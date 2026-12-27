//! Features computed entirely from the supplied task and remaining model labels.

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Deserialize, Serialize)]
pub struct Instrument {
    pub cost: u8,
    pub outcomes: BTreeMap<String, String>,
}

#[derive(Debug, Deserialize, Serialize)]
pub struct RankingTask {
    pub models: Vec<String>,
    pub actions: BTreeMap<String, Vec<String>>,
    pub tests: BTreeMap<String, Instrument>,
    pub assumptions: Vec<String>,
}

type Representation = (Vec<Vec<usize>>, Vec<(u8, Vec<usize>)>);

fn permutations(order: &mut [usize], start: usize, visit: &mut impl FnMut(&[usize])) {
    if start == order.len() {
        visit(order);
        return;
    }
    for index in start..order.len() {
        order.swap(start, index);
        permutations(order, start + 1, visit);
        order.swap(start, index);
    }
}

impl RankingTask {
    /// Canonical fingerprint for benchmark tasks of up to six models.
    pub fn fingerprint(&self) -> Result<String, Box<dyn std::error::Error>> {
        let models: Vec<_> = self.models.iter().map(String::as_str).collect();
        let unique: BTreeSet<_> = models.iter().copied().collect();
        if !(1..=6).contains(&models.len())
            || unique.len() != models.len()
            || self.actions.len() != models.len()
            || models
                .iter()
                .any(|model| self.actions.get(*model).is_none_or(Vec::is_empty))
            || self.tests.values().any(|test| {
                test.outcomes.len() != models.len()
                    || models
                        .iter()
                        .any(|model| !test.outcomes.contains_key(*model))
            })
        {
            return Err("invalid ranking fingerprint task".into());
        }
        let actions: BTreeSet<_> = self.actions.values().flatten().collect();
        let mut order: Vec<_> = (0..models.len()).collect();
        let mut best: Option<Representation> = None;
        permutations(&mut order, 0, &mut |order| {
            let mut incidence: Vec<Vec<_>> = actions
                .iter()
                .map(|action| {
                    order
                        .iter()
                        .enumerate()
                        .filter(|(_, model)| self.actions[models[**model]].contains(action))
                        .map(|(position, _)| position)
                        .collect()
                })
                .collect();
            incidence.sort_unstable();
            let mut instruments: Vec<_> = self
                .tests
                .values()
                .map(|instrument| {
                    let mut labels = BTreeMap::new();
                    let partition: Vec<_> = order
                        .iter()
                        .map(|&model| {
                            let next = labels.len();
                            *labels
                                .entry(&instrument.outcomes[models[model]])
                                .or_insert(next)
                        })
                        .collect();
                    (instrument.cost, partition)
                })
                .collect();
            instruments.sort_unstable();
            let representation = (incidence, instruments);
            if best
                .as_ref()
                .is_none_or(|previous| representation < *previous)
            {
                best = Some(representation);
            }
        });
        let bytes = serde_json::to_vec(&best.ok_or("empty fingerprint traversal")?)?;
        Ok(format!("{:x}", Sha256::digest(bytes)))
    }

    /// Return outcome fibers in label order, preserving the input belief order within them.
    pub fn groups<'a>(
        &self,
        belief: &[&'a str],
        test: &str,
    ) -> Result<Vec<Vec<&'a str>>, &'static str> {
        let instrument = self.tests.get(test).ok_or("unknown ranking instrument")?;
        if belief.is_empty()
            || belief.iter().copied().collect::<BTreeSet<_>>().len() != belief.len()
        {
            return Err("belief must be nonempty with unique models");
        }
        let mut groups = BTreeMap::<&str, Vec<&str>>::new();
        for &model in belief {
            let outcome = instrument
                .outcomes
                .get(model)
                .ok_or("missing ranking outcome")?;
            if !self.models.iter().any(|known| known == model) || !self.actions.contains_key(model)
            {
                return Err("unknown ranking model");
            }
            groups.entry(outcome).or_default().push(model);
        }
        Ok(groups.into_values().collect())
    }

    pub fn features(&self, belief: &[&str], test: &str) -> Result<[f64; 6], &'static str> {
        let groups = self.groups(belief, test)?;
        let cost = self.tests[test].cost;
        if !(1..=6).contains(&cost) {
            return Err("ranking instrument cost out of range");
        }
        let size = belief.len() as f64;
        let squared_sizes: f64 = groups
            .iter()
            .map(|group| (group.len() as f64).powi(2))
            .sum();
        let terminal: usize = groups
            .iter()
            .filter(|group| {
                self.actions[group[0]].iter().any(|action| {
                    group[1..]
                        .iter()
                        .all(|model| self.actions[*model].contains(action))
                })
            })
            .map(Vec::len)
            .sum();
        let largest = groups
            .iter()
            .map(Vec::len)
            .max()
            .ok_or("missing ranking groups")?;
        Ok([
            1.0,
            f64::from(cost) / 6.0,
            squared_sizes / (size * size),
            terminal as f64 / size,
            groups.len() as f64 / size,
            largest as f64 / size,
        ])
    }
}

#[derive(Debug, Deserialize, Serialize)]
pub struct TaskRecord {
    pub split: String,
    pub index: usize,
    pub fingerprint: String,
    pub task_sha256: String,
    pub task: RankingTask,
}

/// Reconstruct the deterministic synthetic corpus used by the ranking campaign.
pub fn corpus(
    seed: &num_bigint::BigInt,
    train_count: usize,
    test_count: usize,
) -> Result<Vec<TaskRecord>, Box<dyn std::error::Error>> {
    let mut rng = crate::recorded_random::RecordedRandom::from_integer(seed);
    let mut records = Vec::new();
    let mut seen = BTreeSet::new();
    for (split, count, size) in [
        ("train", train_count, 4),
        ("heldout", test_count, 4),
        ("shifted", test_count, 6),
    ] {
        for index in 0..count {
            loop {
                let models: Vec<_> = (0..size).map(|i| format!("m{i}")).collect();
                let actions = models
                    .iter()
                    .enumerate()
                    .map(|(i, model)| {
                        let mut menu = vec![format!("a{i}")];
                        for action in ["p0", "p1"] {
                            let include = rng.unit_float() < 0.5;
                            if split != "shifted" && include {
                                menu.push(action.to_owned());
                            }
                        }
                        if split != "shifted" && index % 8 == 0 {
                            menu.push("common".to_owned());
                        }
                        (model.clone(), menu)
                    })
                    .collect();
                let mut instruments: Vec<_> = (0..4)
                    .map(|_| Instrument {
                        cost: 1 + rng.below(6) as u8,
                        outcomes: models
                            .iter()
                            .map(|model| (model.clone(), rng.below(3).to_string()))
                            .collect(),
                    })
                    .collect();
                instruments.push(Instrument {
                    cost: 6,
                    outcomes: models
                        .iter()
                        .enumerate()
                        .map(|(i, model)| (model.clone(), i.to_string()))
                        .collect(),
                });
                for i in (1..instruments.len()).rev() {
                    let j = rng.below((i + 1) as u32) as usize;
                    instruments.swap(i, j);
                }
                let task = RankingTask {
                    models,
                    actions,
                    tests: instruments
                        .into_iter()
                        .enumerate()
                        .map(|(i, test)| (format!("t{i}"), test))
                        .collect(),
                    assumptions: vec![
                        "synthetic noiseless deterministic admitted family".to_owned()
                    ],
                };
                let fingerprint = task.fingerprint()?;
                if seen.insert(fingerprint.clone()) {
                    let canonical =
                        crate::finite_decisions::legacy_json(&serde_json::to_value(&task)?)?;
                    let task_sha256 = format!("{:x}", Sha256::digest(canonical.as_bytes()));
                    records.push(TaskRecord {
                        split: split.to_owned(),
                        index,
                        fingerprint,
                        task_sha256,
                        task,
                    });
                    break;
                }
            }
        }
    }
    Ok(records)
}

const FEATURE_NAMES: [&str; 6] = [
    "bias",
    "cost_div_6",
    "collision_fraction",
    "terminal_fraction",
    "outcome_fraction",
    "largest_fiber_fraction",
];

struct TrainingExample<'a> {
    features: [f64; 6],
    target: f64,
    belief: Vec<&'a str>,
    test: &'a str,
}

struct Teacher<'a> {
    task: &'a RankingTask,
    values: BTreeMap<Vec<&'a str>, f64>,
}

impl<'a> Teacher<'a> {
    fn terminal(&self, belief: &[&str]) -> bool {
        self.task.actions[belief[0]].iter().any(|action| {
            belief[1..]
                .iter()
                .all(|model| self.task.actions[*model].contains(action))
        })
    }

    fn value(&mut self, belief: &[&'a str]) -> Result<f64, &'static str> {
        if self.terminal(belief) {
            return Ok(0.0);
        }
        if let Some(&cached) = self.values.get(belief) {
            return Ok(cached);
        }
        let mut best: Option<f64> = None;
        for test in self.task.tests.keys() {
            let groups = self.task.groups(belief, test)?;
            if groups.len() > 1 {
                let candidate = self.cost(belief.len(), test, &groups)?;
                best = Some(best.map_or(candidate, |previous| previous.min(candidate)));
            }
        }
        let best = best.ok_or("unresolvable ranking belief")?;
        self.values.insert(belief.to_vec(), best);
        Ok(best)
    }

    fn cost(
        &mut self,
        size: usize,
        test: &str,
        groups: &[Vec<&'a str>],
    ) -> Result<f64, &'static str> {
        let mut continuation = 0.0;
        for group in groups {
            continuation += group.len() as f64 / size as f64 * self.value(group)?;
        }
        Ok(f64::from(self.task.tests[test].cost) + continuation)
    }

    fn examples(&mut self) -> Result<Vec<TrainingExample<'a>>, Box<dyn std::error::Error>> {
        let models = &self.task.models;
        self.task.fingerprint()?;
        let mut examples = Vec::new();
        for size in 2..=models.len() {
            let mut combinations: Vec<Vec<usize>> = (1..(1usize << models.len()))
                .filter(|mask| mask.count_ones() as usize == size)
                .map(|mask| (0..models.len()).filter(|i| mask & (1 << i) != 0).collect())
                .collect();
            combinations.sort_unstable();
            for combination in combinations {
                let belief: Vec<_> = combination.iter().map(|i| models[*i].as_str()).collect();
                if self.terminal(&belief) {
                    continue;
                }
                for test in self.task.tests.keys() {
                    let groups = self.task.groups(&belief, test)?;
                    if groups.len() > 1 {
                        let features = self.task.features(&belief, test)?;
                        let target = self.cost(size, test, &groups)? / 24.0;
                        examples.push(TrainingExample {
                            features,
                            target,
                            belief: belief.clone(),
                            test,
                        });
                    }
                }
            }
        }
        Ok(examples)
    }
}

#[derive(Debug, Serialize)]
pub struct RankingModel<'a> {
    pub schema: &'static str,
    pub features: [&'static str; 6],
    pub weights: [f64; 6],
    pub epochs: usize,
    pub step: f64,
    pub l2_gradient: f64,
    pub training_examples: usize,
    pub training_fingerprints: Vec<&'a str>,
}

pub fn fit(
    records: &[TaskRecord],
    epochs: usize,
) -> Result<RankingModel<'_>, Box<dyn std::error::Error>> {
    Ok(fit_inner(records, epochs, false)?.0)
}

pub fn fit_measured(
    records: &[TaskRecord],
    epochs: usize,
) -> Result<(RankingModel<'_>, serde_json::Value), Box<dyn std::error::Error>> {
    fit_inner(records, epochs, true)
}

type FitResult<'a> = Result<(RankingModel<'a>, serde_json::Value), Box<dyn std::error::Error>>;

fn fit_inner(records: &[TaskRecord], epochs: usize, measured: bool) -> FitResult<'_> {
    if !(1..=1000).contains(&epochs) {
        return Err("training epochs must be 1..1000".into());
    }
    if records.is_empty() || records.iter().any(|record| record.split != "train") {
        return Err("fit accepts training split only".into());
    }
    let label_start = timing_start(measured)?;
    let mut examples = Vec::new();
    for record in records {
        examples.extend(
            Teacher {
                task: &record.task,
                values: BTreeMap::new(),
            }
            .examples()?,
        );
    }
    if examples.is_empty() {
        return Err("training requires nonterminal labelled examples".into());
    }
    let label_preparation = timing_end(label_start)?;
    let optimization_start = timing_start(measured)?;
    let mut weights = [0.0; 6];
    for _ in 0..epochs {
        let mut gradient = [0.0; 6];
        for TrainingExample {
            features, target, ..
        } in &examples
        {
            let prediction = weights
                .iter()
                .zip(features)
                .map(|(weight, value)| weight * value)
                .sum::<f64>();
            for j in 0..6 {
                gradient[j] += 2.0 * (prediction - target) * features[j] / examples.len() as f64;
            }
        }
        for j in 0..6 {
            weights[j] -= 0.2 * (gradient[j] + 0.002 * weights[j]);
        }
    }
    let optimization = timing_end(optimization_start)?;
    let model = RankingModel {
        schema: "linear-ranking/1",
        features: FEATURE_NAMES,
        weights,
        epochs,
        step: 0.2,
        l2_gradient: 0.002,
        training_examples: examples.len(),
        training_fingerprints: records
            .iter()
            .map(|record| record.fingerprint.as_str())
            .collect(),
    };
    Ok((
        model,
        serde_json::json!({
            "label_preparation": label_preparation,
            "optimization": optimization,
            "gradient_coordinate_updates": epochs * examples.len() * 6,
        }),
    ))
}

fn timing_start(measured: bool) -> std::io::Result<Option<(std::time::Instant, u64)>> {
    if measured {
        Ok(Some((
            std::time::Instant::now(),
            crate::process_clock::cpu_ns()?,
        )))
    } else {
        Ok(None)
    }
}

fn timing_end(start: Option<(std::time::Instant, u64)>) -> std::io::Result<serde_json::Value> {
    if let Some((wall, cpu)) = start {
        Ok(serde_json::json!({
            "wall_ns": wall.elapsed().as_nanos(),
            "cpu_ns": crate::process_clock::cpu_ns()?.saturating_sub(cpu),
        }))
    } else {
        Ok(serde_json::json!({"wall_ns": 0, "cpu_ns": 0}))
    }
}

/// Score public-table teacher examples after the model is fixed.
pub fn diagnostics(
    records: &[TaskRecord],
    model: &RankingModel<'_>,
) -> Result<Vec<serde_json::Value>, Box<dyn std::error::Error>> {
    let mut rows = Vec::new();
    for record in records {
        let mut teacher = Teacher {
            task: &record.task,
            values: BTreeMap::new(),
        };
        for example in teacher.examples()? {
            let prediction = model
                .weights
                .iter()
                .zip(example.features)
                .map(|(weight, feature)| weight * feature)
                .sum::<f64>();
            rows.push(serde_json::json!({
                "features": example.features, "target": example.target,
                "belief": example.belief, "test": example.test,
                "split": record.split, "task_sha256": record.task_sha256,
                "prediction": prediction,
                "absolute_error_units": 24.0 * (prediction - example.target).abs(),
            }));
        }
    }
    Ok(rows)
}
