use super::{Cost, Decision, Fixture, Policy, Receipt, Target};
use std::{collections::BTreeMap, fmt};

const MAX_MODELS: usize = 12;
const MAX_TESTS: usize = 10;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OracleError {
    TableLimit,
    UnknownModel,
    InconsistentSignatures,
}

impl fmt::Display for OracleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::TableLimit => "finite oracle supports at most twelve models and ten tests",
            Self::UnknownModel => "model absent from the fixture",
            Self::InconsistentSignatures => "signature certificate and recurrence disagree",
        })
    }
}

impl std::error::Error for OracleError {}

type Models = u16;

fn indices(models: Models) -> impl Iterator<Item = usize> + Clone {
    (0..MAX_MODELS).filter(move |index| models & (1 << index) != 0)
}

struct Partition<'a> {
    name: &'a str,
    cost: &'a Cost,
    cells: BTreeMap<&'a str, Models>,
}

impl<'a> Partition<'a> {
    fn split(&self, models: Models) -> impl Iterator<Item = (&'a str, Models)> + '_ {
        self.cells.iter().filter_map(move |(&label, &cell)| {
            let residual = cell & models;
            (residual != 0).then_some((label, residual))
        })
    }
}

struct Panel<'a> {
    fixture: &'a Fixture,
    all: Models,
    partitions: Vec<Partition<'a>>,
}

impl<'a> Panel<'a> {
    fn new(fixture: &'a Fixture) -> Result<Self, OracleError> {
        if fixture.models.len() > MAX_MODELS || fixture.tests.len() > MAX_TESTS {
            return Err(OracleError::TableLimit);
        }
        let partitions = fixture
            .tests
            .iter()
            .map(|(name, test)| {
                let mut cells = BTreeMap::new();
                for (index, model) in fixture.models.iter().enumerate() {
                    let outcome = test.outcomes[model].as_str();
                    *cells.entry(outcome).or_default() |= 1 << index;
                }
                Partition {
                    name,
                    cost: &test.cost,
                    cells,
                }
            })
            .collect();
        Ok(Self {
            fixture,
            all: (1 << fixture.models.len()) - 1,
            partitions,
        })
    }

    fn names(&self, models: Models) -> Vec<String> {
        indices(models)
            .map(|index| self.fixture.models[index].clone())
            .collect()
    }

    fn common_action(&self, models: Models) -> Option<&'a str> {
        let mut models = indices(models).map(|index| &self.fixture.models[index]);
        let first = models.next()?;
        self.fixture.actions[first].iter().find_map(|action| {
            models
                .clone()
                .all(|model| self.fixture.actions[model].contains(action))
                .then_some(action.as_str())
        })
    }

    fn terminal(&self, models: Models, target: Target) -> Option<Option<&'a str>> {
        match target {
            Target::Action => self.common_action(models).map(Some),
            Target::Identity => models.is_power_of_two().then_some(None),
        }
    }

    fn selected(&self, selection: usize) -> impl Iterator<Item = &Partition<'a>> {
        self.partitions
            .iter()
            .enumerate()
            .filter_map(move |(index, test)| (selection & (1 << index) != 0).then_some(test))
    }

    fn classes(&self, selection: usize) -> Vec<Models> {
        let mut classes = vec![self.all];
        for test in self.selected(selection) {
            classes = classes
                .into_iter()
                .flat_map(|class| test.split(class).map(|(_, residual)| residual))
                .collect();
        }
        classes
    }

    fn impossible_class(&self, target: Target) -> Option<Models> {
        let all_tests = (1 << self.partitions.len()) - 1;
        self.classes(all_tests)
            .into_iter()
            .filter(|&models| self.terminal(models, target).is_none())
            .min_by_key(|models| models.trailing_zeros())
    }
}

enum Branch<'a> {
    Test(usize),
    Leaf(Option<&'a str>),
}

struct Choice<'a> {
    cost: Cost,
    branch: Branch<'a>,
}

struct Search<'p, 'a> {
    panel: &'p Panel<'a>,
    target: Target,
    choices: Vec<Option<Choice<'a>>>,
}

impl Search<'_, '_> {
    fn solve(&mut self, models: Models) -> Result<Cost, OracleError> {
        let slot = usize::from(models);
        if let Some(choice) = &self.choices[slot] {
            return Ok(choice.cost.clone());
        }
        let panel = self.panel;
        let choice = if let Some(action) = panel.terminal(models, self.target) {
            Choice {
                cost: Cost::default(),
                branch: Branch::Leaf(action),
            }
        } else {
            let mut best: Option<Choice<'_>> = None;
            for (index, test) in panel.partitions.iter().enumerate() {
                // A test already used on this path is constant on the current residual.
                // Every considered split strictly shrinks the residual, so it suffices
                // to memoize by residual model set.
                let mut children = test.split(models).map(|(_, residual)| residual);
                let (Some(first), Some(second)) = (children.next(), children.next()) else {
                    continue;
                };
                let mut worst = self.solve(first)?.max(self.solve(second)?);
                for child in children {
                    worst = worst.max(self.solve(child)?);
                }
                let cost = test.cost.plus(&worst);
                // The partitions iterate by test name, so ties keep the first one.
                if best.as_ref().is_none_or(|previous| cost < previous.cost) {
                    best = Some(Choice {
                        cost,
                        branch: Branch::Test(index),
                    });
                }
            }
            best.ok_or(OracleError::InconsistentSignatures)?
        };
        let cost = choice.cost.clone();
        self.choices[slot] = Some(choice);
        Ok(cost)
    }

    fn policy(&self, models: Models) -> Result<Policy, OracleError> {
        let choice = self.choices[usize::from(models)]
            .as_ref()
            .ok_or(OracleError::InconsistentSignatures)?;
        Ok(match choice.branch {
            Branch::Leaf(action) => Policy::Leaf {
                models: self.panel.names(models),
                action: action.map(str::to_owned),
            },
            Branch::Test(index) => {
                let test = &self.panel.partitions[index];
                Policy::Test {
                    test: test.name.to_owned(),
                    children: test
                        .split(models)
                        .map(|(label, residual)| Ok((label.to_owned(), self.policy(residual)?)))
                        .collect::<Result<_, _>>()?,
                }
            }
        })
    }
}

impl Fixture {
    /// Return a minimum worst-path-cost policy or a full-signature obstruction.
    /// The observation budget classifies a feasible optimum after the search.
    pub fn solve(&self, budget: Cost, target: Target) -> Result<Receipt, OracleError> {
        let panel = Panel::new(self)?;
        let decision = if let Some(class) = panel.impossible_class(target) {
            Decision::Impossible {
                certificate: panel.names(class),
            }
        } else {
            let mut search = Search {
                panel: &panel,
                target,
                choices: (0..=panel.all).map(|_| None).collect(),
            };
            let worst_cost = search.solve(panel.all)?;
            let tree = search.policy(panel.all)?;
            if worst_cost <= budget {
                Decision::Certified { worst_cost, tree }
            } else {
                Decision::UnresolvedBudget { worst_cost, tree }
            }
        };
        Ok(Receipt {
            version: 1,
            fixture_sha256: self.sha256.clone(),
            assumptions: self.assumptions.clone(),
            target,
            budget,
            replay: "python -m witnessed_decisions.demo".into(),
            decision,
        })
    }

    /// Compute the least cost of a fixed panel paid in full on every path.
    pub fn fixed_cost(&self, target: Target) -> Result<Option<Cost>, OracleError> {
        let panel = Panel::new(self)?;
        Ok((0..1 << panel.partitions.len())
            .filter(|&selection| {
                panel
                    .classes(selection)
                    .into_iter()
                    .all(|class| panel.terminal(class, target).is_some())
            })
            .map(|selection| {
                panel
                    .selected(selection)
                    .fold(Cost::default(), |sum, test| sum.plus(test.cost))
            })
            .min())
    }

    /// Enumerate the inclusion-minimal model sets without a common action.
    pub fn conflicts(&self) -> Result<Vec<Vec<String>>, OracleError> {
        let panel = Panel::new(self)?;
        let mut candidates: Vec<_> = (1..=panel.all).collect();
        candidates.sort_by_cached_key(|&models| {
            (models.count_ones(), indices(models).collect::<Vec<_>>())
        });
        let mut minimal = Vec::new();
        for models in candidates {
            if panel.common_action(models).is_none()
                && !minimal.iter().any(|&edge| edge & !models == 0)
            {
                minimal.push(models);
            }
        }
        Ok(minimal.into_iter().map(|edge| panel.names(edge)).collect())
    }
}
