use inquiry_boundary::{ranking_tasks::RankingTask, ranking_worker::rank_request};
use serde::Deserialize;
use serde_json::Value;
use std::{
    collections::BTreeMap,
    fs::File,
    io::{BufRead, BufReader},
    path::Path,
};

#[derive(Deserialize)]
struct TaskRecord {
    fingerprint: String,
    task_sha256: String,
    task: RankingTask,
}

#[derive(Deserialize)]
struct Candidate {
    id: String,
    features: [f64; 6],
}

#[test]
fn reproduces_public_features_and_order_on_frozen_ranking_steps() {
    let publication = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../dag/derivations/publication_records/evidence/ranking-publication-20261101");
    let tasks: Vec<TaskRecord> =
        serde_json::from_reader(File::open(publication.join("tasks.json")).unwrap()).unwrap();
    for row in &tasks {
        assert_eq!(row.task.fingerprint().unwrap(), row.fingerprint);
    }
    let tasks: BTreeMap<_, _> = tasks
        .into_iter()
        .map(|row| (row.task_sha256, row.task))
        .collect();
    assert_eq!(tasks.len(), 40);
    let model: Value =
        serde_json::from_reader(File::open(publication.join("model.json")).unwrap()).unwrap();
    let weights: [f64; 6] = serde_json::from_value(model["weights"].clone()).unwrap();
    let adjudication = BufReader::new(File::open(publication.join("adjudication.jsonl")).unwrap());
    let mut truth = adjudication
        .lines()
        .map(|line| serde_json::from_str::<Value>(&line.unwrap()).unwrap());
    let mut checked = 0;
    let fresh = inquiry_boundary::ranking_tasks::corpus(&811.into(), 16, 12).unwrap();
    let mut schedule = inquiry_boundary::ranking_trial::assignments(&fresh);
    let mut trials = 0;
    let rows = BufReader::new(File::open(publication.join("rows.jsonl")).unwrap());
    for line in rows.lines() {
        let row: Value = serde_json::from_str(&line.unwrap()).unwrap();
        let task = &tasks[row["task_sha256"].as_str().unwrap()];
        let scheduled = schedule.next().expect("unscheduled ranking row");
        assert_eq!(scheduled.record.task_sha256, row["task_sha256"]);
        assert_eq!(scheduled.record.split, row["split"]);
        assert_eq!(scheduled.method, row["method"]);
        assert_eq!(
            scheduled.observation_budget,
            row["observation_budget"].as_u64().unwrap() as usize
        );
        assert_eq!(
            scheduled.repetition,
            row["repetition"].as_u64().unwrap() as usize
        );
        assert_eq!(
            scheduled.position,
            row["position"].as_u64().unwrap() as usize
        );
        let mut observations = row["steps"].as_array().unwrap().iter();
        let mut attempts = row["attempts"].as_array().unwrap().iter();
        let trial = inquiry_boundary::ranking_trial::execute(
            task,
            row["method"].as_str().unwrap(),
            &weights,
            row["observation_budget"].as_u64().unwrap() as usize,
            row["compute_budget"].as_u64().unwrap() as usize,
            |test| {
                let step = observations.next().expect("unexpected observation");
                assert_eq!(test, step["test"].as_str().unwrap());
                Ok(step["outcome"].as_str().unwrap().to_owned())
            },
            |request| {
                let attempt = attempts.next().expect("unexpected proposal");
                assert_eq!(*request, attempt["request"]);
                Ok(attempt["reply"].clone())
            },
        )
        .unwrap();
        assert!(observations.next().is_none() && attempts.next().is_none());
        let mut expected_costs = row["costs"].as_object().unwrap().clone();
        expected_costs.remove("oracle_preparation").unwrap();
        assert_eq!(trial.costs.as_object().unwrap().len(), expected_costs.len());
        for (phase, cost) in expected_costs {
            assert_eq!(trial.costs[&phase]["calls"], cost["calls"]);
            assert_eq!(trial.costs[&phase]["wall_ns"], 0);
            assert_eq!(trial.costs[&phase]["host_cpu_ns"], 0);
        }
        let actual = serde_json::to_value(trial).unwrap();
        for (key, value) in actual.as_object().unwrap() {
            assert_eq!(*value, row[key], "trial {} field {key}", row["row"]);
        }
        let verdict = truth.next().unwrap();
        assert_eq!(verdict["row"], row["row"]);
        let hidden = verdict["hidden"].as_str().unwrap();
        assert_eq!(scheduled.hidden, hidden);
        assert_eq!(
            scheduled.hidden_index,
            verdict["hidden_index"].as_u64().unwrap() as usize
        );
        assert_eq!(
            inquiry_boundary::ranking_trial::check_action(task, &actual, hidden),
            verdict["independent_check"].as_bool().unwrap()
        );
        let mut tampered = actual;
        tampered["observation_units"] = Value::Null;
        assert!(!inquiry_boundary::ranking_trial::check_action(
            task, &tampered, hidden
        ));
        trials += 1;
        for step in row["steps"].as_array().unwrap() {
            let belief: Vec<_> = step["before"]
                .as_array()
                .unwrap()
                .iter()
                .map(|model| model.as_str().unwrap())
                .collect();
            let candidates: Vec<Candidate> =
                serde_json::from_value(step["request"]["candidates"].clone()).unwrap();
            for candidate in candidates {
                assert_eq!(
                    task.features(&belief, &candidate.id).unwrap(),
                    candidate.features
                );
            }
            let order = rank_request(&step["request"].to_string()).unwrap();
            assert_eq!(serde_json::to_value(order).unwrap(), step["reply"]["order"]);
            checked += 1;
        }
    }
    assert!(truth.next().is_none() && schedule.next().is_none());
    assert_eq!(trials, 5_400);
    assert_eq!(checked, 5_277);
    println!("Checked {checked} frozen ranking steps.");
}

#[test]
fn regenerates_the_frozen_ranking_corpus() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../dag/derivations/publication_records/evidence/ranking-publication-20261101/tasks.json",
    );
    let recorded: Value = serde_json::from_reader(File::open(path).unwrap()).unwrap();
    let generated = inquiry_boundary::ranking_tasks::corpus(&811.into(), 16, 12).unwrap();
    assert_eq!(serde_json::to_value(generated).unwrap(), recorded);
}

#[test]
fn regenerates_the_frozen_model_using_training_only() {
    use inquiry_boundary::ranking_tasks::{corpus, diagnostics, fit, fit_measured};
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(
        "../../dag/derivations/publication_records/evidence/ranking-publication-20261101/model.json",
    );
    let recorded: Value = serde_json::from_reader(File::open(&path).unwrap()).unwrap();
    let generated = corpus(&811.into(), 16, 12).unwrap();
    let (model, costs) = fit_measured(&generated[..16], 160).unwrap();
    assert_eq!(
        costs["gradient_coordinate_updates"].as_u64().unwrap(),
        160 * model.training_examples as u64 * 6
    );
    assert_eq!(serde_json::to_value(&model).unwrap(), recorded);
    let rows = BufReader::new(File::open(path.with_file_name("diagnostics.jsonl")).unwrap())
        .lines()
        .map(|line| serde_json::from_str::<Value>(&line.unwrap()).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(diagnostics(&generated, &model).unwrap(), rows);
    assert!(fit(&generated, 160).is_err());
}

#[test]
fn malformed_ranking_reply_cannot_observe_or_authorize() {
    use inquiry_boundary::{ranking_tasks::corpus, ranking_trial::execute};
    use serde_json::json;
    let tasks = corpus(&811.into(), 2, 0).unwrap();
    let task = &tasks[1].task;
    for (reply, complete) in [
        (json!({"order": ["t0"]}), false),
        (
            json!({"order": ["outside", "outside"], "worker_cpu_ns": 0}),
            true,
        ),
    ] {
        let trial = execute(
            task,
            "fixed",
            &[0.0; 6],
            16,
            1024,
            |_| panic!("invalid ranking reply acquired an observation"),
            |_| Ok(reply.clone()),
        )
        .unwrap();
        assert_eq!(trial.status, "processing_failure");
        assert_eq!(trial.action, None);
        assert_eq!(trial.observation_reads, 0);
        assert_eq!(trial.worker_cpu_complete, complete);
        assert_eq!(trial.attempts[0]["failure"], "protocol");
    }
}
