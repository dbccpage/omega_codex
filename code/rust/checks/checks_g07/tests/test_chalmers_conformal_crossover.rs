use num_rational::Ratio;
use num_traits::Signed;
use serde_json::{json, Value};

const FIXTURE: &str = include_str!(
    "../../../../../experiments/chalmers_gr_sr_qm_qualia_review/evidence/conformal_crossover_fixture.json"
);

fn port(value: &Value) -> usize {
    value.as_u64().unwrap().try_into().unwrap()
}

fn positive_scale(raw: &Value) -> Option<Ratio<i64>> {
    let [numerator, denominator] = raw.as_array()?.as_slice() else {
        return None;
    };
    let (numerator, denominator) = (numerator.as_i64()?, denominator.as_i64()?);
    if numerator <= 0 || denominator <= 0 {
        return None;
    }
    Some(Ratio::new(numerator, denominator))
}

#[test]
fn rejects_nonpositive_rescaling() {
    let mut fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    for scale in [json!([-7, 3]), json!([0, 3]), json!([7, 0])] {
        fixture["target_scale"] = scale;
        assert!(positive_scale(&fixture["target_scale"]).is_none());
    }
}

#[test]
fn matching_requires_an_independent_calibration_port() {
    let fixture: Value = serde_json::from_str(FIXTURE).unwrap();
    let rows = fixture["edge_squares"].as_array().unwrap();
    let mut source = [[Ratio::from_integer(0_i64); 4]; 4];
    let scale = positive_scale(&fixture["target_scale"]).expect("positive fixture scale");
    for row in rows {
        let (u, v) = (port(&row[0]), port(&row[1]));
        source[u][v] = Ratio::from_integer(row[2].as_i64().unwrap());
        source[v][u] = source[u][v];
    }
    let target = source.map(|row| row.map(|value| scale * value));
    let source_reference = source[0][1].abs();
    let target_reference = target[0][1].abs();
    let mut matchings = Vec::new();
    for first in 0..2 {
        // A role- and track-preserving bijection is determined by the first port.
        let matching = [first, first ^ 1, first ^ 2, first ^ 3];
        if (0..4).all(|u| {
            (0..4).all(|v| {
                let source_interval = source[u][v];
                let target_interval = target[matching[u]][matching[v]];
                source_interval.signum() == target_interval.signum()
                    && source_interval / source_reference == target_interval / target_reference
            })
        }) {
            matchings.push(matching);
        }
    }
    assert_eq!(json!(matchings), fixture["matchings"]);
    let data = port(&fixture["source_data_port"]);
    let calibration = port(&fixture["source_calibration_port"]);
    let delivered: Vec<_> = matchings.iter().map(|p| p[data]).collect();
    let anchors: Vec<_> = matchings.iter().map(|p| p[calibration]).collect();
    assert_eq!(json!(delivered), fixture["delivered_ports"]);
    assert_eq!(json!(anchors), fixture["calibration_ports"]);
    assert_ne!(delivered[0], delivered[1]);
    for p in matchings {
        for source_rename in 0..2 {
            for target_rename in 0..2 {
                let renamed_calibration = calibration ^ source_rename;
                let new_anchor = p[renamed_calibration ^ source_rename] ^ target_rename;
                let decoded = (data ^ source_rename) ^ renamed_calibration ^ new_anchor;
                assert_eq!(decoded, p[data] ^ target_rename);
            }
        }
    }
}
