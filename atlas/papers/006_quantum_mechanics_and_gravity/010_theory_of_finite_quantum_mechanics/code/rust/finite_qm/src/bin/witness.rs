use finite_qm::{
    authority_from_structure, bell_amplitude_population, born_l1_reencoding, born_total,
    channel_population_shadow, competitor, factors_on_declared_product, kernel_action,
    kraus_resolution, path_sum_step, reading_paths, sector_add, separable_half_mixture_population,
    third_order, two_path_interference, Edge, Gauss, Kraus, MatrixRole, StructureCert,
    WitnessError,
};

fn main() {
    let weights = born_l1_reencoding(&[Gauss::real(3), Gauss::real(4)]).expect("normalization");
    let cross = two_path_interference(Gauss::real(1), Gauss::real(1)).expect("cross term");
    let product = factors_on_declared_product(MatrixRole::PureAmplitude, [[1, 1], [0, 0]]).expect("factor");
    let bell = factors_on_declared_product(MatrixRole::PureAmplitude, [[1, 0], [0, 1]]).expect("non-factor");
    let edges = [
        Edge { from: 0, to: 1, weight: 1 },
        Edge { from: 1, to: 0, weight: 1 },
    ];
    let stepped = path_sum_step(2, &edges, &[1, 0]).expect("path-sum step");
    let acted = kernel_action(2, &edges, &[1, 0]).expect("kernel");
    assert_eq!(stepped, acted);
    let swap = Kraus {
        matrix: [
            [Gauss::real(0), Gauss::real(1)],
            [Gauss::real(1), Gauss::real(0)],
        ],
    };
    let shadow = channel_population_shadow(&[swap]).expect("column-stochastic shadow");
    let verdict = authority_from_structure(&StructureCert {
        claim_id: "FQ-L1".to_string(),
        derived: true,
    });
    println!("normalization {} {}", weights[0], weights[1]);
    println!("cross term {} {}", cross.coherent, cross.l1_sum);
    println!("factor {}", if product { "yes" } else { "no" });
    println!("non-factor {}", if bell { "no" } else { "yes" });
    println!("path-sum step {} {}", stepped[0], stepped[1]);
    println!(
        "column-stochastic shadow {} {}",
        shadow[0][1].add(shadow[1][1]).expect("sum"),
        shadow[0][0].add(shadow[1][0]).expect("sum")
    );
    println!(
        "authority refusal {}",
        if verdict.grants_authority { "granted" } else { &verdict.reviewed_claim }
    );
    let (x, y, z) = reading_paths();
    let xyz = sector_add(sector_add(x, y).expect("xy"), z).expect("xyz");
    println!("rival born {}", born_total(xyz).expect("rival born"));
    println!("rival competitor {}", competitor(xyz).expect("rival competitor"));
    println!("i3 born {}", third_order(born_total, x, y, z).expect("i3 born"));
    println!("i3 competitor {}", third_order(competitor, x, y, z).expect("i3 competitor"));
    let bad = Kraus {
        matrix: [
            [Gauss::real(1), Gauss::real(1)],
            [Gauss::real(0), Gauss::real(0)],
        ],
    };
    let resolution = kraus_resolution(&[bad]).expect("resolution");
    let refused = channel_population_shadow(&[bad]).expect_err("unresolved gram");
    println!(
        "column sums {} {} gram off {} {}",
        resolution.column_sums[0],
        resolution.column_sums[1],
        resolution.gram[0][1].re,
        if refused == WitnessError::NotAChannel { "refused" } else { "accepted" }
    );
    let population = bell_amplitude_population();
    assert_eq!(population, separable_half_mixture_population());
    println!(
        "population {} {} {} {}",
        population[0], population[1], population[2], population[3]
    );
    let role = factors_on_declared_product(MatrixRole::PopulationTable, [[1, 0], [0, 1]]);
    println!(
        "amplitude role {}",
        match role {
            Err(WitnessError::NotAnAmplitudeMatrix) => "refused",
            _ => "accepted",
        }
    );
}
