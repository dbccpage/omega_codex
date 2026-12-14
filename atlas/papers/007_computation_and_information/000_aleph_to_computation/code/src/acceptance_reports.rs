use std::collections::BTreeMap;

fn main() {
    let largest_input_count = 6_u32;
    let mut masks_checked = 0;
    let mut reports_checked = 0;
    let mut largest_family = 0;

    // Bit i records whether the language accepts input i.
    for input_count in 0..=largest_input_count {
        let language_count = 1_u64 << input_count;
        for observed in 0..language_count {
            let mut fibers = BTreeMap::new();
            for language in 0..language_count {
                let report = language & observed;
                *fibers.entry(report).or_insert(0_u64) += 1;
            }
            let observed_count = observed.count_ones();
            let free_count = input_count - observed_count;
            assert_eq!(fibers.len(), 1_usize << observed_count);
            for (report, count) in fibers {
                assert_eq!(report & observed, report);
                assert_eq!(count, 1_u64 << free_count);
                largest_family = largest_family.max(count);
                reports_checked += 1;
            }
            masks_checked += 1;
        }
    }
    println!(
        "{{\"inputs_through\":{largest_input_count},\"masks_checked\":{masks_checked},\
         \"reports_checked\":{reports_checked},\"largest_indistinguishable_family\":{largest_family}}}"
    );
}
