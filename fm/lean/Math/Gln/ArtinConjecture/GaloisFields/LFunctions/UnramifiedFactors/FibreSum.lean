import Gln.ArtinConjecture.GaloisFields.LFunctions.UnramifiedFactors.HolomorphicFactor
set_option autoImplicit false
set_option linter.unusedVariables false
open Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MeanTestUnramified
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses
variable {B : Base}

theorem tsum_side_le (v : B.V) (b : Bool) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' p : B.P, (if pl p = v ∧ p.1.2.1 = b then r ^ deg p else 0) ≤ (1 - r)⁻¹ := by
  let s : Set B.P := {p | pl p = v ∧ p.1.2.1 = b}
  let ι : s → ℕ := fun p => deg p.1
  have hι : Function.Injective ι := by
    intro x y hxy
    have hx : pl x.1 = v ∧ x.1.1.2.1 = b := x.2
    have hy : pl y.1 = v ∧ y.1.1.2.1 = b := y.2
    have h3 : x.1.1.2.2 = y.1.1.2.2 := PNat.coe_inj.mp hxy
    have h1 : x.1.1.1 = y.1.1.1 := hx.1.trans hy.1.symm
    have h2 : x.1.1.2.1 = y.1.1.2.1 := hx.2.trans hy.2.symm
    exact Subtype.ext (Subtype.ext (Prod.ext h1 (Prod.ext h2 h3)))
  have hg : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hf : Summable (fun x : s => r ^ deg x.1) := hg.comp_injective hι
  have e1 : ∑' p : B.P, (if pl p = v ∧ p.1.2.1 = b then r ^ deg p else 0) = ∑' x : s, r ^ deg x.1 := by
    rw [tsum_subtype s (fun p => r ^ deg p)]
    refine tsum_congr (fun p => ?_)
    by_cases hp : pl p = v ∧ p.1.2.1 = b
    · rw [if_pos hp, Set.indicator_of_mem (show p ∈ s from hp)]
    · rw [if_neg hp, Set.indicator_of_notMem (show p ∉ s from hp)]
  rw [e1, ← tsum_geometric_of_lt_one hr0 hr1]
  exact Summable.tsum_le_tsum_of_inj ι hι (fun c _ => pow_nonneg hr0 _) (fun i => le_refl _) hf hg

theorem tsum_fib_le (v : B.V) (hq : 2 ≤ B.q v) (ε : ℝ) (hε : 0 < ε) :
    ∑' p : B.P, (if pl p = v then ((nm p : ℝ) ^ (-ε)) else 0) ≤ 2 * (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  have hq' : (1 : ℝ) < (B.q v : ℝ) := by exact_mod_cast (show 1 < B.q v by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (B.q v : ℝ) ^ (-ε) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ Real.rpow_nonneg (by linarith) _
  have hr1 : r < 1 := hr ▸ Real.rpow_lt_one_of_one_lt_of_neg hq' (by linarith)
  have hr2 : r ≤ (2 : ℝ) ^ (-ε) := by
    rw [hr]; exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hq) (by linarith)
  have h21 : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have he : ∀ p : B.P, pl p = v → ((nm p : ℝ) ^ (-ε)) = r ^ deg p := by
    intro p hp
    unfold nm
    rw [hp, hr, Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), mul_comm]
  have e1 : ∑' p : B.P, (if pl p = v then ((nm p : ℝ) ^ (-ε)) else 0) =
      ∑' p : B.P, ((if pl p = v ∧ p.1.2.1 = true then r ^ deg p else 0) +
        (if pl p = v ∧ p.1.2.1 = false then r ^ deg p else 0)) := by
    refine tsum_congr (fun p => ?_)
    by_cases hp : pl p = v
    · rw [if_pos hp, he p hp]
      cases hb : p.1.2.1 <;> simp [hp]
    · simp [hp]
  rw [e1, (summable_fibre_side_pow_deg v true r hr0 hr1).tsum_add (summable_fibre_side_pow_deg v false r hr0 hr1)]
  have h1 := tsum_side_le v true r hr0 hr1
  have h2 := tsum_side_le v false r hr0 hr1
  have h3 : (1 - r)⁻¹ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := inv_anti₀ (by linarith) (by linarith)
  linarith

end ArtinGaloisProofs.MeanTestUnramified
