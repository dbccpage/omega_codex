import Gln.ArtinConjecture.GaloisFields.MeasureTheory.LocalMean.Marginal
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalTraceVariables
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6

theorem norm_multiset_map_sum_le_card_mul {M : Multiset ℂ} {f : ℂ → ℂ} {b : ℝ} (h : ∀ x ∈ M, ‖f x‖ ≤ b) :
    ‖(M.map f).sum‖ ≤ M.card * b := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    have h1 := h x (Multiset.mem_cons_self x M)
    have h2 := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    push_cast
    calc _ ≤ ‖f x‖ + ‖(M.map f).sum‖ := norm_add_le _ _
      _ ≤ b + M.card * b := add_le_add h1 h2
      _ = _ := by ring

theorem th_gap (R : ℕ) : 0 < th (2 * R) - th R / 8 := by
  unfold th
  push_cast
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  rw [sub_pos, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem th_anti (R : ℕ) : th (2 * R) ≤ th R := by
  unfold th
  push_cast
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem term_bound (q : ℕ) (hq : 2 ≤ q) (x e ρ : ℝ) (α u : ℂ) (hα : ‖α‖ ≤ (q : ℝ) ^ (-x))
    (hu : -u.re ≤ e) (he : -x + e ≤ -(ρ)) (k : ℕ) :
    ‖(α * (q : ℂ) ^ (-u)) ^ k‖ ≤ ((q : ℝ) ^ (-ρ)) ^ k := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  rw [norm_pow, norm_mul, norm_natCast_cpow_of_pos (by omega) (-u), neg_re]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  calc ‖α‖ * (q : ℝ) ^ (-u.re) ≤ (q : ℝ) ^ (-x) * (q : ℝ) ^ e :=
        mul_le_mul hα (Real.rpow_le_rpow_of_exponent_le hq1 hu) (by positivity) (by positivity)
    _ = (q : ℝ) ^ (-x + e) := (Real.rpow_add hq0 _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 he

theorem norm_localCoefficient_le (R : ℕ) (q : ℕ) (hq : 2 ≤ q) {sp : Prop} {m m' : ℕ} (A : Fin m → PlaceSide sp → Multiset ℂ)
    (B : Fin m' → PlaceSide sp → Multiset ℂ) (hA : ∀ s, ∑ a, (A a s).card ≤ R) (hB : ∀ s, ∑ j, (B j s).card ≤ 2 * R)
    (hAb : ∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) (hBb : ∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R)))
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) (hz : Reg (th R) 0 z) (s : PlaceSide sp) (k : ℕ+) :
    ‖PLc q A B z s k‖ ≤ 3 * R * ((q : ℝ) ^ (-(th (2 * R) - th R / 8))) ^ (k : ℕ) := by
  set ρ := ((q : ℝ) ^ (-(th (2 * R) - th R / 8))) ^ (k : ℕ) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have ha : ∀ a, ‖((A a s).map fun α => (α * (q : ℂ) ^ (-z.1 a)) ^ (k : ℕ)).sum‖ ≤ (A a s).card * ρ := by
    intro a
    refine norm_multiset_map_sum_le_card_mul fun α hα => term_bound q hq (th R) (th R / 8) _ α _ (hAb a s α hα) ?_ ?_ k
    · have := (hz.1 a); rw [sub_zero] at this; linarith [abs_lt.mp this]
    · linarith [th_anti R]
  have hb : ∀ j, ‖((B j s).map fun β => (β * (q : ℂ) ^ (-z.2 j)) ^ (k : ℕ)).sum‖ ≤ (B j s).card * ρ := by
    intro j
    refine norm_multiset_map_sum_le_card_mul fun β hβ => term_bound q hq (th (2 * R)) (th R / 8) _ β _ (hBb j s β hβ) ?_ ?_ k
    · have := (hz.2 j); linarith
    · linarith
  have hsA : ‖∑ a, ((A a s).map fun α => (α * (q : ℂ) ^ (-z.1 a)) ^ (k : ℕ)).sum‖ ≤ R * ρ := by
    calc _ ≤ ∑ a, ‖((A a s).map fun α => (α * (q : ℂ) ^ (-z.1 a)) ^ (k : ℕ)).sum‖ := norm_sum_le _ _
      _ ≤ ∑ a, ((A a s).card : ℝ) * ρ := Finset.sum_le_sum fun a _ => ha a
      _ = ((∑ a, (A a s).card : ℕ) : ℝ) * ρ := by push_cast; rw [Finset.sum_mul]
      _ ≤ R * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hA s) hρ0
  have hsB : ‖∑ j, ((B j s).map fun β => (β * (q : ℂ) ^ (-z.2 j)) ^ (k : ℕ)).sum‖ ≤ (2 * R) * ρ := by
    calc _ ≤ ∑ j, ‖((B j s).map fun β => (β * (q : ℂ) ^ (-z.2 j)) ^ (k : ℕ)).sum‖ := norm_sum_le _ _
      _ ≤ ∑ j, ((B j s).card : ℝ) * ρ := Finset.sum_le_sum fun j _ => hb j
      _ = ((∑ j, (B j s).card : ℕ) : ℝ) * ρ := by push_cast; rw [Finset.sum_mul]
      _ ≤ (2 * R) * ρ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB s) hρ0
  have hs : (1 : ℝ) ≤ Real.sqrt (k : ℕ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast k.pos
  unfold PLc
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ ‖∑ j, ((B j s).map fun β => (β * (q : ℂ) ^ (-z.2 j)) ^ (k : ℕ)).sum -
        ∑ a, ((A a s).map fun α => (α * (q : ℂ) ^ (-z.1 a)) ^ (k : ℕ)).sum‖ := div_le_self (norm_nonneg _) hs
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (2 * R) * ρ + R * ρ := add_le_add hsB hsA
    _ = 3 * R * ρ := by ring

theorem summable_norm_localCoefficient (R : ℕ) (q : ℕ) (hq : 2 ≤ q) {sp : Prop} {m m' : ℕ} (A : Fin m → PlaceSide sp → Multiset ℂ)
    (B : Fin m' → PlaceSide sp → Multiset ℂ) (hA : ∀ s, ∑ a, (A a s).card ≤ R) (hB : ∀ s, ∑ j, (B j s).card ≤ 2 * R)
    (hAb : ∀ a s, ∀ α ∈ A a s, ‖α‖ ≤ (q : ℝ) ^ (-th R)) (hBb : ∀ j s, ∀ β ∈ B j s, ‖β‖ ≤ (q : ℝ) ^ (-th (2 * R)))
    (z : (Fin m → ℂ) × (Fin m' → ℂ)) (hz : Reg (th R) 0 z) :
    Summable fun sk : PlaceSide sp × ℕ+ => ‖PLc q A B z sk.1 sk.2‖ := by
  set r := (q : ℝ) ^ (-(th (2 * R) - th R / 8)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < q))
    (by linarith [th_gap R])
  have hg : Summable fun sk : PlaceSide sp × ℕ+ => 3 * R * r ^ (sk.2 : ℕ) := by
    rw [summable_prod_of_nonneg (fun _ => by positivity)]
    refine ⟨fun s => ?_, Summable.of_finite⟩
    exact ((summable_geometric_of_lt_one hr0 hr1).comp_injective PNat.coe_injective).mul_left _
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun sk => norm_localCoefficient_le R q hq A B hA hB hAb hBb z hz sk.1 sk.2) hg
end ArtinGaloisProofs.LocalTraceVariables
