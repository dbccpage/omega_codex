import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Newton
import Gln.AnabelianGeometry.PadicSection.Covers.Lifting.Approximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part11

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
open AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.MotivicMarkedExtensions.T1 Finsupp
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)

variable {p : ℕ} [hp : Fact p.Prime] {L κ R : Type} [Field L] [Field κ] [Field R]
  {v : AbsoluteValue L ℝ} {r : L → R} {a b : L}

variable (v r) in
structure IsResidueMap : Prop where
  isNonarchimedean : IsNonarchimedean v
  map_add : ∀ {a b}, v a ≤ 1 → v b ≤ 1 → r (a + b) = r a + r b
  map_mul : ∀ {a b}, v a ≤ 1 → v b ≤ 1 → r (a * b) = r a * r b
  eq_zero_iff : ∀ {a}, v a ≤ 1 → (r a = 0 ↔ v a < 1)
  surjective : ∀ z, ∃ a, v a ≤ 1 ∧ r a = z

namespace IsResidueMap
variable (H : IsResidueMap v r)
include H

theorem val_eq_one (ha : v a ≤ 1) (h : r a ≠ 0) : v a = 1 :=
  ha.eq_of_not_lt (mt (H.eq_zero_iff ha).2 h)

theorem map_one : r 1 = 1 :=
  mul_left_cancel₀ (mt (H.eq_zero_iff v.map_one.le).1 v.map_one.not_lt)
    (by rw [← H.map_mul v.map_one.le v.map_one.le, mul_one, mul_one])

theorem map_sub (ha : v a ≤ 1) (hb : v b ≤ 1) : r (a - b) = r a - r b := by
  rw [eq_sub_iff_add_eq, ← H.map_add (val_sub_le H.isNonarchimedean ha hb) hb, sub_add_cancel]

theorem map_pow (ha : v a ≤ 1) : ∀ n : ℕ, r (a ^ n) = r a ^ n
  | 0 => by rw [pow_zero, pow_zero, H.map_one]
  | n + 1 => by rw [pow_succ, pow_succ, H.map_mul (val_pow_le ha n) ha, map_pow ha n]

theorem map_sum {ι : Type} {f : ι → L} (hf : ∀ i, v (f i) ≤ 1) (s : Finset ι) :
    r (∑ i ∈ s, f i) = ∑ i ∈ s, r (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [H.eq_zero_iff]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih,
      H.map_add (hf i) (val_sum_le H.isNonarchimedean zero_le_one fun i _ => hf i)]

theorem eq_iff (ha : v a ≤ 1) (hb : v b ≤ 1) : r a = r b ↔ v (a - b) < 1 := by
  rw [← H.eq_zero_iff (val_sub_le H.isNonarchimedean ha hb), H.map_sub ha hb, sub_eq_zero]

omit hp in
theorem val_artinSchreier_lt (ha : v a ≤ 1) (hb : v b ≤ 1) (h : r a = r b ^ p - r b) :
    v (a - (b ^ p - b)) < 1 := by
  rwa [← H.eq_iff ha (val_sub_le H.isNonarchimedean (val_pow_le hb p) hb),
    H.map_sub (val_pow_le hb p) hb, H.map_pow hb]

end IsResidueMap

variable [Algebra (PadicAlgCl p) L] [Algebra κ R] {s : Place (PadicAlgCl p) L → Place κ R} {g : ℕ}
  [Algebra (RatFunc (PadicAlgCl p)) L] [FiniteDimensional (RatFunc (PadicAlgCl p)) L]
  [IsScalarTower (PadicAlgCl p) (RatFunc (PadicAlgCl p)) L]

variable (v r s g) in
structure IsReduction : Prop extends IsResidueMap v r where
  val_algebraMap : ∀ c : PadicAlgCl p, v (algebraMap _ L c) = ‖c‖
  map_algebraMap : ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → ∃ d, r (algebraMap _ L c) = algebraMap κ R d
  generic : IsRiemannGenus (PadicAlgCl p) L g
  special : IsRiemannGenus κ R g
  divisor : ∀ f, v f = 1 → ∀ P, (dv (PadicAlgCl p) f).mapDomain s P = ord P (r f)
  lift : ∀ A, 2 * (g : ℤ) - 1 ≤ deg A → ∀ h ∈ RiemannRochSubmodule₅ (A.mapDomain s), ∃ f, (f ∈ RiemannRochSubmodule₅ A ∧ v f ≤ 1) ∧ r f = h

namespace IsReduction
variable (H : IsReduction v r s g)
include H

theorem norm_le {ι : Type} [Fintype ι] {w : ι → L} (hw : ∀ i, v (w i) ≤ 1)
    (h : LinearIndependent κ fun i => r (w i)) (c : ι → PadicAlgCl p) : ‖c‖ ≤ v (∑ i, c i • w i) := by
  refine (pi_norm_le_iff_of_nonneg (v.nonneg _)).2 fun i => ?_
  obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (‖c ·‖) ⟨i, by simp⟩
  refine (hj i (by simp)).trans ?_
  by_cases h0 : c j = 0
  · simp [h0]
  have hc (i) : ‖c i / c j‖ ≤ 1 := norm_div (c i) (c j) ▸ div_le_one_of_le₀ (hj i (by simp)) (norm_nonneg _)
  choose d hd using fun i => H.map_algebraMap _ (hc i)
  simp only [← H.val_algebraMap] at hc
  have h1 := H.val_eq_one (val_sum_le H.isNonarchimedean (s := .univ) zero_le_one
    fun i _ => val_mul_le (hc i) (hw i)) fun e => by
      rw [H.map_sum fun i => val_mul_le (hc i) (hw i)] at e
      simp only [H.map_mul (hc _) (hw _), hd] at e
      simp only [← Algebra.smul_def] at e
      simpa [h0, Fintype.linearIndependent_iff.1 h d e j, H.map_one] using hd j
  rw [← mul_one ‖c j‖, ← h1, ← H.val_algebraMap, ← v.map_mul]
  simp only [← Algebra.smul_def, Finset.smul_sum, smul_smul, mul_div_cancel₀ _ h0, le_rfl]

variable [IsAlgClosed κ] [Algebra (RatFunc κ) R] [FiniteDimensional (RatFunc κ) R]
  [IsScalarTower κ (RatFunc κ) R]

theorem surjective_places : Function.Surjective s := fun P => by
  obtain ⟨z, h0, h1⟩ := exists_ord_eq P 1
  obtain ⟨f, hf, rfl⟩ := H.surjective z
  rw [← H.divisor f (H.val_eq_one hf h0)] at h1
  by_contra h
  exact zero_ne_one ((mapDomain_of_notMem_range _ _ h).symm.trans h1)

theorem ord_eq_zero {Q U : Place (PadicAlgCl p) L} {n : ℤ} (hn : 1 + a ∈ RiemannRochSubmodule₅ (single Q n)) (ha : v a < 1)
    (hU : s U ≠ s Q) : ord U (1 + a) = 0 := by
  classical
  have h1 := val_add_le H.isNonarchimedean v.map_one.le ha.le
  have h2 : r (1 + a) = 1 := ((H.eq_iff h1 v.map_one.le).2 (by simpa)).trans H.map_one
  have h3 := H.divisor _ (H.val_eq_one h1 (by simp [h2])) (s U)
  rw [h2, ord_one, mapDomain, Finsupp.sum_apply] at h3
  by_contra h0
  refine h0 (single_eq_same.symm.trans <| (Finset.sum_eq_zero_iff_of_nonneg fun V _ => ?_).1 h3 U
    (mem_support_iff.2 h0))
  simp only [single_apply, principalDivisor_apply₂]
  split_ifs with hV
  · rcases mem_riemannRochSpace_iff₅.1 hn V with h | h
    · rw [h, ord_zero]
    · rwa [single_apply, if_neg fun e : Q = V => hU (e ▸ hV.symm)] at h
  · rfl

variable [CharP R p] {π : PadicAlgCl p} (hπ : IsDworkRoot p v (algebraMap _ L π))
include hπ

theorem exists_equations {A B : Dv (PadicAlgCl p) L} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : IsChartPair g (A.mapDomain s) (B.mapDomain s)) {z : R}
    (hz : ∀ P : Place κ R, ∃ h, z - (h ^ p - h) ∈ P.1) :
    ∃ u₁ ∈ RiemannRochSubmodule₅ (p • A), ∃ u₂ ∈ RiemannRochSubmodule₅ (p • B), ∃ h b, v u₁ ≤ 1 ∧ v u₂ ≤ 1 ∧ r u₁ = z - (b ^ p - b) ∧
      defect p (algebraMap _ L π) u₁ u₂ h = 0 := by
  have hv := H.isNonarchimedean
  obtain ⟨dA, dB⟩ := hAB.degree
  rw [CurvesPositiveChar.deg_mapDomain_place] at dA dB
  have dAB := dA.trans (deg_mono (le_add_of_nonneg_right hB))
  have up {D : Dv (PadicAlgCl p) L} (h : 0 ≤ D) := deg_mono (le_self_nsmul h hp.1.ne_zero)
  have lift₁ := H.lift _ (dA.trans (up hA))
  have lift₂ := H.lift _ (dB.trans (up hB))
  have lift₃ := H.lift _ dAB
  have dW := dAB.trans (up (add_nonneg hA hB))
  have dim := riemannRoch_of_two_mul_genus_sub_one_le_deg H.special (dW.trans (CurvesPositiveChar.deg_mapDomain_place s _).ge)
  rw [CurvesPositiveChar.deg_mapDomain_place, ← riemannRoch_of_two_mul_genus_sub_one_le_deg H.generic dW] at dim
  simp only [mapDomain_smul, mapDomain_add] at lift₁ lift₂ lift₃ dim
  rw [riemannRochDim_eq_finrank, riemannRochDim_eq_finrank, Nat.cast_inj] at dim
  have := finiteDimensional_riemannRochSpace₂ (p • (A.mapDomain s + B.mapDomain s))
  have := finiteDimensional_riemannRochSpace₂ (p • (A + B))
  let w := Module.finBasis κ (RiemannRochSubmodule₅ (p • (A.mapDomain s + B.mapDomain s)))
  have split (i) : ∃ e₁ e₂ e₃, (e₁ ∈ RiemannRochSubmodule₅ (p • A) ∧ v e₁ ≤ 1) ∧ (e₂ ∈ RiemannRochSubmodule₅ (p • B) ∧ v e₂ ≤ 1) ∧
      (e₃ ∈ RiemannRochSubmodule₅ (A + B) ∧ v e₃ ≤ 1) ∧ r (e₁ + e₂ + e₃) = w i := by
    obtain ⟨z₁, m₁, z₂, m₂, z₃, m₃, e⟩ := hAB.exists_add_eq H.special (w i).2
    obtain ⟨e₁, h₁, rfl⟩ := lift₁ _ m₁
    obtain ⟨e₂, h₂, rfl⟩ := lift₂ _ m₂
    obtain ⟨e₃, h₃, rfl⟩ := lift₃ _ m₃
    exact ⟨e₁, e₂, e₃, h₁, h₂, h₃, by
      rwa [H.map_add (val_add_le hv h₁.2 h₂.2) h₃.2, H.map_add h₁.2 h₂.2]⟩
  choose e₁ e₂ e₃ he₁ he₂ he₃ he using split
  have hw := H.norm_le (w := e₁ + e₂ + e₃)
    (fun i => val_add_le hv (val_add_le hv (he₁ i).2 (he₂ i).2) (he₃ i).2) (by
      simp only [Pi.add_apply, he]
      exact w.linearIndependent.map' _ (Submodule.ker_subtype _))
  have hspan : Submodule.span (PadicAlgCl p) (Set.range (e₁ + e₂ + e₃)) = RiemannRochSubmodule₅ (p • (A + B)) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => ?_) ?_
    · exact Submodule.add_mem _ (add_mem
        (riemannRochSpace_mono₁₂ (nsmul_le_nsmul_right (le_add_of_nonneg_right hB) p) (he₁ i).1)
        (riemannRochSpace_mono₁₂ (nsmul_le_nsmul_right (le_add_of_nonneg_left hA) p) (he₂ i).1))
        (riemannRochSpace_mono₁₂ (le_self_nsmul (add_nonneg hA hB) hp.1.ne_zero) (he₃ i).1)
    · rw [finrank_span_eq_card (Fintype.linearIndependent_iff.2 fun c hc =>
        congrFun (norm_le_zero_iff.1 ((hw c).trans (by rw [hc, v.map_zero])))), Fintype.card_fin, dim]
  obtain ⟨z₁, m₁, z₂, m₂, z₃, m₃, e, b, hb⟩ := hAB.exists_equations H.special hz
  obtain ⟨u₁, h₁, rfl⟩ := lift₁ _ m₁
  obtain ⟨u₂, h₂, rfl⟩ := lift₂ _ m₂
  obtain ⟨h, h₃, rfl⟩ := lift₃ _ m₃
  obtain ⟨u₁', n₁, u₂', n₂, h', near, int₂, hd⟩ := hπ.exists_defect_eq_zero H.val_algebraMap he₁ he₂ he₃ hw
    (fun u₁ m₁ u₂ m₂ h m₃ => by
      rw [hspan, defect_eq hπ.ne_zero, ← _root_.map_pow, ← map_inv₀, ← Algebra.smul_def]
      refine Submodule.smul_mem _ _ (mem_riemannRochSpace_iff₅.2 fun P =>
        .sub ?_ ((mem_riemannRochSpace_iff₅.1 (one_add_mul_mem_riemannRochSpace (add_nonneg hA hB) m₃ π) P).pow p))
      rw [nsmul_add]
      exact (mem_riemannRochSpace_iff₅.1 (one_add_mul_mem_riemannRochSpace (nsmul_nonneg hA p) m₁ _) P).mul
        (mem_riemannRochSpace_iff₅.1 (one_add_mul_mem_riemannRochSpace (nsmul_nonneg hB p) m₂ _) P))
    h₁ h₂ h₃ (H.val_artinSchreier_lt (val_add_le hv h₁.2 h₂.2) h₃.2 ((H.map_add h₁.2 h₂.2).trans e))
  have int₁ : v u₁' ≤ 1 := by simpa using val_add_le hv near.le h₁.2
  exact ⟨u₁', n₁, u₂', n₂, h', b, int₁, int₂, ((H.eq_iff int₁ h₁.2).2 near).trans hb, hd⟩

theorem exists_kummer (ha : v a ≤ 1) (hz : ∀ P : Place κ R, ∃ h, r a - (h ^ p - h) ∈ P.1) :
    ∃ u b, v u ≤ 1 ∧ v b ≤ 1 ∧ v (a - u - (b ^ p - b)) < 1 ∧ 1 + algebraMap _ L π ^ p * u ≠ 0 ∧
      ∀ U : Place (PadicAlgCl p) L, ∃ t, ∃ e ∈ U.1, e⁻¹ ∈ U.1 ∧ 1 + algebraMap _ L π ^ p * u = t ^ p * e := by
  classical
  have := infinite_places (k := κ) (F := R)
  obtain ⟨Q₁, Q₂, hQ⟩ := H.surjective_places.exists₂.1 (exists_pair_ne (Place κ R))
  have pos (Q : Place (PadicAlgCl p) L) : 0 ≤ single Q (2 * g : ℤ) := single_nonneg.2 (by positivity)
  obtain ⟨u₁, m₁, u₂, m₂, h, z, h₁, h₂, hz, hd⟩ := H.exists_equations hπ (pos Q₁) (pos Q₂) (by
    rw [mapDomain_single, mapDomain_single]
    refine ⟨⟨single_nonneg.2 (by positivity), single_nonneg.2 (by positivity)⟩,
      by simp only [deg_single]; omega, fun P => ?_⟩
    simp only [single_apply]
    grind) hz
  obtain ⟨b, hb, rfl⟩ := H.surjective z
  have small {u : L} (hu : v u ≤ 1) : v (algebraMap _ L π ^ p * u) < 1 :=
    mul_comm u _ ▸ (val_mul_le hu hπ.val_pow_le_self).trans_lt hπ.lt_one
  have ne {u : L} (hu : v u ≤ 1) : 1 + algebraMap _ L π ^ p * u ≠ 0 := fun e =>
    (small hu).ne (by rw [eq_neg_of_add_eq_zero_right e, v.map_neg, v.map_one])
  have unit {u : L} {Q U} (hu : v u ≤ 1) (m : u ∈ RiemannRochSubmodule₅ (p • single Q (2 * g : ℤ))) (hU : s U ≠ s Q) :
      ord U (1 + algebraMap _ L π ^ p * u) = 0 := by
    have := one_add_mul_mem_riemannRochSpace (nsmul_nonneg (pos Q) p) m (π ^ p)
    rw [_root_.map_pow, smul_single] at this
    exact H.ord_eq_zero this (small hu) hU
  refine ⟨u₁, b, h₁, hb, H.val_artinSchreier_lt (val_sub_le H.isNonarchimedean ha h₁) hb
    (by rw [H.map_sub ha h₁, hz, sub_sub_cancel]), ne h₁, fun U => ?_⟩
  simp only [mem_iff_ord, ord_inv]
  by_cases hU : s U = s Q₁
  · have := unit h₂ m₂ (hU.trans_ne hQ)
    rw [defect_eq hπ.ne_zero, mul_eq_zero_iff_left (inv_ne_zero (pow_ne_zero p hπ.ne_zero)), sub_eq_zero,
      ← eq_mul_inv_iff_mul_eq₀ (ne h₂)] at hd
    refine ⟨_, _, ?_, ?_, hd⟩ <;> simp [ord_inv, this]
  · exact ⟨1, _, (unit h₁ m₁ hU).ge, by simp [unit h₁ m₁ hU], by simp⟩

end IsReduction
end MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
