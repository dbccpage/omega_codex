import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Perturbation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.LogarithmicDerivatives

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem norm_prime_lt_one_padicComplex {q : ℕ} [Fact q.Prime] : ‖(q : ℂ_[q])‖ < 1 := by
  have h := PadicComplex.norm_extends' (p := q) (q : ℚ_[q])
  have hc : ((q : ℚ_[q]) : ℂ_[q]) = (q : ℂ_[q]) := by
    norm_cast
  rw [← hc, h]
  exact Padic.norm_p_lt_one

theorem norm_add_sub_sum_le {q : ℕ} [Fact q.Prime] {g : ℕ} {r : ℝ} (x1 x2 : ℂ_[q])
    (β c1 c2 : Fin g → ℂ_[q])
    (h1 : ‖x1 - ∑ j, c1 j * β j‖ ≤ r) (h2 : ‖x2 - ∑ j, c2 j * β j‖ ≤ r) :
    ‖(x1 + x2) - ∑ j, (c1 + c2) j * β j‖ ≤ r := by
  have he : (x1 + x2) - ∑ j, (c1 + c2) j * β j =
      (x1 - ∑ j, c1 j * β j) + (x2 - ∑ j, c2 j * β j) := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
  rw [he]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {g : ℕ} {et : Fin g → KaehlerDifferential E FZ}

theorem divisorLevelVector_of_succ {X Y : HDiv E FZ} {m : ℕ} {c c' : Fin g → ℂ_[q]}
    (hY : (q : ℤ) • Y - X ∈ Prin E FZ)
    (hex : ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb,
      ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ (m + 1)) • D) ∧
        D - Y ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧ (∀ P ∈ D.support, ¬ G.RedAt P W))
    (h1 : OmGen_KeyAt G et Y (m + 1) c) (h2 : OmGen_KeyAt G et X m c') :
    OmGen_KeyAt G et X m c := by
  refine levelVector_of_agree_on_test_function h2 fun W => ?_
  obtain ⟨D, f, hf, hdiv, hD, hA, hA', hoff⟩ := hex W
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  refine ⟨(q : ℤ) • D, f, hf, ?_, ?_, hA, hA', ?_, fun tp ex hexp => ?_⟩
  · rwa [smul_smul, ← pow_succ]
  · have := (Prin E FZ).add_mem ((Prin E FZ).zsmul_mem hD (q : ℤ)) hY
    rwa [smul_sub, sub_add_sub_cancel] at this
  · intro P hP
    rw [Finsupp.support_smul_eq hq0] at hP
    exact hoff P hP
  · obtain ⟨gg, b, e1, e2, e3⟩ := h1 D f hf hdiv hD hA hA' W tp ex hexp hoff
    refine ⟨gg, b, e1, e2, fun n => (e3 n).trans ?_⟩
    exact pow_le_pow_of_le_one (norm_nonneg _) norm_prime_lt_one_padicComplex.le (Nat.le_succ m)

theorem divisorLevelVector_add {X1 X2 X : HDiv E FZ} {m : ℕ} {c1 c2 c'' : Fin g → ℂ_[q]}
    (hX : X1 + X2 - X ∈ Prin E FZ)
    (hex1 : ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb,
      ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
        D - X1 ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧ (∀ P ∈ D.support, ¬ G.RedAt P W))
    (hex2 : ∀ W : HPlace (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb,
      ∃ (D : HDiv E FZ) (f : FZ), f ≠ 0 ∧ IsDivOf E FZ f (((q : ℤ) ^ m) • D) ∧
        D - X2 ∈ Prin E FZ ∧ f ∈ G.A ∧ f⁻¹ ∈ G.A ∧ (∀ P ∈ D.support, ¬ G.RedAt P W))
    (h1 : OmGen_KeyAt G et X1 m c1) (h2 : OmGen_KeyAt G et X2 m c2)
    (h : OmGen_KeyAt G et X m c'') : OmGen_KeyAt G et X m (c1 + c2) := by
  refine levelVector_of_agree_on_test_function h fun W => ?_
  obtain ⟨D1, f1, hf1, hdiv1, hD1, hA1, hA1', hoff1⟩ := hex1 W
  obtain ⟨D2, f2, hf2, hdiv2, hD2, hA2, hA2', hoff2⟩ := hex2 W
  refine ⟨D1 + D2, f1 * f2, mul_ne_zero hf1 hf2, ?_, ?_, G.A.mul_mem _ _ hA1 hA2, ?_, ?_,
    fun tp ex hexp => ?_⟩
  · rw [smul_add]; exact isDivOf_mul₁₃ hdiv1 hdiv2
  · have := (Prin E FZ).add_mem ((Prin E FZ).add_mem hD1 hD2) hX
    have he : D1 - X1 + (D2 - X2) + (X1 + X2 - X) = D1 + D2 - X := by abel
    rwa [he] at this
  · rw [mul_inv]; exact G.A.mul_mem _ _ hA1' hA2'
  · classical
    intro P hP
    rcases Finset.mem_union.1 (Finsupp.support_add hP) with hP | hP
    · exact hoff1 P hP
    · exact hoff2 P hP
  · obtain ⟨gg1, b1, e1, e2, e3⟩ := h1 D1 f1 hf1 hdiv1 hD1 hA1 hA1' W tp ex hexp hoff1
    obtain ⟨gg2, b2, e1', e2', e3'⟩ := h2 D2 f2 hf2 hdiv2 hD2 hA2 hA2' W tp ex hexp hoff2
    by_cases hz : KaehlerDifferential.D E FZ tp = 0
    · refine ⟨0, 0, ?_, fun j => ?_, fun n => ?_⟩
      · rw [dlog_mul_of_ne_zero hf1 hf2, e1, e1', hz]; simp
      · rw [e2 j, hz, smul_zero, smul_zero]
      · simp
    · have hinj := smul_left_injective FZ hz
      have hbb : ∀ j, b2 j = b1 j := fun j => Subtype.ext (hinj ((e2' j).symm.trans (e2 j)))
      refine ⟨gg1 + gg2, b1, ?_, e2, fun n => ?_⟩
      · rw [dlog_mul_of_ne_zero hf1 hf2, e1, e1', Subring.coe_add, add_smul]
      · have e4 := e3' n
        simp only [hbb] at e4
        rw [map_add, map_add, AddMemClass.coe_add, map_add]
        exact norm_add_sub_sum_le _ _ _ _ _ (e3 n) e4

end K
end PadicSections
