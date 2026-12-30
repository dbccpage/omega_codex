import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ThetaMeasures.UnitaryIdempotentSplitting
open NumberField
open AdelicSymplecticBasics (Pl)
open UnitaryBaseChange
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

section Ring
variable {R : Type} [Ring R]

lemma cut_mul {e : R} (hi : e * e = e) (hc : ∀ y : R, y * e = e * y) (x y : R) :
    (e * x + (1 - e)) * (e * y + (1 - e)) = e * (x * y) + (1 - e) := by
  have h : ∀ z : R, e * (e * z) = e * z := fun z => by rw [← mul_assoc, hi]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, mul_assoc, hi, hc x]
  have h2 : x * (e * y) = e * (x * y) := by rw [← mul_assoc, hc x, mul_assoc]
  simp only [h2, h]
  abel

lemma units_map_eq {S : Type} [Ring S] (φ : R →+* S) {e : R} (x a b : Rˣ)
    (ha : (a : R) = e * (x : R) + (1 - e)) (hb : (b : R) = (1 - e) * (x : R) + e) :
    (φ e = 0 → Units.map φ.toMonoidHom a = 1) ∧ (φ e = 1 → Units.map φ.toMonoidHom a = Units.map φ.toMonoidHom x) ∧
      (φ e = 1 → Units.map φ.toMonoidHom b = 1) := by
  refine ⟨fun h => Units.ext ?_, fun h => Units.ext ?_, fun h => Units.ext ?_⟩
  · show φ (a : R) = 1
    simp [ha, h]
  · show φ (a : R) = φ (x : R)
    simp [ha, h]
  · show φ (b : R) = 1
    simp [hb, h]

variable [StarRing R]

def cut (e : R) (hi : e * e = e) (hc : ∀ y : R, y * e = e * y) (hs : star e = e) (x : UnitarySubgroupOfUnits R) : UnitarySubgroupOfUnits R :=
  ⟨⟨e * (x.1 : R) + (1 - e), e * ((x.1⁻¹ : Rˣ) : R) + (1 - e),
      by rw [cut_mul hi hc, Units.mul_inv, mul_one, add_sub_cancel],
      by rw [cut_mul hi hc, Units.inv_mul, mul_one, add_sub_cancel]⟩, by
    have hx : star x.1 * x.1 = 1 := x.2
    have hx' : star (x.1 : R) * (x.1 : R) = 1 := congrArg Units.val hx
    refine Units.ext ?_
    show star (e * (x.1 : R) + (1 - e)) * (e * (x.1 : R) + (1 - e)) = 1
    rw [star_add, star_sub, star_one, star_mul, hs, hc, cut_mul hi hc, hx', mul_one, add_sub_cancel]⟩

@[simp] lemma cut_val (e : R) (hi : e * e = e) (hc : ∀ y : R, y * e = e * y) (hs : star e = e) (x : UnitarySubgroupOfUnits R) :
    (((cut e hi hc hs x).1 : Rˣ) : R) = e * (x.1 : R) + (1 - e) := rfl

lemma split (e : R) (hi : e * e = e) (hc : ∀ y : R, y * e = e * y) (hs : star e = e) (x : UnitarySubgroupOfUnits R) :
    ∃ a b : UnitarySubgroupOfUnits R, x = a * b ∧ (a.1 : R) = e * (x.1 : R) + (1 - e) ∧ (b.1 : R) = (1 - e) * (x.1 : R) + e := by
  have hi' : (1 - e) * (1 - e) = 1 - e := by simp [mul_sub, sub_mul, hi]
  have hc' : ∀ y : R, y * (1 - e) = (1 - e) * y := fun y => by simp [mul_sub, sub_mul, hc y]
  have hs' : star (1 - e) = 1 - e := by simp [hs]
  refine ⟨cut e hi hc hs x, cut (1 - e) hi' hc' hs' x, Subtype.ext (Units.ext ?_), rfl, by simp⟩
  show (x.1 : R) = (e * (x.1 : R) + (1 - e)) * ((1 - e) * (x.1 : R) + (1 - (1 - e)))
  have h : ∀ z : R, e * (e * z) = e * z := fun z => by rw [← mul_assoc, hi]
  simp only [sub_sub_cancel, mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_assoc, hi, hc (x.1 : R)]
  have h2 : (x.1 : R) * (e * (x.1 : R)) = e * ((x.1 : R) * (x.1 : R)) := by rw [← mul_assoc, hc, mul_assoc]
  simp only [h2, h]
  abel

end Ring

variable (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsCMField k]

open Classical in
def ind (p : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ k :=
  ⟨fun w => if (p : 𝓞 k) ∈ w.asIdeal then 1 else 0, Filter.Eventually.of_forall fun w => by
    dsimp only
    split_ifs
    · exact one_mem _
    · exact zero_mem _⟩

omit [IsCMField k] in
lemma ind_pos (p : ℕ) (w : Pl k) (h : (p : 𝓞 k) ∈ w.asIdeal) : DefiniteUnitaryGroup.ev w (ind k p) = 1 := if_pos h

omit [IsCMField k] in
lemma ind_neg (p : ℕ) (w : Pl k) (h : (p : 𝓞 k) ∉ w.asIdeal) : DefiniteUnitaryGroup.ev w (ind k p) = 0 := if_neg h

omit [IsCMField k] in
lemma ind_sq (p : ℕ) : ind k p * ind k p = ind k p := by
  refine RestrictedProduct.ext _ _ fun w => ?_
  show DefiniteUnitaryGroup.ev w (ind k p * ind k p) = DefiniteUnitaryGroup.ev w (ind k p)
  rw [map_mul]
  by_cases h : (p : 𝓞 k) ∈ w.asIdeal
  · rw [ind_pos k p w h, mul_one]
  · rw [ind_neg k p w h, mul_zero]

lemma natCast_mem_conjPlace_iff₄ (p : ℕ) (w : Pl k) : (p : 𝓞 k) ∈ (AutomorphyLiftingStatement.conjPlace k w).asIdeal ↔ (p : 𝓞 k) ∈ w.asIdeal := by
  show _ ∈ Ideal.comap _ w.asIdeal ↔ _
  rw [Ideal.mem_comap, map_natCast]

lemma star_ind (p : ℕ) : star (ind k p) = ind k p := by
  show (UnitaryLift.cA k).c (ind k p) = ind k p
  refine RestrictedProduct.ext _ _ fun w => ?_
  set f := (UnitaryLift.cA k).c (ind k p) with hf
  show DefiniteUnitaryGroup.ev w f = DefiniteUnitaryGroup.ev w (ind k p)
  have hv : Valued.v (DefiniteUnitaryGroup.ev (AutomorphyLiftingStatement.conjPlace k w) (ind k p)) = Valued.v (DefiniteUnitaryGroup.ev w f) := by
    have := (UnitaryLift.cA k).val f w
    rwa [hf, (UnitaryLift.cA k).invol] at this
  have hid : DefiniteUnitaryGroup.ev w f * DefiniteUnitaryGroup.ev w f = DefiniteUnitaryGroup.ev w f := by
    rw [← map_mul, hf, ← map_mul, ind_sq]
  rcases eq_or_ne (DefiniteUnitaryGroup.ev w f) 0 with h0 | h0
  · rw [h0]
    by_cases h : (p : 𝓞 k) ∈ w.asIdeal
    · rw [h0, ind_pos k p _ ((natCast_mem_conjPlace_iff₄ k p w).2 h), map_zero, map_one] at hv
      exact absurd hv one_ne_zero
    · rw [ind_neg k p w h]
  · have h1 : DefiniteUnitaryGroup.ev w f = 1 := mul_left_cancel₀ h0 (by rw [hid, mul_one])
    rw [h1]
    by_cases h : (p : 𝓞 k) ∈ w.asIdeal
    · rw [ind_pos k p w h]
    · rw [h1, ind_neg k p _ (fun h' => h ((natCast_mem_conjPlace_iff₄ k p w).1 h')), map_zero, map_one] at hv
      exact absurd hv zero_ne_one

theorem split_at (n p : ℕ) (x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    ∃ a b : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), x = a * b ∧
      (∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal → prW w a.1 = 1) ∧
      (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w a.1 = prW w x.1) ∧
      (∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal → prW w b.1 = 1) := by
  set e : FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) := (ind k p) ⊗ₜ[(k : Type)] (1 : UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) with he
  have hi : e * e = e := by
    rw [he, Algebra.TensorProduct.tmul_mul_tmul, ind_sq, mul_one]
  have hc : ∀ y : FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k), y * e = e * y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => rw [he, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm u,
        mul_one, one_mul]
    | add u v hu hv => rw [add_mul, mul_add, hu, hv]
  have hs : star e = e := by
    rw [he, TensorProduct.star_tmul, star_ind, star_one]
  obtain ⟨a, b, hab, ha, hb⟩ := split e hi hc hs x
  have e1 : ∀ w : Pl k, (p : 𝓞 k) ∈ w.asIdeal →
      (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))).toRingHom e = 1 := fun w h => by
    rw [he]
    refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
    rw [ind_pos k p w h]
    rfl
  have e0 : ∀ w : Pl k, (p : 𝓞 k) ∉ w.asIdeal →
      (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))).toRingHom e = 0 := fun w h => by
    rw [he]
    refine (Algebra.TensorProduct.map_tmul _ _ _ _).trans ?_
    rw [ind_neg k p w h, TensorProduct.zero_tmul]
  exact ⟨a, b, hab, fun w h => (units_map_eq _ x.1 a.1 b.1 ha hb).1 (e0 w h),
    fun w h => (units_map_eq _ x.1 a.1 b.1 ha hb).2.1 (e1 w h),
    fun w h => (units_map_eq _ x.1 a.1 b.1 ha hb).2.2 (e1 w h)⟩

end ThetaMeasures.UnitaryIdempotentSplitting
