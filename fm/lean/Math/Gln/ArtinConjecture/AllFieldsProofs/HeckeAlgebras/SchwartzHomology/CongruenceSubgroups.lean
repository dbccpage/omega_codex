import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.FinitenessStatement
set_option autoImplicit false
open scoped NumberField
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem p_lt_one (p : ℕ) (w : AdelicSymplecticBasics.Pl E) (h : (p : 𝓞 E) ∈ w.asIdeal) :
    Valued.v ((p : AdelicSymplecticBasics.Fv E w)) < 1 := by
  have e : ((p : AdelicSymplecticBasics.Fv E w)) = algebraMap E (AdelicSymplecticBasics.Fv E w) (algebraMap (𝓞 E) E (p : 𝓞 E)) := by simp
  rw [e]
  erw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem w _).2 h

theorem not_isUnit_prime_pow (p b : ℕ) (hb : 0 < b) (w : AdelicSymplecticBasics.Pl E) (h : (p : 𝓞 E) ∈ w.asIdeal) :
    ¬ IsUnit ((p : w.adicCompletionIntegers E) ^ b) := by
  intro hu
  have hu' : IsUnit (p : w.adicCompletionIntegers E) := (isUnit_pow_iff hb.ne').1 hu
  obtain ⟨u, hu2⟩ := isUnit_iff_exists_inv.1 hu'
  have h2 : (p : AdelicSymplecticBasics.Fv E w) * (u : AdelicSymplecticBasics.Fv E w) = 1 := by
    have := congrArg Subtype.val hu2
    simpa using this
  have h3 := congrArg Valued.v h2
  rw [map_mul, map_one] at h3
  have h4 : Valued.v (u : AdelicSymplecticBasics.Fv E w) ≤ 1 := u.2
  have h5 := p_lt_one p w h
  have h6 : Valued.v ((p : AdelicSymplecticBasics.Fv E w)) * Valued.v (u : AdelicSymplecticBasics.Fv E w) ≤
      Valued.v ((p : AdelicSymplecticBasics.Fv E w)) * 1 := mul_le_mul_right h4 _
  rw [h3, mul_one] at h6
  exact (not_le.2 h5) h6

def cong (N : ℕ) (w : AdelicSymplecticBasics.Pl E) (q : w.adicCompletionIntegers E) : Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)) :=
  (Matrix.GeneralLinearGroup.map (n := Fin N) (Ideal.Quotient.mk (Ideal.span {q}))).ker.map
    (Matrix.GeneralLinearGroup.map (n := Fin N) (w.adicCompletionIntegers E).subtype)

theorem mem_cong (p b : ℕ) (hb : 0 < b) (w : AdelicSymplecticBasics.Pl E) (h : (p : 𝓞 E) ∈ w.asIdeal)
    (g : GL (Fin N) (AdelicSymplecticBasics.Fv E w)) :
    g ∈ cong N w ((p : w.adicCompletionIntegers E) ^ b) ↔ ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
      g.val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y := by
  classical
  constructor
  · rintro ⟨A, hA, rfl⟩ i j
    have h1 : Ideal.Quotient.mk (Ideal.span {((p : w.adicCompletionIntegers E) ^ b)}) (A.val i j) =
        Ideal.Quotient.mk _ ((1 : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers E)) i j) := by
      have := congrArg (fun x : GL (Fin N) _ => x.val i j) (MonoidHom.mem_ker.1 hA)
      simpa [Matrix.one_apply, apply_ite (Ideal.Quotient.mk _)] using this
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton'] at h1
    obtain ⟨y, hy⟩ := h1
    refine ⟨y, y.2, ?_⟩
    have h2 := congrArg (w.adicCompletionIntegers E).subtype
      (show A.val i j = (1 : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers E)) i j +
        (p : w.adicCompletionIntegers E) ^ b * y by linear_combination -hy)
    by_cases hij : i = j <;> simpa [Matrix.one_apply, hij] using h2
  · intro hg
    choose y hy he using hg
    let A : Matrix (Fin N) (Fin N) (w.adicCompletionIntegers E) :=
      Matrix.of fun i j => (if i = j then 1 else 0) + (p : w.adicCompletionIntegers E) ^ b * ⟨y i j, hy i j⟩
    have hAm : A.map (Ideal.Quotient.mk (Ideal.span {((p : w.adicCompletionIntegers E) ^ b)})) = 1 := by
      ext i j
      have : Ideal.Quotient.mk (Ideal.span {((p : w.adicCompletionIntegers E) ^ b)})
          ((p : w.adicCompletionIntegers E) ^ b) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      simp only [Matrix.map_apply, A, Matrix.of_apply, map_add, map_mul, this, zero_mul, add_zero,
        Matrix.one_apply, apply_ite (Ideal.Quotient.mk _), map_one, map_zero]
    have hd : Ideal.Quotient.mk (Ideal.span {((p : w.adicCompletionIntegers E) ^ b)}) A.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hAm, Matrix.det_one]
    rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton'] at hd
    obtain ⟨z, hz⟩ := hd
    have hu : IsUnit A.det := by
      have hsum : A.det + (-(z * (p : w.adicCompletionIntegers E) ^ b)) = 1 := by rw [hz]; ring
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h1 | h1
      · exact h1
      · rw [IsUnit.neg_iff, IsUnit.mul_iff] at h1
        exact absurd h1.2 (not_isUnit_prime_pow p b hb w h)
    obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det A).2 hu
    refine ⟨U, MonoidHom.mem_ker.2 (Units.ext ?_), Units.ext ?_⟩
    · ext i j
      have := congrFun (congrFun hAm i) j
      simpa [hU] using this
    · ext i j
      by_cases hij : i = j <;> simp [hU, A, he, hij]

def lowerUnitriangular (F : Type) [Field F] (N : ℕ) : Subgroup (GL (Fin N) F) where
  carrier := {g | (∀ i j : Fin N, i < j → g.val i j = 0) ∧ ∀ j, g.val j j = 1}
  one_mem' := ⟨fun i j h => by simp [h.ne], fun j => by simp⟩
  mul_mem' {g k} hg hk := by
    refine ⟨fun i j hij => ?_, fun j => ?_⟩
    · show (g.val * k.val) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases le_or_gt l i with h | h
      · rw [hk.1 l j (h.trans_lt hij), mul_zero]
      · rw [hg.1 i l h, zero_mul]
    · show (g.val * k.val) j j = 1
      rw [Matrix.mul_apply, Finset.sum_eq_single j, hg.2, hk.2, one_mul]
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with h | h
        · rw [hk.1 l j h, mul_zero]
        · rw [hg.1 j l h, zero_mul]
      · simp
  inv_mem' {g} hg := by
    letI : Invertible g.val := g.invertible
    have hb : g.val.BlockTriangular OrderDual.toDual := fun i j h => hg.1 i j h
    have hi : ((g⁻¹ : GL (Fin N) F).val).BlockTriangular OrderDual.toDual := by
      rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb
    refine ⟨fun i j h => hi h, fun j => ?_⟩
    have h1 : (g.val * (g⁻¹ : GL (Fin N) F).val) j j = 1 := by simp
    rw [Matrix.mul_apply, Finset.sum_eq_single j, hg.2, one_mul] at h1
    · exact h1
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with h | h
      · rw [show (g⁻¹ : GL (Fin N) F).val l j = 0 from hi h, mul_zero]
      · rw [hg.1 j l h, zero_mul]
    · simp

open Classical in
def principalCongruenceLevel (p b : ℕ) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) : Subgroup (ArithmeticGroupCohomology.GLa E N) :=
  ArithmeticGroupCohomology.prodGL fun w => if (p : 𝓞 E) ∈ w.asIdeal then cong N w ((p : w.adicCompletionIntegers E) ^ b) else Kt w

open Classical in
def lowerUnipotentCongruence (E : Type) [Field E] [NumberField E] (N p b : ℕ) : Subgroup (ArithmeticGroupCohomology.GLa E N) :=
  ArithmeticGroupCohomology.prodGL fun w => if (p : 𝓞 E) ∈ w.asIdeal then
    lowerUnitriangular (AdelicSymplecticBasics.Fv E w) N ⊓ cong N w ((p : w.adicCompletionIntegers E) ^ b) else ⊥

theorem finite_above (p : ℕ) (hp : p ≠ 0) : {w : AdelicSymplecticBasics.Pl E | (p : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have h := Ideal.finite_factors (R := 𝓞 E) (I := Ideal.span {(p : 𝓞 E)})
    (by simpa [Ideal.span_singleton_eq_bot] using hp)
  exact h.subset fun v hv => by simpa [Ideal.dvd_span_singleton] using hv

open Classical in
theorem exists_scalar (p : ℕ) (hp : p ≠ 0) (m : ℕ) : ∃ u : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, ∀ w : AdelicSymplecticBasics.Pl E,
    AutomorphicRepresentationsGL.ev w (u : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = if (p : 𝓞 E) ∈ w.asIdeal then (p : AdelicSymplecticBasics.Fv E w) ^ m else 1 := by
  let a : AutomorphicRepresentationsGL.FiniteAdeles₄ E := ⟨fun w => if (p : 𝓞 E) ∈ w.asIdeal then (p : AdelicSymplecticBasics.Fv E w) ^ m else 1, by
    filter_upwards [(finite_above (E := E) p hp).eventually_cofinite_notMem] with w hw
    have hw' : ¬ (p : 𝓞 E) ∈ w.asIdeal := hw
    simp only [if_neg hw']
    exact one_mem _⟩
  let c : AutomorphicRepresentationsGL.FiniteAdeles₄ E := ⟨fun w => if (p : 𝓞 E) ∈ w.asIdeal then ((p : AdelicSymplecticBasics.Fv E w) ^ m)⁻¹ else 1, by
    filter_upwards [(finite_above (E := E) p hp).eventually_cofinite_notMem] with w hw
    have hw' : ¬ (p : 𝓞 E) ∈ w.asIdeal := hw
    simp only [if_neg hw']
    exact one_mem _⟩
  have hac : a * c = 1 := AutomorphicRepresentationsGL.ext_ev fun w => by
    rw [map_mul, map_one]
    show (if (p : 𝓞 E) ∈ w.asIdeal then (p : AdelicSymplecticBasics.Fv E w) ^ m else 1) *
      (if (p : 𝓞 E) ∈ w.asIdeal then ((p : AdelicSymplecticBasics.Fv E w) ^ m)⁻¹ else 1) = 1
    split_ifs
    · refine mul_inv_cancel₀ (pow_ne_zero _ ?_)
      rw [← map_natCast (algebraMap E (AdelicSymplecticBasics.Fv E w)), map_ne_zero]
      exact Nat.cast_ne_zero.2 hp
    · exact one_mul 1
  exact ⟨⟨a, c, hac, (mul_comm c a).trans hac⟩, fun w => rfl⟩

theorem mem_principalCongruenceLevel (p b : ℕ) (hb : 0 < b) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)))
    (g : ArithmeticGroupCohomology.GLa E N) : g ∈ principalCongruenceLevel p b Kt ↔ ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → ∀ i j,
      ∃ y ∈ w.adicCompletionIntegers E,
        (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w) := by
  simp only [principalCongruenceLevel, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun w => ?_
  by_cases h : (p : 𝓞 E) ∈ w.asIdeal
  · simp [h, mem_cong p b hb w h]
  · simp [h]

theorem mem_lowerUnipotentCongruence (p b : ℕ) (hb : 0 < b) (g : ArithmeticGroupCohomology.GLa E N) : g ∈ lowerUnipotentCongruence E N p b ↔
    ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → (∀ i j : Fin N, i < j → (ArithmeticGroupCohomology.localComponentGL w g).val i j = 0) ∧
      (∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧ ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
        (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1) := by
  simp only [lowerUnipotentCongruence, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  refine forall_congr' fun w => ?_
  by_cases h : (p : 𝓞 E) ∈ w.asIdeal
  · simp [h, mem_cong p b hb w h, lowerUnitriangular, and_assoc]
  · simp [h]

theorem exists_diagonal_prime_pow_adele (p : ℕ) (hp : p ≠ 0) : ∃ t : ArithmeticGroupCohomology.GLa E N, ∀ w : AdelicSymplecticBasics.Pl E,
    ((p : 𝓞 E) ∈ w.asIdeal →
      (ArithmeticGroupCohomology.localComponentGL w t).val = Matrix.diagonal (fun j : Fin N => (p : AdelicSymplecticBasics.Fv E w) ^ ((j : ℕ) + 1))) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1) := by
  classical
  choose u hu using fun j : Fin N => exists_scalar (E := E) p hp ((j : ℕ) + 1)
  refine ⟨Units.map (Matrix.diagonalRingHom (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toMonoidHom (MulEquiv.piUnits.symm u), fun w => ?_⟩
  have key : (ArithmeticGroupCohomology.localComponentGL w (Units.map (Matrix.diagonalRingHom (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).toMonoidHom
      (MulEquiv.piUnits.symm u))).val = Matrix.diagonal (fun j => AutomorphicRepresentationsGL.ev w (u j : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    show (Matrix.diagonal fun j => (u j : AutomorphicRepresentationsGL.FiniteAdeles₄ E)).map (AutomorphicRepresentationsGL.ev w) = _
    rw [Matrix.diagonal_map (map_zero _)]
  refine ⟨fun h => ?_, fun h => Units.ext ?_⟩
  · rw [key]; simp only [hu, if_pos h]
  · rw [key]; simp only [hu, if_neg h]; exact Matrix.diagonal_one

end ArtinAllFieldsLemmas.SchwartzCongruenceSubgroups
