import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmallSetStatements
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.M
open MvPolynomial Classical

section
variable {k B : Type} [Field k] [CommRing B] [Algebra k B] {d : ℕ} (u : Fin d → B)

theorem exists_algHom_vanishing_with_values [IsAlgClosed k] (hi : (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.IsIntegral)
    (I : Ideal B) (y : Fin d → k) (h : ∀ f : MvPolynomial (Fin d) k, aeval u f ∈ I → eval y f = 0) :
    ∃ x : B →ₐ[k] k, (∀ a ∈ I, x a = 0) ∧ ∀ i, x (u i) = y i := by
  let _ : Algebra (MvPolynomial (Fin d) k) B := (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) k) B := ⟨hi⟩
  have : (RingHom.ker (eval y : MvPolynomial (Fin d) k →+* k)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hIQ, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker (eval y : MvPolynomial (Fin d) k →+* k)) I (fun f hf => h f hf)
  have e : ∀ f : MvPolynomial (Fin d) k, Ideal.Quotient.mk Q (aeval u f) = algebraMap k (B ⧸ Q) (eval y f) := by
    intro f
    have : f - C (eval y f) ∈ Q.comap (algebraMap (MvPolynomial (Fin d) k) B) := by
      rw [hc, RingHom.mem_ker]; simp
    have h2 : aeval u (f - C (eval y f)) ∈ Q := this
    rw [map_sub, aeval_C] at h2
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h2
  have : Algebra.IsIntegral k (B ⧸ Q) := ⟨fun b => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨p, hp, hb⟩ := hi b
    refine ⟨p.map (eval y), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap k (B ⧸ Q)).comp (eval y) = (Ideal.Quotient.mk Q).comp
        (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom := RingHom.ext fun f => (e f).symm
    rw [this, ← Polynomial.hom_eval₂, hb, map_zero]⟩
  let E : k ≃ₐ[k] (B ⧸ Q) := AlgEquiv.ofBijective (Algebra.ofId k _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨(E.symm : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k Q), fun a ha => ?_, fun i => ?_⟩
  · have : Ideal.Quotient.mk Q a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hIQ ha)
    simp [this]
  · have := e (X i)
    simp only [aeval_X, eval_X] at this
    simp [this]

theorem algHom_aeval_eq_aeval_comp {C : Type} [CommRing C] [Algebra k C] (x : B →ₐ[k] C) (f : MvPolynomial (Fin d) k) :
    x (aeval u f) = aeval (fun i => x (u i)) f := by
  rw [← AlgHom.comp_apply, comp_aeval]

def restrictionToLine (c : Fin d → k) (i : Fin d) : MvPolynomial (Fin d) k →ₐ[k] Polynomial k :=
  aeval fun j => if j = i then Polynomial.X else Polynomial.C (c j)

theorem restrictionToLine_aeval (c : Fin d → k) (i : Fin d) (h : ∀ j, j ≠ i → u j = algebraMap k B (c j))
    (f : MvPolynomial (Fin d) k) : Polynomial.aeval (u i) (restrictionToLine c i f) = aeval u f := by
  rw [restrictionToLine, algHom_aeval_eq_aeval_comp]
  congr 2
  funext j
  by_cases hj : j = i
  · simp [hj]
  · simp [hj, h j hj]

theorem exists_point_on_line_with_value [IsAlgClosed k] (hi : (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.IsIntegral)
    (P : Ideal B) (i : Fin d) (hP : P.IsPrime) (h : ∀ j, (∃ a, u j - algebraMap k _ a ∈ P) ↔ j ≠ i) (a : k) :
    ∃ x : B →ₐ[k] k, (∀ a ∈ P, x a = 0) ∧ x (u i) = a := by
  have h1 : ∀ j, ∃ a, j ≠ i → u j - algebraMap k _ a ∈ P := fun j => by
    by_cases hj : j = i
    · exact ⟨0, fun h => absurd hj h⟩
    · obtain ⟨a, ha⟩ := (h j).2 hj
      exact ⟨a, fun _ => ha⟩
  choose c hc using h1
  obtain ⟨x, hx, hy⟩ := exists_algHom_vanishing_with_values u hi P (Function.update c i a) (fun f hf => by
    have h0 : restrictionToLine c i f = 0 := by
      by_contra h0
      have h2 := restrictionToLine_aeval (fun j => Ideal.Quotient.mkₐ k P (u j)) c i
        (fun j hj => (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (hc j hj)) f
      rw [← algHom_aeval_eq_aeval_comp] at h2
      have h3 : Ideal.Quotient.mkₐ k P (aeval u f) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hf
      have h4 : IsIntegral k (Ideal.Quotient.mkₐ k P (u i)) :=
        IsAlgebraic.isIntegral ⟨_, h0, h2.trans h3⟩
      obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one k _
        (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h4))
      exact (h i).1 ⟨b, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hb.symm⟩ rfl
    have := restrictionToLine_aeval (Function.update c i a) c i (fun j hj => by simp [hj]) f
    rw [h0, map_zero] at this
    exact this.symm)
  exact ⟨x, hx, by simpa using hy i⟩

theorem exists_prime_line_through_point [IsDomain B] (hi : (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.IsIntegral)
    (hj : Function.Injective (aeval u : MvPolynomial (Fin d) k →ₐ[k] B)) (x : B →ₐ[k] k) (i : Fin d) :
    ∃ P : Ideal B, (P.IsPrime ∧ ∀ j, (∃ a, u j - algebraMap k _ a ∈ P) ↔ j ≠ i) ∧ ∀ a ∈ P, x a = 0 := by
  let _ : Algebra (MvPolynomial (Fin d) k) B := (aeval u : MvPolynomial (Fin d) k →ₐ[k] B).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) k) B := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin d) k) B := (faithfulSMul_iff_algebraMap_injective _ _).2 hj
  have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker (restrictionToLine (fun j => x (u j)) i)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨P, hle, hP, hl⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (p := RingHom.ker (restrictionToLine (fun j => x (u j)) i)) (q := (RingHom.ker x).under (MvPolynomial (Fin d) k))
    (RingHom.ker x) (fun f hf => by
      have h1 : restrictionToLine (fun j => x (u j)) i f = 0 := hf
      show x (aeval u f) = 0
      rw [algHom_aeval_eq_aeval_comp, ← restrictionToLine_aeval (fun j => x (u j)) (fun j => x (u j)) i (fun _ _ => rfl), h1, map_zero])
  have hm : ∀ j a, u j - algebraMap k _ a ∈ P ↔ restrictionToLine (fun j => x (u j)) i (X j - C a) = 0 := fun j a => by
    rw [← RingHom.mem_ker, hl.over]
    show _ ↔ aeval u (X j - C a) ∈ P
    simp
  refine ⟨P, ⟨hP, fun j => ⟨?_, fun hj => ⟨x (u j), ?_⟩⟩⟩, fun a ha => hle ha⟩
  · rintro ⟨a, ha⟩ rfl
    rw [hm] at ha
    apply Polynomial.X_sub_C_ne_zero a
    simpa [restrictionToLine] using ha
  · rw [hm]; simp [restrictionToLine, hj]
end

section
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {d : ℕ} {t : Fin d → Ω}

theorem val_aeval_tA (f : MvPolynomial (Fin d) k) : (aeval (tA k t) f : CoordinateIntegralClosure k t).1 = aeval t f :=
  algHom_aeval_eq_aeval_comp (tA k t) (CoordinateIntegralClosure k t).val f

theorem injective_aeval_tA (h : AlgebraicIndependent k t) :
    Function.Injective (aeval (tA k t) : MvPolynomial (Fin d) k →ₐ[k] CoordinateIntegralClosure k t) := fun f g e =>
  h (by rw [← val_aeval_tA, ← val_aeval_tA, e])

theorem isIntegral_aeval_tA (h : AlgebraicIndependent k t) :
    (aeval (tA k t) : MvPolynomial (Fin d) k →ₐ[k] CoordinateIntegralClosure k t).toRingHom.IsIntegral := fun a => by
  obtain ⟨p, hp, ha⟩ : IsIntegral (Algebra.adjoin k (Set.range t)) a.1 := a.2
  refine ⟨p.map (h.aevalEquiv.symm : _ →+* _), hp.map _, Subtype.ext ?_⟩
  show (CoordinateIntegralClosure k t).val.toRingHom _ = 0
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, ← ha]
  congr 1
  refine RingHom.ext fun z => ?_
  obtain ⟨f, rfl⟩ := h.aevalEquiv.surjective z
  rw [h.algebraMap_aevalEquiv, ← val_aeval_tA]
  simp

theorem px_aeval_tA_eq_eval (x : RationalPoints₂ k t) (f : MvPolynomial (Fin d) k) : x (aeval (tA k t) f) = eval (tx x) f := by
  rw [algHom_aeval_eq_aeval_comp]; rfl
end

theorem pts_1 : ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ y, ∃ x : RationalPoints₂ k t, tx x = y := by
  intro k _ _ _ _ d Ω _ _ _ t h y
  obtain ⟨x, -, hx⟩ := exists_algHom_vanishing_with_values (tA k t) (isIntegral_aeval_tA h.1) ⊥ y (fun f hf => by
    have : f = 0 := injective_aeval_tA h.1 (by simpa using hf)
    simp [this])
  exact ⟨x, funext hx⟩

theorem pts_4 : ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ a : CoordinateIntegralClosure k t, a ≠ 0 → ∃ f : MvPolynomial _ k, f ≠ 0 ∧
    ∀ x : RationalPoints₂ k t, x a = 0 → eval (tx x) f = 0 := by
  intro k _ _ _ _ d Ω _ _ _ t h a ha
  let _ : Algebra (MvPolynomial (Fin d) k) (CoordinateIntegralClosure k t) :=
    (aeval (tA k t) : MvPolynomial (Fin d) k →ₐ[k] CoordinateIntegralClosure k t).toRingHom.toAlgebra
  obtain ⟨f, hf, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ideal.comap_ne_bot_of_integral_mem (R := MvPolynomial (Fin d) k) ha (Ideal.mem_span_singleton_self a) (isIntegral_aeval_tA h.1 a))
  refine ⟨f, h0, fun x hx => ?_⟩
  have h1 : aeval (tA k t) f ∈ Ideal.span {a} := hf
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 h1
  rw [← px_aeval_tA_eq_eval, hb, map_mul, hx, zero_mul]

theorem pts_5 : ForAllClosedExtensionsWithCoordinates fun k Ω _ _ _ _ t => ∀ z : Ω, ∃ f : MvPolynomial _ k, f ≠ 0 ∧ aeval t f * z ∈ CoordinateIntegralClosure k t := by
  intro k _ _ _ _ d Ω _ _ _ t h z
  obtain ⟨y, hy, hz⟩ := (h.isAlgebraic.isAlgebraic z).exists_integral_multiple
  obtain ⟨f, rfl⟩ := h.1.aevalEquiv.surjective y
  refine ⟨f, fun e => hy (by simp [e]), ?_⟩
  rw [Algebra.smul_def, h.1.algebraMap_aevalEquiv] at hz
  exact hz

theorem pts_6 : ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ (x : RationalPoints₂ k t) i, ∃ P, LiesOverLine P i ∧ x ∈ IdealZeroLocus P := by
  intro k _ _ _ _ d Ω _ _ _ t h x i
  exact exists_prime_line_through_point (tA k t) (isIntegral_aeval_tA h.1) (injective_aeval_tA h.1) x i

theorem pts_7 : ForAllClosedExtensionsWithCoordinates fun k _ _ _ _ _ t => ∀ (P : Ideal (CoordinateIntegralClosure k t)) i, LiesOverLine P i → ∀ a, ∃ x ∈ IdealZeroLocus P, tx x i = a := by
  intro k _ _ _ _ d Ω _ _ _ t h P i hP a
  exact exists_point_on_line_with_value (tA k t) (isIntegral_aeval_tA h.1) P i hP.1 hP.2 a

end ProPGrothendieck.SurfaceActionLimitTower.M
