import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.LinearFormsSpecialization.DominatingValuationRing

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
noncomputable section
open MvPolynomial

variable {k K Ω : Type} [Field k] [Field K] [Algebra k K] [Field Ω] [Algebra k Ω]

theorem exists_specialization_valuationRing [IsAlgClosed Ω] {n : ℕ} (θ : Fin n → K) (t : Fin n → Ω) (V : ValuationSubring K)
    (hV : ∀ q : MvPolynomial (Fin n) k, aeval θ q ∈ V ∧ (aeval t q = 0 ↔ V.valuation (aeval θ q) < 1))
    (ι : Type) [Finite ι] (x : ι → K) (hx : ∀ i, x i ∈ V) : ∃ z : ι → Ω, ∀ P : MvPolynomial (Fin n ⊕ ι) k,
      aeval (Sum.elim θ x) P = 0 → aeval (Sum.elim t z) P = 0 := by
  classical
  let ψV : MvPolynomial (Fin n) k →+* V :=
    (aeval θ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom.codRestrict V (fun q => (hV q).1)
  let π := IsLocalRing.residue V
  let ft : MvPolynomial (Fin n) k →+* Ω := (aeval t : MvPolynomial (Fin n) k →ₐ[k] Ω).toRingHom
  have hker : ∀ q, π (ψV q) = 0 ↔ ft q = 0 := by
    intro q
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact (hV q).2.symm
  have : (RingHom.ker ft).IsPrime := RingHom.ker_isPrime ft
  let Q := MvPolynomial (Fin n) k ⧸ RingHom.ker ft
  let jκ : Q →+* IsLocalRing.ResidueField V :=
    Ideal.Quotient.lift _ (π.comp ψV) (fun q hq => (hker q).mpr hq)
  have hjκ : Function.Injective jκ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hker q).mp ha)
  let gΩ : FractionRing Q →+* Ω := IsFractionRing.lift (RingHom.kerLift_injective ft)
  let gκ : FractionRing Q →+* IsLocalRing.ResidueField V := IsFractionRing.lift hjκ
  have hgΩ : ∀ q, gΩ (algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ q)) = ft q := fun q => by
    rw [IsFractionRing.lift_algebraMap]; rfl
  have hgκ : ∀ q, gκ (algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ q)) = π (ψV q) := fun q => by
    rw [IsFractionRing.lift_algebraMap]; rfl
  letI : Algebra (FractionRing Q) (IsLocalRing.ResidueField V) := gκ.toAlgebra
  letI : Algebra (FractionRing Q) Ω := gΩ.toAlgebra
  let T : MvPolynomial ι (FractionRing Q) →ₐ[FractionRing Q] IsLocalRing.ResidueField V :=
    aeval (fun i => π ⟨x i, hx i⟩)
  have hT : RingHom.ker T.toRingHom ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial ι (FractionRing Q)) ∈ RingHom.ker T.toRingHom := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨m, hm, hTm⟩ := Ideal.exists_le_maximal _ hT
  letI : Field (MvPolynomial ι (FractionRing Q) ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType (FractionRing Q) (MvPolynomial ι (FractionRing Q) ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (FractionRing Q) m)
      (Ideal.Quotient.mkₐ_surjective (FractionRing Q) m)
  have : Module.Finite (FractionRing Q) (MvPolynomial ι (FractionRing Q) ⧸ m) :=
    finite_of_finite_type_of_isJacobsonRing _ _
  let Λ : (MvPolynomial ι (FractionRing Q) ⧸ m) →ₐ[FractionRing Q] Ω := IsAlgClosed.lift
  let z : ι → Ω := fun i => Λ (Ideal.Quotient.mk m (X i))
  refine ⟨z, fun P hP => ?_⟩
  let cq : k →+* FractionRing Q := (algebraMap Q (FractionRing Q)).comp ((Ideal.Quotient.mk _).comp C)
  let qX : Fin n → FractionRing Q := fun j => algebraMap Q (FractionRing Q) (Ideal.Quotient.mk _ (X j))
  let Φ : MvPolynomial (Fin n ⊕ ι) k →+* MvPolynomial ι (FractionRing Q) :=
    eval₂Hom (C.comp cq) (Sum.elim (fun j => C (qX j)) X)
  let evV : MvPolynomial (Fin n ⊕ ι) k →+* V :=
    eval₂Hom (ψV.comp C) (Sum.elim (fun j => ψV (X j)) (fun i => ⟨x i, hx i⟩))
  have hΛ : ∀ a : FractionRing Q, Λ (Ideal.Quotient.mk m (C a)) = gΩ a := fun a => Λ.commutes a
  have hTC : ∀ a : FractionRing Q, T (C a) = gκ a := fun a => aeval_C _ a
  have hA : ((Λ : _ →+* Ω).comp (Ideal.Quotient.mk m)).comp Φ = (aeval (Sum.elim t z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Φ, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [hΛ]
      exact (hgΩ (C c)).trans (by simp [ft])
    · rintro (j | i)
      · simp only [RingHom.comp_apply, Φ, eval₂Hom_X', Sum.elim_inl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_X]
        rw [hΛ]
        exact (hgΩ (X j)).trans (by simp [ft])
      · simp [Φ, z]
  have hB : (T : MvPolynomial ι (FractionRing Q) →+* _).comp Φ = π.comp evV := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Φ, evV, eval₂Hom_C, RingHom.coe_coe]
      rw [hTC]
      exact hgκ (C c)
    · rintro (j | i)
      · simp only [RingHom.comp_apply, Φ, evV, eval₂Hom_X', Sum.elim_inl, RingHom.coe_coe]
        rw [hTC]
        exact hgκ (X j)
      · simp [Φ, evV, T]
  have hE : (SubringClass.subtype V).comp evV = (aeval (Sum.elim θ x)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [evV, ψV]
    · rintro (j | i)
      · simp [evV, ψV]
      · simp [evV]
  have h0 : evV P = 0 := by
    apply Subtype.ext
    have := congrArg (fun f => f P) hE
    simp only [RingHom.comp_apply] at this
    rw [ZeroMemClass.coe_zero, ← hP]
    exact this
  have h1 : Φ P ∈ m := by
    apply hTm
    show T (Φ P) = 0
    have := congrArg (fun f => f P) hB
    simp only [RingHom.comp_apply, RingHom.coe_coe] at this
    rw [this, h0, map_zero]
  have := congrArg (fun f => f P) hA
  simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr h1, map_zero] at this
  simpa using this.symm

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Pl
