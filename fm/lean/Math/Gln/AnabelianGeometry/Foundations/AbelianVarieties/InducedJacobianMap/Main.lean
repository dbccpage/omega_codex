import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.InducedJacobianMap

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def JacobianMapOverBase : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM : T.M → T.M),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
  ∀ uJ : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T, (∀ X, uJ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM X)) → uJ ∈ ZarhinThetaJacobians.Hom k T T

def AutPreservesHeights : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM : T.M → T.M),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
  ∀ τ : Ω, Transcendental k τ → ∀ y : T.M, ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y →
    ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ (γM y) ∧ ZarhinThetaJacobians.ht k T τ (γM y) = ZarhinThetaJacobians.ht k T τ y

def AutPreservesPairings : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM : T.M → T.M),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
  ∀ (n : ℕ) (A A' : T.M), A ∈ T.TorsionPreimageSubgroup n → A' ∈ T.TorsionPreimageSubgroup n → T.ee n (γM A) (γM A') = T.ee n A A'

def AutPreservesKummerCondition : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ γ ∈ RationalAutomorphisms k C, ∀ (γM : T.M → T.M),
    (∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv)) →
  ∀ uJ : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T, (∀ X, uJ (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T (γM X)) →
  ∀ (C₁ : Cv K Ω), C₁.IsCurveModel → ∀ (π : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : T.M) (D : C₁.Dv),
    HasThetaPullbackDatum C₁ T π a D → HasThetaPullbackDatum C₁ T (uJ ∘ π) (γM a) D


section G

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem inv_mem_rationalAutomorphisms {C : Cv K Ω} {γ : C.F ≃ₐ[Ω] C.F} (hγ : γ ∈ RationalAutomorphisms k C) : γ⁻¹ ∈ RationalAutomorphisms k C := by
  intro f
  have h := hγ (γ⁻¹ f)
  have e : γ (γ⁻¹ f) = f := by simp [AlgEquiv.aut_inv]
  rw [e] at h
  exact h.symm

theorem divisor_push_push_inv {C : Cv K Ω} (γ : C.F ≃ₐ[Ω] C.F) (D : C.Dv) :
    B.HDiv.push (ka γ) (B.HDiv.push (ka γ⁻¹) D) = D := by
  have hv : ∀ V : C.CurvePlace₂, B.HPlace.push (ka γ) (B.HPlace.push (ka γ⁻¹) V) = V := by
    intro V
    apply Subtype.ext
    ext x
    simp [B.HPlace.push, ka, ValuationSubring.mem_comap, AlgEquiv.aut_inv]
  simp only [B.HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  rw [← Finsupp.mapDomain_comp]
  have : (B.HPlace.push (ka γ) ∘ B.HPlace.push (ka γ⁻¹)) = id := funext hv
  rw [this, Finsupp.mapDomain_id]

theorem induced_push_map_add {C : Cv K Ω} {T : ThetaVarietyData K Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (s : B.ConstantPreservingAut₃ Ω C.F)
    (γM : T.M → T.M) (h : ∀ X, (i (γM X) : C.Dv) = B.HDiv.push s (i X : C.Dv)) (X Y : T.M) :
    γM (X + Y) = γM X + γM Y := by
  apply i.injective
  apply Subtype.ext
  rw [h, map_add, map_add, AddSubgroup.coe_add, map_add, AddSubgroup.coe_add, h, h]

theorem induced_push_apply_inv {C : Cv K Ω} {T : ThetaVarietyData K Ω} (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (γ : C.F ≃ₐ[Ω] C.F)
    (γM γM' : T.M → T.M) (h : ∀ X, (i (γM X) : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv))
    (h' : ∀ X, (i (γM' X) : C.Dv) = B.HDiv.push (ka γ⁻¹) (i X : C.Dv)) (X : T.M) :
    γM (γM' X) = X := by
  apply i.injective
  apply Subtype.ext
  rw [h, h', divisor_push_push_inv]

end G

section O

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem over_of_mem_lattice {p h : ℕ} {T : ThetaVarietyData K Ω} (hOK : T.IsThetaVariety p k h) (τ : Ω) {y : T.M} (hy : y ∈ T.Λ) :
    ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y := by
  intro a ha
  rw [hOK.o5c y hy, IntermediateField.mem_bot] at ha
  obtain ⟨c, rfl⟩ := ha
  have : algebraMap K Ω c ∈ IntermediateField.adjoin k {τ} := by
    rw [IsScalarTower.algebraMap_apply K k Ω]
    exact IntermediateField.algebraMap_mem _ _
  exact isAlgebraic_algebraMap (⟨_, this⟩ : IntermediateField.adjoin k {τ})

theorem over_sub₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hOK : T.IsThetaVariety p k h) {τ : Ω} {y y' : T.M}
    (hy : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y) (hy' : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y') : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ (y - y') := by
  let M : Subfield Ω := (algebraicClosure (IntermediateField.adjoin k {τ}) Ω).toSubfield
  have hM : ∀ a, a ∈ M ↔ IsAlgebraic (IntermediateField.adjoin k {τ}) a := fun a =>
    mem_algebraicClosure_iff
  intro a ha
  have ha' : a ∈ (T.fl y ⊔ T.fl y').toSubfield := hOK.o5d y y' ha
  rw [IntermediateField.sup_toSubfield] at ha'
  have : (T.fl y).toSubfield ⊔ (T.fl y').toSubfield ≤ M :=
    sup_le (fun x hx => (hM x).2 (hy x hx)) (fun x hx => (hM x).2 (hy' x hx))
  exact (hM a).1 (this ha')

theorem over_add₂ {p h : ℕ} {T : ThetaVarietyData K Ω} (hOK : T.IsThetaVariety p k h) {τ : Ω} {y y' : T.M}
    (hy : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y) (hy' : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ y') : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ (y + y') := by
  have h0 : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ (-y') := by
    have := over_sub₂ hOK (over_of_mem_lattice hOK τ T.Λ.zero_mem) hy'
    simpa using this
  have := over_sub₂ hOK hy h0
  simpa using this

end O

theorem inducedJacobianMapProperty_of (hH : JacobianMapOverBase) (hT : AutPreservesHeights) (hE : AutPreservesPairings) (hK : AutPreservesKummerCondition)
    (hHt : ZarhinThetaJacobians.HeightStatement) : InducedJacobianMapProperty := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM γM' uJ uJ' h1 h1' h2 h2'
  have hγ' := inv_mem_rationalAutomorphisms hγ
  let g : T.M →+ T.M := AddMonoidHom.mk' γM (induced_push_map_add i (ka γ) γM h1)
  have hg : ∀ X, g X = γM X := fun _ => rfl
  refine ⟨⟨hH p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1 uJ h2,
    hH p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ⁻¹ hγ' γM' h1' uJ' h2', ?_⟩,
    hE p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1,
    hK p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1 uJ h2⟩
  intro τ hτ y v y' v' hy hy' e1 e2
  rw [h2] at e1
  rw [h2'] at e2
  have m1 : -γM y + v' ∈ T.Λ := QuotientAddGroup.eq.mp e1
  have m2 : -γM' y' + v ∈ T.Λ := QuotientAddGroup.eq.mp e2
  have oy1 := (hT p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1 τ hτ y hy).1
  have oy2 := (hT p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ⁻¹ hγ' γM' h1' τ hτ y' hy').1
  have ov' : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ v' := by
    have := over_add₂ hOK oy1 (over_of_mem_lattice hOK τ m1)
    simpa using this
  have ov : ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ v := by
    have := over_add₂ hOK oy2 (over_of_mem_lattice hOK τ m2)
    simpa using this
  have hinv := induced_push_apply_inv i γ γM γM' h1 h1' y'
  have sh : ∀ a b : T.M, ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ a → ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ b → a - b ∈ T.Λ →
      ZarhinThetaJacobians.ht k T τ a = ZarhinThetaJacobians.ht k T τ b := fun a b ha hb hab =>
    (hHt p K k Ω hp hU C.g T hOK τ hτ a b ha hb).2.2.2.1 hab
  have tT : ∀ a, ZarhinThetaJacobians.IsAlgebraicOverSimpleExtension k T τ a → ZarhinThetaJacobians.ht k T τ (γM a) = ZarhinThetaJacobians.ht k T τ a := fun a ha =>
    (hT p K k Ω hp hU C h0 hMd T Φ d η i hJ hOK γ hγ γM h1 τ hτ a ha).2
  have p1 : γM y + y' = γM (y + γM' y') := by rw [← hg (y + γM' y'), map_add, hg, hg, hinv]
  have p2 : γM y - y' = γM (y - γM' y') := by rw [← hg (y - γM' y'), map_sub, hg, hg, hinv]
  have q1 : ZarhinThetaJacobians.ht k T τ (v' + y') = ZarhinThetaJacobians.ht k T τ (y + v) := by
    rw [sh (v' + y') (γM y + y') (over_add₂ hOK ov' hy') (over_add₂ hOK oy1 hy')
      (by have : v' + y' - (γM y + y') = -γM y + v' := by abel
          rw [this]; exact m1), p1,
      tT _ (over_add₂ hOK hy oy2),
      sh (y + γM' y') (y + v) (over_add₂ hOK hy oy2) (over_add₂ hOK hy ov)
      (by have : y + γM' y' - (y + v) = -(-γM' y' + v) := by abel
          rw [this]; exact T.Λ.neg_mem m2)]
  have q2 : ZarhinThetaJacobians.ht k T τ (v' - y') = ZarhinThetaJacobians.ht k T τ (y - v) := by
    rw [sh (v' - y') (γM y - y') (over_sub₂ hOK ov' hy') (over_sub₂ hOK oy1 hy')
      (by have : v' - y' - (γM y - y') = -γM y + v' := by abel
          rw [this]; exact m1), p2,
      tT _ (over_sub₂ hOK hy oy2),
      sh (y - γM' y') (y - v) (over_sub₂ hOK hy oy2) (over_sub₂ hOK hy ov)
      (by have : y - γM' y' - (y - v) = -γM' y' + v := by abel
          rw [this]; exact m2)]
  rw [q1, q2]

end PadicSections.G.Mv
