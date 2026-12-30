import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PrincipalDivisorDescent

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem zKOfTC_cl {p : ℕ} {K₂ k Ω : Type} [Field K₂] [Field k] [Field Ω] [Algebra K₂ k] [Algebra K₂ Ω]
    [Algebra k Ω] [IsScalarTower K₂ k Ω] (hUm : IsUniversalDomain p K₂ k Ω) : IsAlgClosedFiniteTrdeg (k0 K₂ k Ω) := by
  haveI := hUm.2.1
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K₂
  haveI : Algebra.IsAlgebraic K₂ k := IsAlgClosure.isAlgebraic
  let ek : k ≃ₐ[K₂] (k0 K₂ k Ω) := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K₂ k Ω)
  haveI : IsAlgClosed (k0 K₂ k Ω) := IsAlgClosed.of_ringEquiv k _ ek.toRingEquiv
  haveI : Algebra.IsAlgebraic K₂ (k0 K₂ k Ω) := ek.isAlgebraic
  refine ⟨inferInstance, ?_⟩
  rw [show Algebra.trdeg K₂ (k0 K₂ k Ω) = 0 from by
    first
    | exact Algebra.IsAlgebraic.trdeg_eq_zero
    | exact trdeg_eq_zero
    | exact Algebra.trdeg_eq_zero
    | exact IsAlgebraic.trdeg_eq_zero]
  exact Cardinal.aleph0_pos

theorem zKOfTC_lift (hPc : GaloisActionFirstClause) (hDvP : ThetaVarieties.Dv) {p : ℕ} (l : ℕ) [Fact l.Prime] {K₂ k Ω F : Type}
    [Field K₂] [Field k] [Field Ω] [Algebra K₂ k] [Algebra K₂ Ω] [Algebra k Ω] [IsScalarTower K₂ k Ω]
    [Field F] [Algebra k F] (hp : p.Prime) (hUm : IsUniversalDomain p K₂ k Ω) (hlp : l ≠ p) (C : Cv K₂ Ω)
    (hC : C.IsCurveModelWithThetaCharacteristic) (e : HPlace k F → C.CurvePlace₂) (hL5 : ∀ V, C.IsRationalPointOver (k0 K₂ k Ω) V ↔ V ∈ Set.range e)
    (he : Function.Injective e) (T : ThetaVarietyData K₂ Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hJ : C.IsJacobianData (k0 K₂ k Ω) T Φ d η iJ) (h : ℕ) (hOK : T.IsThetaVariety p k h) (X : T.M) (m : ℕ)
    (hX : l ^ m • X ∈ T.Λ) : ∃ D : HDiv k F, (iJ X : C.Dv) - Finsupp.mapDomain e D ∈ Prin Ω C.F := by
  have hl : l.Prime := Fact.out
  have hcl := zKOfTC_cl hUm
  have hnd : ¬ p ∣ l ^ m := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  have hfl : T.fl X ≤ k0 K₂ k Ω := (hDvP p K₂ k Ω hp hUm h T hOK (l ^ m) hnd).2.2 X hX
  obtain ⟨y, hy, hFx⟩ := hOK.o6b _ hcl X hfl
  have hE : ∀ σ : Ω ≃ₐ[K₂] Ω, (∀ c ∈ k0 K₂ k Ω, σ c = c) →
      C.gs σ (iJ (X + y) : C.Dv) = (iJ (X + y) : C.Dv) := fun σ hσ => by
    rw [← hJ.2.2.2.2.2.1 σ, hFx σ hσ]
  have hsupp : ∀ V ∈ (iJ (X + y) : C.Dv).support, V ∈ Set.range e := by
    intro V hV
    rw [← hL5]
    have hPcV := hPc p K₂ k Ω hp hUm C hC.1 (k0 K₂ k Ω) V hcl
    apply hPcV.1.1
    apply hPcV.2
    apply Set.Finite.subset ((iJ (X + y) : C.Dv).support.finite_toSet)
    rintro W ⟨σ, hσ, rfl⟩
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    have h1 := HDiv.push_apply (C.lift σ) (iJ (X + y) : C.Dv) V
    change (C.gs σ (iJ (X + y) : C.Dv)) (C.gp σ V) = (iJ (X + y) : C.Dv) V at h1
    rw [hE σ hσ] at h1
    rw [h1]
    exact Finsupp.mem_support_iff.1 hV
  refine ⟨(iJ (X + y) : C.Dv).comapDomain e he.injOn, ?_⟩
  rw [Finsupp.mapDomain_comapDomain e he _ (fun V hV => hsupp V hV)]
  have h2 : (iJ X : C.Dv) - (iJ (X + y) : C.Dv) = -(iJ y : C.Dv) := by
    rw [map_add, AddSubgroup.coe_add]; abel
  rw [h2]
  exact (Prin Ω C.F).neg_mem ((hJ.2.2.2.2.1 y).1 hy)

end PadicSections.G.ZarhinThetaJacobians
