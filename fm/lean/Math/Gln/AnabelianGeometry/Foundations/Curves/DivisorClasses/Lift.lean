import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PicardTorsion
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Jacobian
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B PadicSections.G.ThetaVarieties

theorem DivisorClassLift.lift (hPc : GaloisActionFirstClause) (hDvP : ThetaVarieties.Dv) {p : ℕ} {k Ω F : Type}
    [Field k] [Field Ω] [Algebra k Ω] [Field F] [Algebra k F] (hp : p.Prime) (hUm : IsUniversalDomain p k k Ω)
    (C : Cv k Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (e : HPlace k F → C.CurvePlace₂) (hL5 : ∀ V, C.IsRationalPointOver (k0 k k Ω) V ↔ V ∈ Set.range e)
    (he : Function.Injective e) (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω)
    (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ) (iJ : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F))
    (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η iJ) (h : ℕ) (hOK : T.IsThetaVariety p k h) (X : T.M) (m : ℕ)
    (hnd : ¬ p ∣ m) (hX : m • X ∈ T.Λ) :
    ∃ D : HDiv k F, (iJ X : C.Dv) - Finsupp.mapDomain e D ∈ Prin Ω C.F := by
  have hcl := ZarhinThetaJacobians.zKOfTC_cl hUm
  have hfl : T.fl X ≤ k0 k k Ω := (hDvP p k k Ω hp hUm h T hOK m hnd).2.2 X hX
  obtain ⟨y, hy, hFx⟩ := hOK.o6b _ hcl X hfl
  have hE : ∀ σ : Ω ≃ₐ[k] Ω, (∀ c ∈ k0 k k Ω, σ c = c) →
      C.gs σ (iJ (X + y) : C.Dv) = (iJ (X + y) : C.Dv) := fun σ hσ => by
    rw [← hJ.2.2.2.2.2.1 σ, hFx σ hσ]
  have hsupp : ∀ V ∈ (iJ (X + y) : C.Dv).support, V ∈ Set.range e := by
    intro V hV
    rw [← hL5]
    have hPcV := hPc p k k Ω hp hUm C hC.1 (k0 k k Ω) V hcl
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

theorem DivisorClassLift.b3 : B3 := by
  intro p k Ω _ _ _ hp hUm Fk _ _ M hM T Φ d η iJ hJ hOK X m hX0 hXm hnd
  obtain ⟨-, hC, hLk⟩ := hM
  obtain ⟨-, -, -, hL4, hL5, -, -⟩ := hLk
  have he : Function.Injective M.e := fun v w h => Subtype.ext
    (((hL4 v (M.e v)).1 rfl).symm.trans (by rw [h]; exact (hL4 w (M.e w)).1 rfl))
  set Y := iJ.symm ⟨X, hX0⟩ with hYdef
  have hY : (iJ Y : M.C.Dv) = X := by rw [hYdef, AddEquiv.apply_symm_apply]
  have hYm : m • Y ∈ T.Λ := by
    rw [hJ.2.2.2.2.1, map_nsmul, AddSubgroup.coe_nsmul, hY]; exact hXm
  obtain ⟨D, hD⟩ := DivisorClassLift.lift JacobianConstruction.pc Products₂.dv hp hUm M.C hC M.e hL5 he T Φ d η iJ hJ
    M.C.g hOK Y m hnd hYm
  exact ⟨D, by rw [← hY]; exact hD⟩

end PadicSections.G.Mv
