import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.ConstantImageZero
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDescent.DivisionPoints

noncomputable section

open Classical

namespace PadicSections.G.HomSaturation

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointFieldHomFixed PadicSections.G.ReductionFixedConstant

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem sep_up {F L : IntermediateField K Ω} (hle : F ≤ L) {a : Ω} (ha : IsSeparable F a) :
    IsSeparable L a := by
  let _ : Algebra F L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower F L Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact ha.tower_top L

theorem cl_nsmul {T : ThetaVarietyData K Ω} (l : ℕ) (Y : T.M) : cl T (l • Y) = l • cl T Y :=
  QuotientAddGroup.mk_nsmul _ _ _

theorem sat {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {r : ℕ} (E : Fin r → IntermediateField k Ω)
    (z : Fin r → T.M) (hG : PointsGenerateAfterReduction k T E z) (l : ℕ) (hl : ¬ p ∣ l)
    (u : ThetaQuotientGroup T →+ ThetaQuotientGroup T') (hu : u ∈ H₀ k T T' E z) (hker : ∀ x : ThetaQuotientGroup T, l • x = 0 → u x = 0) :
    ∃ u' ∈ H₀ k T T' E z, u = l • u' := by
  have hC := c0_of p K k Ω hp hU
  have hdiv : ∀ X : T.M, ∃ Y : T.M, l • Y - X ∈ T.Λ := (thetaFunctionSecondStatement_of c0_of p K k Ω hp hU h T hT l hl).1
  let φ : ThetaQuotientGroup T →+ ThetaQuotientGroup T := DistribMulAction.toAddMonoidHom (ThetaQuotientGroup T) l
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨Y, hY⟩ := hdiv X
    refine ⟨cl T Y, ?_⟩
    show l • cl T Y = _
    rw [← cl_nsmul]
    exact (cl_eq_iff _ _).2 hY
  have hk : φ.ker ≤ u.ker := fun x hx => hker x hx
  let e := QuotientAddGroup.quotientKerEquivOfSurjective φ hφ
  let u' : ThetaQuotientGroup T →+ ThetaQuotientGroup T' := (QuotientAddGroup.lift φ.ker u hk).comp e.symm.toAddMonoidHom
  have hP : ∀ x, u' (l • x) = u x := by
    intro x
    have : e.symm (l • x) = QuotientAddGroup.mk x := by
      rw [AddEquiv.symm_apply_eq]; rfl
    show QuotientAddGroup.lift φ.ker u hk (e.symm (l • x)) = u x
    rw [this, QuotientAddGroup.lift_mk]
  have hHom : u' ∈ Hom k T T' := by
    intro X X' hX
    obtain ⟨Y, hY⟩ := hdiv X
    have hY' : X - l • Y ∈ T.Λ := by have := T.Λ.neg_mem hY; rwa [neg_sub] at this
    have hXY : cl T X = l • cl T Y := by rw [← cl_nsmul]; exact (cl_eq_iff _ _).2 hY'
    have huY : u (cl T Y) = cl T' X' := by rw [← hP, ← hXY, hX]
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · have hσn : σ • (l • Y) = l • (σ • Y) := map_nsmul (DistribMulAction.toAddMonoidHom T.M σ) l Y
      have h1 : cl T (σ • X) = l • cl T (σ • Y) := by
        rw [← cl_nsmul, cl_eq_iff, ← hσn, ← smul_sub]
        exact (hT.o4 σ).1 _ hY'
      rw [h1, hP]; exact (hu.1 Y X' huY).1 σ hσ
    · have h1 : cl T (T.red s X) = l • cl T (T.red s Y) := by
        rw [← cl_nsmul, cl_eq_iff, ← map_nsmul, ← map_sub]
        exact (hT.o8 s hs).1 _ hY'
      rw [h1, hP]; exact (hu.1 Y X' huY).2 s hs
  refine ⟨u', ⟨hHom, fun i y hy => ?_⟩, AddMonoidHom.ext fun x => ?_⟩
  · have hly : u (cl T (z i)) = cl T' (l • y) := by
      rw [← hP, map_nsmul, hy, cl_nsmul]
    have hfl := hu.2 i _ hly
    intro a ha
    have hfix := fix_of_hom hT hT' hHom (E i) (hG.1 i).2.1 hy
    have hsep := sep_up (le_of_sub hfl) (hT'.o12 l hl y a ha)
    exact hC.2.2.2 ((E i).restrictScalars K) a (fun σ hσ => hfix σ (fun c hc => hσ c hc) a ha) hsep
  · show u x = l • u' x
    rw [← map_nsmul, hP]

end PadicSections.G.HomSaturation
