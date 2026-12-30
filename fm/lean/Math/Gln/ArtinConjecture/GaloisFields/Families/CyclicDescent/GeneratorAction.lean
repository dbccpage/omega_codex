import Gln.ArtinConjecture.GaloisFields.Families.CyclicDescent.Descent
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.rk_l5
open ArtinGalois.ReciprocityTheoremAssembly

variable [ArtinGalois.Fam.CanP]

def gOf {B : ArtinGalois.Fam.Base} {Δ : FamilySystemData B} {D₀ : ArtinGalois.Fam.Datum B} {𝓦 : FamilySystem B.p} (hW : IsPadicFamilySystem Δ D₀ 𝓦) (i' : 𝓦.I) (k : 𝓦.Kf)
    (g : (hW.𝓕 i' k).TT ≃+* (hW.𝓕 i' k).TT) : (𝓦.Y i' k).T ≃+* (𝓦.Y i' k).T :=
  ((hW.l₀ i' k).eT.trans g).trans (hW.l₀ i' k).eT.symm

def GeneratorHeckeCompatible : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k
  (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (g : (hW.𝓕 i' k).TT ≃+* (hW.𝓕 i' k).TT),
  Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl → Y.IsGam (hW.𝓕 i' k) g →
  ∀ w ∉ (𝓦.D i').pR, ((𝓦.Y i' k).H w).map (gOf hW i' k g).toRingHom = (𝓦.Y i' k).H ((τ : 𝔾 B.p) • w)

def GamCoord : Prop := FIn → SIn → K_ext → K_coord → FamilyBaseChangeExistsUnique → ∀ (B : ArtinGalois.Fam.Base) (Δ : FamilySystemData B), Recip Δ →
  ∀ (D₀ : ArtinGalois.Fam.Datum B) (𝓦 : FamilySystem B.p) (hW : IsPadicFamilySystem Δ D₀ 𝓦), FamilySystemLaws.enl 𝓦 → ∀ {i' i} (h : 𝓦.le i' i) (n : ℕ)
  (C : ArtinGalois.ReciprocityTheoremAssembly.Cyc (𝓦.D i).F (B.p ^ n)) (τ : (𝓦.D i).GK), Pre 𝓦 i' n C τ → ∀ k
  (Y : ArtinGalois.Fam.Cyc (hW.A i) (hW.A i') (B.p ^ n)) (g : (hW.𝓕 i' k).TT ≃+* (hW.𝓕 i' k).TT),
  Y.L = hW.L h → Y.γ = toAbsoluteGalois B.p τ → Y.Spl → Y.IsGam (hW.𝓕 i' k) g →
  ∃ e : WeightAlgebra (𝓦.cf k) (𝓦.m i') ≃ₐ[(𝓦.cf k).O] ArtinGalois.FA.B0 (𝓦.cf k).O (𝓦.m i) (B.p ^ n),
    (∀ a, ArtinGalois.FA.diag (𝓦.cf k).O (𝓦.m i) (B.p ^ n) (e a) = 𝓦.sm h k a) ∧
    ∀ a, gOf hW i' k g (algebraMap _ _ a) =
      algebraMap (WeightAlgebra (𝓦.cf k) (𝓦.m i')) (𝓦.Y i' k).T (e.symm (ArtinGalois.FA.cyclicVariableShift (𝓦.cf k).O (𝓦.m i) (B.p ^ n) (e a)))

set_option maxHeartbeats 800000 in
theorem gam (hJ : CycJoin) (hH : GeneratorHeckeCompatible) (hK : GamCoord) : Gam := by
  intro hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl i' i h n C τ hP k
  have hExt : Ext (𝓦.D i) (𝓦.D i') := hE B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (𝓦.D i) (𝓦.D i')
    (hW.gr i) (hW.gr i') (hW.L h).hF (hW.fits i) (hW.fits i')
  obtain ⟨Y, hYL, hYγ, hYs⟩ := hJ hF B Δ (hW.D i) (hW.D i') (hW.A i) (hW.A i') (hW.L h) (𝓦.D i) (𝓦.D i') n C τ
    (hW.gr i) (hW.gr i') (hW.fits i) (hW.fits i') hExt (hW.nn i i' (hW.L h)) hP.1 hP.2.1 hP.2.2.2
  let t0 : (hW.𝓕 i' k).TT →+* (hW.𝓕 i k).TT :=
    (((hW.l₀ i k).eT.toRingHom.comp (𝓦.bc h k).b).comp (hW.l₀ i' k).eT.symm.toRingHom)
  have hBC : ArtinGalois.Fam.IsFamilyBaseChangeMap (hW.𝓕 i' k) (hW.𝓕 i k) Y.L t0 := by rw [hYL]; exact hW.bc h k
  have h0 := hF.fixedComponentBasic B (hW.D i) (hW.D i') (hW.c k) (hW.A i) (hW.A i') (B.p ^ n) Y (hW.𝔊 i k) (hW.φ i)
    (hW.𝓕 i k) (hW.a i k) (hW.𝔊 i' k) (hW.φ i') (hW.𝓕 i' k) t0 (hW.seed i (hW.c k) (hW.big k))
    (hW.seed i' (hW.c k) (hW.big k)) ⟨_, (hW.gr i').2.2⟩ hBC
  obtain ⟨g, hg, -⟩ := h0.1
  have hinv := h0.2.1 g hg
  have hgg : (((hW.l₀ i' k).eT.symm.trans (gOf hW i' k g)).trans (hW.l₀ i' k).eT) = g := by
    ext x; simp [gOf]
  refine ⟨Y, gOf hW i' k g, hYL, hYγ, hYs, ⟨hH hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k Y g hYL hYγ hYs hg, ?_,
    hK hF hS hE hC hB B Δ hR D₀ 𝓦 hW henl h n C τ hP k Y g hYL hYγ hYs hg⟩, by rw [hgg]; exact hg⟩
  intro a
  apply (hW.l₀ i k).eT.injective
  have := hinv ((hW.l₀ i' k).eT a)
  simpa [t0, gOf] using this

def ForallGeneratorHeckeCompatible : Prop := ∀ [ArtinGalois.Fam.CanP], GeneratorHeckeCompatible
def N_GamCoord : Prop := ∀ [ArtinGalois.Fam.CanP], GamCoord

end ArtinGaloisProofs.rk_l5
