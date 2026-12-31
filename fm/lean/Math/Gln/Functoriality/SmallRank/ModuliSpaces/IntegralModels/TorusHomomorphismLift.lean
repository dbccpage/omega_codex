import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.ComponentAction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.TangentPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.HermitianDomain
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.CoframeAction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.PeriodData
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.AdelicLattice
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Koecher
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ComplexFibreLatticeLevel
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudes.PrincipalLevels
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.FamilyExistence
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.FiniteBirationalIsomorphism
import Gln.Functoriality.SmallRank.ModuliSpaces.BailyBorel.Main
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.DoubleCosetRepresentatives
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.TwistedMarkings
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.HodgeBoundUnconditional
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.RiemannForm
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationComparison
import Gln.Functoriality.SmallRank.Adeles.UnitaryU22.CongruenceSubgroup
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.TestPoints
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryHeckeMaps.ForgetfulMap
import Gln.Functoriality.SmallRank.Schemes.SmoothOverDedekind.RegularStalks
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComponentGroupsLattices
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.ComplexStructure
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Defs
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.CMPointFrame
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.AdelicMatrices
import Gln.Functoriality.SmallRank.ModuliSpaces.PeriodMap.ProjectiveModules
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationStatement
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.PrincipalLevels
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.PresentationsInFamilies
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.ThetaCocycle
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryUniformisation.HodgeBound
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.KottwitzConditionDescent
import Gln.Functoriality.SmallRank.ModuliSpaces.ComplexUniformisation.Existence
import Gln.Functoriality.SmallRank.LinearAlgebra.HermitianForms.LandherrRankFour
import Gln.Functoriality.SmallRank.Assembly.UnitaryShimuraVariety.GenericSmoothness
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open MiddleDegreeVanishing
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def actRealLinear (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (m : ℂ) :
    (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun := actV A m
  map_add' a b := by funext w; simp [actV, mulVec_add]
  map_smul' r a := by funext w; simp [actV, mulVec_smul, smul_comm m r]
theorem act_emb (A : GL (UnitaryLift.EvenUnitaryIndex 2) F) (m : ℕ) (z : UnitaryLift.EvenUnitaryIndex 2 → F) :
    actV A (m : ℂ) (archimedeanEmbeddingVector₂ z) = archimedeanEmbeddingVector₂ (m • (A.val *ᵥ z)) := by
  funext w i
  simp only [actV, archimedeanEmbeddingVector₂, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.map_apply, nsmul_eq_mul, map_mul,
    map_sum, map_natCast]
theorem rat_mv (M : GL (UnitaryLift.EvenUnitaryIndex 2) F) (z : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (M.val *ᵥ z) = (rationalToAdelicGL₆ M).val *ᵥ rationalToAdelicVector₂ z := by
  funext i
  simp [rationalToAdelicVector₂, mulVec, dotProduct, map_sum]
theorem rat_nsmul (m : ℕ) (z : UnitaryLift.EvenUnitaryIndex 2 → F) : rationalToAdelicVector₂ (m • z) = m • rationalToAdelicVector₂ z := by
  funext i; simp [rationalToAdelicVector₂]
theorem div_vec (z : UnitaryLift.EvenUnitaryIndex 2 → F) (n : ℕ) (hn : 0 < n) : ∃ z', z = n • z' := by
  have hn' : (n : F) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(n : F)⁻¹ • z, ?_⟩
  funext i
  simp [hn']
theorem smul_pt (c : UnitarySimilitudeSetting F) {x : GUa F} {A : GL (UnitaryLift.EvenUnitaryIndex 2) F} {δ : c.D.G}
    (hδ : (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₆ A⁻¹ * x.1) (z : UnitaryLift.EvenUnitaryIndex 2 → F) :
    δ • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ (A.val *ᵥ z)) = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z) := by
  apply c.eV.injective
  rw [c.groupEquiv_smul, c.eV.apply_symm_apply, c.eV.apply_symm_apply, hδ, rat_mv, mulVec_mulVec, mulVec_mulVec]
  have e : ((x.1⁻¹ * rationalToAdelicGL₆ A⁻¹ * x.1).val * (x⁻¹ : GUa F).1.val * (rationalToAdelicGL₆ A).val) = (x⁻¹ : GUa F).1.val := by
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    rw [show (x⁻¹ : GUa F).1 = x.1⁻¹ from rfl, show rationalToAdelicGL₆ A⁻¹ = (rationalToAdelicGL₆ A)⁻¹ from map_inv _ _]
    group
  rw [e]
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry NeronModelInfra
open MiddleDegreeVanishing
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
def emV : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun := archimedeanEmbeddingVector₂
  map_zero' := by funext w i; simp [archimedeanEmbeddingVector₂]
  map_add' a b := by funext w i; simp [archimedeanEmbeddingVector₂]
theorem lift_core (c : UnitarySimilitudeSetting F) {p p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {x : GUa F} {A : GL (UnitaryLift.EvenUnitaryIndex 2) F} {δ : c.D.G}
    (hδ : (c.eG δ).1 = x.1⁻¹ * rationalToAdelicGL₆ A⁻¹ * x.1) {m : ℕ} {Γ₁ Γ₂ : Submodule ℤ (Fin c.D.g → ℂ)}
    {E₁ : SchemeHomOver (𝟙 (Sp ℂ)) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ₁.toAddSubgroup)}
    {E₂ : SchemeHomOver (𝟙 (Sp ℂ)) p'.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ₂.toAddSubgroup)}
    (hU₁ : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ₁ E₁) (hU₂ : UnitarySimilitudeShimura.Unif p'.X.f p'.X.L c.D.g Γ₂ E₂)
    (jR₁ jR₂ : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ))
    (hη₁ : ∀ z, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
      (E₁.symm (jR₁ (archimedeanEmbeddingVector₂ z) : (Fin c.D.g → ℂ) ⧸ Γ₁.toAddSubgroup)).1)
    (hη₂ : ∀ z, (p'.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ z))).1 =
      (E₂.symm (jR₂ (archimedeanEmbeddingVector₂ z) : (Fin c.D.g → ℂ) ⧸ Γ₂.toAddSubgroup)).1)
    (hsp₁ : ∀ z ∈ Γ₁, ∃ z', jR₁ (archimedeanEmbeddingVector₂ z') = z) {d₁ : p.X.Lie} {d₂ : p'.X.Lie}
    {ℓ₁ : d₁.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} {ℓ₂ : d₂.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)} (hl₁ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d₁ Γ₁ E₁ ℓ₁)
    (hl₂ : UnitaryShimuraModels.IsLieDifferentialOfUniformization d₂ Γ₂ E₂ ℓ₂) (T : Hom p.X p'.X) (D' : d₁.V →ₗ[ℂ] d₂.V) (hD : Lie.IsDifferentialOf d₁ d₂ T D')
    (hT : ∀ y, (p.μ.η (δ • y)).1 ≫ Hom.m T = (p'.μ.η (m • y)).1) (w : Fin c.D.g → ℂ) :
    jR₂.symm (ℓ₂ (D' (ℓ₁.symm w))) = actV A (m : ℂ) (jR₁.symm w) := by
  have hmod : ∀ z, (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (jR₁ (emV z)) -
      jR₂ (actRealLinear A (m : ℂ) (emV z)) ∈ Γ₂ := by
    intro z
    have u2 := UnitarySimilitudeShimura.un0.2 c.D.g c.D.g p.X p'.X d₁ d₂ Γ₁ E₁ Γ₂ E₂ ℓ₁ ℓ₂ T D' hU₁ hU₂ hl₁ hl₂ hD
      (ℓ₁.symm (jR₁ (archimedeanEmbeddingVector₂ z)))
    rw [ℓ₁.apply_symm_apply, ← hη₁ z, ← smul_pt c hδ z, hT] at u2
    have e3 : m • c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ (A.val *ᵥ z)) =
        c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ (m • (A.val *ᵥ z))) := by
      rw [rat_nsmul, mulVec_smul, map_nsmul]
    rw [e3, hη₂] at u2
    have e4 := E₂.symm.injective (Subtype.ext u2)
    have e5 := (QuotientAddGroup.eq).1 e4
    have e6 : actRealLinear A (m : ℂ) (emV z) = archimedeanEmbeddingVector₂ (m • (A.val *ᵥ z)) := act_emb A m z
    rw [e6]
    have e7 : (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (jR₁ (emV z)) = ℓ₂ (D' (ℓ₁.symm (jR₁ (archimedeanEmbeddingVector₂ z)))) := rfl
    rw [e7, sub_eq_neg_add]
    exact e5
  exact lift_eq hU₁.lat hU₂.lat jR₁ jR₂ (ℓ₂.toLinearMap ∘ₗ D' ∘ₗ ℓ₁.symm.toLinearMap) (actRealLinear A (m : ℂ)) emV
    (fun z n hn => div_vec z n hn) hmod hsp₁ w
end UniformisedCompactification.UniformizationStabilizerGroups
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry NeronModelInfra
open MiddleDegreeVanishing
open _root_.UnitaryShimuraModels.AbS
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped TensorProduct
noncomputable section
namespace UniformisedCompactification.UniformizationStabilizerGroups
section
variable {g g' g'' : ℕ} {X : _root_.UnitaryShimuraModels.AbS ℂ g} {Y : _root_.UnitaryShimuraModels.AbS ℂ g'} {W : _root_.UnitaryShimuraModels.AbS ℂ g''}
theorem isDifferential_comp₇ {d₁ : X.Lie} {d₂ : Y.Lie} {d₃ : W.Lie} {f : Hom X Y} {k : Hom Y W} {D : d₁.V →ₗ[ℂ] d₂.V}
    {E : d₂.V →ₗ[ℂ] d₃.V} (hf : Lie.IsDifferentialOf d₁ d₂ f D) (hk : Lie.IsDifferentialOf d₂ d₃ k E) :
    Lie.IsDifferentialOf d₁ d₃ (Hom.comp k f) (E ∘ₗ D) := fun T _ _ I h a v => by
  rw [Hom.comp_app, hf T I h a v, hk T I h a (D v)]; rfl
theorem isDifferential_inv₂ {d₁ : X.Lie} {d₂ : Y.Lie} {t : Hom X Y} {τ : Hom Y X} [IsIso (Hom.m t)]
    (hτ : Hom.m τ = inv (Hom.m t)) (D : d₁.V ≃ₗ[ℂ] d₂.V) (h : Lie.IsDifferentialOf d₁ d₂ t (D : d₁.V →ₗ[ℂ] d₂.V)) :
    Lie.IsDifferentialOf d₂ d₁ τ (D.symm : d₂.V →ₗ[ℂ] d₁.V) := fun T _ _ I hI a v => by
  have e := h T I hI a (D.symm v)
  have e' : (D : d₁.V →ₗ[ℂ] d₂.V) (D.symm v) = v := D.apply_symm_apply v
  rw [e'] at e
  rw [← e]
  apply Subtype.ext
  simp only [Hom.app_val, Category.assoc, hτ, IsIso.hom_inv_id, Category.comp_id]
  rfl
end
end UniformisedCompactification.UniformizationStabilizerGroups

namespace UniformisedCompactification
open UniformizationStabilizerGroups in
theorem thetaLift (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (pd : PhiData) : ThetaLift := by
  intro F _ _ _ c i i' R _ _ _ s₀ S S' ω o Y e p₁ p₂ θ δ x A ε yZ φ hU hs₀ hψ hsC hok hok' hk1 hk2 hθ hθr ha hδ hpt
    hφ1 hφ0 hφ2
  obtain ⟨m, hm, H⟩ := hθr
  refine ⟨m, hm, fun a a' Z h hZ => ?_⟩
  have hZa := UniformisedCompactification.HolomorphicFrames.neg_act ha hZ
  obtain ⟨hf, p, u', hl', hu, hc'⟩ := hpt Z hZ
  obtain ⟨p', hu'⟩ := us F c (UniformisedCompactification.actF A.val Z) x hZa
  obtain ⟨o₁, hl₁⟩ := en _ c.D ℂ c.sC i p
  obtain ⟨o₂, hl₂⟩ := en _ c.D ℂ c.sC i p'
  have hr1 : MiddleDegreeVanishing.SG.Rel 1 p p := (ui F c p p Z Z x x 1 hZ hZ hu hu).2 ⟨1, one_mem _, ⟨fun _ => 1, detProduct_one_ne_zero, by
    rw [frameChange_one]; funext w; simp [UniformisedCompactification.actF]⟩, by simp [rationalToAdelicGL₆]⟩
  have hrδ : MiddleDegreeVanishing.SG.Rel δ p p' := (ui F c p p' Z _ x x δ hZ hZa hu hu').2 ⟨A, uni_mem ha,
    ⟨fun _ => 1, detProduct_one_ne_zero, (frameChange_one _).symm⟩, by
      rw [hδ, show rationalToAdelicGL₆ A⁻¹ = (rationalToAdelicGL₆ A)⁻¹ from map_inv _ _]; group⟩
  have K1 := hk1.2 ℂ (algebraMap R ℂ)
  rw [hsC] at K1
  have K2 := hk2.2 ℂ (algebraMap R ℂ)
  rw [hsC] at K2
  have c1 := K1 p p u' o₁ (yZ Z ≫ e.hom) hψ hr1 hl' hl₁ hc'
  have c2 := K2 p p' u' o₂ (yZ Z ≫ e.hom) hψ hrδ hl' hl₂ hc'
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at c1 c2
  have hs1 : (yZ Z ≫ p₁) ≫ S.f = specMapOfRingHom₂ (algebraMap R ℂ) := by
    rw [← hf, ← hk1.1]; simp
  have hs2 : (yZ Z ≫ p₂) ≫ S.f = specMapOfRingHom₂ (algebraMap R ℂ) := by
    rw [← hf, ← hk2.1]; simp
  have h1 : ⊤ ≤ (yZ Z ≫ p₁) ⁻¹ᵁ ω.U a := h.trans ((yZ Z).preimage_mono inf_le_left)
  have h2 : ⊤ ≤ (yZ Z ≫ p₂) ⁻¹ᵁ ω.U a' := h.trans ((yZ Z).preimage_mono inf_le_right)
  obtain ⟨χ₁, v₁, e₁, g₁, b₁, t₁, Γ₁, E₁, jR₁, d₁, ℓ₁, Dt₁, q₁, -, bc₁, tan₁, lv₁, un₁, J₁, -, sp₁, η₁, lie₁, isd₁⟩ :=
    pd F c i R s₀ (algebraMap R ℂ) S ω o a (yZ Z ≫ p₁) Z x p o₁ h1 hs1 hl₁ hu (by simpa using c1)
  obtain ⟨χ₂, v₂, e₂, g₂, b₂, t₂, Γ₂, E₂, jR₂, d₂, ℓ₂, Dt₂, q₂, -, bc₂, tan₂, lv₂, un₂, J₂, -, -, η₂, lie₂, isd₂⟩ :=
    pd F c i R s₀ (algebraMap R ℂ) S ω o a' (yZ Z ≫ p₂) _ x p' o₂ h2 hs2 hl₂ hu' (by simpa using c2)
  have f1 := hφ1 a Z hZ χ₁ v₁ e₁ g₁ b₁ p t₁ Γ₁ E₁ jR₁ d₁ ℓ₁ Dt₁ (fun r => Dt₁.symm (b₁ r)) q₁ bc₁ tan₁ lv₁ un₁ J₁ η₁
    lie₁ isd₁ (fun r => Dt₁.apply_symm_apply _)
  have f2 := hφ2 a' Z hZ χ₂ v₂ e₂ g₂ b₂ p' t₂ Γ₂ E₂ jR₂ d₂ ℓ₂ Dt₂ (fun r => Dt₂.symm (b₂ r)) q₂ bc₂ tan₂ lv₂ un₂ J₂ η₂
    lie₂ isd₂ (fun r => Dt₂.apply_symm_apply _)
  have H2 := H ℂ (yZ Z) a a' h χ₁ χ₂ v₁ v₂ e₁ e₂ g₁ g₂ b₁ b₂ (algebraMap R ℂ)
  rw [hsC] at H2
  obtain ⟨ph, Dφ, N, hact, hIs, hN, hdet⟩ := H2 p p' u' t₁ t₂ q₁ q₂ bc₁ bc₂ tan₁ tan₂
    (by rw [← Category.assoc]; exact hs1) hψ hl' (by rw [← Category.assoc]; exact hc') hrδ lv₁ lv₂
  have hiso : IsIso (Hom.m t₂) := lv₂.1
  obtain ⟨τ, hτ⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv t₂
  have hD := isDifferential_comp₇ (isDifferential_comp₇ isd₁ hIs) (isDifferential_inv₂ hτ Dt₂ isd₂)
  have hT : ∀ y, (p.μ.η (δ • y)).1 ≫ Hom.m (Hom.comp τ (Hom.comp ph t₁)) = (p'.μ.η (m • y)).1 := fun y => by
    have e1 := congrArg Subtype.val (hact y)
    simp only [Hom.app_val] at e1
    have e2 : (p.μ.η (δ • y)).1 ≫ Hom.m t₁ ≫ Hom.m ph = (p'.μ.η (m • y)).1 ≫ Hom.m t₂ := by
      rw [← Category.assoc]; exact e1
    rw [Hom.comp_m, Hom.comp_m, ← Category.assoc, e2, Category.assoc, hτ, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨jR₁, jR₂, fun r => ℓ₁ (Dt₁.symm (b₁ r)), fun l => ℓ₂ (Dt₂.symm (b₂ l)), N, J₂, f1, f2, hdet, fun r => ?_⟩
  have L := lift_core c hδ un₁ un₂ jR₁ jR₂ η₁ η₂ sp₁ lie₁ lie₂ _ _ hD hT (ℓ₁ (Dt₁.symm (b₁ r)))
  rw [← L, ℓ₁.symm_apply_apply]
  congr 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hN, map_sum, map_smul]
end UniformisedCompactification
end
end
section
noncomputable section
namespace UniformisedCompactification
open MiddleDegreeVanishing in
theorem adaptU_of_thetaLift (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (vg : CoverUniformisation₂) (pu : PhiUniq)
    (tl : ThetaLift) : MiddleDegreeVanishing.AdaptU :=
  adaptedUniformisation_of_hypotheses ui us en lc vg pu (thetaCl tl UniformizationStabilizerGroups.coFrLin UniformizationStabilizerGroups.coFrAct)
open MiddleDegreeVanishing in
theorem adaptU_of_phiData (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (vg : CoverUniformisation₂) (pu : PhiUniq)
    (pd : PhiData) : MiddleDegreeVanishing.AdaptU :=
  adaptU_of_thetaLift ui us en lc vg pu (thetaLift ui us en pd)
open MiddleDegreeVanishing in
theorem adaptU (ui : UnIff) (us : UniformisationSurjective₄) (en : MiddleDegreeVanishing.SG.Entry) (lc : MiddleDegreeVanishing.SG.LevelStructureCalculus) (vg : CoverUniformisation₂) : MiddleDegreeVanishing.AdaptU :=
  adaptU_of_phiData ui us en lc vg (phiUniq phiData) phiData
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace TraceDualHermitianForm
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation AdelicLatticeRationalPoints
theorem rat_int {r : ℚ} (h : IsIntegral ℤ (r : F)) : ∃ n : ℤ, r = n := by
  have h' : IsIntegral ℤ r := by
    have : IsIntegral ℤ (algebraMap ℚ F r) := by simpa using h
    exact (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 this
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h'
  exact ⟨n, by simpa using hn.symm⟩
theorem tr_int (o : 𝓞 F) : ∃ n : ℤ, Algebra.trace ℚ F (o : F) = n := by
  have h : IsIntegral ℤ (Algebra.trace ℚ F (o : F)) := Algebra.isIntegral_trace o.isIntegral_coe
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by simpa using hn.symm⟩
theorem dual_clear (F : Type) [Field F] [NumberField F] [IsCMField F] : ∃ d : ℕ, 0 < d ∧ ∀ f : F,
    (∀ a : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (f * a) = n) → ∃ o : 𝓞 F, (d : F) * f = algebraMap (𝓞 F) F o := by
  classical
  let b := integralBasis F
  have hC : IsCompact (Set.range fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (b.traceDual i)) :=
    (Set.finite_range _).isCompact
  obtain ⟨d, hd, h⟩ := exists_clear hC
  refine ⟨d, hd, fun f hf => ?_⟩
  have hi : ∀ i, ∃ o : 𝓞 F, algebraMap (𝓞 F) F o = (d : F) * b.traceDual i := fun i => by
    refine int_of_mem ?_
    simpa using h _ ⟨i, rfl⟩
  choose o ho using hi
  have hn : ∀ i, ∃ n : ℤ, b.traceDual.repr f i = n := fun i => by
    obtain ⟨n, hn⟩ := hf (RingOfIntegers.basis F i)
    refine ⟨n, ?_⟩
    rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, ← hn]
    simp [b, integralBasis_apply]
  choose n hn using hn
  refine ⟨∑ i, n i • o i, ?_⟩
  conv_lhs => rw [← b.traceDual.sum_repr f]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hn, map_zsmul, ho, Rat.smul_def, zsmul_eq_mul]
  push_cast
  ring
theorem int_open : IsOpen (intAd F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  have : (intAd F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    ext z; exact mem_intAd.trans AutomorphicRepresentationsGL.mem_integralFiniteAdeles.symm
  rw [this]; exact AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄
theorem int_dvd {q : ℕ} (hq : 0 < q) {n : ℤ} {α : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (hα : α ∈ intAd F) (h : (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * α) :
    (q : ℤ) ∣ n := by
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  have e : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((n : F) / q) = α := by
    refine (nat_unit hq).mul_left_cancel ?_
    rw [← h, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_div_cancel₀ _ hq', map_intCast]
  obtain ⟨o, ho⟩ := int_of_mem (e ▸ hα : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((n : F) / q) ∈ intAd F)
  obtain ⟨k, hk⟩ := rat_int (F := F) (r := (n : ℚ) / q) (by
    have : (((n : ℚ) / q : ℚ) : F) = algebraMap (𝓞 F) F o := by rw [ho]; push_cast; rfl
    rw [this]; exact o.isIntegral_coe)
  refine ⟨k, ?_⟩
  have hq2 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have : (n : ℚ) = q * k := by rw [← hk]; field_simp
  exact_mod_cast this
def CongInv (ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : ℕ) (ρ : ℚ) : Prop := ∃ α ∈ intAd F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν = 1 + q * α
theorem approx {ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (h : ν' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles F) (g₁ g₂ : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ ρ : ℚ,
    (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g₁ ∈ intAd F ∧ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g₂ ∈ intAd F := by
  have hc : ν' ∈ closure (((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F)).range : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := h
  have hU : IsOpen {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | (z - ν') * g₁ ∈ intAd F ∧ (z - ν') * g₂ ∈ intAd F} :=
    (int_open.preimage ((continuous_id.sub continuous_const).mul continuous_const)).inter
      (int_open.preimage ((continuous_id.sub continuous_const).mul continuous_const))
  have h0 : ν' ∈ {z : AutomorphicRepresentationsGL.FiniteAdeles₄ F | (z - ν') * g₁ ∈ intAd F ∧ (z - ν') * g₂ ∈ intAd F} := by
    show (ν' - ν') * g₁ ∈ intAd F ∧ (ν' - ν') * g₂ ∈ intAd F
    rw [sub_self, zero_mul, zero_mul]
    exact ⟨zero_mem _, zero_mem _⟩
  obtain ⟨z, hz, hz2⟩ := mem_closure_iff.1 hc _ hU h0
  obtain ⟨ρ, hρ⟩ := RingHom.mem_range.1 hz2
  refine ⟨ρ, ?_⟩
  have e : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) = z := by rw [← hρ]; simp
  rw [e]; exact hz
theorem cg_of {ν ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} (e : ν' * ν = 1) {q : ℕ} (hq : 0 < q) {ρ : ℚ}
    (h : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * (ν * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹) ∈ intAd F) : CongInv ν q ρ := by
  refine ⟨_, h, ?_⟩
  have hq' : (q : F) ≠ 0 := by exact_mod_cast hq.ne'
  have e2 : (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_inv_cancel₀ hq', map_one]
  calc _ = 1 + (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν - ν' * ν) := by rw [e]; ring
    _ = 1 + ((q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹) * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) * ν - ν' * ν) := by
      rw [e2, one_mul]
    _ = _ := by ring
theorem cg_ne {ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : ℕ} (hq : q.Prime) {ρ : ℚ} (h : CongInv ν q ρ) : ρ ≠ 0 := by
  rintro rfl
  obtain ⟨α, hα, e⟩ := h
  have e2 : ((-1 : ℤ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * α := by
    have : (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 + q * α := by simpa using e
    push_cast
    linear_combination this
  have := int_dvd hq.pos hα e2
  have h1 : q ∣ 1 := by
    have := Int.natCast_dvd_natCast.1 (by simpa using this : (q : ℤ) ∣ ((1 : ℕ) : ℤ))
    exact this
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)
theorem cg_ratio {ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {q : ℕ} (hq : q.Prime) {ρ ρ' : ℚ} (h : CongInv ν q ρ) (h' : CongInv ν q ρ') :
    ∃ (A : ℕ) (B : ℤ), 0 < A ∧ A.Coprime q ∧ (A : ℚ) * ρ' = B * ρ := by
  have hρ := cg_ne hq h
  obtain ⟨α, hα, e⟩ := id h
  obtain ⟨β, hβ, e'⟩ := id h'
  set r : ℚ := ρ' / ρ with hr
  have hrd : (r.den : ℚ) * ρ' = r.num * ρ := by
    have : (r.den : ℚ) * r = r.num := by rw [mul_comm]; exact Rat.mul_den_eq_num r
    rw [← this, hr]; field_simp
  refine ⟨r.den, r.num, r.den_pos, ?_, hrd⟩
  have hF : (r.den : F) * (ρ' : F) = (r.num : F) * (ρ : F) := by exact_mod_cast congrArg (fun t : ℚ => (t : F)) hrd
  have hA : (r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ' : F) = (r.num : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_intCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, ← map_mul, hF]
  have e3 : (((r.num - r.den : ℤ)) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = q * ((r.den : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * β - (r.num : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * α) := by
    push_cast
    have h1 := congrArg (· * ν) hA
    simp only [mul_assoc, e, e'] at h1
    linear_combination -h1
  have hd := int_dvd hq.pos (sub_mem (mul_mem (nat_mem _) hβ) (mul_mem (intCast_mem _ _) hα)) e3
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
  intro hqd
  have hqd' : (q : ℤ) ∣ r.den := Int.natCast_dvd_natCast.2 hqd
  have hqn : (q : ℤ) ∣ r.num := by simpa using dvd_add hd hqd'
  have h2 : q ∣ r.num.natAbs := Int.natCast_dvd.1 hqn
  exact hq.one_lt.ne' (Nat.dvd_one.1 (r.reduced ▸ Nat.dvd_gcd h2 hqd))
theorem chi_close (c : UnitarySimilitudeSetting F) {ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F} {ρ : ℚ} {f : F}
    (h : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f ∈ intAd F) :
    c.χ (ν' * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f) = ((Algebra.trace ℚ F ((ρ : F) * f) : ℚ) : UnitaryShimuraModels.RatModInt) := by
  have e : ν' * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((ρ : F) * f) -
      (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) f := by
    rw [map_mul]; ring
  rw [e, map_sub, c.χ_rat, c.χ_int _ (mem_intAd'.1 h), sub_zero]
theorem ratModInt_coe_eq_zero_iff {t : ℚ} : (t : UnitaryShimuraModels.RatModInt) = 0 ↔ ∃ n : ℤ, t = n := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
  · rintro ⟨n, rfl⟩; exact ⟨n, by simp⟩
theorem star_alg (a : F) : star (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) a) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (star a) := (UnitaryLift.cA F).ext a
theorem herm_alg (y y' : UnitaryLift.EvenUnitaryIndex 2 → F) : star (rationalToAdelicVector₂ y) ⬝ᵥ (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) *ᵥ rationalToAdelicVector₂ y') =
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UniformisedCompactification.hermitianProduct₂ y y') := by
  have e : UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (UnitaryLift.EvenFormMatrix 2 F).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, Matrix.one_apply, apply_ite]
  have e2 : star (rationalToAdelicVector₂ y) = fun i => algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UniformisedCompactification.cmConj F (y i)) := by
    funext i; exact star_alg (y i)
  rw [e, ← rationalVector_mulVec₃, e2, UniformisedCompactification.hermitianProduct₂]
  exact (RingHom.map_dotProduct (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) _ _).symm
theorem herm_nsmul (s : ℕ) (v v' : UnitaryLift.EvenUnitaryIndex 2 → F) : UniformisedCompactification.hermitianProduct₂ (s • v) v' = (s : F) * UniformisedCompactification.hermitianProduct₂ v v' := by
  have : (fun i => UniformisedCompactification.cmConj F ((s • v) i)) = (s : F) • fun i => UniformisedCompactification.cmConj F (v i) := by
    funext i; simp [nsmul_eq_mul]
  rw [UniformisedCompactification.hermitianProduct₂, this, smul_dotProduct, smul_eq_mul, UniformisedCompactification.hermitianProduct₂]
theorem herm_smul (a : 𝓞 F) (v v' : UnitaryLift.EvenUnitaryIndex 2 → F) : UniformisedCompactification.hermitianProduct₂ v (a • v') = (a : F) * UniformisedCompactification.hermitianProduct₂ v v' := by
  have : a • v' = (a : F) • v' := by funext i; simp [Algebra.smul_def]
  rw [UniformisedCompactification.hermitianProduct₂, this, mulVec_smul, dotProduct_smul, smul_eq_mul, UniformisedCompactification.hermitianProduct₂]
theorem herm_add (v v' v'' : UnitaryLift.EvenUnitaryIndex 2 → F) : UniformisedCompactification.hermitianProduct₂ v (v' + v'') = UniformisedCompactification.hermitianProduct₂ v v' + UniformisedCompactification.hermitianProduct₂ v v'' := by
  rw [UniformisedCompactification.hermitianProduct₂, mulVec_add, dotProduct_add]; rfl
theorem herm_zero (v : UnitaryLift.EvenUnitaryIndex 2 → F) : UniformisedCompactification.hermitianProduct₂ v 0 = 0 := by
  rw [UniformisedCompactification.hermitianProduct₂, mulVec_zero, dotProduct_zero]
theorem psi_rat (c : UnitarySimilitudeSetting F) (x : GUa F) (v v' : UnitaryLift.EvenUnitaryIndex 2 → F) :
    c.D.ψ (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ v)) (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ v')) =
      c.χ (((adelicSimilitude (x⁻¹ : GUa F) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * UniformisedCompactification.hermitianProduct₂ v v')) := by
  rw [c.ψ_eq, c.eV.apply_symm_apply, c.eV.apply_symm_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    adelicSimilitude_spec, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_left_comm, herm_alg, map_mul (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))]
end TraceDualHermitianForm
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Filter Topology
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace MiddleDegreeVanishing
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
namespace RationalLatticeApproximation
open AdelicSimilitudeCharacter IntegralAdeleLattice LevelSubgroupConjugation AdelicLatticeRationalPoints TraceDualHermitianForm
theorem o_mem (a : 𝓞 F) : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a : F) ∈ intAd F := mem_intAd'.2 fun v => by
  rw [show (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a : F)) v = ((a : F) : v.adicCompletion F) from rfl,
    IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  exact v.valuation_le_one a
theorem dens (c : UnitarySimilitudeSetting F) (x : GUa F) {y : c.D.V} (hy : y ∈ c.D.Λ) {N : ℕ} (hN : 0 < N) :
    ∃ v ∈ rationalLatticeSubmodule₂ c x, ∃ z ∈ c.D.Λ, y = c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ v) + N • z := by
  set X := (x⁻¹ : GUa F).1.val with hX
  set w : AdVec F := x.1.val *ᵥ c.eV y with hw
  set n' : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F)⁻¹ with hn'
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  have hnn : (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * n' = 1 := by
    rw [hn', ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, mul_inv_cancel₀ hN', map_one]
  have hXw : X *ᵥ w = c.eV y := by rw [hw, mulVec_mulVec, hX, xi_x, one_mulVec]
  have h0 : (0 : AdVec F) ∈ pSet c x := (rationalLatticeSubmodule₂ c x).zero_mem |> fun h => by
    have e : rationalToAdelicVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) = 0 := by funext i; simp [rationalToAdelicVector₂]
    have h' : rationalToAdelicVector₂ (0 : UnitaryLift.EvenUnitaryIndex 2 → F) ∈ pSet c x := h
    rwa [e] at h'
  have hU : IsOpen ((fun u : AdVec F => n' • (u - w)) ⁻¹' pSet c x) :=
    pSet_open.preimage ((continuous_const_smul n').comp (continuous_id.sub continuous_const))
  obtain ⟨v, hv⟩ := rationalVector_denseRange.exists_mem_open hU ⟨w, by simpa using h0⟩
  set p : AdVec F := n' • (rationalToAdelicVector₂ v - w) with hp
  have hpp : inLat c (X *ᵥ p) := hv
  have e1 : rationalToAdelicVector₂ v = w + N • p := by
    have : N • p = rationalToAdelicVector₂ v - w := by
      rw [hp, ← Nat.cast_smul_eq_nsmul (AutomorphicRepresentationsGL.FiniteAdeles₄ F), smul_smul, hnn, one_smul]
    rw [this, add_sub_cancel]
  have e2 : c.eV.symm (X *ᵥ rationalToAdelicVector₂ v) = y + N • c.eV.symm (X *ᵥ p) := by
    rw [e1, mulVec_add, hXw, mulVec_smul, map_add, map_nsmul, c.eV.symm_apply_apply]
  refine ⟨v, ?_, -c.eV.symm (X *ᵥ p), neg_mem hpp, ?_⟩
  · show c.eV.symm (X *ᵥ rationalToAdelicVector₂ v) ∈ c.D.Λ
    rw [e2]
    exact add_mem hy (c.D.Λ.toAddSubmonoid.nsmul_mem hpp N)
  · rw [e2, smul_neg, add_neg_cancel_right]
theorem clear_fin {ι : Type} [DecidableEq ι] (G : Finset ι) (T : ι → F) (q : ℕ)
    (h : ∀ g ∈ G, ∃ (s : ℕ) (o : 𝓞 F), s.Coprime q ∧ (s : F) * T g = algebraMap (𝓞 F) F o) :
    ∃ s₁ : ℕ, s₁.Coprime q ∧ ∀ g ∈ G, ∃ o : 𝓞 F, (s₁ : F) * T g = algebraMap (𝓞 F) F o := by
  induction G using Finset.induction_on with
  | empty => exact ⟨1, Nat.coprime_one_left q, by simp⟩
  | insert a G ha ih =>
    obtain ⟨s', hs', h'⟩ := ih fun g hg => h g (Finset.mem_insert_of_mem hg)
    obtain ⟨s, o, hs, ho⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨s * s', Nat.Coprime.mul_left hs hs', fun g hg => ?_⟩
    rcases Finset.mem_insert.1 hg with rfl | hg
    · exact ⟨s' * o, by rw [map_mul, ← ho]; push_cast; ring⟩
    · obtain ⟨o', ho'⟩ := h' g hg
      exact ⟨s * o', by rw [map_mul, ← ho']; push_cast; ring⟩
theorem clear_lat {L : Submodule (𝓞 F) (UnitaryLift.EvenUnitaryIndex 2 → F)} (hL : L.FG) (cc : F) (v : UnitaryLift.EvenUnitaryIndex 2 → F) {q : ℕ}
    (h : ∀ v' ∈ L, ∃ (s : ℕ) (o : 𝓞 F), s.Coprime q ∧ (s : F) * (cc * UniformisedCompactification.hermitianProduct₂ v v') = algebraMap (𝓞 F) F o) :
    ∃ s₁ : ℕ, s₁.Coprime q ∧ ∀ v' ∈ L, ∃ o : 𝓞 F, (s₁ : F) * (cc * UniformisedCompactification.hermitianProduct₂ v v') = algebraMap (𝓞 F) F o := by
  classical
  obtain ⟨G, hG⟩ := hL
  obtain ⟨s₁, hs, h₁⟩ := clear_fin G (fun g => cc * UniformisedCompactification.hermitianProduct₂ v g) q fun g hg =>
    h g (hG ▸ Submodule.subset_span hg)
  refine ⟨s₁, hs, fun v' hv' => ?_⟩
  rw [← hG] at hv'
  induction hv' using Submodule.span_induction with
  | mem g hg => exact h₁ g hg
  | zero => exact ⟨0, by rw [herm_zero, map_zero]; simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨o, ho⟩ := ha
    obtain ⟨o', ho'⟩ := hb
    exact ⟨o + o', by rw [herm_add, map_add, ← ho, ← ho']; ring⟩
  | smul a b _ hb =>
    obtain ⟨o, ho⟩ := hb
    exact ⟨a * o, by rw [herm_smul, map_mul, ← ho]; show _ = (a : F) * _; ring⟩
theorem fg_lat (c : UnitarySimilitudeSetting F) (x : GUa F) : (rationalLatticeSubmodule₂ c x).FG := by
  have := fg_core c x
  rwa [show Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) = rationalLatticeSubmodule₂ c x from Submodule.span_eq (rationalLatticeSubmodule₂ c x)] at this
theorem xi_ne (c : UnitarySimilitudeSetting F) : c.ξ ≠ 0 := fun h => by
  have := c.ξ_im (Classical.arbitrary _)
  simp [h] at this
theorem uniAt_lat (c : UnitarySimilitudeSetting F) (x : GUa F) {d : ℕ}
    (hD : ∀ f : F, (∀ a : 𝓞 F, ∃ n : ℤ, Algebra.trace ℚ F (f * a) = n) → ∃ o : 𝓞 F, (d : F) * f = algebraMap (𝓞 F) F o)
    {q : ℕ} (hq : q.Prime) (hdq : d.Coprime q) : UniformisedCompactification.UniAt (rationalLatticeSubmodule₂ c x) q := by
  set n := adelicSimilitude (x⁻¹ : GUa F) with hn
  set ν' : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ((n : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hν'
  set ν : AutomorphicRepresentationsGL.FiniteAdeles₄ F := (((n⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hν
  have e : ν' * ν = 1 := by
    have := congrArg Subtype.val n.mul_inv
    exact this
  have hQ : ∀ g : AutomorphicRepresentationsGL.FiniteAdeles₄ F, ∃ ρ : ℚ, CongInv ν q ρ ∧ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * g ∈ intAd F := fun g => by
    obtain ⟨ρ, h1, h2⟩ := approx (n : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 g (ν * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q : F)⁻¹)
    exact ⟨ρ, cg_of e hq.pos h2, h1⟩
  obtain ⟨ρ₀, h₀, -⟩ := hQ 0
  have hρ₀ : (ρ₀ : F) ≠ 0 := by exact_mod_cast cg_ne hq h₀
  refine ⟨(ρ₀ : F) * c.ξ, mul_ne_zero hρ₀ (xi_ne c), fun v => ⟨?_, fun hall => ?_⟩⟩
  · rintro ⟨s, hs, hsv⟩ v' hv'
    set h := UniformisedCompactification.hermitianProduct₂ v v' with hh
    obtain ⟨ρ, hρ, hcl⟩ := hQ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * ((s : F) * h)))
    have hdual : ∀ a : 𝓞 F, ∃ m : ℤ, Algebra.trace ℚ F ((ρ : F) * (c.ξ * ((s : F) * h)) * a) = m := fun a => by
      have hp := (c.D.perf _).1 hsv _ ((rationalLatticeSubmodule₂ c x).smul_mem a hv')
      rw [psi_rat, herm_nsmul, herm_smul, ← hh] at hp
      have e3 : c.ξ * ((s : F) * ((a : F) * h)) = c.ξ * ((s : F) * h) * a := by ring
      have hc2 : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * ((s : F) * ((a : F) * h))) ∈ intAd F := by
        rw [e3, map_mul, ← mul_assoc]
        exact mul_mem hcl (o_mem a)
      rw [← hn, chi_close c hc2, ratModInt_coe_eq_zero_iff, e3, ← mul_assoc] at hp
      exact hp
    obtain ⟨o, ho⟩ := hD _ hdual
    obtain ⟨A, B, hA, hAq, hAB⟩ := cg_ratio hq hρ h₀
    have hABF : (A : F) * (ρ₀ : F) = (B : F) * (ρ : F) := by
      exact_mod_cast congrArg (fun t : ℚ => (t : F)) hAB
    refine ⟨d * s * A, B • o, Nat.Coprime.mul_left (Nat.Coprime.mul_left hdq hs) hAq, ?_⟩
    rw [map_zsmul, zsmul_eq_mul]
    push_cast
    linear_combination ((d : F) * s * c.ξ * h) * hABF + (B : F) * ho
  · obtain ⟨s₁, hs₁, hs⟩ := clear_lat (fg_lat c x) _ v hall
    obtain ⟨ρ, hρ, hcl⟩ := hQ (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ₀ : F)⁻¹)
    obtain ⟨A, B, hA, hAq, hAB⟩ := cg_ratio hq h₀ hρ
    have hABF : (A : F) * (ρ : F) = (B : F) * (ρ₀ : F) := by
      exact_mod_cast congrArg (fun t : ℚ => (t : F)) hAB
    refine ⟨s₁ * A, Nat.Coprime.mul_left hs₁ hAq, ?_⟩
    show c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ ((s₁ * A) • v)) ∈ c.D.Λ
    refine (c.D.perf _).2 fun y' hy' => ?_
    obtain ⟨N, hN, hNy⟩ := c.D.tors (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ ((s₁ * A) • v)))
    obtain ⟨v', hv', z, hz, rfl⟩ := dens c x hy' hN
    have h2 := (c.D.perf _).1 hNy z hz
    rw [map_nsmul, AddMonoidHom.nsmul_apply] at h2
    rw [map_add, map_nsmul, h2, add_zero, psi_rat, herm_nsmul, ← hn]
    obtain ⟨o, ho⟩ := hs v' hv'
    set h := UniformisedCompactification.hermitianProduct₂ v v' with hh
    have hf : c.ξ * (((s₁ * A : ℕ) : F) * h) = (ρ₀ : F)⁻¹ * algebraMap (𝓞 F) F (A • o) := by
      rw [nsmul_eq_mul, map_mul, map_natCast, ← ho]
      push_cast
      field_simp
    have hc2 : (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (ρ : F) - ν') * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c.ξ * (((s₁ * A : ℕ) : F) * h)) ∈ intAd F := by
      rw [hf, map_mul, ← mul_assoc]
      exact mul_mem hcl (o_mem _)
    rw [chi_close c hc2, ratModInt_coe_eq_zero_iff]
    obtain ⟨m, hm⟩ := tr_int (B • o)
    refine ⟨m, ?_⟩
    rw [← hm]
    congr 1
    show _ = algebraMap (𝓞 F) F (B • o)
    rw [map_zsmul, zsmul_eq_mul, ← ho]
    push_cast
    linear_combination ((s₁ : F) * c.ξ * h) * hABF
end RationalLatticeApproximation
theorem SG.rationalLatticeProperties_holds : MiddleDegreeVanishing.SG.RationalLatticeProperties₂ := by
  intro F _ _ _ c
  obtain ⟨d, hd, hD⟩ := TraceDualHermitianForm.dual_clear F
  refine ⟨d + 1, fun x => ⟨AdelicLatticeRationalPoints.rationalLatticeSubmodule₂ c x, rfl, RationalLatticeApproximation.fg_lat c x, ?_, fun q hq hle => ?_, fun y hy N hN => ?_⟩⟩
  · have := AdelicLatticeRationalPoints.span_core c x
    rwa [show Submodule.span (𝓞 F) (rationalAdelicLatticeSet c x) = AdelicLatticeRationalPoints.rationalLatticeSubmodule₂ c x from Submodule.span_eq (AdelicLatticeRationalPoints.rationalLatticeSubmodule₂ c x)] at this
  · refine RationalLatticeApproximation.uniAt_lat c x hD hq ?_
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
    exact fun h => absurd (Nat.le_of_dvd hd h) (by omega)
  · exact RationalLatticeApproximation.dens c x hy hN
end MiddleDegreeVanishing
end
end
section
theorem MiddleDegreeVanishing.SG.lattice_level_holds : MiddleDegreeVanishing.SG.LatLev := MiddleDegreeVanishing.SG.latLev_of MiddleDegreeVanishing.SG.rationalLatticeProperties_holds MiddleDegreeVanishing.SG.boundedElementLevelPropertiesLattice_holds
end
section

noncomputable section
namespace MiddleDegreeVanishing
namespace CoverUniformization
open MiddleDegreeVanishing.SG.Done

theorem uniIff : UnIff := unIff' UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un
theorem uniSurj : UniformisationSurjective₄ := unSurj UnitarySimilitudeShimura.un
theorem uniEx : UniformisationExists₃ := uniformisationExists_of_landherr landherr_rank_four UnitarySimilitudeShimura.un0 UnitarySimilitudeShimura.un entry
theorem uniHol : UniformisationHolomorphicLifts :=
  unHol _root_.UnitaryShimuraModels.Done.per object_baseChange_holds₂ uniEx uniSurj uniIff entry levelStructureCalculus_holds₃ presOf presCmp

theorem unitary_model_smooth : SmU :=
  shimura_smooth_of_orbitDense_of_invarianceOfDomain ⟨shEx, heckeMapEtale_of MiddleDegreeVanishing.SG.main_heckeMapsOverField, levelStructureCalculus_holds₃, entry, relCalc, uniEx, uniSurj, uniIff, uniHol⟩
    orbDense UniformisedCohomology.invDom

theorem phiIn_of (wd : PullbackValueWellDefined) (ne : PhiNe) (hl : PhiHol) : PhiIn :=
  phiIn wd ne phiInvM (phiChgM wd ne) hl (UniformisedCompactification.phiHb_of wd)

theorem coverUniformisation_of_phiIn₂ (ph : PhiIn) : CoverUniformisation₂ := uniformisation_on_component_of_inputs uniIff uniSurj uniEx entry levelStructureCalculus_holds₃ componentGroup_arithmetic_of_level ph

theorem adaptU_of (ph : PhiIn) : AdaptU :=
  UniformisedCompactification.adaptU uniIff uniSurj entry levelStructureCalculus_holds₃ (coverUniformisation_of_phiIn₂ ph)

end CoverUniformization
end MiddleDegreeVanishing

namespace MiddleDegreeVanishing.SG
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS

theorem weakLefschetzData_of_homSpread_of_phiIn (hHS : HomSpread) (hPh : MiddleDegreeVanishing.PhiIn) (hFR : MiddleDegreeVanishing.FinRed) : WeakLefschetzDataAtPrincipalLevels :=
  have h := main_hasse
  weakLefschetzData_of_correspondence_of_hasse UniformisedCompactification.mainAbs UniformisedCompactification.siegAll MiddleDegreeVanishing.CoverUniformization.unitary_model_smooth
    (MiddleDegreeVanishing.double_coset_uniformisation_of_inputs MiddleDegreeVanishing.CoverUniformization.uniIff MiddleDegreeVanishing.CoverUniformization.uniSurj MiddleDegreeVanishing.CoverUniformization.uniEx MiddleDegreeVanishing.componentGroup_arithmetic_of_level hPh hFR)
    (main_corEx_open hHS) (MiddleDegreeVanishing.CoverUniformization.adaptU_of hPh) forgetfulMap_etale_holds lattice_level_holds
    h.2.2.2.1 h.2.1 h.2.2.1 shField_holds

theorem weakLefschetzData_of_homSpread_of_period_map (hHS : HomSpread) (hWD : MiddleDegreeVanishing.PullbackValueWellDefined) (hNe : MiddleDegreeVanishing.PhiNe) (hHol : MiddleDegreeVanishing.PhiHol)
    (hFR : MiddleDegreeVanishing.FinRed) : WeakLefschetzDataAtPrincipalLevels :=
  weakLefschetzData_of_homSpread_of_phiIn hHS (MiddleDegreeVanishing.CoverUniformization.phiIn_of hWD hNe hHol) hFR

end MiddleDegreeVanishing.SG

end
end
section
noncomputable section
namespace MiddleDegreeVanishing.SG
theorem mod_heckeR : HeckeR := main_heckeR_open homSpread_holds₂
theorem mod_corEx : CorEx := main_corEx_open homSpread_holds₂
theorem weakLefschetzData_of_period_properties (hWD : MiddleDegreeVanishing.PullbackValueWellDefined) (hNe : MiddleDegreeVanishing.PhiNe) (hHol : MiddleDegreeVanishing.PhiHol) (hFR : MiddleDegreeVanishing.FinRed) : WeakLefschetzDataAtPrincipalLevels :=
  weakLefschetzData_of_homSpread_of_period_map homSpread_holds₂ hWD hNe hHol hFR
end MiddleDegreeVanishing.SG
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace UniformizationFromData
open UnIff (thetaX exists_sub_mem_lattice_of_isOpen)
theorem fg_fill {M : Type} [AddCommGroup M] (Γ L : AddSubgroup M) (hf : Γ.toIntSubmodule.FG)
    (h : ∀ n : ℕ, 0 < n → ∀ z ∈ Γ, ∃ l ∈ L, ∃ γ ∈ Γ, z = l + n • γ) : Γ ≤ L := by
  let B : Submodule ℤ Γ.toIntSubmodule := (L.toIntSubmodule).comap Γ.toIntSubmodule.subtype
  have : Module.Finite ℤ Γ.toIntSubmodule := Module.Finite.iff_fg.2 hf
  have div : ∀ n : ℕ, 0 < n → ∀ q : Γ.toIntSubmodule ⧸ B, ∃ q', q = n • q' := fun n hn q => by
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨l, hl, γ, hγ, e⟩ := h n hn z hz
    refine ⟨Submodule.Quotient.mk ⟨γ, hγ⟩, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
    show z - n • γ ∈ L
    rw [e, add_sub_cancel_right]; exact hl
  obtain ⟨r, hr, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {(2 : ℤ)})
    (⊤ : Submodule ℤ (Γ.toIntSubmodule ⧸ B)) Module.Finite.fg_top (fun q _ => by
      obtain ⟨q', e⟩ := div 2 two_pos q
      rw [e, show (2 : ℕ) • q' = (2 : ℤ) • q' from (two_nsmul _).trans (two_zsmul _).symm]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) trivial)
  have hne : r ≠ 0 := fun e => by
    rw [e, zero_sub, neg_mem_iff, Ideal.mem_span_singleton] at hr
    omega
  have hq : ∀ q : Γ.toIntSubmodule ⧸ B, q = 0 := fun q => by
    obtain ⟨q', e⟩ := div r.natAbs (Int.natAbs_pos.2 hne) q
    have h1 : r • q' = 0 := hr0 q' trivial
    rw [e]
    rcases Int.natAbs_eq r with h2 | h2
    · rw [h2] at h1; simpa using h1
    · rw [h2, neg_smul, neg_eq_zero] at h1; simpa using h1
  intro z hz
  have := hq (Submodule.Quotient.mk ⟨z, hz⟩)
  rw [Submodule.Quotient.mk_eq_zero] at this
  exact this
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitarySimilitudeSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
def jH (D : PhiDat c ε o a y Z x) : (UnitaryLift.EvenUnitaryIndex 2 → F) →+ (Fin c.D.g → ℂ) :=
  AddMonoidHom.mk' (fun z => D.jR (archimedeanEmbeddingVector₂ z)) fun u v => by
    rw [← map_add]; congr 1; funext w j; simp [archimedeanEmbeddingVector₂]
theorem eta_pt (D : PhiDat c ε o a y Z x) (z : UnitaryLift.EvenUnitaryIndex 2 → F) :
    D.p.μ.η (thetaX c x z) = _root_.UnitaryShimuraModels.Un.pt D.hun (jH D z) :=
  Subtype.ext (by rw [_root_.UnitaryShimuraModels.Un.pt_val]; exact D.hη z)
theorem jH_mem_lattice_iff (D : PhiDat c ε o a y Z x) (z : UnitaryLift.EvenUnitaryIndex 2 → F) : jH D z ∈ D.Γ ↔ thetaX c x z ∈ c.D.Λ := by
  rw [← _root_.UnitaryShimuraModels.Un.pt_zero D.hun, ← eta_pt, D.p.μ.ker]
theorem exists_jH_eq_of_mem (D : PhiDat c ε o a y Z x) {z : Fin c.D.g → ℂ} (hz : z ∈ D.Γ) : ∃ u, jH D u = z := by
  obtain ⟨b₀, hb⟩ := D.hun.lat
  have hfg : D.Γ.toAddSubgroup.toIntSubmodule.FG := by
    show D.Γ.FG
    rw [hb]; exact Submodule.fg_span (Set.finite_range _)
  have key := fg_fill D.Γ.toAddSubgroup ((jH D).range ⊓ D.Γ.toAddSubgroup) hfg fun n hn z hz => by
    have hp := _root_.UnitaryShimuraModels.Un.pt_tors D.hun hn hz
    obtain ⟨u, hu⟩ := D.p.μ.surj _ n hn hp
    obtain ⟨v, hv⟩ := exists_sub_mem_lattice_of_isOpen c x c.Λ_open u
    have e1 : D.p.μ.η u = D.p.μ.η (thetaX c x v) := by
      rw [← sub_eq_zero, ← map_sub]; exact (D.p.μ.ker _).2 hv
    rw [hu, eta_pt, _root_.UnitaryShimuraModels.Un.pt_eq_iff] at e1
    have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have e2 : z = jH D (n • v) + n • ((n : ℂ)⁻¹ • z - jH D v) := by
      rw [map_nsmul, smul_sub, add_sub_cancel, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ hnz, one_smul]
    refine ⟨jH D (n • v), ⟨⟨_, rfl⟩, ?_⟩, _, e1, e2⟩
    have : jH D (n • v) = z - n • ((n : ℂ)⁻¹ • z - jH D v) := eq_sub_of_add_eq e2.symm
    rw [this]
    exact D.Γ.sub_mem hz (D.Γ.toAddSubgroup.nsmul_mem e1 n)
  obtain ⟨⟨u, hu⟩, -⟩ := key hz
  exact ⟨u, hu⟩
theorem uniformised_of_phiDat (D : PhiDat c ε o a y Z x) : IsUniformisedBy₄ c D.p Z x :=
  ⟨D.Γ, D.e, D.jR, D.hun, D.hJ, fun z => jH_mem_lattice_iff D z, fun z hz => exists_jH_eq_of_mem D hz, D.hη⟩
end UniformizationFromData
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open scoped TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
namespace FrameDataUniqueness
open _root_.UnitaryShimuraModels.AbS (Hom)
open UniformizationFromData (jH exists_jH_eq_of_mem eta_pt uniformised_of_phiDat)
open UnIff (thetaX)
abbrev epA : (_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)) := ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩
theorem eps_inj {V : Type} [AddCommGroup V] [Module ℂ V] {u u' : V} (h : epA ⊗ₜ[ℂ] u = epA ⊗ₜ[ℂ] u') : u = u' := by
  let φ : (_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)) →ₗ[ℂ] ℂ :=
    (TrivSqZeroExt.sndHom ℂ ℂ) ∘ₗ ((_root_.UnitaryShimuraModels.dualNumberIdeal : Ideal (DualNumber ℂ)).subtype.restrictScalars ℂ)
  let K := TensorProduct.lift ((LinearMap.lsmul ℂ V).comp φ)
  have hK : ∀ w : V, K (epA ⊗ₜ[ℂ] w) = w := fun w => by
    simp [K, φ, epA]
  rw [← hK u, h, hK]
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
variable {c : UnitarySimilitudeSetting F} {ε : Fin c.D.g ≃ InfinitePlace F × UnitaryLift.EvenUnitaryIndex 2} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R]
  {s₀ : 𝓞 c.k →+* R} {S : MiddleDegreeVanishing.SG.Sh i s₀} {ω : _root_.UnitaryShimuraModels.Coc S.X} {o : MiddleDegreeVanishing.SG.HodgeBundleLieFrames₂ S ω} {a : ω.I} {y : Sp ℂ ⟶ S.X}
  {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
theorem chi_eq (D D' : PhiDat c ε o a y Z x) : D.χ = D'.χ := by
  have h : specMapOfRingHom₂ D.χ ≫ (ω.aff a).fromSpec = specMapOfRingHom₂ D'.χ ≫ (ω.aff a).fromSpec := D.hy.symm.trans D'.hy
  rw [cancel_mono] at h
  exact (CommRingCat.hom_ext_iff.1 (Spec.map_injective h) : _)
theorem tan_chase {C : Type*} [Category C] {W P P' A A' B : C} (u : W ⟶ P) (u' u'' : W ⟶ P') (m : P ⟶ P') (t : P ⟶ A)
    (t' : P' ⟶ A') (g : A ⟶ B) (g' : A' ⟶ B) (ev : W ⟶ A) (ev' : W ⟶ A') (τ : W ⟶ B) (rig : m ≫ t' ≫ g' = t ≫ g)
    (h1 : u ≫ t = ev) (h2 : u ≫ m = u') (h4 : u'' ≫ t' = ev') (t1 : ev ≫ g = τ) (t2 : ev' ≫ g' = τ) :
    (u' ≫ t') ≫ g' = (u'' ≫ t') ≫ g' := by
  calc (u' ≫ t') ≫ g' = u ≫ m ≫ t' ≫ g' := by rw [← h2]; simp
    _ = ev ≫ g := by rw [rig, ← h1]; simp
    _ = (u'' ≫ t') ≫ g' := by rw [t1, h4, t2]
theorem tan_chase₂ {C : Type*} [Category C] {W P A B : C} {a b : W ⟶ P} (m : P ⟶ A) (f : A ⟶ B) (f₀ : P ⟶ B)
    (e : m ≫ f = f₀) (hab : a ≫ f₀ = b ≫ f₀) : (a ≫ m) ≫ f = (b ≫ m) ≫ f := by
  rw [Category.assoc, Category.assoc, e, hab]
theorem frame_eq (D D' : PhiDat c ε o a y Z x) (θ : Hom D.p.X D'.p.X) (Dθ : D.d.V →ₗ[ℂ] D'.d.V)
    (hD : _root_.UnitaryShimuraModels.AbS.Lie.IsDifferentialOf D.d D'.d θ Dθ) (hi : IsIso (Hom.m D'.t))
    (rig : Hom.m θ ≫ Hom.m D'.t ≫ D'.g = Hom.m D.t ≫ D.g) (r : Fin c.D.g) : Dθ (D.bs' r) = D'.bs' r := by
  have hχ := chi_eq D D'
  have hbc' : (o.u a).IsNaiveObjectBaseChange₃ D.χ D'.v D'.g := by rw [hχ]; exact D'.hbc
  have htan' : _root_.UnitaryShimuraModels.IsTangentBaseChange D.χ (o.d a) D'.e₁ D'.g (o.f a) D'.bs := by rw [hχ]; exact D'.htan
  have h1 := congrArg Subtype.val (D.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D.bs' r))
  have h2 := congrArg Subtype.val (hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D.bs' r))
  have h3 := congrArg Subtype.val (D'.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (Dθ (D.bs' r)))
  have h4 := congrArg Subtype.val (D'.hD (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA (D'.bs' r))
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val, D.hb] at h1
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val] at h2 h3
  rw [_root_.UnitaryShimuraModels.AbS.Hom.app_val, D'.hb] at h4
  have t1 := D.htan (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA r
  have t2 := htan' (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self epA r
  have keyP := hbc'.1.pb.hom_ext
    (tan_chase _ _ _ _ _ _ _ _ _ _ _ rig h1 h2 h4 t1 t2)
    (tan_chase₂ (Hom.m D'.t) D'.v.X.f D'.p.X.f (_root_.UnitaryShimuraModels.AbS.Hom.over D'.t)
      ((D'.d.τ (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self (epA ⊗ₜ Dθ (D.bs' r))).2.trans
        (D'.d.τ (DualNumber ℂ) _root_.UnitaryShimuraModels.dualNumberIdeal _root_.UnitaryShimuraModels.dualNumberIdeal_mul_self (epA ⊗ₜ D'.bs' r)).2.symm))
  exact eps_inj (D'.d.inj _ _ _ (Subtype.ext ((cancel_mono _).1 keyP)))
theorem dat_eq (ui : UnIff) (rc : MiddleDegreeVanishing.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (hZ : UniformisedCompactification.IsNeg Z)
    (D D' : PhiDat c ε o a y Z x) : D.val = D'.val := by
  have hr : MiddleDegreeVanishing.SG.Rel (1 : c.D.G) D.p D'.p :=
    RelOfUniformization.rel_of_uniformised_translate ui c 1 hZ (uniformised_of_phiDat D) (by rw [map_one, mul_one]; exact uniformised_of_phiDat D')
  obtain ⟨θ, hθ, hη⟩ := (rc _ c.D ℂ c.sC).2.2.2.1 D.p D'.p hr
  have hbc' : (o.u a).IsNaiveObjectBaseChange₃ D.χ D'.v D'.g := by rw [chi_eq D D']; exact D'.hbc
  have rig := UniformizationRigidity.rig_eq D.hbc hbc' D.hlv D'.hlv hθ hη
  obtain ⟨Dθ, hDθ, -⟩ := _root_.UnitaryShimuraModels.lieD_holds ℂ _ _ D.p.X D'.p.X D.d D'.d θ
  have hfr := frame_eq D D' θ Dθ hDθ D'.hlv.1 rig
  have hind := _root_.UnitaryShimuraModels.Un.ind_of D.hun D'.hun un0 D.hℓ D'.hℓ hDθ
  obtain ⟨T, hT⟩ : ∃ T, T = D'.ℓ.toLinearMap ∘ₗ Dθ ∘ₗ D.ℓ.symm.toLinearMap := ⟨_, rfl⟩
  rw [← hT] at hind
  have hj : ∀ u, T (jH D u) = jH D' u := fun u => by
    have hmem : ∀ u, (T.toAddMonoidHom.comp (jH D) - jH D') u ∈ D'.Γ := fun u => by
      refine (_root_.UnitaryShimuraModels.Un.pt_eq_iff D'.hun).1 ?_
      show _root_.UnitaryShimuraModels.Un.pt D'.hun (T (jH D u)) = _
      rw [← hind (jH D u), ← eta_pt, hη, eta_pt]
    exact sub_eq_zero.1 (_root_.UnitaryShimuraModels.Un.add_zero D'.hun.lat _ hmem u)
  have hjR : ∀ z, T z = D'.jR (D.jR.symm z) := fun z => by
    have e : T.restrictScalars ℝ = D'.jR.toLinearMap ∘ₗ D.jR.symm.toLinearMap :=
      _root_.UnitaryShimuraModels.Un.lat_ext D.hun.lat fun z hz => by
        obtain ⟨u, rfl⟩ := exists_jH_eq_of_mem D hz
        show T (jH D u) = D'.jR (D.jR.symm (D.jR (archimedeanEmbeddingVector₂ u)))
        rw [hj, LinearEquiv.symm_apply_apply]
        rfl
    exact LinearMap.congr_fun e z
  have hrow : ∀ r, D.jR.symm (D.ℓ (D.bs' r)) = D'.jR.symm (D'.ℓ (D'.bs' r)) := fun r => by
    have e := hjR (D.ℓ (D.bs' r))
    rw [hT] at e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at e
    rw [← hfr r, e, LinearEquiv.symm_apply_apply]
  unfold PhiDat.val
  simp only [hrow]
end FrameDataUniqueness
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry Complex
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
theorem pullbackValueWellDefined_of_uniformisation (ui : UnIff) (rc : MiddleDegreeVanishing.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : PullbackValueWellDefined := by
  intro F _ _ _ u a j Z hZ
  by_cases h : Nonempty (PhiDat u.c u.ε u.o a (u.pt j Z) Z (u.x j))
  · obtain ⟨D⟩ := h
    exact ⟨D.val, phiAt_iff.2 fun D' => FrameDataUniqueness.dat_eq ui rc un0 hZ D D'⟩
  · exact ⟨0, phiAt_iff.2 fun D' => (h ⟨D'⟩).elim⟩
namespace FrameDataExistence
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem dat_ex (rc : MiddleDegreeVanishing.SG.RelCalc) (en : MiddleDegreeVanishing.SG.Entry) (u : UniformisationData₄ F) (a : u.ω.I) (j : u.J) {Z : UniformisedCompactification.Frame₃ F}
    (hZ : UniformisedCompactification.IsNeg Z) (hc : ⊤ ≤ (u.pt j Z) ⁻¹ᵁ u.ω.U a) :
    ∃ D : PhiDat u.c u.ε u.o a (u.pt j Z) Z (u.x j), LinearIndependent ℂ D.bs' := by
  obtain ⟨hf, q, o', hl', hu, hc'⟩ := (u.spec j Z hZ).2
  obtain ⟨o, hl⟩ := en _ u.c.D ℂ u.c.sC u.i q
  have hk := u.hk.2 ℂ (algebraMap u.R ℂ)
  rw [u.comp] at hk
  have hy : u.pt j Z ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o := by
    have := hk q q o' o (u.π j Z ≫ u.b') u.injC ((rc _ u.c.D ℂ u.c.sC).1 q) hl' hl hc'
    simpa only [Category.assoc] using this
  have hyf : u.pt j Z ≫ u.S.f = specMapOfRingHom₂ (algebraMap u.R ℂ) := by
    show u.π j Z ≫ u.b' ≫ u.p ≫ u.S.f = _
    rw [u.hk.1, ← Category.assoc]; exact hf
  obtain ⟨χ, v, e₁, g, bs, t, Γ, e, jR, d, ℓ, Dt, h1, -, h2, h3, h4, hU, hJ, -, -, hη, h5, h6⟩ :=
    UniformisedCompactification.phiData F u.c u.i u.R u.s₀ (algebraMap u.R ℂ) u.S u.ω u.o a (u.pt j Z) Z (u.x j) q o hc hyf hl hu hy
  exact ⟨⟨χ, v, e₁, g, bs, q, t, Γ, e, jR, d, ℓ, Dt.toLinearMap, fun r => Dt.symm (bs r), h1, h2, h3, h4, hU, hJ, hη, h5,
    h6, fun r => by simp⟩, bs.linearIndependent.map' Dt.symm.toLinearMap (LinearEquiv.ker _)⟩
end FrameDataExistence
theorem phiNe (ui : UnIff) (rc : MiddleDegreeVanishing.SG.RelCalc) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) (en : MiddleDegreeVanishing.SG.Entry) : PhiNe := by
  intro F _ _ _ u a j Z hZ hc
  obtain ⟨D, hD⟩ := FrameDataExistence.dat_ex rc en u a j hZ hc
  have e := phiAt_iff.1 (PhiValueChangeOfFrame.phiAtValue_spec (pullbackValueWellDefined_of_uniformisation ui rc un0 F u a j Z hZ)) D
  show phiAtValue u.c u.ε u.o a (u.pt j Z) Z (u.x j) ≠ 0
  rw [e]
  exact CoframeInjectivity.val_ne hZ D hD
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
open MiddleDegreeVanishing.SG.Done
theorem pullbackValueWellDefined_holds : PullbackValueWellDefined := pullbackValueWellDefined_of_uniformisation uniformisationRelationIff_holds₂ relCalc UnitarySimilitudeShimura.un0
theorem phiNe_holds : PhiNe := phiNe uniformisationRelationIff_holds₂ relCalc UnitarySimilitudeShimura.un0 entry
theorem coverUniformisation_of_phiHol (ph : PhiHol) : CoverUniformisation₂ :=
  uniformisation_on_component_of_inputs uniformisationRelationIff_holds₂ uniformisationSurjective_holds₄ uniformisationExists_holds₄ entry levelStructureCalculus_holds₃ (fun F _ _ _ c i x hU hn => componentGroup_arithmetic_of_level F c i x hU hn)
    (phiIn pullbackValueWellDefined_holds phiNe_holds phiInvM (phiChgM pullbackValueWellDefined_holds phiNe_holds) ph (UniformisedCompactification.phiHb_of pullbackValueWellDefined_holds))
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace DiagonalUnitaryReduction
open AdelicSymplecticBasics (Pl toV)
open ModularityOverCMFields.PGLTwoReductionCM (Bd)
variable {F : Type} [Field F] [NumberField F]

theorem den_set (K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hK : IsCompact K) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ y ∈ K, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) * y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  classical
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hK
  have hB : ∀ v : Pl F, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖AutomorphicRepresentationsGL.ev v y‖ ≤ B := fun v => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.ev_cont v).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  choose B hB0 hBK using hB
  choose d hd0 hd using fun v : Pl F => SymplecticTransfer.exists_small v (B v)
  refine ⟨∏ v ∈ T, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun y hy => AutomorphicRepresentationsGL.mem_integralFiniteAdeles.2 fun v => ?_⟩
  have hNle : ∀ u, ‖toV u ((∏ v ∈ T, d v : 𝓞 F) : F)‖ ≤ 1 := fun u => SymplecticTransfer.norm_toCompletion_integer_le_one _
  rw [map_mul, AutomorphicRepresentationsGL.ev_alg, norm_mul]
  by_cases hv : v ∈ T
  · have e : ((∏ u ∈ T, d u : 𝓞 F) : F) = (d v : F) * ((∏ u ∈ T.erase v, d u : 𝓞 F) : F) := by
      rw [← Finset.mul_prod_erase T d hv]; push_cast; rfl
    rw [e, map_mul, norm_mul]
    have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (∏ u ∈ T.erase v, d u)
    have h2 := hBK v _ hy
    have h3 := hd v
    calc ‖toV v (d v : F)‖ * ‖toV v ((∏ u ∈ T.erase v, d u : 𝓞 F) : F)‖ * ‖AutomorphicRepresentationsGL.ev v y‖
        ≤ ‖toV v (d v : F)‖ * 1 * B v := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact h3
  · exact mul_le_one₀ (hNle v) (norm_nonneg _) (hT hy v hv)

theorem exists_bounded_denominators_of_isCompact {ι : Type} [Fintype ι] [DecidableEq ι] (C : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) (hC : IsCompact C) :
    ∃ d : F, d ≠ 0 ∧ C ⊆ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F ι d := by
  let K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⋃ p : ι × ι, ((fun g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val p.1 p.2) '' C ∪
    (fun g : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (g⁻¹).val p.1 p.2) '' C)
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (hC.image ((Units.continuous_val (M := Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2)).union
      (hC.image ((Units.continuous_coe_inv (M := Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2))
  obtain ⟨N, hN0, hN⟩ := den_set K hK
  refine ⟨(N : F), by simpa using hN0, fun g hg => ⟨fun i j => hN _ ?_, fun i j => hN _ ?_⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inl ⟨_, hg, rfl⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inr ⟨_, hg, rfl⟩⟩

theorem den_nat (x y : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ M : ℕ, M ≠ 0 ∧ (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F ∧ (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  obtain ⟨N, hN0, hN⟩ := den_set ({x, y} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (Set.toFinite _).isCompact
  have hI : (Ideal.span {N} : Ideal (𝓞 F)) ≠ ⊥ := by simpa using hN0
  have hM0 : Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {N} : Ideal (𝓞 F)))
  have key : ∀ t ∈ ({x, y} : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)),
      ((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := fun t ht => by
    have e : ((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) =
        algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (z : F) * algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (N : F) := by
      have e1 : (((Ideal.absNorm (Ideal.span {N} : Ideal (𝓞 F)) : ℕ) : 𝓞 F) : F) = (z : F) * (N : F) := by
        rw [hz, mul_comm]; rfl
      rw [← map_mul, ← e1]; simp
    rw [e, mul_assoc]
    exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).mul_mem (ModularityOverCMFields.PGLTwoReductionCM.alg_O z) (hN t ht)
  exact ⟨_, hM0, key x (by simp), key y (by simp)⟩

theorem gcd_step {A : Type} [CommRing A] (O : Subring A) {a b w : A} {M : ℕ} {n : ℤ} (hM : M ≠ 0)
    (hb : b ∈ O) (hw : w ∈ O) (hab : a * b = (M : A) ^ 2) (hn : (n : A) = a + (M : A) ^ 3 * w) :
    ∃ q : ℕ, q ≠ 0 ∧ ∃ x ∈ O, ∃ y ∈ O, a = (q : A) * x ∧ (q : A) = a * y := by
  set m : ℤ := (M : ℤ) ^ 3 with hm
  have hm0 : m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hM)
  have hmA : (m : A) = (M : A) ^ 3 := by simp [hm]
  set q := Int.gcd n m with hq
  have hq0 : q ≠ 0 := fun h => hm0 (Int.gcd_eq_zero_iff.1 h).2
  obtain ⟨n', hn'⟩ := Int.gcd_dvd_left n m
  obtain ⟨m', hm'⟩ := Int.gcd_dvd_right n m
  have hbez : ((q : ℤ) : A) = (n : A) * (Int.gcdA n m : A) + (m : A) * (Int.gcdB n m : A) := by
    rw [hq, Int.gcd_eq_gcd_ab]; push_cast; rfl
  have hnA : (n : A) = (q : A) * (n' : A) := by
    conv_lhs => rw [hn']
    push_cast [← hq]; rfl
  have hmA' : (M : A) ^ 3 = (q : A) * (m' : A) := by
    rw [← hmA]; conv_lhs => rw [hm']
    push_cast [← hq]; rfl
  refine ⟨q, hq0, (n' : A) - (m' : A) * w, O.sub_mem (intCast_mem O n') (O.mul_mem (intCast_mem O m') hw),
    (Int.gcdA n m : A) + ((M : A) * b) * ((Int.gcdB n m : A) + w * (Int.gcdA n m : A)),
    O.add_mem (intCast_mem O _) (O.mul_mem (O.mul_mem (natCast_mem O M) hb)
      (O.add_mem (intCast_mem O _) (O.mul_mem hw (intCast_mem O _)))), ?_, ?_⟩
  · have : a = (n : A) - (M : A) ^ 3 * w := by rw [hn]; ring
    rw [this, hnA, hmA']; ring
  · have e : ((q : ℤ) : A) = (q : A) := by push_cast; rfl
    rw [← e, hbez, hn, hmA]
    have : (M : A) ^ 3 = a * b * M := by rw [hab]; ring
    rw [this]; ring

theorem rat_int {F : Type} [Field F] [NumberField F] (t : ℚ) (h : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) :
    ∃ n : ℤ, (n : ℚ) = t := by
  obtain ⟨a, ha⟩ : ∃ a : 𝓞 F, (a : F) = (t : F) := LocalHarmonicAnalysis.Red.int_of fun v => by
    have := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.1 h v
    rwa [AutomorphicRepresentationsGL.ev_alg] at this
  have hi : IsIntegral ℤ (algebraMap ℚ F t) := by
    have : algebraMap ℚ F t = (t : F) := by simp
    rw [this, ← ha]; exact a.2
  have hi' : IsIntegral ℤ t := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ F).injective).1 hi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  exact ⟨n, by simpa using hn⟩

variable [IsCMField F]

theorem sim_dec (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : ∃ (c : ℚ) (hc : 0 < c) (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ), ν = MiddleDegreeVanishing.AdelicSimilitudeCharacter.qUnit c hc.ne' * e ∧
    ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F ∧ (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := by
  set r : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hr
  set ri : AutomorphicRepresentationsGL.FiniteAdeles₄ F := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) with hri
  have hrri : r * ri = 1 := by
    exact congrArg Subtype.val (Units.mul_inv ν)
  obtain ⟨M, hM0, hMr, hMi⟩ := den_nat r ri
  have hMF : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 = ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r) * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ri) := by
    rw [show (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ri) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * (r * ri) by ring, hrri, mul_one]
  have hMu : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_pow, ← map_mul, inv_mul_cancel₀ (by simpa using hM0), map_one]
  let O : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := {y | algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (y - r) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F}
  have hO : IsOpen O := AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  have hrO : r ∈ O := by simp [O, zero_mem]
  obtain ⟨y, hyO, ⟨t, rfl⟩⟩ := mem_closure_iff.1 (ν : UnitarySimilitudeShimura.RationalFiniteAdeles F).2 O hO hrO
  have et : ((algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).comp (algebraMap ℚ F)) t = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) := by simp
  rw [et] at hyO
  set w : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F) ^ 2)⁻¹ * (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) - r) with hw
  have hwO : w ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F := hyO
  have htr : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) = r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * w := by
    have : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2 * w = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (t : F) - r := by
      rw [hw, ← mul_assoc, mul_comm ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 2), hMu, one_mul]
    rw [this]; ring
  have hMt : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (((M : ℚ) * t : ℚ) : F) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 3 * w := by
    have : (((M : ℚ) * t : ℚ) : F) = (M : F) * (t : F) := by push_cast; rfl
    rw [this, map_mul, htr, map_natCast]; ring
  obtain ⟨n, hn⟩ := rat_int (F := F) ((M : ℚ) * t) (by
    rw [hMt]
    exact (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).add_mem hMr ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).mul_mem ((AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F).pow_mem (natCast_mem _ M) 3) hwO))
  have hnA : (n : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r + (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ^ 3 * w := by
    rw [← hMt, ← hn]; simp
  obtain ⟨q, hq0, x, hx, y, hy, hax, hqy⟩ := gcd_step (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) hM0 hMi hwO hMF.symm hnA
  have hqQ : (0 : ℚ) < (q : ℚ) / (M : ℚ) := div_pos (by exact_mod_cast Nat.pos_of_ne_zero hq0)
    (by exact_mod_cast Nat.pos_of_ne_zero hM0)
  set c : ℚ := (q : ℚ) / (M : ℚ) with hc
  have hcF : (M : F) * (c : F) = (q : F) := by
    rw [hc]; push_cast
    rw [mul_div_cancel₀ _ (by exact_mod_cast hM0)]
  set Cc : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (c : F) with hCc
  set Ci : AutomorphicRepresentationsGL.FiniteAdeles₄ F := algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((c⁻¹ : ℚ) : F) with hCi
  have hCC : Ci * Cc = 1 := by
    rw [hCi, hCc, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hqQ.ne', Rat.cast_one, map_one]
  have hMC : (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * Cc = (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [hCc, ← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, hcF, map_natCast]
  have hMinv : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (by simpa using hM0), map_one]
  have hrx : r = Cc * x := by
    calc r = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * r := by rw [hMinv, one_mul]
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * r) := by ring
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * ((M : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (Cc * x)) := by rw [hax, ← hMC]; ring
      _ = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((M : F))⁻¹ * (M : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (Cc * x) := by ring
      _ = Cc * x := by rw [hMinv, one_mul]
  have hqu : algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = 1 := by
    rw [← map_natCast (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), ← map_mul, inv_mul_cancel₀ (by simpa using hq0), map_one]
  have hxy : x * y = 1 := by
    have e1 : (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (x * y) = (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by rw [← mul_assoc, ← hax, ← hqy]
    calc x * y = (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * (q : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) * (x * y) := by rw [hqu, one_mul]
      _ = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((q : F))⁻¹ * ((q : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * (x * y)) := by ring
      _ = 1 := by rw [e1, hqu]
  have hyr : y = Cc * ri := by
    calc y = (r * ri) * y := by rw [hrri, one_mul]
      _ = (Cc * ri) * (x * y) := by rw [hrx]; ring
      _ = Cc * ri := by rw [hxy, mul_one]
  refine ⟨c, hqQ, (MiddleDegreeVanishing.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν, by group, ?_, ?_⟩
  · have e : (((((MiddleDegreeVanishing.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ)) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = Ci * r := rfl
    rw [e, hrx, ← mul_assoc, hCC, one_mul]; exact hx
  · have e : (((((MiddleDegreeVanishing.AdelicSimilitudeCharacter.qUnit c hqQ.ne')⁻¹ * ν)⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ri * Cc := by
      rw [_root_.mul_inv_rev, inv_inv]; rfl
    rw [e, mul_comm, ← hyr]; exact hy

end DiagonalUnitaryReduction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace DiagonalUnitaryReduction
open ModularityOverCMFields.PGLTwoReductionCM (Bd)
open UnitaryTwoTwoBorel

def dgU {R : Type} [CommRing R] (x : Rˣ) : GL (UnitaryLift.EvenUnitaryIndex 2) R where
  val := diagonal (Sum.elim (fun _ => 1) (fun _ => (x : R)))
  inv := diagonal (Sum.elim (fun _ => 1) (fun _ => ((x⁻¹ : Rˣ) : R)))
  val_inv := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rcases i with i | i <;> simp
  inv_val := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; rcases i with i | i <;> simp

theorem diagonal_similitude_form_eq_smul {R : Type} [CommRing R] [StarRing R] (x : Rˣ) (hx : star (x : R) = x) :
    (dgU x).valᴴ * UnitaryLift.EvenFormMatrix 2 R * (dgU x).val = (x : R) • UnitaryLift.EvenFormMatrix 2 R := by
  have e : (dgU x).val = diagonal (Sum.elim (fun _ => 1) (fun _ => (x : R))) := rfl
  rw [e, diagonal_conjTranspose]
  ext i j
  rw [mul_diagonal, diagonal_mul]
  rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, hx, mul_comm]

variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem star_rat (c : ℚ) : star (c : F) = (c : F) := map_ratCast (starRingEnd F) c

def dQ (c : ℚ) (hc : 0 < c) : MiddleDegreeVanishing.GUq F :=
  ⟨dgU (Units.mk0 (c : F) (by exact_mod_cast hc.ne')), c, hc, diagonal_similitude_form_eq_smul _ (star_rat c)⟩

theorem adelicSimilitude_dQ (c : ℚ) (hc : 0 < c) :
    MiddleDegreeVanishing.AdelicSimilitudeCharacter.adelicSimilitude (MiddleDegreeVanishing.AdelicSimilitudeCharacter.iotaMap (dQ (F := F) c hc)) = MiddleDegreeVanishing.AdelicSimilitudeCharacter.qUnit c hc.ne' :=
  MiddleDegreeVanishing.AdelicSimilitudeCharacter.adelicSimilitude_eq _ _ (MiddleDegreeVanishing.AdelicSimilitudeCharacter.rat_sim (dQ c hc).1 c (diagonal_similitude_form_eq_smul _ (star_rat c)))

theorem sim_star {g : GL (UnitaryLift.EvenUnitaryIndex 2) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)} {x : AutomorphicRepresentationsGL.FiniteAdeles₄ F}
    (h : g.valᴴ * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * g.val = x • UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : star x = x := by
  have hS : (UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F))ᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    rw [UnitaryLift.EvenFormMatrix, fromBlocks_conjTranspose]; simp
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hS, ← Matrix.mul_assoc, h,
    conjTranspose_smul, hS] at e
  have := congrFun (congrFun e (Sum.inl 0)) (Sum.inr 0)
  simpa [UnitaryLift.EvenFormMatrix] using this.symm

theorem lift_fin (h : GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hh : h.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * h.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) :
    ∃ g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)), finPart g.1 = h := by
  classical
  let G : Matrix RankFourIndex RankFourIndex (AdeleRingProduct F) := fun i j =>
    ((fun _ => if i = j then 1 else 0, fun _ => if i = j then 1 else 0), h.val i j)
  have hC : ∀ w : InfinitePlace F, G.map (infinitePlaceHom w) = 1 := fun w => by
    ext i j
    show (if i = j then (1 : ℂ) else 0) = (1 : Matrix RankFourIndex RankFourIndex ℂ) i j
    rw [Matrix.one_apply]
  have hF : G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = h.val := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]; rfl
  have hG : G * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) * Gᴴ = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) := by
    refine Matrix.ext fun i j => ?_
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => absurd (cplx w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (fun w => ?_) ?_
    · have e := congrArg (fun M => M i j) (map_star_mul (infinitePlaceHom w.1) (infinitePlaceHom_star₂ w.1) G (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)))
      simp only [hC, splitForm_map_infinitePlaceHom₂, conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at e
      have e2 := congrArg (fun M => M i j) (splitForm_map_infinitePlaceHom₂ (F := F) w.1)
      exact e.trans e2.symm
    · have e3 : Gᴴ.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ := by
        ext a b; rfl
      have e4 : (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := UnitaryLift.evenFormMatrix_map _
      have e : (G * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) * Gᴴ).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
          (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
        rw [Matrix.map_mul, Matrix.map_mul, e3, hF, e4, hh]
      exact congrArg (fun M => M i j) e
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self G hG, ?_⟩
  exact Units.ext hF

theorem mem_unitarySimilitude_of_isUnitary {γ : GL RankFourIndex F} (h : IsUni γ) : γ ∈ MiddleDegreeVanishing.GUq F := by
  refine ⟨1, one_pos, ?_⟩
  have : γ.valᴴ * UnitaryLift.EvenFormMatrix 2 F * γ.val = UnitaryLift.EvenFormMatrix 2 F := h
  simpa using this

end DiagonalUnitaryReduction
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK)
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace DiagonalUnitaryReduction
open UnitaryTwoTwoBorel
open MiddleDegreeVanishing.AdelicSimilitudeCharacter (adelicSimilitude iotaMap qUnit)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def dE (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) (h : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)) : MiddleDegreeVanishing.GUa F :=
  ⟨dgU (Units.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype.toMonoidHom e), e, diagonal_similitude_form_eq_smul _ h⟩

theorem dE_mem_bounded_denominators_one (e : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) (h : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h1 : ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) (h2 : (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F) :
    (dE e h).1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex 2) 1 := by
  classical
  refine ⟨fun i j => ModularityOverCMFields.PGLTwoReductionCM.Bd_one ?_, fun i j => ModularityOverCMFields.PGLTwoReductionCM.Bd_one ?_⟩
  · show diagonal (Sum.elim (fun _ => 1) (fun _ => ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F
    rw [diagonal_apply]
    split_ifs
    · rcases i with i | i
      · exact one_mem _
      · exact h1
    · exact zero_mem _
  · show diagonal (Sum.elim (fun _ => 1) (fun _ => (((e⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles F)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F
    rw [diagonal_apply]
    split_ifs
    · rcases i with i | i
      · exact one_mem _
      · exact h2
    · exact zero_mem _

theorem to_uni (g : MiddleDegreeVanishing.GUa F) : ∃ (δ : MiddleDegreeVanishing.GUq F) (k : MiddleDegreeVanishing.GUa F) (h : MiddleDegreeVanishing.GUa F),
    k.1 ∈ ModularityOverCMFields.PGLTwoReductionCM.BoundedDenominatorMatrices F (UnitaryLift.EvenUnitaryIndex 2) 1 ∧ g = iotaMap δ * h * k ∧
    h.1.val * UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) * h.1.valᴴ = UnitaryLift.EvenFormMatrix 2 (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
  obtain ⟨c, hc, e, hν, h1, h2⟩ := sim_dec (adelicSimilitude g)
  have hS : star ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := sim_star (MiddleDegreeVanishing.AdelicSimilitudeCharacter.adelicSimilitude_spec g)
  have hCs : star ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
    sim_star (MiddleDegreeVanishing.AdelicSimilitudeCharacter.rat_sim (dQ c hc).1 c (diagonal_similitude_form_eq_smul _ (star_rat c)))
  have hes : star ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    have hv : ((adelicSimilitude g : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) = ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) * ((e : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
      rw [hν]; rfl
    have hu : IsUnit ((qUnit (F := F) c hc.ne' : UnitarySimilitudeShimura.RationalFiniteAdeles F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F) :=
      (Units.map (UnitarySimilitudeShimura.RationalFiniteAdeles F).subtype.toMonoidHom (qUnit (F := F) c hc.ne')).isUnit
    rw [hv, star_mul', hCs] at hS
    exact hu.mul_left_cancel hS
  have hsE : adelicSimilitude (dE e hes) = e := MiddleDegreeVanishing.AdelicSimilitudeCharacter.adelicSimilitude_eq _ _ (diagonal_similitude_form_eq_smul _ hes)
  set h : MiddleDegreeVanishing.GUa F := (iotaMap (dQ c hc))⁻¹ * g * (dE e hes)⁻¹ with hh
  have hs : adelicSimilitude h = 1 := by
    rw [hh, map_mul, map_mul, map_inv, map_inv, adelicSimilitude_dQ, hsE, hν]
    group
  refine ⟨dQ c hc, dE e hes, h, dE_mem_bounded_denominators_one e hes h1 h2, by rw [hh]; group, ?_⟩
  have := MiddleDegreeVanishing.AdelicSimilitudeCharacter.adelicSimilitude_spec h
  rw [hs] at this
  exact (MiddleDegreeVanishing.AdelicSimilitudeCharacter.swap_iff _).2 (by simpa using this)

end DiagonalUnitaryReduction

theorem DiagonalUnitaryReduction.finRed : MiddleDegreeVanishing.FinRed := by
  classical
  intro F _ _ _ hU
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg F RankFourIndex (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) (UnitaryWhittaker.unitaryDatumH F 2) hU
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  let C : Set (GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := (fun p : GL RankFourIndex (AdeleRingProduct F) × GL RankFourIndex (AdeleRingProduct F) => UnitaryTwoTwoBorel.finPart p.1 * UnitaryTwoTwoBorel.finPart p.2) ''
    ((Subtype.val '' Ω) ×ˢ (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F RankFourIndex : Set (GL RankFourIndex (AdeleRingProduct F))))
  have hC : IsCompact C := ((hΩ.1.image continuous_subtype_val).prod (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (UnitaryTwoTwoBorel.archimedeanAdeleCharacter w0))).image
    ((UnitaryTwoTwoBorel.continuous_finPart₃.comp continuous_fst).mul (UnitaryTwoTwoBorel.continuous_finPart₃.comp continuous_snd))
  obtain ⟨d, hd, hCd⟩ := DiagonalUnitaryReduction.exists_bounded_denominators_of_isCompact C hC
  refine ⟨d * 1, by simpa using hd, fun g => ?_⟩
  obtain ⟨δ, k, h, hk1, hg, hu⟩ := DiagonalUnitaryReduction.to_uni g
  obtain ⟨G, hG⟩ := DiagonalUnitaryReduction.lift_fin h.1 hu
  obtain ⟨γ', hγ', t, ω, hω, a, k', hk', he, ha, hcone⟩ := hcov G
  obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hγ')
  have hk'' : k'.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F RankFourIndex := Subgroup.mem_subgroupOf.1 hk'
  have hγu : IsUni γ := by
    apply UnitaryTwoTwoBorel.uni_of_place γ w0
    have := UnitaryTwoTwoBorel.matC_mul_splitForm_mul_conjTranspose w0 γ'
    rwa [← hγ, UnitaryTwoTwoBorel.matC_rational_eq_map_embedding] at this
  have hfin : MiddleDegreeVanishing.rationalToAdelicGL₆ γ * h.1 ∈ C := by
    refine ⟨(ω.1, k'.1), ⟨⟨ω, hω, rfl⟩, hk''⟩, ?_⟩
    have e := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) => UnitaryTwoTwoBorel.finPart x.1) he
    simp only [Subgroup.coe_mul, map_mul, hG, mul_one, UnitaryTwoTwoBorel.finPart_eq_one_of_diagonal ha] at e
    show UnitaryTwoTwoBorel.finPart ω.1 * UnitaryTwoTwoBorel.finPart k'.1 = MiddleDegreeVanishing.rationalToAdelicGL₆ γ * h.1
    rw [← e, ← hγ]; rfl
  refine ⟨γ * δ.1⁻¹, (MiddleDegreeVanishing.GUq F).mul_mem (DiagonalUnitaryReduction.mem_unitarySimilitude_of_isUnitary hγu) ((MiddleDegreeVanishing.GUq F).inv_mem δ.2), ?_⟩
  have e : MiddleDegreeVanishing.rationalToAdelicGL₆ (γ * δ.1⁻¹) * g.1 = (MiddleDegreeVanishing.rationalToAdelicGL₆ γ * h.1) * k.1 := by
    have e1 : g.1 = MiddleDegreeVanishing.rationalToAdelicGL₆ δ.1 * h.1 * k.1 := congrArg Subtype.val hg
    have e2 : MiddleDegreeVanishing.rationalToAdelicGL₆ (γ * δ.1⁻¹) = MiddleDegreeVanishing.rationalToAdelicGL₆ γ * (MiddleDegreeVanishing.rationalToAdelicGL₆ δ.1)⁻¹ := by simp only [MiddleDegreeVanishing.rationalToAdelicGL₆, map_mul, map_inv]
    rw [e1, e2]; group
  rw [e]
  exact ModularityOverCMFields.PGLTwoReductionCM.mul_mem_CB_mul (hCd hfin) hk1

end UniformisedCompactification
end
end
section
open Metric
noncomputable section
namespace UniformisedCompactification
namespace LevelTransferObjects
open _root_.UnitaryShimuraModels (Chart)
theorem chartCmp {T : Type} [CommRing T] [Algebra ℂ T] {n : ℕ} {σ₀ : T →ₐ[ℂ] ℂ} (c₁ c₂ : Chart T n σ₀) :
    ∃ (c : Chart T n σ₀) (w : (Fin n → ℂ) → Fin n → ℂ), c.r ≤ c₁.r ∧ c.σ = c₁.σ ∧
      DifferentiableOn ℂ w (ball 0 c.r) ∧ ∀ z ∈ ball 0 c.r, w z ∈ ball 0 c₂.r ∧ c₂.σ (w z) = c.σ z := by
  obtain ⟨S, ε, hε, hS⟩ := c₂.nhd c₂.r c₂.pos
  have hEv : ∀ᶠ z in nhds (0 : Fin n → ℂ), ∀ s ∈ S, ‖c₁.σ z s - σ₀ s‖ < ε := by
    rw [Filter.eventually_all_finset]
    intro s _
    have hc : ContinuousAt (fun z => c₁.σ z s) 0 :=
      ((c₁.hol s).differentiableAt (ball_mem_nhds _ c₁.pos)).continuousAt
    have ht : Filter.Tendsto (fun z => c₁.σ z s) (nhds 0) (nhds (σ₀ s)) := by
      have := hc.tendsto
      rwa [c₁.ctr] at this
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.1 ht) ε hε
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hEv
  obtain ⟨c, e₁, e₂⟩ := UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ c₁ (min c₁.r ρ) (lt_min c₁.pos hρ) (min_le_left _ _)
  have hw : ∀ z ∈ ball (0 : Fin n → ℂ) c.r, ∃ u ∈ ball (0 : Fin n → ℂ) c₂.r, c₂.σ u = c₁.σ z := fun z hz => by
    rw [e₁] at hz
    obtain ⟨u, hu, e⟩ := hS (c₁.σ z) (hb z (ball_subset_ball (min_le_right _ _) hz))
    exact ⟨u, ball_subset_ball (min_le_left _ _) hu, e⟩
  obtain ⟨t, ht⟩ := c₂.crd
  refine ⟨c, fun z i => c₁.σ z (t i) - σ₀ (t i), e₁ ▸ min_le_left _ _, e₂, ?_, fun z hz => ?_⟩
  · refine differentiableOn_pi.2 fun i => ?_
    rw [e₁]
    exact ((c₁.hol (t i)).mono (ball_subset_ball (min_le_left _ _))).sub_const _
  · obtain ⟨u, hu, e⟩ := hw z hz
    have : (fun i => c₁.σ z (t i) - σ₀ (t i)) = u := by
      funext i
      rw [← e, ht u hu i]
      ring
    show (fun i => c₁.σ z (t i) - σ₀ (t i)) ∈ ball 0 c₂.r ∧ c₂.σ (fun i => c₁.σ z (t i) - σ₀ (t i)) = c.σ z
    rw [this, e₂]
    exact ⟨hu, e⟩
end LevelTransferObjects
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing
namespace PeriodFamilyFibres
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open «un-hol»
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
def ComplexStructurePresentationOfSign (s : ℚ) : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsCMField F] (c : UnitarySimilitudeSetting F)
  (i : MiddleDegreeVanishing.SG.Lev c.D) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (t : UnitaryShimuraModels.AbS.Hom p.X o.X) (Z : UniformisedCompactification.Frame₃ F) (x : GUa F)
  (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
  (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
  (d : o.X.Lie) (Dt : dp.V →ₗ[ℂ] d.V) (ex : d.V →+ o.X.P ℂ),
  UniformisedCompactification.IsNeg Z → MiddleDegreeVanishing.SG.IsLevelImageBy i p o t → UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e →
  (∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v)) →
  (∀ y, jR (archimedeanEmbeddingVector₂ y) ∈ Γ ↔ c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y) ∈ c.D.Λ) → (∀ z ∈ Γ, ∃ y, jR (archimedeanEmbeddingVector₂ y) = z) →
  (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))).1 = (e.symm (jR (archimedeanEmbeddingVector₂ y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) →
  UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ → UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d t Dt → UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex →
  ∃ K q, 0 < q * s ∧ Pres c o d ex x K q ∧ ∀ u, K u = Dt (ℓ.symm (jR u))
theorem exists_complexStructurePresentationOfSign (h : UniformisationPresentation) : ∃ s : ℚ, s ≠ 0 ∧ ComplexStructurePresentationOfSign s := h
theorem object_baseChange_comp {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {ψ : T →+* T'} {φ : T' →+* T''}
    {u : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T'} {w : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T''} {gv : v.X.A ⟶ u.X.A} {g : w.X.A ⟶ v.X.A}
    (h1 : u.IsNaiveObjectBaseChange₃ ψ v gv) (h2 : v.IsNaiveObjectBaseChange₃ φ w g) : u.IsNaiveObjectBaseChange₃ (φ.comp ψ) w (g ≫ gv) := by
  obtain ⟨e1⟩ := h1.2.2.1
  obtain ⟨e2⟩ := h2.2.2.1
  refine ⟨h1.1.comp h2.1, fun b => ?_, ⟨((Scheme.Modules.pullbackComp g gv).app _).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e1 ≪≫ e2⟩, fun j => ?_, fun r => ?_⟩
  · rw [reassoc_of% h2.2.1 b, h1.2.1 b, Category.assoc]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (h2.2.2.2.1 j)).trans ((Category.assoc _ _ _).trans
      ((congrArg (spm φ ≫ ·) (h1.2.2.2.1 j)).trans (by rw [specMap_comp₂, Category.assoc]; rfl))))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ gv) (h2.2.2.2.2 r)).trans ((Category.assoc _ _ _).trans
      ((congrArg (spm φ ≫ ·) (h1.2.2.2.2 r)).trans (by rw [specMap_comp₂, Category.assoc]))))
theorem level_of_iso₂ {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} (e : u.Iso v) (h : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p v) : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p u := by
  obtain ⟨θ, hθ⟩ := e
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := h
  exact ⟨_, MiddleDegreeVanishing.SG.GenericFibrePointData.isLevelImageBy_comp_inv₂ hθ hι hϑ⟩
structure FramedPeriodFibre₂ {T : Type} [CommRing T] (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (σ : T →+* ℂ)
    (lam : Fin (2 * c.D.g) → Fin c.D.g → ℂ) (exz : (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A)) : Type 1 extends Fib o σ lam exz where
  fr : Fin c.D.g → d'.V
  tan : UnitaryShimuraModels.IsTangentBaseChange σ d d' g b fr
  ℓfr : ∀ j, ℓ (fr j) = Pi.single j 1
theorem exists_family_framedPeriodFibre (per : UniformisationInFamilies) (hob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (d : o.X.Lie)
    (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) :
    ∃ (ch : Chart T n σ₀) (exz : (Fin n → ℂ) → (Fin c.D.g → ℂ) → (Sp ℂ ⟶ o.X.A))
      (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ),
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧
      (∀ w : Metric.ball (0 : Fin n → ℂ) ch.r → Fin c.D.g → ℂ, Continuous w → _root_.UnitaryShimuraModels.PeriodMap₃.CF fun z => exz z.1 (w z)) ∧
      ∀ z ∈ Metric.ball 0 ch.r, Nonempty (FramedPeriodFibre₂ o d b (ch.σ z).toRingHom (fun r => lam r z) (exz z)) := by
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := per T n _ o.X d b σ₀
  refine ⟨ch, exz, lam, h1, fun w hw z₀ U h0 => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z) := continuous_subtype_val.prodMk hw
    have ho := (h2 U 0).1
    have he : ∀ᶠ z in nhds z₀, ⊤ ≤ exz z.1 (w z) ⁻¹ᵁ U :=
      (hc.continuousAt.eventually_mem (ho.mem_nhds ⟨z₀.2, h0⟩)).mono fun z h => h.2
    refine ⟨he, fun φ => ?_⟩
    obtain ⟨G, hG, hv⟩ := (h2 U φ).2
    have := ContinuousAt.comp (f := fun z : Metric.ball (0 : Fin n → ℂ) ch.r => (z.1, w z))
      (hG.continuousOn.continuousAt (ho.mem_nhds ⟨z₀.2, h0⟩)) hc.continuousAt
    refine this.congr (he.mono fun z h => ?_)
    show G (z.1, w z) = _root_.UnitaryShimuraModels.PeriodMap₃.val _ U φ
    rw [_root_.UnitaryShimuraModels.PeriodMap₃.val, dif_pos h, hv z.1 _ h z.2]
  · obtain ⟨o', g, bc⟩ := (hob c.k c.D T ℂ (ch.σ z).toRingHom).1 i o
    obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ o'.X
    obtain ⟨b', tan⟩ := _root_.UnitaryShimuraModels.Om.tan_ex bc.1 d d' b
    obtain ⟨e, ℓ, hU, hL, h4, h5, h6⟩ := h3 z hz o'.X g d' b' bc.1 fun j => tan _ _ _ _ j
    obtain ⟨ex, e1, e2, e3⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.mkExp hU hL
    exact ⟨⟨⟨o', g, bc, d', ℓ, ex, e1, e3, h5, fun v => by rw [e2, h6]⟩, b', tan, h4⟩⟩
theorem exists_presentation_of_uniformised (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (pj : ComplexStructurePresentationOfSign s) {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {Z : UniformisedCompactification.Frame₃ F} {x : GUa F}
    (hZ : UniformisedCompactification.IsNeg Z) (hl : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o) (hU : IsUniformisedBy₄ c p Z x) (d : o.X.Lie) (ex : d.V →+ o.X.P ℂ)
    (hex : UnitaryShimuraModels.PeriodMap₃.IsExp o.X d ex) :
    ∃ (t : UnitaryShimuraModels.AbS.Hom p.X o.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d.V) (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d.V) (q : ℚ), 0 < q * s ∧ Pres c o d ex x K q ∧
      (∀ u, K u = Dt (ℓ.symm (jR u))) ∧ (∀ u, K (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • K u)) ∧ MiddleDegreeVanishing.SG.IsLevelImageBy i p o t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₄ Z w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))).1 = (e.symm (jR (archimedeanEmbeddingVector₂ y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d t (Dt : dp.V →ₗ[ℂ] d.V) := by
  obtain ⟨t, ht⟩ := hl
  obtain ⟨Γ, e, jR, h1, h2, h3, h4, h5⟩ := hU
  obtain ⟨⟨dp⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds ℂ _ p.X
  obtain ⟨ℓ, hℓ⟩ := un0.1 _ p.X dp Γ e h1
  have := ht.1
  obtain ⟨Dt, hD⟩ := UniformisedCompactification.TangentBasisChart.lie_equiv t dp d
  obtain ⟨K, q, hq, hP, hK⟩ := pj F c i p o t Z x Γ e jR dp ℓ d Dt ex hZ ht h1 h2 h3 h4 h5 hℓ hD hex
  refine ⟨t, Γ, e, jR, dp, ℓ, Dt, K, q, hq, hP, hK, fun u => ?_, ht, h1, h2, h5, hℓ, hD⟩
  rw [hK, hK, h2, map_neg, map_neg]
  simp only [map_smul]
end PeriodFamilyFibres
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing
namespace PeriodFibreUniformization
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (CF LL)
open «un-hol» PeriodFamilyFibres
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D}
def FramedFibrePresentation {T : Type} [CommRing T] (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (d : o.X.Lie) (b : Fin c.D.g → d.V) (x : GUa F) (q : ℚ) (σ : T →+* ℂ)
    (H : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ)) (Z : UniformisedCompactification.Frame₃ F) : Prop :=
  ∃ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie) (fr : Fin c.D.g → d'.V) (ex : d'.V →+ o'.X.P ℂ)
    (K : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] d'.V) (ℓ : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)), o.IsNaiveObjectBaseChange₃ σ o' g ∧
    UnitaryShimuraModels.IsTangentBaseChange σ d d' g b fr ∧ Pres c o' d' ex x K q ∧ (∀ j, ℓ (fr j) = Pi.single j 1) ∧ (∀ u, ℓ (K u) = H u) ∧
    (∀ u, H (fun w => FrameComplexStructure₄ Z w *ᵥ u w) = -(I • H u)) ∧ ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o' ∧ IsUniformisedBy₄ c p Z x
theorem exists_frame_of_uniformised_fibre (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : ComplexStructurePresentationOfSign s) (uniformisationExists₄ : UniformisationExists₃) (unsurj : UniformisationSurjective₄) (uniff : UnIff) (ent : MiddleDegreeVanishing.SG.Entry)
    (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) {o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {d' : o'.X.Lie} {ex : d'.V →+ o'.X.P ℂ}
    {x₀ : GUa F} {K q₀} (hP : Pres c o' d' ex x₀ K q₀) (hq : 0 < q₀ * s) {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} (hp : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o') :
    ∃ Zc : UniformisedCompactification.Frame₃ F, UniformisedCompactification.IsNeg Zc ∧ (∀ u, K (fun w => FrameComplexStructure₄ Zc w *ᵥ u w) = -(I • K u)) ∧
      ∀ h : UniformisedCompactification.PlacewiseMatrixTwo F, (∀ w, IsUnit (h w).det) → ∃ p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p' o' ∧ IsUniformisedBy₄ c p' (UniformisedCompactification.changeFrame₃ Zc h) x₀ := by
  obtain ⟨Z', x', hZ', hUn'⟩ := uniformisationExists₄ F c p hU
  obtain ⟨-, -, -, -, -, -, -, K', q', hq', hP', -, hJ', -⟩ := exists_presentation_of_uniformised un0 pj hZ' hp hUn' d' ex hP.exp
  have hqq : 0 < q₀ * q' := by
    have h2 := mul_pos hq hq'
    rw [show q₀ * s * (q' * s) = q₀ * q' * (s * s) by ring] at h2
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
  obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x₀ x' K K' q₀ q' hP hP' hqq
  refine ⟨UniformisedCompactification.actF γ.val Z', ?_, complexStructure_translated_frame₂ hZ' hγ hK hJ', fun h hh => ?_⟩
  · have e : UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val Z') (fun _ => 1) = UniformisedCompactification.actF γ.val Z' := by
      funext w; simp only [UniformisedCompactification.changeFrame₃, Matrix.mul_one]
    rw [← e]
    exact negAct hZ' hγ fun _ => by simp
  · have hneg := negAct hZ' hγ hh
    obtain ⟨p'', hUn''⟩ := unsurj F c _ x₀ hneg
    obtain ⟨u'', hu''⟩ := ent c.k c.D ℂ c.sC i p''
    have rel : MiddleDegreeVanishing.SG.Rel δ p p'' := (uniff F c p p'' Z' _ x' x₀ δ hZ' hneg hUn' hUn'').2
      ⟨γ, hγ, ⟨h, Finset.prod_ne_zero_iff.2 fun w _ => (hh w).ne_zero, rfl⟩, hx⟩
    have iso := ((lv c.k c.D ℂ c.sC i (isUnit_discriminant₂ c)).2.2 p p'' o' u'' hp hu'').2 ⟨δ, hδ, rel⟩
    exact ⟨p'', level_of_iso₂ iso hu'', hUn''⟩
theorem exists_period_family_at_level (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : ComplexStructurePresentationOfSign s) (per : UniformisationInFamilies) (hob : MiddleDegreeVanishing.SG.ObjectBaseChangeCompatibility) (uniformisationExists₄ : UniformisationExists₃) (unsurj : UniformisationSurjective₄)
    (uniff : UnIff) (ent : MiddleDegreeVanishing.SG.Entry) (lv : MiddleDegreeVanishing.SG.LevelStructureCalculus) (pcmp : PresCmp) (hU : UnitaryLift.Unr F) {T : Type} [CommRing T]
    [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ) [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T]
    (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T) (d : o.X.Lie) (b : Module.Basis (Fin c.D.g) T d.V) (σ₀ : T →ₐ[ℂ] ℂ) (x : GUa F)
    (exists_place_above₆ : ∀ (σ : T →ₐ[ℂ] ℂ) (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange₃ σ.toRingHom o' g →
      ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o')
    (hbase : ∀ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange₃ σ₀.toRingHom o' g →
      ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (Z₀ : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z₀ ∧ IsUniformisedBy₄ c p Z₀ x ∧ MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o') :
    ∃ (ch : Chart T n σ₀) (lam : Fin (2 * c.D.g) → (Fin n → ℂ) → Fin c.D.g → ℂ)
      (cr : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin (2 * c.D.g) → ℝ)) (q : ℚ) (v : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F), 0 < q * s ∧
      (∀ r, DifferentiableOn ℂ (lam r) (Metric.ball 0 ch.r)) ∧ DifferentiableOn ℂ v (Metric.ball 0 ch.r) ∧
      ∀ z ∈ Metric.ball 0 ch.r, UniformisedCompactification.IsNeg (v z) ∧
        FramedFibrePresentation o d b x q (ch.σ z).toRingHom (LL (fun r => lam r z) ∘ₗ cr) (v z) := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing ℂ T
  obtain ⟨ch, exz, lam, h1, h2, h3⟩ := exists_family_framedPeriodFibre per hob n o d b σ₀
  let Zb := Metric.ball (0 : Fin n → ℂ) ch.r
  have : PreconnectedSpace Zb := Subtype.preconnectedSpace (convex_ball _ _).isPreconnected
  let Fb := fun z : Zb => (h3 z.1 z.2).some
  let z₀ : Zb := ⟨0, Metric.mem_ball_self ch.pos⟩
  have hb' : ∀ σ : T →ₐ[ℂ] ℂ, σ = σ₀ → ∀ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange₃ σ.toRingHom o' g →
      ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (Z₀ : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z₀ ∧ IsUniformisedBy₄ c p Z₀ x ∧ MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o' := by
    rintro _ rfl
    exact hbase
  obtain ⟨p₀, Z₀, hZ₀, hUn₀, hp₀⟩ := hb' (ch.σ 0) ch.ctr (Fb z₀).o' (Fb z₀).g (Fb z₀).bc
  obtain ⟨-, -, -, -, -, -, -, K₀, q, hq, hP₀, -, -, -⟩ := exists_presentation_of_uniformised un0 pj hZ₀ hp₀ hUn₀ (Fb z₀).d' (Fb z₀).ex (Fb z₀).exp
  obtain ⟨cr, hcr⟩ := presentation_spreads_over_connected_family₂ (σ := fun z : Zb => ch.σ z) (lam := fun z r => lam r z.1) (exz := fun z => exz z.1)
    (fun t => (ch.hol t).continuousOn.domRestrict) (fun r => (h1 r).continuousOn.domRestrict) h2
    (fun z => (Fb z).toFib) z₀ hP₀
  let jR : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := fun z => (LL fun r => lam r z) ∘ₗ cr
  have hjR : ∀ u, DifferentiableOn ℂ (fun z => jR z u) (Metric.ball 0 ch.r) := fun u => by
    simp only [jR, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (h1 r).const_smul (cr u r)
  have key : ∀ z, z ∈ Metric.ball 0 ch.r → ∃ Zc : UniformisedCompactification.Frame₃ F, UniformisedCompactification.IsNeg Zc ∧
      (∀ u, jR z (fun w => FrameComplexStructure₄ Zc w *ᵥ u w) = -(I • jR z u)) ∧ Function.Injective (jR z) ∧
      ∀ h : UniformisedCompactification.PlacewiseMatrixTwo F, (∀ w, IsUnit (h w).det) → ∀ hz' : z ∈ Metric.ball 0 ch.r, ∃ p' : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p' (Fb ⟨z, hz'⟩).o' ∧ IsUniformisedBy₄ c p' (UniformisedCompactification.changeFrame₃ Zc h) x := by
    intro z hz
    obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz⟩
    obtain ⟨p, hp⟩ := exists_place_above₆ (ch.σ z) _ _ (Fb ⟨z, hz⟩).bc
    obtain ⟨Zc, n1, n2, n3⟩ := exists_frame_of_uniformised_fibre un0 hs pj uniformisationExists₄ unsurj uniff ent lv pcmp hU hP hq hp
    have hjk : ∀ u, jR z u = (Fb ⟨z, hz⟩).ℓ (K u) := fun u => (hJ u).symm
    refine ⟨Zc, n1, fun u => ?_, fun u u' e => ?_, fun h hh _ => n3 h hh⟩
    · rw [hjk, hjk, n2, map_neg, map_smul]
    · rw [hjk, hjk] at e
      exact hP.bij.1 ((Fb ⟨z, hz⟩).ℓ.injective e)
  choose! Zf hZ1 hZ2 hZ3 hZ4 using key
  obtain ⟨r', hr', hle, hD⟩ := frameHol ch.pos hjR hZ3 hZ1 hZ2
  obtain ⟨ch₁, c1, c2⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.shrink_holds T n σ₀ ch r' hr' hle
  refine ⟨ch₁, lam, cr, q, fun z => UniformisedCompactification.changeFrame₃ (Zf z) fun w => (frameBottomBlock₂ (Zf z) w)⁻¹, hq,
    fun r => c1 ▸ (h1 r).mono (Metric.ball_subset_ball hle), c1 ▸ hD, fun z hz => ?_⟩
  rw [c1] at hz
  have hz' := Metric.ball_subset_ball hle hz
  have hh : ∀ w, IsUnit (((frameBottomBlock₂ (Zf z) w)⁻¹ : Matrix (Fin 2) (Fin 2) ℂ).det) :=
    fun w => (Matrix.isUnit_nonsing_inv_det_iff).2 (botUnit (hZ1 z hz') w)
  refine ⟨negChg (hZ1 z hz') hh, ?_⟩
  rw [c2]
  obtain ⟨K, hP, hJ⟩ := hcr ⟨z, hz'⟩
  obtain ⟨p', a1, a2⟩ := hZ4 z hz' _ hh hz'
  have eJ : ∀ w, FrameComplexStructure₄ (UniformisedCompactification.changeFrame₃ (Zf z) fun w => (frameBottomBlock₂ (Zf z) w)⁻¹) w = FrameComplexStructure₄ (Zf z) w := fun w => frameComplexStructure_changeFrame₂ _ _ w (hh w)
  exact ⟨(Fb ⟨z, hz'⟩).o', (Fb ⟨z, hz'⟩).g, (Fb ⟨z, hz'⟩).d', (Fb ⟨z, hz'⟩).fr, (Fb ⟨z, hz'⟩).ex, K, (Fb ⟨z, hz'⟩).ℓ,
    (Fb ⟨z, hz'⟩).bc, (Fb ⟨z, hz'⟩).tan, hP, (Fb ⟨z, hz'⟩).ℓfr, hJ, fun u => by simp only [eJ]; exact hZ2 z hz' u, p', a1, a2⟩
end PeriodFibreUniformization
end MiddleDegreeVanishing
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing
namespace LevelMatrixComparison
open _root_.UnitaryShimuraModels (AbS Sp spm Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open «un-hol» PeriodFamilyFibres PeriodFibreUniformization BaireIdentityTheorem
variable {F : Type} [Field F] [NumberField F] [IsCMField F] {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {n : ℕ}
def matrixActionAtInfinity (γ : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) where
  toFun u w := γ.map w.embedding *ᵥ u w
  map_add' a b := by funext w; simp [Matrix.mulVec_add]
  map_smul' t a := by
    funext w
    have e : t • a w = (t : ℂ) • a w := by funext k; simp
    simp only [Pi.smul_apply, RingHom.id_apply]
    rw [e, Matrix.mulVec_smul]
    funext k; simp
theorem act_mul (a b : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.actF (a * b) Z = UniformisedCompactification.actF a (UniformisedCompactification.actF b Z) := by
  funext w
  simp only [UniformisedCompactification.actF, Matrix.map_mul, Matrix.mul_assoc]
theorem act_chg (a : Matrix (UnitaryLift.EvenUnitaryIndex 2) (UnitaryLift.EvenUnitaryIndex 2) F) (Z : UniformisedCompactification.Frame₃ F) (h : UniformisedCompactification.PlacewiseMatrixTwo F) :
    UniformisedCompactification.actF a (UniformisedCompactification.changeFrame₃ Z h) = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF a Z) h := by
  funext w
  simp only [UniformisedCompactification.actF, UniformisedCompactification.changeFrame₃, Matrix.mul_assoc]
theorem act_one (Z : UniformisedCompactification.Frame₃ F) : UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z = Z := by
  funext w; simp [UniformisedCompactification.actF]
theorem same_gam (ui : UnIff) (us : UniformisationSurjective₄) (rc : MiddleDegreeVanishing.SG.RelCalc) {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {x : GUa F}
    {γ γ₀ : GL (UnitaryLift.EvenUnitaryIndex 2) F} (hγ : γ ∈ GUq F) (hγ₀ : γ₀ ∈ GUq F) {δ δ₀ : c.D.G} (hδ : δ ∈ i.K) (hδ₀ : δ₀ ∈ i.K)
    (hx : x.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1) (hx₀ : x.1 = rationalToAdelicGL₆ γ₀ * x.1 * (c.eG δ₀).1)
    (hn : NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ.val Z) = NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ₀.val Z)) : γ = γ₀ := by
  obtain ⟨hh, hd, e⟩ := chg_of_norm (NormalizedFrameContinuity.neg_act ⟨γ, hγ⟩ hZ) (NormalizedFrameContinuity.neg_act ⟨γ₀, hγ₀⟩ hZ) hn
  have hf : ∃ hh : UniformisedCompactification.PlacewiseMatrixTwo F, UniformisedCompactification.detProd hh ≠ 0 ∧ Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (γ₀⁻¹ * γ).val Z) hh := by
    refine ⟨hh, hd, ?_⟩
    have e1 := congrArg (UniformisedCompactification.actF (γ₀⁻¹).val) e
    rw [act_chg, ← act_mul, ← act_mul] at e1
    rw [Units.val_mul]
    rw [show (γ₀⁻¹).val * γ₀.val = (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val by rw [← Units.val_mul, inv_mul_cancel], act_one] at e1
    exact e1
  have hk : (c.eG (δ * δ₀⁻¹)) ∈ Kof c i := ⟨_, i.K.mul_mem hδ (i.K.inv_mem hδ₀), rfl⟩
  have hg : rationalToAdelicGL₆ (γ₀⁻¹ * γ) = (rationalToAdelicGL₆ γ₀)⁻¹ * rationalToAdelicGL₆ γ := by simp [rationalToAdelicGL₆, map_mul, map_inv]
  have hm : (c.eG (δ * δ₀⁻¹)).1 = (c.eG δ).1 * ((c.eG δ₀).1)⁻¹ := by simp [map_mul, map_inv]
  have key : x.1 = rationalToAdelicGL₆ (γ₀⁻¹ * γ) * x.1 * (c.eG (δ * δ₀⁻¹)).1 := by
    rw [hg, hm]
    have a1 : rationalToAdelicGL₆ γ * x.1 = x.1 * ((c.eG δ).1)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]; exact hx.symm
    have a2 : (rationalToAdelicGL₆ γ₀)⁻¹ * x.1 = x.1 * (c.eG δ₀).1 := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]; exact hx₀
    calc x.1 = (rationalToAdelicGL₆ γ₀)⁻¹ * x.1 * (c.eG δ₀).1⁻¹ := by rw [a2, mul_assoc, mul_inv_cancel, mul_one]
      _ = (rationalToAdelicGL₆ γ₀)⁻¹ * (rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1) * (c.eG δ₀).1⁻¹ := by rw [← hx]
      _ = _ := by group
  have := RationalStabilizerTriviality.fix_one ui us rc c i hZ x (mul_mem (inv_mem hγ₀) hγ) hf hk key
  rw [inv_mul_eq_one] at this
  exact this.symm
theorem lvlCmp (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : ComplexStructurePresentationOfSign s) (ui : UnIff) (us : UniformisationSurjective₄) (rc : MiddleDegreeVanishing.SG.RelCalc) (pcmp : PresCmp)
    {T : Type} [CommRing T] {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T} {d : o.X.Lie} {b : Fin c.D.g → d.V} {x : GUa F} {q : ℚ} (hq : 0 < q * s)
    {r : ℝ} (hr : 0 < r) {σ : (Fin n → ℂ) → (T →+* ℂ)} {H : (Fin n → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ)}
    {v v₂ : (Fin n → ℂ) → UniformisedCompactification.Frame₃ F} (dv : DifferentiableOn ℂ v (Metric.ball 0 r)) (d₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 r))
    (nv : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (v z)) (n₂ : ∀ z ∈ Metric.ball 0 r, UniformisedCompactification.IsNeg (v₂ z))
    (hF : ∀ z ∈ Metric.ball 0 r, FramedFibrePresentation o d b x q (σ z) (H z) (v z))
    (hlev : ∀ z ∈ Metric.ball 0 r, ∀ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A), o.IsNaiveObjectBaseChange₃ (σ z) o' g →
      ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o' ∧ IsUniformisedBy₄ c p (v₂ z) x) :
    ∃ γ₀ : GL (UnitaryLift.EvenUnitaryIndex 2) F, ∀ z ∈ Metric.ball 0 r, ∃ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie)
      (fr : Fin c.D.g → d'.V) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X o'.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d'.V), o.IsNaiveObjectBaseChange₃ (σ z) o' g ∧ UnitaryShimuraModels.IsTangentBaseChange (σ z) d d' g b fr ∧ MiddleDegreeVanishing.SG.IsLevelImageBy i p o' t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₄ (v₂ z) w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))).1 = (e.symm (jR (archimedeanEmbeddingVector₂ y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d' t (Dt : dp.V →ₗ[ℂ] d'.V) ∧
      Function.Bijective (H z ∘ₗ matrixActionAtInfinity γ₀.val) ∧ (∀ u, (H z ∘ₗ matrixActionAtInfinity γ₀.val) (fun w => FrameComplexStructure₄ (v₂ z) w *ᵥ u w) = -(I • (H z ∘ₗ matrixActionAtInfinity γ₀.val) u)) ∧
      ∀ j, (H z ∘ₗ matrixActionAtInfinity γ₀.val) (jR.symm (ℓ (Dt.symm (fr j)))) = Pi.single j 1 := by
  have step : ∀ z ∈ Metric.ball 0 r, ∃ (o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ) (g : o'.X.A ⟶ o.X.A) (d' : o'.X.Lie)
      (fr : Fin c.D.g → d'.V) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC) (t : UnitaryShimuraModels.AbS.Hom p.X o'.X) (Γ : Submodule ℤ (Fin c.D.g → ℂ))
      (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup))
      (jR : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) ≃ₗ[ℝ] (Fin c.D.g → ℂ)) (dp : p.X.Lie) (ℓ : dp.V ≃ₗ[ℂ] (Fin c.D.g → ℂ))
      (Dt : dp.V ≃ₗ[ℂ] d'.V) (ℓ' : d'.V ≃ₗ[ℂ] (Fin c.D.g → ℂ)) (γ : GL (UnitaryLift.EvenUnitaryIndex 2) F) (δ : c.D.G),
      o.IsNaiveObjectBaseChange₃ (σ z) o' g ∧ UnitaryShimuraModels.IsTangentBaseChange (σ z) d d' g b fr ∧ MiddleDegreeVanishing.SG.IsLevelImageBy i p o' t ∧
      UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e ∧ (∀ v, jR (fun w => FrameComplexStructure₄ (v₂ z) w *ᵥ v w) = -(I • jR v)) ∧
      (∀ y, (p.μ.η (c.eV.symm ((x⁻¹ : GUa F).1.val *ᵥ rationalToAdelicVector₂ y))).1 = (e.symm (jR (archimedeanEmbeddingVector₂ y) : (Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)).1) ∧
      UnitaryShimuraModels.IsLieDifferentialOfUniformization dp Γ e ℓ ∧ UnitaryShimuraModels.AbS.Lie.IsDifferentialOf dp d' t (Dt : dp.V →ₗ[ℂ] d'.V) ∧ (∀ j, ℓ' (fr j) = Pi.single j 1) ∧
      γ ∈ GUq F ∧ δ ∈ i.K ∧ x.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1 ∧
      NormalizedFrameContinuity.frameNorm (UniformisedCompactification.actF γ.val (v₂ z)) = NormalizedFrameContinuity.frameNorm (v z) ∧
      (∀ u, H z (matrixActionAtInfinity γ.val u) = ℓ' (Dt (ℓ.symm (jR u)))) := fun z hz => by
    obtain ⟨o', g, d', fr, ex, K, ℓ', hbc, htan, hP, hfr, hH, hJv, -⟩ := hF z hz
    obtain ⟨p, hl, hUn⟩ := hlev z hz o' g hbc
    obtain ⟨t, Γ, e, jR, dp, ℓ, Dt, K', q', hq', hP', hK', hJ', hLv, hUf, hJR, hη, hLU, hD⟩ :=
      exists_presentation_of_uniformised un0 pj (n₂ z hz) hl hUn d' ex hP.exp
    have hqq : 0 < q * q' := by
      have h2 := mul_pos hq hq'
      rw [show q * s * (q' * s) = q * q' * (s * s) by ring] at h2
      exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hs)).1 h2
    obtain ⟨γ, hγ, δ, hδ, hx, hK⟩ := pcmp F c i o' d' ex x x K K' q q' hP hP' hqq
    have hHK : ∀ u, H z (matrixActionAtInfinity γ.val u) = ℓ' (K' u) := fun u => by rw [← hH, ← hK u]; rfl
    have hinj : Function.Injective (H z) := fun a b e => hP.bij.1 (ℓ'.injective (by rw [hH, hH, e]))
    let K₂ : (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) := (ℓ'.restrictScalars ℝ).toLinearMap ∘ₗ K'
    have cx := complexStructure_translated_frame₂ (K := H z) (K' := K₂) (n₂ z hz) hγ hHK (fun u => by
      show ℓ' (K' _) = -(I • ℓ' (K' u))
      rw [hJ', map_neg, map_smul])
    refine ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, ℓ', γ, δ, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hfr, hγ, hδ, hx, ?_, ?_⟩
    · exact norm_eq hinj (NormalizedFrameContinuity.neg_act ⟨γ, hγ⟩ (n₂ z hz)) (nv z hz) cx (hJv)
    · exact fun u => by rw [hHK, hK']
  let G : Set (GL (UnitaryLift.EvenUnitaryIndex 2) F) := {γ | γ ∈ GUq F ∧ ∃ δ ∈ i.K, x.1 = rationalToAdelicGL₆ γ * x.1 * (c.eG δ).1}
  obtain ⟨γ₀, ⟨hγ₀, δ₀, hδ₀, hx₀⟩, h₀⟩ := frame_one hr d₂ dv n₂ nv (G := G) (fun γ h => h.1) fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, γ, δ, -, -, -, -, -, -, -, -, -, hγ, hδ, hx, hn, -⟩ := step z hz
    exact ⟨γ, ⟨hγ, δ, hδ, hx⟩, hn⟩
  refine ⟨γ₀, fun z hz => ?_⟩
  obtain ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, ℓ', γ, δ, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hfr, hγ, hδ, hx, hn, hK⟩ := step z hz
  obtain rfl : γ = γ₀ := same_gam ui us rc (n₂ z hz) hγ hγ₀ hδ hδ₀ hx hx₀ (hn.trans (h₀ z hz).symm)
  have hH : ∀ u, (H z ∘ₗ matrixActionAtInfinity γ.val) u = ℓ' (Dt (ℓ.symm (jR u))) := hK
  refine ⟨o', g, d', fr, p, t, Γ, e, jR, dp, ℓ, Dt, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, ?_, fun u => ?_, fun j => ?_⟩
  · have : ⇑(H z ∘ₗ matrixActionAtInfinity γ.val) = ℓ' ∘ Dt ∘ ℓ.symm ∘ jR := funext hH
    rw [this]
    exact ℓ'.bijective.comp (Dt.bijective.comp (ℓ.symm.bijective.comp jR.bijective))
  · rw [hH, hH, hJR, map_neg, map_neg, map_neg, map_smul, map_smul, map_smul]
  · rw [hH]
    simp [hfr]
end LevelMatrixComparison
end MiddleDegreeVanishing
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open MiddleDegreeVanishing MiddleDegreeVanishing.SG.Done
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace LevelTransferObjects
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem level_of_object_iso {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC} {u v : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} (e : u.Iso v)
    (h : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p v) : MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p u := by
  obtain ⟨θ, hθ⟩ := e
  have := hθ.1
  obtain ⟨ι, hι⟩ := _root_.UnitaryShimuraModels.Lvc.exists_inv θ
  obtain ⟨ϑ, hϑ⟩ := h
  exact ⟨_, MiddleDegreeVanishing.SG.GenericFibrePointData.isLevelImageBy_comp_inv₂ hθ hι hϑ⟩
theorem isUnit_discriminant₇ (u : UniformisationData₄ F) : IsUnit (u.c.sC u.c.D.dis) := UniformizedPointChoice.isUnit_discriminant_of_comp_eq u.comp u.ok
theorem frame_one_chg (Z : UniformisedCompactification.Frame₃ F) : Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF (1 : GL (UnitaryLift.EvenUnitaryIndex 2) F).val Z) (fun _ => 1) := by
  funext w; simp [UniformisedCompactification.actF, UniformisedCompactification.changeFrame₃]
theorem pi_eq (ui : UnIff) (u : UniformisationData₄ F) {j : u.J} {Z : UniformisedCompactification.Frame₃ F} (hZ : UniformisedCompactification.IsNeg Z) {y₁ : Sp ℂ ⟶ u.XC}
    (h₁ : y₁ ≫ u.gC = 𝟙 _) (hP : IsUniformisedPointOver u.c u.S' (algebraMap u.R ℂ) Z (u.x j) (y₁ ≫ u.b')) : u.π j Z = y₁ := by
  obtain ⟨e1, e2⟩ := u.spec j Z hZ
  have e3 := UniformizedPointChoice.pt_eq ui levelStructureCalculus_holds₃ (isUnit_discriminant₇ u) hZ hZ e2 hP
    ⟨1, (GUq F).one_mem, ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], frame_one_chg Z⟩, 1, (Kof u.c u.i').one_mem, by simp⟩
  exact u.pb.hom_ext e3 (e1.trans h₁.symm)
theorem rep_move (ui : UnIff) (us : UniformisationSurjective₄) (u : UniformisationData₄ F) {Z : UniformisedCompactification.Frame₃ F} {x' : GUa F} {y' : Sp ℂ ⟶ u.S'.X}
    (hZ : UniformisedCompactification.IsNeg Z) (hP : IsUniformisedPointOver u.c u.S' (algebraMap u.R ℂ) Z x' y') :
    ∃ j Z', UniformisedCompactification.IsNeg Z' ∧ IsUniformisedPointOver u.c u.S' (algebraMap u.R ℂ) Z' (u.x j) y' := by
  obtain ⟨j, γ, hγ, k, hk, hx⟩ := u.reps.1 x'
  have n' : UniformisedCompactification.IsNeg (UniformisedCompactification.actF (γ⁻¹).val Z) := NormalizedFrameContinuity.neg_act ⟨γ⁻¹, (GUq F).inv_mem hγ⟩ hZ
  obtain ⟨y'', hy⟩ := UniformizedPointChoice.pt_ex us entry levelStructureCalculus_holds₃ u.comp u.injC (isUnit_discriminant₇ u) (u.x j) n'
  have e : Z = UniformisedCompactification.changeFrame₃ (UniformisedCompactification.actF γ.val (UniformisedCompactification.actF (γ⁻¹).val Z)) (fun _ => 1) := by
    funext w
    have h1 : γ.val.map w.embedding * (γ⁻¹).val.map w.embedding = 1 := by
      rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp
    simp only [UniformisedCompactification.changeFrame₃, UniformisedCompactification.actF, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  have := UniformizedPointChoice.pt_eq ui levelStructureCalculus_holds₃ (isUnit_discriminant₇ u) n' hZ hy hP ⟨γ, hγ, ⟨fun _ => 1, by simp [UniformisedCompactification.detProd], e⟩, k, hk, hx⟩
  exact ⟨j, _, n', this ▸ hy⟩
theorem fibAt {c : UnitarySimilitudeSetting F} {i : MiddleDegreeVanishing.SG.Lev c.D} {R : Type} [CommRing R] {s₀ : 𝓞 c.k →+* R} (S : MiddleDegreeVanishing.SG.Sh i s₀)
    (ψ : R →+* ℂ) (hi : Function.Injective ψ) (hψ : ψ.comp s₀ = c.sC) (hd : IsUnit (c.sC c.D.dis)) {T : Type}
    [CommRing T] [Algebra ℂ T] {y : Sp T ⟶ S.X} {o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i T}
    (hy : y ≫ S.c = S.pt ((algebraMap ℂ T).comp ψ) o) (σ : T →ₐ[ℂ] ℂ) {o' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ i ℂ} {g : o'.X.A ⟶ o.X.A}
    (bc : o.IsNaiveObjectBaseChange₃ σ.toRingHom o' g) :
    (specMapOfRingHom₂ σ.toRingHom ≫ y) ≫ S.c = S.pt ψ o' ∧ ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ c.D c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ i p o' := by
  have e : σ.toRingHom.comp ((algebraMap ℂ T).comp ψ) = ψ := RingHom.ext fun r => σ.commutes _
  have h2 := S.pt_bc ((algebraMap ℂ T).comp ψ) σ.toRingHom o o' g bc
  rw [e] at h2
  have h3 : (specMapOfRingHom₂ σ.toRingHom ≫ y) ≫ S.c = S.pt ψ o' := by rw [Category.assoc, hy, h2]
  refine ⟨h3, ?_⟩
  have ha : o'.Adm (ψ.comp s₀) := (S.adm ψ o' hi).1 ⟨_, h3⟩
  rw [hψ] at ha
  exact ((levelStructureCalculus_holds₃ _ c.D ℂ c.sC i hd).1 o').1 ha
theorem exists_marked_point_of_base_point (ui : UnIff) (us : UniformisationSurjective₄) (ue : UniformisationExists₃) (u : UniformisationData₄ F) {y₀ : Sp ℂ ⟶ u.XC} (h₀ : y₀ ≫ u.gC = 𝟙 _) :
    ∃ (j : u.J) (Z : UniformisedCompactification.Frame₃ F) (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC), UniformisedCompactification.IsNeg Z ∧ IsUniformisedBy₄ u.c p Z (u.x j) ∧
      (∀ o'' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ, (y₀ ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o'' → MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o'') ∧
      ∀ o''' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i ℂ, (y₀ ≫ u.b' ≫ u.p) ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o''' → MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i p o''' := by
  have hf : (y₀ ≫ u.b') ≫ u.S'.f = specMapOfRingHom₂ (algebraMap u.R ℂ) := by
    rw [Category.assoc, u.pb.w, ← Category.assoc, h₀, Category.id_comp]
  obtain ⟨o₁, e₁⟩ := u.S'.pt_surj (algebraMap u.R ℂ) ((y₀ ≫ u.b') ≫ u.S'.c) (by rw [Category.assoc]; exact hf)
  have ha : o₁.Adm ((algebraMap u.R ℂ).comp u.s₀) := (u.S'.adm _ o₁ u.injC).1 ⟨_, e₁.symm⟩
  rw [u.comp] at ha
  obtain ⟨p₁, hl₁⟩ := ((levelStructureCalculus_holds₃ _ u.c.D ℂ u.c.sC u.i' (isUnit_discriminant₇ u)).1 o₁).1 ha
  obtain ⟨Z₁, x₁, hZ₁, hU₁⟩ := ue F u.c p₁ u.unr
  obtain ⟨j, Z, hZ, -, p, o₂, hl₂, hU₂, hc₂⟩ := rep_move ui us u hZ₁
    (⟨hf, p₁, o₁, hl₁, hU₁, e₁.symm⟩ : IsUniformisedPointOver u.c u.S' (algebraMap u.R ℂ) Z₁ x₁ (y₀ ≫ u.b'))
  refine ⟨j, Z, p, hZ, hU₂, fun o'' e => ?_, fun o''' e => ?_⟩
  · exact level_of_object_iso ((u.S'.pt_iff _ o'' o₂).1 (e.symm.trans hc₂)) hl₂
  · obtain ⟨u₃, hu₃⟩ := entry _ u.c.D ℂ u.c.sC u.i p
    have h3 := CoverPointsLatticeBasis.cover_point_comp_eq_level_point u.hk (algebraMap u.R ℂ) u.injC u.comp p o₂ u₃ (y₀ ≫ u.b') hl₂ hu₃ hc₂
    have e' : (y₀ ≫ u.b') ≫ u.p ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o''' := by
      rw [← e]; simp only [Category.assoc]
    exact level_of_object_iso ((u.S.pt_iff _ o''' u₃).1 (e'.symm.trans h3)) hu₃
end LevelTransferObjects
end UniformisedCompactification
end
end
section
open NumberField Matrix CategoryTheory AlgebraicGeometry
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open MiddleDegreeVanishing MiddleDegreeVanishing.SG.Done
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace LevelTransferObjects
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem specMap_comp_eq₁₀ {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (φ : A →+* B) (ψ : B →+* C) :
    specMapOfRingHom₂ (ψ.comp φ) = specMapOfRingHom₂ ψ ≫ specMapOfRingHom₂ φ := by
  simp only [specMapOfRingHom₂]; rw [← Spec.map_comp]; rfl
theorem specMap_id_eq₄ {A : Type} [CommRing A] : specMapOfRingHom₂ (RingHom.id A) = 𝟙 (Sp A) := by simp [specMapOfRingHom₂]
variable (u : UniformisationData₄ F) {T : Type} [CommRing T] [Algebra ℂ T]
theorem fibOver {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T)) (σ : T →ₐ[ℂ] ℂ) :
    (specMapOfRingHom₂ σ.toRingHom ≫ y) ≫ u.gC = 𝟙 _ := by
  have e : σ.toRingHom.comp (algebraMap ℂ T) = RingHom.id ℂ := RingHom.ext fun t => σ.commutes t
  rw [Category.assoc, hy, ← specMap_comp_eq₁₀, e, specMap_id_eq₄]
theorem overS' {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T)) :
    (y ≫ u.b') ≫ u.S'.f = specMapOfRingHom₂ ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) := by
  rw [Category.assoc, u.pb.w, ← Category.assoc, hy, specMap_comp_eq₁₀]
theorem overS {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T)) :
    (y ≫ u.b' ≫ u.p) ≫ u.S.f = specMapOfRingHom₂ ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) := by
  have := overS' u hy
  rw [← u.hk.1] at this
  simpa only [Category.assoc] using this
theorem exists_object_upper_level_of_point {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T)) :
    ∃ o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' T, (y ≫ u.b') ≫ u.S'.c = u.S'.pt ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) o := by
  obtain ⟨o, e⟩ := u.S'.pt_surj ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) ((y ≫ u.b') ≫ u.S'.c)
    (by rw [Category.assoc]; exact overS' u hy)
  exact ⟨o, e.symm⟩
theorem exists_object_in_chart_of_point (a : u.ω.I) {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T))
    (hU : ⊤ ≤ (y ≫ u.b' ≫ u.p) ⁻¹ᵁ u.ω.U a) :
    ∃ (χ : Γ(u.S.X, u.ω.U a) →+* T) (o : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i T) (g : o.X.A ⟶ (u.o.u a).X.A) (d : o.X.Lie)
      (b : Module.Basis (Fin u.c.D.g) T d.V), y ≫ u.b' ≫ u.p = specMapOfRingHom₂ χ ≫ (u.ω.aff a).fromSpec ∧ (u.o.u a).IsNaiveObjectBaseChange₃ χ o g ∧
      _root_.UnitaryShimuraModels.IsTangentBaseChange χ (u.o.d a) d g (u.o.f a) b ∧
      (y ≫ u.b' ≫ u.p) ≫ u.S.c = u.S.pt ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) o := by
  have hχ : y ≫ u.b' ≫ u.p = specMapOfRingHom₂ (_root_.UnitaryShimuraModels.Om.ev (y ≫ u.b' ≫ u.p) (u.ω.U a) hU) ≫ (u.ω.aff a).fromSpec :=
    (_root_.UnitaryShimuraModels.Om.ev_spec _ (u.ω.aff a) hU).symm
  generalize _root_.UnitaryShimuraModels.Om.ev (y ≫ u.b' ≫ u.p) (u.ω.U a) hU = χ at hχ
  obtain ⟨o, g, bc⟩ := (object_baseChange_holds₂ _ u.c.D _ T χ).1 u.i (u.o.u a)
  obtain ⟨⟨d⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T u.c.D.g o.X
  obtain ⟨b, hb⟩ := TangentBasisChart.tan_basis bc.1 (u.o.d a) d (u.o.f a)
  refine ⟨χ, o, g, d, b, hχ, bc, hb, ?_⟩
  have h1 : (y ≫ u.b' ≫ u.p) ≫ u.S.c = u.S.pt (χ.comp (u.o.str a)) o := by
    rw [u.S.pt_bc (u.o.str a) χ (u.o.u a) o g bc, ← u.o.hu a, hχ, Category.assoc]
  have h2 : specMapOfRingHom₂ (χ.comp (u.o.str a)) = specMapOfRingHom₂ ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) := by
    calc specMapOfRingHom₂ (χ.comp (u.o.str a)) = u.S.pt (χ.comp (u.o.str a)) o ≫ u.S.π := (u.S.pt_over _ o).symm
      _ = ((y ≫ u.b' ≫ u.p) ≫ u.S.c) ≫ u.S.π := by rw [h1]
      _ = (y ≫ u.b' ≫ u.p) ≫ u.S.f := Category.assoc _ _ _
      _ = _ := overS u hy
  have h3 : χ.comp (u.o.str a) = (algebraMap ℂ T).comp (algebraMap u.R ℂ) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  rwa [h3] at h1
theorem level_of_finer_level₂ {y₁ : Sp ℂ ⟶ u.XC} {p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC} {o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ} {o₃ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i ℂ}
    (h₂ : (y₁ ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o₂)
    (h₃ : (y₁ ≫ u.b' ≫ u.p) ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o₃) (hl : MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o₂) : MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i p o₃ := by
  obtain ⟨u₃, hu₃⟩ := entry _ u.c.D ℂ u.c.sC u.i p
  have h3 := CoverPointsLatticeBasis.cover_point_comp_eq_level_point u.hk (algebraMap u.R ℂ) u.injC u.comp p o₂ u₃ (y₁ ≫ u.b') hl hu₃ h₂
  have e' : (y₁ ≫ u.b') ≫ u.p ≫ u.S.c = u.S.pt (algebraMap u.R ℂ) o₃ := by
    rw [← h₃]; simp only [Category.assoc]
  exact level_of_object_iso ((u.S.pt_iff _ o₃ u₃).1 (e'.symm.trans h3)) hu₃
end LevelTransferObjects
end UniformisedCompactification
end
end
section
open CategoryTheory AlgebraicGeometry NumberField Matrix Complex
open NeronModelInfra (SchemeHomOver)
open scoped ComplexOrder TensorProduct
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace MiddleDegreeVanishing
namespace HolomorphicFrameLift
open EtaleCohomologyTheory (Sp specMapOfRingHom₂)
open _root_.UnitaryShimuraModels (AbS Chart UniformisationInFamilies)
open _root_.UnitaryShimuraModels.AbS
open _root_.UnitaryShimuraModels.PeriodMap₃ (LL)
open «un-hol» PeriodFamilyFibres PeriodFibreUniformization LevelMatrixComparison UniformisedCompactification.LevelTransferObjects
variable {F : Type} [Field F] [NumberField F] [IsCMField F]
theorem frame_differentiableOn_comp {n m : ℕ} {v : (Fin m → ℂ) → UniformisedCompactification.Frame₃ F} {w : (Fin n → ℂ) → Fin m → ℂ} {s : Set (Fin n → ℂ)}
    {t : Set (Fin m → ℂ)} (h1 : DifferentiableOn ℂ v t) (h2 : DifferentiableOn ℂ w s) (h : ∀ z ∈ s, w z ∈ t) :
    DifferentiableOn ℂ (v ∘ w) s := by
  let _ : NormedAddCommGroup (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Matrix (UnitaryLift.EvenUnitaryIndex 2) (Fin 2) ℂ) := Matrix.normedSpace
  exact DifferentiableOn.comp h1 h2 h
theorem lift' (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : ComplexStructurePresentationOfSign s) (per : UniformisationInFamilies) (ue : UniformisationExists₃) (us : UniformisationSurjective₄) (ui : UnIff) (pc : PresCmp)
    (u : UniformisationData₄ F) {T : Type} [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (e : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension e ℂ T] {y : Sp T ⟶ u.XC} (hy : y ≫ u.gC = specMapOfRingHom₂ (algebraMap ℂ T))
    (σ₀ : T →ₐ[ℂ] ℂ) (ch₀ : Chart T e σ₀) (j : u.J) {p₀ : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC} {Z₀ : UniformisedCompactification.Frame₃ F} (hZ₀ : UniformisedCompactification.IsNeg Z₀)
    (hU₀ : IsUniformisedBy₄ u.c p₀ Z₀ (u.x j))
    (hL₀ : ∀ o'' : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ, ((specMapOfRingHom₂ σ₀.toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o'' → MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p₀ o'') :
    ∃ (c₁ : Chart T e σ₀) (v : (Fin e → ℂ) → UniformisedCompactification.Frame₃ F), DifferentiableOn ℂ v (Metric.ball 0 c₁.r) ∧
      ∀ z ∈ Metric.ball 0 c₁.r, UniformisedCompactification.IsNeg (v z) ∧ ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC) (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ), MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o₂ ∧
        IsUniformisedBy₄ u.c p (v z) (u.x j) ∧ ((specMapOfRingHom₂ (c₁.σ z).toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o₂ := by
  obtain ⟨oP, ePt⟩ := exists_object_upper_level_of_point u hy
  obtain ⟨⟨d⟩, hd⟩ := _root_.UnitaryShimuraModels.lieEx_holds T _ oP.X
  obtain ⟨f, hf, ⟨b⟩⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.projective_free_after_localisation T d.V _ σ₀.toRingHom (hd d)
  let T' := Localization.Away f
  have i0 := Algebra.IsStandardSmoothOfRelativeDimension.localization_away (S := T') f
  have i1 : Algebra.IsStandardSmoothOfRelativeDimension e ℂ T' := by
    have := Algebra.IsStandardSmoothOfRelativeDimension.trans e 0 ℂ T T'
    rwa [zero_add] at this
  have i2 := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth e (R := ℂ) (S := T')
  let σ' : T' →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom f (f := σ₀) (Ne.isUnit hf)
  have hσ : ∀ t, σ' (algebraMap T T' t) = σ₀ t := fun t => IsLocalization.Away.lift_eq f (Ne.isUnit hf) t
  obtain ⟨o', g, bc⟩ := (MiddleDegreeVanishing.SG.Done.object_baseChange_holds₂ u.c.k u.c.D T T' (algebraMap T T')).1 u.i' oP
  obtain ⟨⟨d'⟩, -⟩ := _root_.UnitaryShimuraModels.lieEx_holds T' _ o'.X
  obtain ⟨e', -⟩ := _root_.UnitaryShimuraModels.Om.tan_e bc.1 d d'
  let Y : Sp T' ⟶ u.S'.X := specMapOfRingHom₂ (algebraMap T T') ≫ y ≫ u.b'
  have hY : Y ≫ u.S'.c = u.S'.pt ((algebraMap ℂ T').comp (algebraMap u.R ℂ)) o' := by
    have e1 : (algebraMap ℂ T').comp (algebraMap u.R ℂ) = (algebraMap T T').comp ((algebraMap ℂ T).comp (algebraMap u.R ℂ)) := by
      rw [IsScalarTower.algebraMap_eq ℂ T T']; rfl
    rw [e1, u.S'.pt_bc _ _ oP o' g bc, ← ePt]
    simp only [Y, Category.assoc]
  have exists_place_above₆ : ∀ (σ : T' →ₐ[ℂ] ℂ) (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ) (g₂ : o₂.X.A ⟶ o'.X.A), o'.IsNaiveObjectBaseChange₃ σ.toRingHom o₂ g₂ →
      ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o₂ := fun σ o₂ g₂ b₂ =>
    (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY σ b₂).2
  have e0 : specMapOfRingHom₂ σ'.toRingHom ≫ specMapOfRingHom₂ (algebraMap T T') = specMapOfRingHom₂ σ₀.toRingHom := by
    rw [← specMap_comp_eq₁₀]; congr 1; exact RingHom.ext hσ
  have hbase : ∀ (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ) (g₂ : o₂.X.A ⟶ o'.X.A), o'.IsNaiveObjectBaseChange₃ σ'.toRingHom o₂ g₂ →
      ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC) (Z : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z ∧ IsUniformisedBy₄ u.c p Z (u.x j) ∧ MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o₂ := fun o₂ g₂ b₂ =>
    ⟨p₀, Z₀, hZ₀, hU₀, hL₀ o₂ (by
      have := (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY σ' b₂).1
      rw [← this]
      simp only [Y, ← e0, Category.assoc])⟩
  obtain ⟨chB, _, _, _, vB, _, _, dvB, hB⟩ := exists_period_family_at_level un0 hs pj per MiddleDegreeVanishing.SG.Done.object_baseChange_holds₂ ue us ui MiddleDegreeVanishing.SG.Done.entry MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ pc u.unr
    e o' d' (b.map e') σ' (u.x j) exists_place_above₆ hbase
  obtain ⟨c₁, w, dw, hw⟩ := _root_.UnitaryShimuraModels.PeriodMap₃.chart_localisation_holds T T' f e σ₀ σ' hσ ch₀ chB
  refine ⟨c₁, vB ∘ w, frame_differentiableOn_comp dvB dw (fun z hz => (hw z hz).1), fun z hz => ?_⟩
  obtain ⟨n₁, o₂, g₂, -, -, -, -, -, b₂, -, -, -, -, -, p, lp, up⟩ := hB (w z) (hw z hz).1
  refine ⟨n₁, p, o₂, lp, up, ?_⟩
  have e2 : specMapOfRingHom₂ (c₁.σ z).toRingHom = specMapOfRingHom₂ (chB.σ (w z)).toRingHom ≫ specMapOfRingHom₂ (algebraMap T T') := by
    rw [← specMap_comp_eq₁₀]; congr 1; exact RingHom.ext fun t => ((hw z hz).2 t).symm
  rw [← (fibAt u.S' _ u.injC u.comp (isUnit_discriminant₇ u) hY (chB.σ (w z)) b₂).1]
  simp only [Y, e2, Category.assoc]
theorem main (un0 : UnitaryShimuraModels.DifferentialInducesHom) {s : ℚ} (hs : s ≠ 0) (pj : ComplexStructurePresentationOfSign s) (per : UniformisationInFamilies) (ue : UniformisationExists₃) (us : UniformisationSurjective₄) (ui : UnIff) (pc : PresCmp)
    (wd : PullbackValueWellDefined) : PhiHol := by
  intro F _ _ _ u a T _ _ _ e _ y σ₀ hy hUa
  obtain ⟨χ, oT, gT, dT, bT, hχ, bcT, tanT, hOT⟩ := exists_object_in_chart_of_point u a hy hUa
  obtain ⟨j, Z₀, p₀, hZ₀, hU₀, hL', hL⟩ := exists_marked_point_of_base_point ui us ue u (fibOver u hy σ₀)
  have exists_place_above₆ : ∀ (σ : T →ₐ[ℂ] ℂ) (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i ℂ) (g₂ : o₂.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange₃ σ.toRingHom o₂ g₂ →
      ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i p o₂ := fun σ o₂ g₂ b₂ =>
    (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT σ b₂).2
  have hbase : ∀ (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i ℂ) (g₂ : o₂.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange₃ σ₀.toRingHom o₂ g₂ →
      ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC) (Z : UniformisedCompactification.Frame₃ F), UniformisedCompactification.IsNeg Z ∧ IsUniformisedBy₄ u.c p Z (u.x j) ∧ MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i p o₂ := fun o₂ g₂ b₂ =>
    ⟨p₀, Z₀, hZ₀, hU₀, hL o₂ (by
      rw [← (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT σ₀ b₂).1]
      simp only [Category.assoc])⟩
  obtain ⟨chA, lamA, crA, qA, vA, hqA, dlam, dvA, hA⟩ := exists_period_family_at_level un0 hs pj per MiddleDegreeVanishing.SG.Done.object_baseChange_holds₂ ue us ui MiddleDegreeVanishing.SG.Done.entry
    MiddleDegreeVanishing.SG.Done.levelStructureCalculus_holds₃ pc u.unr e oT dT bT σ₀ (u.x j) exists_place_above₆ hbase
  obtain ⟨c₁, v₂, dv₂', h₂⟩ := lift' un0 hs pj per ue us ui pc u e hy σ₀ chA j hZ₀ hU₀ hL'
  obtain ⟨c, w, hle, hsig, dw, hw⟩ := chartCmp c₁ chA
  have sub : Metric.ball (0 : Fin e → ℂ) c.r ⊆ Metric.ball 0 c₁.r := Metric.ball_subset_ball hle
  have dv₂ : DifferentiableOn ℂ v₂ (Metric.ball 0 c.r) := dv₂'.mono sub
  have h₂' : ∀ z ∈ Metric.ball 0 c.r, UniformisedCompactification.IsNeg (v₂ z) ∧ ∃ (p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC) (o₂ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i' ℂ), MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i' p o₂ ∧
      IsUniformisedBy₄ u.c p (v₂ z) (u.x j) ∧ ((specMapOfRingHom₂ (c.σ z).toRingHom ≫ y) ≫ u.b') ≫ u.S'.c = u.S'.pt (algebraMap u.R ℂ) o₂ := fun z hz => by
    rw [hsig]; exact h₂ z (sub hz)
  let H : (Fin e → ℂ) → (InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ) →ₗ[ℝ] (Fin u.c.D.g → ℂ) := fun z => LL (fun r => lamA r (w z)) ∘ₗ crA
  have hF : ∀ z ∈ Metric.ball 0 c.r, FramedFibrePresentation oT dT bT (u.x j) qA (c.σ z).toRingHom (H z) (vA (w z)) := fun z hz => by
    rw [← (hw z hz).2]; exact (hA (w z) (hw z hz).1).2
  have hlev : ∀ z ∈ Metric.ball 0 c.r, ∀ (o₃ : MiddleDegreeVanishing.SG.NaiveModuliObject₃ u.i ℂ) (g₃ : o₃.X.A ⟶ oT.X.A), oT.IsNaiveObjectBaseChange₃ (c.σ z).toRingHom o₃ g₃ →
      ∃ p : MiddleDegreeVanishing.SG.InfiniteLevelPoint₃ u.c.D u.c.sC, MiddleDegreeVanishing.SG.IsImageAtLevel₃ u.i p o₃ ∧ IsUniformisedBy₄ u.c p (v₂ z) (u.x j) := fun z hz o₃ g₃ b₃ => by
    obtain ⟨-, p, o₂, lp, up, h⟩ := h₂' z hz
    exact ⟨p, level_of_finer_level₂ u h (by
      rw [← (fibAt u.S _ u.injC u.comp (isUnit_discriminant₇ u) hOT (c.σ z) b₃).1]
      simp only [Category.assoc]) lp, up⟩
  obtain ⟨γ₀, hγ⟩ := lvlCmp un0 hs pj ui us MiddleDegreeVanishing.SG.Done.relCalc pc hqA c.pos (σ := fun z => (c.σ z).toRingHom) (H := H)
    (v := vA ∘ w) (v₂ := v₂) (frame_differentiableOn_comp dvA dw fun z hz => (hw z hz).1) dv₂ (fun z hz => (hA (w z) (hw z hz).1).1)
    (fun z hz => (h₂' z hz).1) hF hlev
  have hdat : ∀ z ∈ Metric.ball 0 c.r, ∃ V : Fin u.c.D.g → InfinitePlace F → UnitaryLift.EvenUnitaryIndex 2 → ℂ,
      (∀ t, (H z ∘ₗ matrixActionAtInfinity γ₀.val) (V t) = Pi.single t 1) ∧ Function.Bijective (H z ∘ₗ matrixActionAtInfinity γ₀.val) ∧
      (∀ t, (H z ∘ₗ matrixActionAtInfinity γ₀.val) (fun w => FrameComplexStructure₄ (v₂ z) w *ᵥ t w) = -(I • (H z ∘ₗ matrixActionAtInfinity γ₀.val) t)) ∧
      u.π j (v₂ z) = specMapOfRingHom₂ (c.σ z).toRingHom ≫ y ∧
      u.phi a j (v₂ z) = (∏ w, ((v₂ z w).toRows₂).det) * (Matrix.of fun t q => coFr (v₂ z) (V t) (u.ε q)).det := fun z hz => by
    obtain ⟨o', g, d', fr, p, t, Γ, e', jR, dp, ℓ, Dt, hbc, htan, hLv, hUf, hJR, hη, hLU, hD, hbij, hcx, hV⟩ := hγ z hz
    obtain ⟨hn, p₂, o₂, lp, up, h⟩ := h₂' z hz
    have hP : IsUniformisedPointOver u.c u.S' (algebraMap u.R ℂ) (v₂ z) (u.x j) ((specMapOfRingHom₂ (c.σ z).toRingHom ≫ y) ≫ u.b') := by
      refine ⟨?_, p₂, o₂, lp, up, h⟩
      rw [Category.assoc, u.pb.w, ← Category.assoc, fibOver u hy, Category.id_comp]
    have hpi := pi_eq ui u hn (fibOver u hy (c.σ z)) hP
    refine ⟨fun r => jR.symm (ℓ (Dt.symm (fr r))), hV, hbij, hcx, hpi, ?_⟩
    have spec := PhiValueChangeOfFrame.phiAtValue_spec (wd F u a j (v₂ z) hn)
    have e1 : u.pt j (v₂ z) = specMapOfRingHom₂ ((c.σ z).toRingHom.comp χ) ≫ (u.ω.aff a).fromSpec := by
      show u.π j (v₂ z) ≫ u.b' ≫ u.p = _
      rw [hpi, specMap_comp_eq₁₀, Category.assoc, Category.assoc, hχ]
    exact spec _ o' d' (g ≫ gT) fr p t Γ e' jR dp ℓ (Dt : dp.V →ₗ[ℂ] d'.V) (fun r => Dt.symm (fr r)) e1 (object_baseChange_comp bcT hbc)
      (_root_.UnitaryShimuraModels.Om.tan_comp tanT htan) hLv hUf hJR hη hLU hD (fun r => by simp)
  choose! V hV hbij hcx hpi hphi using hdat
  have hol : ∀ t, DifferentiableOn ℂ (fun z => (H z ∘ₗ matrixActionAtInfinity γ₀.val) t) (Metric.ball 0 c.r) := fun t => by
    simp only [H, LinearMap.comp_apply, Fintype.linearCombination_apply]
    exact DifferentiableOn.fun_sum fun r _ => (show DifferentiableOn ℂ (fun z => lamA r (w z)) (Metric.ball 0 c.r) from
      (dlam r).comp dw fun z hz => (hw z hz).1).const_smul (crA (matrixActionAtInfinity γ₀.val t) r)
  refine ⟨c, j, v₂, dv₂, ?_, fun z hz => ⟨(h₂' z hz).1, hpi z hz⟩⟩
  exact (HolomorphicDeterminantProduct.holPhi hol hbij dv₂ (fun z hz => (h₂' z hz).1) hcx hV u.ε).congr fun z hz => hphi z hz
end HolomorphicFrameLift
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing
theorem period_frames_holomorphic_of_uniformisation (ui : UnIff) (us : UniformisationSurjective₄) (wd : PullbackValueWellDefined) (per : _root_.UnitaryShimuraModels.UniformisationInFamilies) (un0 : _root_.UnitaryShimuraModels.DifferentialInducesHom) : PhiHol := by
  obtain ⟨s, hs, pj⟩ := PeriodFamilyFibres.exists_complexStructurePresentationOfSign presJ
  exact HolomorphicFrameLift.main un0 hs pj per (uniformisationExists_of_landherr landherr_rank_four un0 UnitarySimilitudeShimura.un MiddleDegreeVanishing.SG.Done.entry) us ui presCmp wd
end MiddleDegreeVanishing
end
end
section
noncomputable section
namespace MiddleDegreeVanishing.SG
theorem weakLefschetzData_of_holomorphic (hHol : MiddleDegreeVanishing.PhiHol) : WeakLefschetzDataAtPrincipalLevels :=
  weakLefschetzData_of_period_properties MiddleDegreeVanishing.pullbackValueWellDefined_holds MiddleDegreeVanishing.phiNe_holds hHol UniformisedCompactification.DiagonalUnitaryReduction.finRed
theorem weakLefschetzDataAtPrincipalLevels_holds : WeakLefschetzDataAtPrincipalLevels :=
  weakLefschetzData_of_holomorphic (MiddleDegreeVanishing.period_frames_holomorphic_of_uniformisation MiddleDegreeVanishing.uniformisationRelationIff_holds₂ MiddleDegreeVanishing.uniformisationSurjective_holds₄ MiddleDegreeVanishing.pullbackValueWellDefined_holds _root_.UnitaryShimuraModels.Done.per UnitarySimilitudeShimura.un0)
end MiddleDegreeVanishing.SG
end
end
