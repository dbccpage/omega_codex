import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.BaseDataWithPowers
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.HomomorphismsForSubfields
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.FiniteExtension
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.IntegralMatrices
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.Statement

noncomputable section

open Classical

namespace PadicSections.G.BaseDataExistence

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B

theorem paP (hPh : TowerPairFourthStep) (hGx : ZarhinThetaJacobians.FunctionFieldBecomesCurve) (hJac : ThetaVarieties.Jac) (hUpJ : UpJ) (hBcK : BcK) (hAlgebraicBaseChangeProperty : AlgebraicBaseChangeProperty)
    (hTlE : ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) (hPwE : PwE) (hGdn : Gdn) (hT8J : T8J) (hCzJ : CzJ) (hGcJ : ZarhinThetaJacobians.JacobianHasGeneratingPoints) (hLv0 : TowerLevelProperty)
    (hGE : NonHyperellipticDiagonalPair.GenEx) (hGU : NonHyperellipticDiagonalPair.HGenUp) : PadicSections.G.BaseDataWithPowers.PaP := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn
  have hp : p.Prime := Fact.out
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨J', hJ'⟩ := hN
  obtain ⟨⟨J, hJ⟩, -⟩ := hLv0 p l K k hl hK 𝒯 h𝒯 N ⟨J', hJ'⟩
  have hFE' : B.IsFunField k (fx k 𝒯.ρ' N) := by rw [hJ']; exact (h𝒯.2.1.2 J').1
  have hFE : B.IsFunField k (fx k 𝒯.ρ N) := by rw [hJ]; exact (h𝒯.1.2 J).1
  obtain ⟨g₀, hg₀2, hg₀⟩ := h𝒯.2.2.2.1
  have hFB : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h0 := (h𝒯.2.1.2 ∅).1
    rwa [Finset.coe_empty] at h0
  have hle : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) ≤ fx k 𝒯.ρ' N := by
    apply IntermediateField.adjoin.mono
    intro x hx g hg
    apply hx
    rw [hJ'] at hg
    simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
    exact ⟨hg.1, fun y hy => absurd hy (by simp)⟩
  obtain ⟨g', hg'⟩ := hGE k (fx k 𝒯.ρ' N) inferInstance hFE'
  have hg'2 : (2 : ℤ) ≤ (g' : ℤ) := hGU k _ _ inferInstance hFB hFE' (IntermediateField.inclusion hle)
    (g₀ : ℤ) (g' : ℤ) hg₀ hg' (by exact_mod_cast hg₀2)
  obtain ⟨K₁, hfin, F₀, F₀', -, hF₀', -⟩ := hPh p l K k hl hK 𝒯 h𝒯 (fx k 𝒯.ρ N) (fx k 𝒯.ρ' N) hFE hFE' ∅ ∅
  haveI := hfin
  have hUK : IsUniversalDomain p K₁ k Ω := by
    refine ⟨charP_of_injective_algebraMap (algebraMap K K₁).injective p, ?_, hU1.2.2.1, hU1.2.2.2⟩
    haveI : Algebra.IsAlgebraic K k := hU1.2.1.isAlgebraic
    exact ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) (L := K₁) (A := k)⟩
  have hfgK₁ := PadicSections.G.FinitelyGeneratedOfFinite.fg_of_fin K₁ hK
  obtain ⟨K1, hK1, hfd1, H1⟩ := hGx p K₁ k Ω hp hUK (fx k 𝒯.ρ' N) F₀' g' hFE' hg' (by omega) hF₀'
  haveI := hfd1
  obtain ⟨C, j, e, hCmd, -, hLk⟩ := H1 K1 hK1 le_rfl hfd1
  let ek : k ≃ₐ[K₁] (k0 K₁ k Ω) := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K₁ k Ω)
  let φ0 : ↥K1 →ₐ[K₁] k := ek.symm.toAlgHom.comp (IntermediateField.inclusion hK1)
  letI : Algebra ↥K1 k := φ0.toRingHom.toAlgebra
  haveI : IsScalarTower K₁ ↥K1 k := IsScalarTower.of_algebraMap_eq fun c => (φ0.commutes c).symm
  haveI : IsScalarTower ↥K1 k Ω := IsScalarTower.of_algebraMap_eq fun x => by
    change (x : Ω) = algebraMap k Ω (ek.symm (IntermediateField.inclusion hK1 x))
    have := congrArg Subtype.val (ek.apply_symm_apply (IntermediateField.inclusion hK1 x))
    exact this.symm
  have hk0 : k0 (↥K1) k Ω = IntermediateField.extendScalars hK1 := by
    ext x
    rw [IntermediateField.mem_extendScalars]
    simp only [k0, AlgHom.mem_fieldRange, IsScalarTower.coe_toAlgHom']
  rw [← hk0] at hLk
  have hUm2 : IsUniversalDomain p K1 k Ω := ZarhinThetaJacobians.universalDomainFiniteExtension_holds p K₁ K1 k Ω hUK hfd1
  have hfg2 := ZarhinThetaJacobians.zKOfFg_holds K₁ K1 hfd1 hfgK₁
  obtain ⟨T'', ⟨Φ, d, η, iJ, hJd⟩, hOK⟩ := hJac p K1 k Ω hp hUm2 C hCmd
  obtain ⟨-, hUpMd, hUpJd, hUpLk⟩ := hUpJ p K1 k Ω hp hUm2 C
  have hMd' := hUpMd hCmd
  let Φ' : (Cv.curveAlgebraicBaseChange k C).Frm := ⟨Φ.t, Φ.ht, Φ.lt, Φ.strictTotalOrder, Φ.D₀, Φ.hdeg, Φ.hℓ⟩
  have hJ' := hUpJd hCmd.1 T'' Φ d η iJ hJd Φ' rfl rfl rfl
  have hLk' := hUpLk hCmd.1 g' _ j e hLk
  have hLk'' : ZarhinThetaJacobians.CarriesFunctionFieldToCurve (Cv.curveAlgebraicBaseChange k C) (k0 k k Ω) (Cv.curveAlgebraicBaseChange k C).g j e := by rw [hLk'.2.1]; exact hLk'
  obtain ⟨-, hyp227, -, -, -, -⟩ := hBcK p K1 k Ω hp hUm2 _ T'' hOK
  obtain ⟨ζ, hZt⟩ := ZarhinThetaJacobians.exists_isCompatibleRootsOfUnity₂ p l K k Ω hp hU1 hl
  obtain ⟨⟨ι₀, Ψ, hTl⟩, -⟩ := hTlE p K1 k Ω hp hUm2 C.g C.g T'' T'' hOK hOK l ζ hl hZt
  obtain ⟨q, Ef, z, hGc⟩ := hGcJ p K1 k Ω hp hUm2 C hCmd T'' Φ d η iJ hJd hOK
  have hT8 := hT8J p k k Ω hp hU2 (Cv.curveAlgebraicBaseChange k C) hMd' (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T'') ⟨Φ', d, η, iJ, hJ'⟩ hyp227
  have hCz := hCzJ p k k Ω hp hU2 (Cv.curveAlgebraicBaseChange k C) hMd' (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T'') ⟨Φ', d, η, iJ, hJ'⟩ hyp227
  refine ⟨⟨Cv.curveAlgebraicBaseChange k C, j, e⟩, ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T'', Φ', d, η, iJ, ζ, ι₀, Ψ, ⟨hFE', hMd', hLk''⟩, hJ', hyp227, hZt,
    hTl, fun r => ?_⟩
  obtain ⟨T', ι, pr, q', E', z', hOKT', hGcT', hPw, hT8', hCz', hPwK⟩ :=
    hPwE p K1 k Ω hp hUm2 _ T'' hOK q Ef z hGc hT8 hCz r
  obtain ⟨-, hOKup', hSec', -, -, -⟩ := hBcK p K1 k Ω hp hUm2 _ T' hOKT'
  have hAd := (hAlgebraicBaseChangeProperty p K1 k Ω hp hUm2 _ T'' hOK _ T' hOKT').2
  have hD := fun (c : Fin (r + 1) → ℤ_[l]) (hc : LinearIndependent ℤ c) =>
    hGdn p K1 k Ω hp hUm2 _ T'' hOK _ T' hOKT' hfg2 l ζ (Fin (2 * C.g)) ι₀ Ψ hl hZt hTl q Ef z hGc
      q' E' z' hGcT' r ι pr hPw c hc
  refine ⟨ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T', ι, pr, hOKup', hT8', hCz', ⟨fun i => (hAd _ _).2 (hPw.1 i), hPw.2.1, hPw.2.2⟩,
    hPwK, fun c hc => fun m hm f hf hf0 => ?_⟩
  exact hD c hc m hm f (by rw [← hSec' m 0]; exact hf) hf0

end PadicSections.G.BaseDataExistence
