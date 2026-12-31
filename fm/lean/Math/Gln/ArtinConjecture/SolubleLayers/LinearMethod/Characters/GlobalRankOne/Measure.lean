import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.ZetaOperator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.ReciprocityComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalModelCover
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.CharacterCase.GlobalRankOne
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc Op
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K]

theorem vec_eq {K : PField p} [FiniteDimensional ℚ_[p] K] {𝔈 : Curve p} {F : Loc.Model 𝔈 K} {a} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} (c : CharacterCase.Cover F s) {t χ l}
    (pos : F.PosOn t .one χ) {ψ : K →*₀ ℂ_[p]} (e : ∀ u, (χ u : ℂ_[p]) = ψ u) (w : C.Rec.HasIntegerWeights ψ l) (cr : ∀ τ, 1 ≤ l τ ↔ τ ∈ Set.range (C.Rec.emb K ∘ s t)) (u : Kˣ) (i) :
    ψ u * c.G.act u (c.G.bracket 𝔈.toRoots (C.Rec.emb K ∘ s t) (c.v t) (C.Rec.onUnits (C.Rec.smooth ψ l)) l) (c.e i) =
      (c.sign t : ℤ) * F.t t .one χ (fun g => Φ₀ (GeneralLinearGroup.scalar _ u * g * 1)) i default default := by
  have hl σ : l (cEmb σ) = integerWeights χ σ := (congrFun (isAlg_algHom fun σ => l (cEmb σ)).2 σ).symm.trans <| congrArg (Function.invFun _) <|
    wt_congr (((Units.continuous_val.tendsto (1 : Kˣ)).eventually w).mono fun u h => Units.ext <| by
      rw [e, h, algHom_apply, C.Rec.algChar, ← cEmb_bijective.prod_comp]; rfl) σ
  have b := c.bracket t χ l pos hl default default
  rw [LocalModelProperties.extendByZeroFromUnits_eq e (by simp), C.Rec.Cover.F, smul_smul, Fintype.prod_of_injective _ (c.base t).inj _ (fun τ => ((l τ - 1).toNat.factorial : ℂ_[p]))
    (fun τ h => by rw [show (l τ - 1).toNat = 0 by have := mt (cr τ).1 h; omega]; simp) (by intro; rfl), ← Finset.prod_mul_distrib] at b
  have := c.act (GeneralLinearGroup.scalar _ u) _ (((c.sign t : ℤ) : ℂ_[p]) • F.tM t .one χ Φ₀ default default) b i
  have h (g : GL (Fin 1) ℂ_[p]) (x y) : Weight.one.rep g x y = 1 := by
    change ((g.det ^ (0 : ℤ) : ℂ_[p]ˣ) : ℂ_[p]) * evalMat g.1 1 = 1
    simp
  have lc g x y : Weight.one.loc χ g x y = χ g.det := by simp [Weight.twist, Weight.tens, h]
  refine (congrArg _ this).trans ?_
  rw [← pos.act_t (isCc_Φ₀ K), map_smul]
  simp only [mul_apply, Fintype.sum_unique, lc, Loc.Model.act_t_apply, map_one, Units.val_one, one_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, e]
  exact (mul_rotate' _ _ _)

end ArtinSoluble.L.CharacterCase.GlobalRankOne
