import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TrivialCharacterBasis.IndependentFamilies
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.CharacterSplitting.Annihilator

namespace AbsoluteGrothendieck.WeightTowerSplitting.Cons
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas AbsoluteGrothendieck.WeightTowerSplitting.Ext MvPowerSeries Matrix Module
open AbsoluteGrothendieck.L0 (dZ form)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

def co_v (A : ChainFormData p) (z : A.P) : Fin A.R → ℂ_[p] := fun r => ev p 1 (z r)
def co_x (A : ChainFormData p) (l : Fin A.h) : Fin A.R → ℂ_[p] := fun r => GaussFieldAbelConverse.zc p (A.δ r l)

theorem lin_th_sub_one (z : Fin A.h → ℤ_[p]) (l : Fin A.h) : lin p (th p z - 1) l = z l := by
  have h := congrFun ((w64_GR p A.h).2.2.1 z).2 l
  simp only [lin] at h ⊢
  rw [map_sub, ap_th_grp, h, coeff_one, if_neg (by simp)]
  simp

theorem latticeForm_dotProduct_eq_lin_d (l : Fin A.h) (y : A.P) : co_x A l ⬝ᵥ co_v A y = GaussFieldAbelConverse.zc p (lin p (A.d y) l) := by
  have h1 : lin p (A.d y) l = ∑ r, lin p (y r * (th p (A.δ r) - 1)) l := by
    simp only [lin, ChainFormData.d, dZ, map_sum]
  rw [h1, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(w64_GR p A.h).2.2.2.2.1, map_sub, map_one, ap_th_grp, ((w64_GR p A.h).2.2.1 _).1, sub_self, zero_smul,
    add_zero, Pi.smul_apply, ← ap_th_grp, lin_th_sub_one, smul_eq_mul, map_mul, co_v, ev_one_eq_constantCoeff₂, mul_comm]
  rfl

theorem latticeForm_dotProduct_eq_ite {e : Fin A.h → A.P} (he : ∀ l, A.d (e l) = X l) (l k : Fin A.h) :
    co_x A l ⬝ᵥ co_v A (e k) = if l = k then 1 else 0 := by
  rw [latticeForm_dotProduct_eq_lin_d, he]
  by_cases h : l = k
  · simp [lin, h, coeff_X]
  · simp [lin, h, coeff_X, Finsupp.single_left_inj]

theorem linearIndependent_latticeForm {e : Fin A.h → A.P} (he : ∀ l, A.d (e l) = X l) : LinearIndependent ℂ_[p] (co_x A) := by
  refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
  have := congrArg (· ⬝ᵥ co_v A (e k)) hc
  simpa [sum_dotProduct, latticeForm_dotProduct_eq_ite he] using this

theorem linearIndependent_value_of_smul_rho_eq_sum (hA : A.Ok) {e : Fin A.h → A.P} (he : ∀ l, A.d (e l) = X l) {g : LA} {m : Fin A.h → A.P}
    (hg : constantCoeff g ≠ 0) (hm : g • A.ρ = ∑ l, (X l : LA) • m l) :
    LinearIndependent ℂ_[p] (co_v A ∘ m) := by
  have h1 : ∀ l, co_v A (m l) = ev p 1 g • fun r => GaussFieldAbelConverse.zc p (lin p (A.ρ r) l) := by
    intro l
    funext r
    have h2 := congrArg (fun f => lin p f l) (congrFun hm r)
    have h3 : lin p ((∑ l, (X l : LA) • m l) r) l = ∑ k, lin p (X k * m k r) l := by
      simp only [lin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
    simp only [h3, Pi.smul_apply, smul_eq_mul, (w64_GR p A.h).2.2.2.2.1, ex_rho_const hA] at h2
    rw [Finset.sum_eq_single l (fun k _ hk => by simp [lin, coeff_X, Finsupp.single_left_inj, hk.symm])
      (by simp)] at h2
    simp [lin, coeff_X] at h2
    simp only [co_v, ev_one_eq_constantCoeff₂, Pi.smul_apply, smul_eq_mul, ← map_mul, lin, h2]
  have h4 : ∀ l, A.B.map (ev p 1) *ᵥ co_v A (m l) = (-ev p 1 g) • co_x A l := by
    intro l
    funext i
    rw [h1, mulVec_smul, Pi.smul_apply, ex_lin_rho hA, ex_B_rho hA, lin_th_sub_one]
    simp [co_x]
  have hg' : ev p 1 g ≠ 0 := by
    rw [ev_one_eq_constantCoeff₂]
    exact fun h => hg (PadicInt.coe_eq_zero.1 ((map_eq_zero (algebraMap ℚ_[p] ℂ_[p])).1 h))
  refine Fintype.linearIndependent_iff.2 fun c hc k => ?_
  have h5 := congrArg (fun v => (A.B.map (ev p 1) *ᵥ v) ⬝ᵥ co_v A (e k)) hc
  simpa [mulVec_sum, mulVec_smul, h4, sum_dotProduct, latticeForm_dotProduct_eq_ite he, hg'] using h5

theorem co_B_unit (hA : A.Ok) : IsUnit (A.B.map (ev p 1)).det := by
  rw [show (ev p 1 : LA → ℂ_[p]) = torsionEvalHom ap_tor_one from funext fun f => (torsionEvalHom_apply _ f).symm,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact hA.2.1.map _

theorem co_dim {act : OpenInertiaAction p A.h} (hA : A.Ok) (hP : A.Plus act) {e : Fin A.h → A.P}
    (he : ∀ l, A.d (e l) = X l) : finrank ℂ_[p] (A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1 : Submodule ℂ_[p] _) + A.h = A.R ∧
      finrank ℂ_[p] (A.radicalAt 1) = A.h ∧ ∀ l, ∀ z ∈ A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1, co_x A l ⬝ᵥ z = 0 := by
  have h1 : CharacterSplitting.sh_ann (A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1) = Submodule.span ℂ_[p] (Set.range (co_x A)) := by
    ext x
    rw [CharacterSplitting.sh_ann_sup, Submodule.mem_inf, CharacterSplitting.sh_mem_ann, CharacterSplitting.sh_mem_ann, ← hP.2,
      Submodule.mem_span_range_iff_exists_fun]
    refine exists_congr fun c => ?_
    rw [eq_comm, funext_iff, funext_iff]
    simp [form, co_x, mul_comm]
  have h2 := CharacterSplitting.sh_finrank_ann (A.SpanOfValuesAt 1 ⊔ A.orthogonalComplementAt 1)
  rw [h1, finrank_span_eq_card (linearIndependent_latticeForm he), Fintype.card_fin] at h2
  let ε := LinearEquiv.ofInjectiveEndo (A.B.map (ev p 1)).mulVecLin
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 (co_B_unit hA)))
  have h3 : A.orthogonalComplementAt 1 = (CharacterSplitting.sh_ann (A.SpanOfValuesAt 1)).comap (ε : _ →ₗ[ℂ_[p]] _) := by
    ext v
    rw [mem_orthogonalComplementAt, inv_one, Submodule.mem_comap, CharacterSplitting.sh_mem_ann]
    exact forall₂_congr fun w _ => by rw [dotProduct_comm]; rfl
  have h4 : finrank ℂ_[p] (A.orthogonalComplementAt 1) = finrank ℂ_[p] (CharacterSplitting.sh_ann (A.SpanOfValuesAt 1)) := by
    rw [h3, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  have h5 := CharacterSplitting.sh_finrank_ann (A.SpanOfValuesAt 1)
  have h6 := Submodule.finrank_sup_add_finrank_inf_eq (A.SpanOfValuesAt 1) (A.orthogonalComplementAt 1)
  refine ⟨by omega, by unfold ChainFormData.radicalAt; omega, fun l => ?_⟩
  rw [← CharacterSplitting.sh_mem_ann, h1]
  exact Submodule.subset_span ⟨l, rfl⟩

end
end AbsoluteGrothendieck.WeightTowerSplitting.Cons
