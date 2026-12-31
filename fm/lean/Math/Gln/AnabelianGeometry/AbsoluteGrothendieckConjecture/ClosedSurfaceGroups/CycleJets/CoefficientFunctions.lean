import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CycleJets.FiniteSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.DualityForm.InversionEquivariant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.SemilinearReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ScalarModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.IwasawaAlgebraModules.BinomialSeries.Main

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.WeightLinearAlgebra AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem multiIndexTotalDegree_eq_degree (I : Fin h →₀ ℕ) : multiIndexTotalDegree I = I.degree := rfl

theorem cycleJet_lo_iff (j : ℕ) (f : padicIntMvPowerSeries p h) :
    (j : ℕ∞) ≤ f.order ↔ ∀ I : Fin h →₀ ℕ, multiIndexTotalDegree I < j → coeff I f = 0 :=
  ⟨fun hf I hI => coeff_of_lt_order (lt_of_lt_of_le (by rw [← multiIndexTotalDegree_eq_degree]; exact_mod_cast hI) hf),
    fun hf => nat_le_order fun I hI => hf I hI⟩

theorem le_order_mul_left₂ {j : ℕ} (g : padicIntMvPowerSeries p h) {f : padicIntMvPowerSeries p h} (hf : (j : ℕ∞) ≤ f.order) :
    (j : ℕ∞) ≤ (g * f).order := (hf.trans le_add_self).trans le_order_mul

theorem le_order_finset_sum {j : ℕ} {ι : Type} (s : Finset ι) (f : ι → padicIntMvPowerSeries p h) (hf : ∀ i, (j : ℕ∞) ≤ (f i).order) :
    (j : ℕ∞) ≤ (∑ i ∈ s, f i).order := by
  rw [cycleJet_lo_iff]
  intro I hI
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => (cycleJet_lo_iff j _).1 (hf i) I hI

theorem le_order_galois_subst {j : ℕ} (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) {f : padicIntMvPowerSeries p h} (hf : (j : ℕ∞) ≤ f.order) :
    (j : ℕ∞) ≤ (openActionSubst p act σ f).order := by
  refine le_trans ?_ (le_order_subst (galoisSubstSeries_hasSubst (openActionMatrix act) σ) f)
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (galoisSubstSeries p (openActionMatrix act) σ i).order :=
    le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.2 (galoisSubstSeries_const _ σ i)
  calc (j : ℕ∞) = 1 * j := (one_mul _).symm
    _ ≤ _ := mul_le_mul' h1 hf

theorem constantCoeff_groupLike (a : Fin h → ℤ_[p]) : constantCoeff (th p a) = 1 := by
  unfold th
  rw [map_prod]
  exact Finset.prod_eq_one fun i _ => constantCoeff_padicBinomialPow_eq_one i _

def galoisSubstLinearMap (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) : padicIntMvPowerSeries p h →ₗ[ℤ_[p]] padicIntMvPowerSeries p h :=
  (substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst (openActionMatrix act) σ)).toLinearMap

theorem subL_apply (act : OpenInertiaAction p h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    galoisSubstLinearMap act σ f = openActionSubst p act σ f := (congrFun (openActionSubst_eq_galoisSubstRingHom act σ) f).symm

theorem inertia_smul_zc (σ : padicInertiaSubgroup p) (a : ℤ_[p]) : σ • GaussFieldAbelConverse.zc p a = GaussFieldAbelConverse.zc p a :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p) σ a

variable {X ι : Type}

def coeffFunctionSpan (j : ℕ) (ev : X → ι → padicIntMvPowerSeries p h) : Submodule ℂ_[p] (X → ℂ_[p]) :=
  Submodule.span ℂ_[p] {φ | ∃ (r : ι) (I : Fin h →₀ ℕ), multiIndexTotalDegree I < j ∧ φ = fun x => GaussFieldAbelConverse.zc p (coeff I (ev x r))}

theorem finiteDimensional_coeffFunctions [Fintype ι] (j : ℕ) (ev : X → ι → padicIntMvPowerSeries p h) : FiniteDimensional ℂ_[p] (coeffFunctionSpan j ev) := by
  refine FiniteDimensional.span_of_finite _ ?_
  refine ((Set.finite_univ (α := ι)).prod (Finsupp.finite_of_degree_lt (σ := Fin h) j)).image
    (fun q => fun x => GaussFieldAbelConverse.zc p (coeff q.2 (ev x q.1))) |>.subset ?_
  rintro _ ⟨r, I, hI, rfl⟩
  exact ⟨(r, I), ⟨trivial, hI⟩, rfl⟩

theorem coeff_linear_map_mem_coeffFunctions [Fintype ι] {j : ℕ} (ev : X → ι → padicIntMvPowerSeries p h) (L : (ι → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h)
    (hL : ∀ m, (∀ r, (j : ℕ∞) ≤ (m r).order) → (j : ℕ∞) ≤ (L m).order) (I : Fin h →₀ ℕ) (hI : multiIndexTotalDegree I < j) :
    (fun x => GaussFieldAbelConverse.zc p (coeff I (L (ev x)))) ∈ coeffFunctionSpan j ev := by
  classical
  let S := (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset
  have key : ∀ m : ι → padicIntMvPowerSeries p h, coeff I (L m) =
      ∑ r, ∑ J ∈ S, coeff J (m r) * coeff I (L (Pi.single r (monomial J 1))) := by
    intro m
    have h0 := (cycleJet_lo_iff j _).1 (hL (m - ∑ r, ∑ J ∈ S, coeff J (m r) • Pi.single r (monomial J (1 : ℤ_[p])))
      fun r => (cycleJet_lo_iff j _).2 fun J hJ => by
        have hJS : J ∈ S := (Set.Finite.mem_toFinset _).2 hJ
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, map_sub, map_sum, map_smul]
        rw [Finset.sum_eq_single r (fun r' _ hr => by simp [Pi.single_eq_of_ne hr.symm]) (by simp),
          Finset.sum_eq_single J (fun J' _ hJ' => by simp [coeff_monomial, hJ'.symm]) (fun hh => absurd hJS hh)]
        simp) I hI
    simp only [map_sub, map_sum, map_smul, smul_eq_mul] at h0
    exact sub_eq_zero.1 h0
  have : (fun x => GaussFieldAbelConverse.zc p (coeff I (L (ev x)))) = ∑ r, ∑ J ∈ S,
      GaussFieldAbelConverse.zc p (coeff I (L (Pi.single r (monomial J 1)))) • fun x => GaussFieldAbelConverse.zc p (coeff J (ev x r)) := by
    funext x
    rw [key, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [map_mul, mul_comm]
    rfl
  rw [this]
  exact Submodule.sum_mem _ fun r _ => Submodule.sum_mem _ fun J hJ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨r, J, (Finsupp.finite_of_degree_lt (σ := Fin h) j).mem_toFinset.1 hJ, rfl⟩)

theorem coeff_linear_comb_mem_coeffFunctions [Fintype ι] {j : ℕ} (ev : X → ι → padicIntMvPowerSeries p h) (g : ι → padicIntMvPowerSeries p h) (I : Fin h →₀ ℕ)
    (hI : multiIndexTotalDegree I < j) : (fun x => GaussFieldAbelConverse.zc p (coeff I (∑ r, g r * ev x r))) ∈ coeffFunctionSpan j ev := by
  let L : (ι → padicIntMvPowerSeries p h) →ₗ[ℤ_[p]] padicIntMvPowerSeries p h :=
    { toFun := fun m => ∑ r, g r * m r
      map_add' := fun m m' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c m => by simp [Finset.smul_sum] }
  exact coeff_linear_map_mem_coeffFunctions ev L (fun m hm => le_order_finset_sum _ _ fun r => le_order_mul_left₂ _ (hm r)) I hI

theorem smul_comp_mem_coeffFunctions {j : ℕ} (ev : X → ι → padicIntMvPowerSeries p h) (σ : padicInertiaSubgroup p) (a : X → X)
    (ha : ∀ r I, multiIndexTotalDegree I < j → (fun x => GaussFieldAbelConverse.zc p (coeff I (ev (a x) r))) ∈ coeffFunctionSpan j ev) :
    ∀ f ∈ coeffFunctionSpan j ev, (fun x => σ • f (a x)) ∈ coeffFunctionSpan j ev := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r, I, hI, rfl⟩ := hf
    simp only [inertia_smul_zc]
    exact ha r I hI
  | zero =>
    have : (fun x => σ • (0 : X → ℂ_[p]) (a x)) = 0 :=
      funext fun _ => map_zero (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ)
    rw [this]
    exact Submodule.zero_mem _
  | add f g _ _ hf hg =>
    have : (fun x => σ • (f + g) (a x)) = (fun x => σ • f (a x)) + fun x => σ • g (a x) :=
      funext fun _ => map_add (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _
    rw [this]
    exact Submodule.add_mem _ hf hg
  | smul c f _ hf =>
    have : (fun x => σ • (c • f) (a x)) = (σ • c) • fun x => σ • f (a x) :=
      funext fun _ => inertia_smul_mul σ _ _
    rw [this]
    exact Submodule.smul_mem _ _ hf

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CycleJets
