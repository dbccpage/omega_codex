import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.ArchimedeanConstants
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.ExponentFunction
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants)
open TotallyRealFunctoriality.Ba (ArchimedeanContinuousParameter ArchimedeanDiscreteParameter mN multisetDenominatorProduct ip)
section
variable {k k' : Fld} [NumberField k] [NumberField k'] (h : k ≤ k')
def φb (w : CP k') : k →+* ℂ := w.1.embedding.comp (incl h)
def bl (q : ArchimedeanDiscreteParameter k) (w : CP k') : ℤ := embeddingCases (fun _ => 0) (fun v => q.2 v) (fun v => -q.2 v) (φb h w)
def bz (p : ArchimedeanContinuousParameter k) (w : CP k') : ℂ := embeddingCases (fun v => p.1 v) (fun v => p.2 v) (fun v => p.2 v) (φb h w)
theorem differentiable_bz (w : CP k') : Differentiable ℂ fun p : ArchimedeanContinuousParameter k => bz h p w := by
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · simp only [bz, e, embeddingCases_real]; fun_prop
  · simp only [bz, e, embeddingCases_complex]; fun_prop
  · simp only [bz, e, embeddingCases_conj]; fun_prop
theorem heckeCharCompNorm_complex_component {χ : Hecke k} {q : ArchimedeanDiscreteParameter k} {p : ArchimedeanContinuousParameter k} (hi : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 p.1 q.2 p.2) (w : CP k') (y : ℂˣ) :
    ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).co w y : ℂ) = chC (bl h q w) (bz h p w) y := by
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_complex_component₂]
  show ((χ.χ (iE (φb h w) y) : ℂˣ) : ℂ) = _
  rcases emb_tri (φb h w) with ⟨v, e⟩ | ⟨v, e⟩ | ⟨v, e⟩
  · simp only [bl, bz, e, embeddingCases_real]
    rw [iE, embeddingCases_real, ← re_eq, ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.re_eq hi]
    exact LocalCoefficients.BaseChangeRankOne.chR_normSq_eq_chC _ _ y
  · simp only [bl, bz, e, embeddingCases_complex]
    rw [TotallyRealFunctoriality.InductionCentralCharacter.heckeChar_embedding_eq_complexComponent]
    exact ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq hi v y
  · simp only [bl, bz, e, embeddingCases_conj]
    rw [TotallyRealFunctoriality.InductionCentralCharacter.chi_iE_cnj_eq_co_uC, ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq hi v _, unitsConj_val, Loc.chC_conj _ _ y.ne_zero]
variable [IsTotallyComplex k']
theorem re_empty : IsEmpty (RP k') :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem induced_heckeCharCompNorm {χ : Hecke k} {q : ArchimedeanDiscreteParameter k} {p : ArchimedeanContinuousParameter k} (hi : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 p.1 q.2 p.2) :
    RankinSelbergTheory.Ind (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (fun _ _ => 0) (fun _ _ => 0) (fun w _ => bl h q w) fun w _ => bz h p w := by
  haveI := re_empty (k' := k')
  exact TotallyRealFunctoriality.RealPlaceInduction.ind_of _ _ _ _ _ (fun w => isEmptyElim w) (fun w y => heckeCharCompNorm_complex_component h hi w y)
variable {m : ℕ} (lT : CP k' → Fin m → ℤ) (zT : CP k' → Fin m → ℂ)
def T (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ := ∏ w, ∏ i, gC (lT w i + bl h q w) (zT w i + bz h p w) s
def tN (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ := ∏ w, ∏ i, TotallyRealFunctoriality.Ba.nC (lT w i + bl h q w) (zT w i + bz h p w) s
def tD (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : ℂ := ∏ w, ∏ i, TotallyRealFunctoriality.Ba.dC (lT w i + bl h q w) (zT w i + bz h p w) s
theorem T_eq (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) (s : ℂ) : T h lT zT q p s = tN h lT zT q p s / tD h lT zT q p s := by
  simp only [T, tN, tD, gC, TotallyRealFunctoriality.Ba.nC, TotallyRealFunctoriality.Ba.dC, Finset.prod_div_distrib]
theorem differentiable_tN (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => tN h lT zT q x.1 x.2 :=
  TotallyRealFunctoriality.Ba.mprod_d _ fun w => TotallyRealFunctoriality.Ba.mprod_d _ fun i =>
    ((RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int _).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => x.2 + (zT w i + bz h x.1 w))
      (differentiable_snd.add ((differentiable_const _).add ((differentiable_bz h w).comp differentiable_fst)))).const_mul _
theorem differentiable_tD (q : ArchimedeanDiscreteParameter k) : Differentiable ℂ fun x : ArchimedeanContinuousParameter k × ℂ => tD h lT zT q x.1 x.2 :=
  TotallyRealFunctoriality.Ba.mprod_d _ fun w => TotallyRealFunctoriality.Ba.mprod_d _ fun i =>
    (RankinSelbergTheory.GodementJacquetArchimedean.differentiable_iC_int _).comp (f := fun x : ArchimedeanContinuousParameter k × ℂ => 1 - x.2 - (zT w i + bz h x.1 w))
      (((differentiable_const _).sub differentiable_snd).sub ((differentiable_const _).add ((differentiable_bz h w).comp differentiable_fst)))
theorem eventually_gammaProduct_ne_zero (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) : ∀ᶠ s in codiscrete ℂ, tD h lT zT q p s ≠ 0 :=
  TotallyRealFunctoriality.Ba.multiset_prod_ne_zero_codiscrete Finset.univ.val _ fun w _ => TotallyRealFunctoriality.Ba.multiset_prod_ne_zero_codiscrete Finset.univ.val _ fun i _ => TotallyRealFunctoriality.Ba.eventually_codiscrete_dC_ne_zero _ _
variable {h lT zT}
theorem side_chi (hx : MbX) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) {lT : CP k' → Fin τ.rk → ℤ} {zT : CP k' → Fin τ.rk → ℂ}
    {e₀ u₀} (iT : RankinSelbergTheory.Ind τ.f e₀ u₀ lT zT) (d : ∀ σ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k σ.rk)
    (hdd : ∀ σ : CF k, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) (χ : Hecke k) (uχ : UH χ) {q : ArchimedeanDiscreteParameter k} {p : ArchimedeanContinuousParameter k}
    (hi : ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 p.1 q.2 p.2) :
    MeromorphicEq (fun s => (∏ᶠ v, c v) * T h lT zT q p s) fun s => mN X d q p s / multisetDenominatorProduct X d q p s := by
  haveI := re_empty (k' := k')
  obtain ⟨-, ic⟩ := ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd k χ _ _ _ _ uχ hi
  have uk : ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)).Unitary := by
    rw [Hecke.one_tw]
    exact BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm h uχ)
  obtain ⟨x, y, H⟩ := RankinSelbergTheory.Main.fe k' τ.rk 1 τ.f _ τ.2 one_pos hG.1 uk
  have g1 := H τ.f _ hG.1 uk (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have s1 := TotallyRealFunctoriality.Ba.side hx h hG d hdd χ uχ ⟨_, _, _, _⟩ ic g1
  have i2 : RankinSelbergTheory.Ind ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ)) (fun _ _ => 0) (fun _ _ => 0) (fun w _ => bl h q w) fun w _ => bz h p w := by
    rw [Hecke.one_tw]; exact induced_heckeCharCompNorm h hi
  have e1 := (hx k' τ.rk 1 τ.f _ _ _ _ _ _ _ _ _ x y τ.2 one_pos hG.1 uk iT i2 g1).trans
    (MeromorphicEq.of_eq fun s => TotallyRealFunctoriality.InductionCentralCharacter.gP_eq_prod_gC _ _ _ _ _ _ _ _ s)
  refine MeromorphicEq.trans ?_ s1
  refine MeromorphicEq.mul MeromorphicEq.rfl (MeromorphicEq.symm (e1.trans (MeromorphicEq.of_eq fun s => ?_)))
  simp only [T, Fin.prod_univ_one]
theorem side_all (hx : MbX) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) {τ : CF k'} {X : Isob k} {c} (hG : IsExactInductionWithConstants h τ X c) {lT : CP k' → Fin τ.rk → ℤ}
    {zT : CP k' → Fin τ.rk → ℂ} {e₀ u₀} (iT : RankinSelbergTheory.Ind τ.f e₀ u₀ lT zT) (d : ∀ σ : CF k, TotallyRealFunctoriality.Ba.InducedArchimedeanData k σ.rk)
    (hdd : ∀ σ : CF k, RankinSelbergTheory.Ind σ.f (d σ).e (d σ).u (d σ).l (d σ).z) (q : ArchimedeanDiscreteParameter k) (p : ArchimedeanContinuousParameter k) :
    MeromorphicEq (fun s => (∏ᶠ v, c v) * T h lT zT q p s) fun s => mN X d q p s / multisetDenominatorProduct X d q p s := by
  set Cc := ∏ᶠ v, c v
  let W : ArchimedeanContinuousParameter k × ℂ → ℂ := fun x => Cc * tN h lT zT q x.1 x.2 * multisetDenominatorProduct X d q x.1 x.2 - mN X d q x.1 x.2 * tD h lT zT q x.1 x.2
  have Wd : Differentiable ℂ W := (((differentiable_const _).fun_mul (differentiable_tN h lT zT q)).fun_mul (TotallyRealFunctoriality.Ba.differentiable_mD X d q)).fun_sub
    ((TotallyRealFunctoriality.Ba.differentiable_mN X d q).fun_mul (differentiable_tD h lT zT q))
  have h1 : ∀ t ∈ {t : (RP k → ℝ) × (CP k → ℝ) | ∃ χ : Hecke k, ArchimedeanWhittakerTheory.UHe χ ∧
      ArchimedeanWhittakerTheory.HasHeckeInfinityType χ q.1 (fun w => t.1 w * Complex.I) q.2 fun w => t.2 w * Complex.I}, ∀ s, W (ip t, s) = 0 := fun t ht s => by
    obtain ⟨χ, uχ, iχ⟩ := ht
    have H := side_chi (p := ip t) hx hG iT d hdd χ uχ iχ
    have E : MeromorphicEq (fun s => W (ip t, s)) fun _ => 0 := by
      filter_upwards [H, TotallyRealFunctoriality.Ba.eventually_codiscrete_mD_ne_zero X d q (ip t), eventually_gammaProduct_ne_zero h lT zT q (ip t)] with s e a b
      rw [T_eq] at e
      field_simp at e
      show Cc * tN h lT zT q (ip t) s * multisetDenominatorProduct X d q (ip t) s - mN X d q (ip t) s * tD h lT zT q (ip t) s = 0
      linear_combination e
    exact congrFun (E.eq_of_cont (Wd.continuous.comp (by fun_prop)) continuous_const) s
  have h2 : ∀ s, W (p, s) = 0 := fun s =>
    TotallyRealFunctoriality.Ba.van (fun p => W (p, s)) (Wd.comp (by fun_prop)) _ (hd k q.1 q.2) (fun t ht => h1 t ht s) p
  filter_upwards [TotallyRealFunctoriality.Ba.eventually_codiscrete_mD_ne_zero X d q p, eventually_gammaProduct_ne_zero h lT zT q p] with s a b
  have := h2 s
  simp only [W] at this
  rw [T_eq]
  field_simp
  linear_combination this
end
end UnitaryConverseTheorem.SolubleBaseChangeInduction.NormCharacterParameters
