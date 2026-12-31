import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.HeckeInfinityType
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.InfinitesimalBaseChange.GammaDivisor
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.HeckeCharacters
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TotallyRealModularity.BaseChangeInfinitesimalCharacter
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
open AutomorphicRepresentationsGL hiding WBC
open ComplexEmbedding (conjugate)
variable {k K : Fld} [NumberField k] [NumberField K]

theorem infI_of_isReal (A : Isob k) (φ : k →+* ℂ) (hr : (InfinitePlace.mk φ).IsReal) :
    isobaricInfinitesimalCharacter A φ = pz (restrictRealParameterToComplex (TotallyRealFunctoriality.realParameterOfSum A ⟨_, hr⟩)) := by
  simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.realParameterOfSum, Cusp.inf, dif_pos hr, pz, restrictRealParameterToComplex, Multiset.bind_assoc, Multiset.map_bind]

theorem infI_of_not_isReal (A : Isob k) (φ : k →+* ℂ) (hr : ¬ (InfinitePlace.mk φ).IsReal) (w : CP k) (hw : InfinitePlace.mk φ = w.1) :
    isobaricInfinitesimalCharacter A φ = if φ = w.1.embedding then pz (TotallyRealFunctoriality.coI A w) else antiholomorphicExponents (TotallyRealFunctoriality.coI A w) := by
  obtain ⟨w0, hw0⟩ := w
  simp only at hw
  subst hw
  simp only [isobaricInfinitesimalCharacter, TotallyRealFunctoriality.coI, Cusp.inf, dif_neg hr]
  split_ifs <;> simp only [pz, antiholomorphicExponents, Multiset.map_bind]

theorem qz_resRC_eq_pz (X : Multiset (SymmetricPowerDeduction.RI × ℝ)) : antiholomorphicExponents (restrictRealParameterToComplex X) = pz (restrictRealParameterToComplex X) := by
  simp only [antiholomorphicExponents, pz, restrictRealParameterToComplex, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨c | c, x⟩ := a
  · simp
  · simpa [sub_eq_add_neg, neg_div] using Multiset.pair_comm _ _

theorem inf_tr (rr : TotallyRealFunctoriality.ReRes) [IsTotallyReal k] (h : k ≤ K) (tK : TotallyRealFunctoriality.IsTotallyRealOrCM₂ K) {A : Isob k} {A' : Isob K}
    (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') (φ : K →+* ℂ) : isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h)) := by
  have hv : (InfinitePlace.mk (φ.comp (incl h))).IsReal := IsTotallyReal.isReal _
  obtain ⟨r1, r2⟩ := rr k K h A A' tK uA uA' W
  have e : (InfinitePlace.mk φ).comap (incl h) = InfinitePlace.mk (φ.comp (incl h)) := InfinitePlace.comap_mk _ _
  by_cases hr : (InfinitePlace.mk φ).IsReal
  · rw [infI_of_isReal A' φ hr, infI_of_isReal A _ hv, r1 ⟨_, hv⟩ ⟨_, hr⟩ e]
  · let w : CP K := ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 hr⟩
    rw [infI_of_not_isReal A' φ hr w rfl, infI_of_isReal A _ hv, r2 ⟨_, hv⟩ w e]
    split_ifs
    · rfl
    · exact qz_resRC_eq_pz _

theorem multiset_bind_finset_sum {ι α β : Type} (T : Finset ι) (s : ι → Multiset α) (f : α → Multiset β) :
    (∑ i ∈ T, s i).bind f = ∑ i ∈ T, (s i).bind f := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => simp [Finset.sum_insert ha, Multiset.add_bind, ih]

section cm
variable [IsCMField K]
theorem inf_chr {μ : Hecke K} {z : ℂ} (φ : K →+* ℂ) (h : ∀ y : ℂˣ, (μ.co (wOf φ) y : ℂ) = chC 0 z y) :
    μ.cusp.inf φ = {z} := by
  have hc := Hecke.complexParam_cusp_eq (LocalHarmonicAnalysis.locAll.2.1 : T.LocInf) μ (wOf φ) 0 z h
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr]
  split_ifs
  · show pz (μ.cusp.parC (wOf φ)) = _
    rw [hc]; simp [pz]
  · show antiholomorphicExponents (μ.cusp.parC (wOf φ)) = _
    rw [hc]; simp [antiholomorphicExponents]

theorem inf_twist_eq_map_add {n : ℕ} (π : Cusp K (Fin n)) {μ : Hecke K} {z : ℂ} (φ : K →+* ℂ)
    (h : ∀ y : ℂˣ, (μ.co (wOf φ) y : ℂ) = chC 0 z y) : (π.tw μ).inf φ = (π.inf φ).map (· + z) := by
  have hc := ArchimedeanWhittakerTheory.TemperednessPoleOrders.complexParameter_twist π μ (wOf φ) 0 z h
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  simp only [Cusp.inf, dif_neg hr]
  split_ifs
  · show pz ((π.tw μ).parC (wOf φ)) = (pz (π.parC (wOf φ))).map _
    rw [hc]; simp only [pz, Multiset.map_map, Function.comp]
    refine Multiset.map_congr rfl fun a _ => ?_
    push_cast; ring
  · show antiholomorphicExponents ((π.tw μ).parC (wOf φ)) = (antiholomorphicExponents (π.parC (wOf φ))).map _
    rw [hc]; simp only [antiholomorphicExponents, Multiset.map_map, Function.comp]
    refine Multiset.map_congr rfl fun a _ => ?_
    push_cast; ring
end cm

theorem WTen_of_WBC_of_isWeakInduction (gl : Glob) (h : k ≤ K) {A M N : Isob k} {A' : Isob K} (μ : Hecke K) (W : WBC h A A')
    (WM : IsWeakAutomorphicInduction h {cf μ.cusp one_pos} M) (WN : IsWeakAutomorphicInduction h (twI μ A') N) : IsWeakTensorProduct₂ M A N := by
  simp only [IsWeakAutomorphicInduction, BaseChangeAndInduction.setOf_placeUnder_eq_placesOver₂, finprod_mem_coe_finset] at WM WN
  filter_upwards [WM, WN, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 W, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (TotallyRealFunctoriality.eventually_satake_twist gl μ A'),
    (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (LocalCoefficients.BaseChangeRankOne.unr_ae μ), ae_card gl N, ae_card gl M, ae_card gl A] with v m n w1 w2 w3 c1 c2 c3
  refine eq_of_eulerPoly_eq c1.2 (fun a ha => ?_) ?_
  · obtain ⟨x, hx, ha⟩ := Multiset.mem_bind.1 ha
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 ha
    exact mul_ne_zero (c2.2 x hx) (c3.2 y hy)
  · rw [n, LocalBaseChange₃.eulerPoly_tensor_eq_prod_expand _ _ _ _ _ m]
    refine Finset.prod_congr rfl fun w hw => ?_
    have e := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton μ (w3 w hw)
    have e' : satI {cf μ.cusp one_pos} w = {((μ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ)} := by
      rw [satI, Multiset.singleton_bind]; exact e
    rw [w2 w hw, w1 w hw, BaseChangeAndInduction.mem_placesOver₆.1 hw, e', tens, Multiset.singleton_bind]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    rw [mul_comm]
    exact congrArg (fun x : ℂˣ => (x : ℂ) * a) ((BaseChangeAndInduction.localCharacter_apply μ w _).trans (Hecke.loc_apply μ w _).symm)

theorem not_real_le [IsCMField k] [IsTotallyReal K] (h : k ≤ K) : False := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  have hc := IsTotallyComplex.isComplex (K := k) (InfinitePlace.mk (φ.comp (incl h)))
  refine InfinitePlace.not_isReal_iff_isComplex.2 hc (InfinitePlace.isReal_mk_iff.2 ?_)
  have : ComplexEmbedding.IsReal φ := InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  exact this.comp _

section cm2
variable [IsCMField k] [IsCMField K]
theorem id_chr (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) (h : k ≤ K) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC h A A') (φ₀ : k →+* ℂ) (μ : Hecke K) (uμ : UH μ) (c : CP K → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC 0 ((c w : ℂ) * Complex.I) y) :
    ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ₀), (isobaricInfinitesimalCharacter A' φ').map (· + (c (wOf φ') : ℂ) * Complex.I) =
      ∑ φ' ∈ Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ₀), (isobaricInfinitesimalCharacter A φ₀).map (· + (c (wOf φ') : ℂ) * Complex.I) := by
  have uC : AutomorphicTensorProduct.Unit ({cf μ.cusp one_pos} : Isob K) := fun x hx => by
    rw [Multiset.mem_singleton.1 hx]; exact BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit uμ
  have uB : AutomorphicTensorProduct.Unit (twI μ A') := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ μ uμ (uA' y hy)
  obtain ⟨M, uM, WM⟩ := ai k K h (.inr inferInstance) (.inr inferInstance) _ uC
  obtain ⟨N, uN, WN⟩ := ai k K h (.inr inferInstance) (.inr inferInstance) _ uB
  have e1 := BaseChangeAndInduction.Ar.inf_ind BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms h uC uM WM φ₀
  have e2 := BaseChangeAndInduction.Ar.inf_ind BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms h uB uN WN φ₀
  have e3 := it k M A N uM uA uN (WTen_of_WBC_of_isWeakInduction BaseChangeAndInduction.Main.glob h μ W WM WN) φ₀
  rw [e2, e1, multiset_bind_finset_sum] at e3
  refine (Finset.sum_congr rfl fun φ' _ => ?_).trans (e3.trans (Finset.sum_congr rfl fun φ' _ => ?_))
  · simp only [isobaricInfinitesimalCharacter, twI, Multiset.bind_map, Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => (inf_twist_eq_map_add a.f φ' (hμ _)).symm
  · have : isobaricInfinitesimalCharacter {cf μ.cusp one_pos} φ' = {(c (wOf φ') : ℂ) * Complex.I} := by
      rw [isobaricInfinitesimalCharacter, Multiset.singleton_bind]; exact inf_chr φ' (hμ _)
    rw [this, Multiset.singleton_bind]
    exact Multiset.map_congr rfl fun a _ => add_comm _ _

theorem inf_cm (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) (h : k ≤ K) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (W : WBC h A A') (φ : K →+* ℂ) : isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h)) := by
  set φ₀ := φ.comp (incl h) with hφ₀
  set T := Finset.univ.filter (fun φ' : K →+* ℂ => φ'.comp (incl h) = φ₀) with hT
  let Mw (X : (K →+* ℂ) → Multiset ℂ) (w : CP K) : Multiset ℂ := ∑ φ' ∈ T with wOf φ' = w, X φ'
  have hdn := ArchimedeanWhittakerTheory.HeckeCharacterDensity.heckeInfinityTypeDensity_holds K (fun _ => 0) (fun _ => 0)
  have hD := (Function.Surjective.denseRange (Prod.snd_surjective (α := RP K → ℝ) (β := CP K → ℝ))).dense_image continuous_snd hdn
  have fib : ∀ (X : (K →+* ℂ) → Multiset ℂ) (t : CP K → ℝ), ∑ w, (Mw X w).map (· + (t w : ℂ) * Complex.I) =
      ∑ φ' ∈ T, (X φ').map (· + (t (wOf φ') : ℂ) * Complex.I) := fun X t => by
    rw [← Finset.sum_fiberwise T wOf]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Multiset.coe_mapAddMonoidHom, map_sum]
    refine Finset.sum_congr rfl fun φ' m => ?_
    rw [(Finset.mem_filter.1 m).2]
    rfl
  have key := UnitaryWhittaker.GammaQuotientDivisor.eq_of_sum_map_imaginary_shift_eq (Mw fun φ' => isobaricInfinitesimalCharacter A' φ') (Mw fun _ => isobaricInfinitesimalCharacter A φ₀) _ hD (fun t ht => by
    obtain ⟨t₀, ⟨μ, uμ, iμ⟩, rfl⟩ := ht
    rw [fib, fib]
    refine id_chr ai it h uA uA' W φ₀ μ ((Hecke.unitary_iff μ).1 ?_) t₀.2 fun w y => ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.co_eq iμ w y
    exact (ArchimedeanWhittakerTheory.CuspWhittakerInjectivity.hInd K μ _ _ _ _ uμ iμ).1) (wOf φ)
  have one : T.filter (fun φ' => wOf φ' = wOf φ) = {φ} := by
    ext φ'
    simp only [Finset.mem_filter, Finset.mem_singleton, hT, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, b⟩
      rcases InfinitePlace.mk_eq_iff.1 (congrArg Subtype.val b) with e | e
      · exact e
      · exfalso
        have : conjugate φ₀ = φ₀ := by
          have t := congrArg (fun f : K →+* ℂ => f.comp (incl h)) e
          rw [conj_comp, a] at t
          exact t
        exact conj_ne φ₀ this
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simpa [Mw, one] using key
end cm2

theorem infinitesimalCharWeakBaseChange_aux (ai : TotallyRealFunctoriality.WeakInductionRealOrCM) (rr : TotallyRealFunctoriality.ReRes) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) : G.InfinitesimalCharWeakBaseChange := by
  intro k K _ _ h A A' tk tK uA uA' W φ
  rcases tk with tk | tk
  · exact inf_tr rr h tK uA uA' W φ
  · rcases tK with tK | tK
    · exact (not_real_le h).elim
    · exact inf_cm ai it h uA uA' W φ
end TotallyRealModularity.BaseChangeInfinitesimalCharacter
