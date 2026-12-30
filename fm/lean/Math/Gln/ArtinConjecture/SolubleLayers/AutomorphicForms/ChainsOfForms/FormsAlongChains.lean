import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.BaseChangeOfForms.Conductor
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ChainsOfForms.BaseChangeOfForms.Ordinary
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.Flath
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.PrincipalSeriesLevel
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.FixedVectors
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.NormsOfDeepUnits
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.Main
import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.ConductorBounds.StepBound
noncomputable section
namespace ArtinSoluble.X.ZV
open NumberField IsDedekindDomain Filter ArtinGalois.Fam
open scoped Classical
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)
open ArtinGaloisProofs.ReachedChainDatum (mk eq_of_liesOver_same_field liesOver_self_place)
open ArtinGaloisProofs.F8T_form (n_pos eq_placeBelow_of_liesOver)
open ArtinGaloisProofs.F8B_lev (congruenceSet_subset_integralPoints)
namespace Fm
variable {B : ArtinGalois.Fam.Base} {D : Datum B} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem liesOver_under₂ {F K C : Fld} [NumberField K] [NumberField C] (le : K ≤ C) {w : RamanujanSelberg.Pl C} {v : RamanujanSelberg.Pl F} (h : PlaceLiesAbove w v) : PlaceLiesAbove (AutomorphicTensorProduct.und le w) v :=
  h.imp fun _ h => ⟨h.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under h.2.1, h.2.2⟩

theorem finite_in (D : Datum B) : {w | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w}.Finite :=
  (eventually_cofinite.1 ((ArtinGaloisProofs.F8T_form.tendsto_place_below_cofinite D.hFK).eventually D.S0.eventually_cofinite_notMem)).subset fun _ ⟨_, m, o⟩ n => n (eq_placeBelow_of_liesOver D.hFK o ▸ m.1)

theorem bounded (L : LocalCorrespondence.IsLocalLanglandsData a ε r) (hI : AutomorphicInputs) {m v} (m0 : m ≠ 0) {w : RamanujanSelberg.Pl D.K} (o : PlaceLiesAbove w v) (nP : v ∉ D.P) (h : v ∈ D.S0 ∨ ∃ i, D.q i m = v) :
    ∃ c, ∀ (χ : Arith D) φ, IsAlmostSphericalCuspForm φ → IsForm m χ φ → ConductorExponentLe₂ ε r w φ c := by
  obtain h | ⟨i, rfl⟩ := h
  · refine (le_of_fixed L (n_pos B) hI (ArtinGaloisProofs.F8B_lev.levSet w)).imp fun c k χ φ cu f => k φ cu fun σ loc => ?_
    obtain ⟨ψ, sp, ne, fx⟩ := f.2.2.2.2.1
    have := (D9.isotypicOfSameSpace_holds nonzeroMembersCuspidalSameSpace_holds D.K D.N φ ψ w σ (n_pos B) cu loc sp ne).2 _ (congruenceSet_subset_integralPoints w) (fx w ⟨v, ⟨h, nP⟩, o⟩)
    rwa [ArtinGaloisProofs.F8B_lev.congruenceSet_eq] at this
  obtain ⟨x, mem, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.q i m).ne_bot
  have lt : Valued.v (baseToCompletion w x) < 1 := (ArtinGaloisProofs.F9_two.valued_le_of_mem_pow o ((pow_one (D.q i m).asIdeal).ge mem)).trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega)
  have lv : F8B_lev.LevSet (x := lf w) {baseToCompletion w x} := ⟨⟨_, rfl, (map_ne_zero _).2 ((map_ne_zero _).2 (by exact_mod_cast ne))⟩, fun _ e => e ▸ lt.le⟩
  have deep (v : RamanujanSelberg.Pl D.F) (o : PlaceLiesAbove w v) (mem : x ∈ v.asIdeal) (e : LocalCorrespondence.Ext (lf v) (lf w)) (he : e.Over) (u) (h : Valued.v (u - 1 : (lf w).K) ≤ Valued.v (baseToCompletion w x)) :
      Valued.v (e.nm u - 1) < 1 := by
    obtain rfl : v = w.under (𝓞 D.F) := (eq_placeBelow_of_liesOver D.hFK o).trans (HeightOneSpectrum.ext (AutomorphicTensorProduct.placeBelow_asIdeal_eq _ w))
    exact (ArtinGaloisProofs.F8f_lev.deep w e he x u (h.trans_eq (congrArg _ (he x).symm))).trans_lt ((HeightOneSpectrum.valuedAdicCompletion_eq_valuation' _ _).trans_lt
      ((HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 mem))
  obtain ⟨e, he⟩ := ArtinGaloisProofs.F8R_T.ext_exists D.hFK _ _ o
  refine (le_of_fixed L (n_pos B) hI lv).imp fun c k χ φ cu f => k φ cu fun σ loc => ?_
  obtain ⟨U, U', sum, blk, one⟩ := exists_sum _ _ (f.2.2.2.2.2.2 i w m0 o a ε r L _ · ⟨σ, loc, A12.CompF.iso_refl _⟩)
  refine D9.LevUp_holds hI.llc a ε r L _ _ σ _ U _ lv (fun _ e => e ▸ lt) (A12.CompF.iso_refl _) sum ?_
  rintro u j ⟨_, rfl, h⟩ d
  refine one j u ?_
  obtain c | c := lt_or_ge j.1 (B.b + 1)
  · exact congrFun₂ (ArtinGaloisProofs.F8B_lev.rho_one ((blk e he j).1 c).1 d) 0 0
  refine (((blk e he j).2 c).1 _ 1 1 (by simpa using Valued.v.map_one_add_of_lt (h.trans_lt lt)) rfl ?_ u rfl).trans (by simp [Arith.dl])
  simpa only [map_one] using deep _ o mem e he _ h

theorem hasInvariantVector_of_conductor_le (L : LocalCorrespondence.IsLocalLanglandsData a ε r) {φ : RamanujanSelberg.G D.K D.N → ℂ} (cu : IsAlmostSphericalCuspForm φ) {c} (le : ∀ w, D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w → ConductorExponentLe₂ ε r w φ c)
    (deep : ∀ v ∈ ↑D.S0 \ D.P, D.nn ≤ v.asIdeal ^ c) : HasLevelFixedVector D φ := by
  refine (finite_in D).induction_on_subset (motive := fun T _ => ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan φ, ψ ≠ 0 ∧ ∀ w ∈ T, ∀ k ∈ Ucg w, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) _
    ⟨φ, ArtinGaloisProofs.F8B_lev.mem_formSpace_self cu, cu.1.ne, nofun⟩ @fun w T h _ n ⟨ψ, sp, ne, fx⟩ => ?_
  obtain ⟨σ, loc, gen⟩ := generic L (n_pos B) cu w
  have cs := AutomorphicRepMainTheorems.conductors.2.1
  have aw := A12.artinConductor_identification cs AutomorphicRepMainTheorems.localLanglands.1 a ε r L _ _ (r _ _ σ)
  obtain ⟨f, cf, fc⟩ : ∃ f, WeilDeligneDictionary.IsCond (r _ _ σ) f ∧ f ≤ c := ⟨_, aw.1, by have := le w h _ ⟨σ, loc, A12.CompF.iso_refl _⟩; first | exact aw.2.ge.trans this | exact this⟩
  have := Module.nontrivial_of_finrank_eq_succ ((cs.2.2 a ε r L).2 _ _ σ f (n_pos B) gen cf).1
  obtain ⟨y, y0⟩ := exists_ne (0 : WeilDeligneDictionary.fixed σ f)
  obtain ⟨j, inj, eq, k⟩ := (D9.isotypicOfSameSpace_holds nonzeroMembersCuspidalSameSpace_holds D.K D.N φ ψ w σ (n_pos B) cu loc sp ne).1 (fun u => {k | u ∈ T ∧ k ∈ Ucg u})
    (fun u _ h => congruenceSet_subset_integralPoints u h.2) fun u _ k h => fx u h.1 k h.2
  refine ⟨j y, (k y).1, (map_ne_zero_iff j inj).2 (by simpa), Set.forall_mem_insert.2 ⟨fun k m g => ?_, fun u t _ m => (k y).2 u (ne_of_mem_of_not_mem t n) _ ⟨t, m⟩⟩⟩
  suffices k ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup (lf w) B.p f by
    rw [← eq, show σ.π k y = y from sub_eq_zero.1 ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 y.2 k) this)]
  refine ⟨congruenceSet_subset_integralPoints w m, fun s t _ => (A12.LevCond.norm_le _ _).2 ?_⟩
  obtain ⟨⟨x, hx, b⟩, v, hv, o⟩ := And.intro (m.2.2 s t) h
  exact b.trans ((ArtinGaloisProofs.F9_two.valued_le_of_mem_pow o (deep v hv hx)).trans (WithZero.exp_le_exp.2 (by omega)))

variable (D) in
def places (m : ℕ) : Finset (RamanujanSelberg.Pl D.F) := D.S0 ∪ Finset.univ.image (D.q · m)

theorem mem_places {m v} (m0 : m ≠ 0) : v ∈ places D m ↔ v ∈ ↑D.S0 ∪ D.AuxiliaryPlaceSet₂ m := by simp [places, Datum.AuxiliaryPlaceSet₂, m0]

variable {K : Fld} [NumberField K] (hK : D.K ≤ K) (m : ℕ)

abbrev dat (c : ℕ) : Datum B := mk D K hK (places D m) Finset.subset_union_left (∏ v ∈ places D m with v ∉ D.P, v.asIdeal ^ c)
  (Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero c v.ne_bot)

theorem dat_le (c) (v : RamanujanSelberg.Pl D.F) (h : v ∈ places D m ∧ v ∉ D.P) : (dat hK m c).nn ≤ v.asIdeal ^ c :=
  Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun v : RamanujanSelberg.Pl D.F => v.asIdeal ^ c) (Finset.mem_filter.2 h))

theorem eventually_datum_valid (h : D.SatisfiesStandingConditions) : ∀ᶠ c in atTop, (dat hK m c).SatisfiesStandingConditions := by
  obtain ⟨-, ⟨v, ⟨s, n⟩, -⟩, -⟩ := h.2
  replace s : v ∈ places D m := Finset.mem_union_left _ s
  obtain ⟨w, o⟩ := ArtinGaloisProofs.ReachedChainDatum.exists_place_liesOver₄ (dat hK m 0) v
  obtain ⟨k, b⟩ := ArtinGaloisProofs.F9_two.prime_bound w
  refine (eventually_ge_atTop k).mono fun c le => ⟨fun u h => ?_, ArtinGaloisProofs.F9_two.neat_of_level_le_pow (D := dat hK m c) s n o b ((dat_le hK m c v ⟨s, n⟩).trans (Ideal.pow_le_pow_right le))⟩
  obtain ⟨v, mem, h⟩ := u.isPrime.prod_le.1 h
  obtain rfl : v = u := HeightOneSpectrum.ext (v.isMaximal.eq_of_le u.isPrime.ne_top (u.isPrime.le_of_pow_le h))
  exact (Finset.mem_filter.1 mem :)

open ArtinGaloisProofs.F8T_form in
theorem dat_form (hI : AutomorphicInputs) (hS : WeightRingProperties) (cp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) (reach : Reach D.K K) (m0 : m ≠ 0) : ∀ᶠ c in atTop, ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G K D.N → ℂ),
    IsOfFinOrder χ.μ → IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' → IsForm (D := dat hK m c) 0 (char _ _ _ χ) φ' := by
  obtain ⟨a, ε, r, L⟩ := hI.llc.2.2.1
  have := tcK D
  have hT := @towerImplication_holds ⟨fun _ _ _ _ => True⟩ hI
  have le (w : RamanujanSelberg.Pl K) : (dat hK m 0).LiesAbovePlaceSet₂ (↑(places D m) \ D.P) w → ∀ᶠ c in atTop, ∀ (χ : Arith D) φ φ', IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' → ConductorExponentLe₂ ε r w φ' c := by
    rintro ⟨v, h, o⟩
    obtain ⟨c, b⟩ := bounded L hI m0 (Fm.liesOver_under₂ hK o) h.2 (by simpa [places] using h.1)
    rw [show AutomorphicTensorProduct.und hK w = ArtinGaloisProofs.F8T_tower.pu hK w from HeightOneSpectrum.ext (AutomorphicTensorProduct.placeBelow_asIdeal_eq hK w)] at b
    obtain ⟨c', t⟩ := tower L (n_pos B) cp hI (ArtinGaloisProofs.F8T_tower.reach_tower reach).1 c w
    exact (eventually_ge_atTop c').mono fun _ le χ φ φ' f bc V p => (t φ φ' bc (b χ φ ⟨bc.1, bc.2.2.1⟩ f) V p).trans le
  filter_upwards [(finite_in (dat hK m 0)).eventually_all.2 le] with c le χ φ φ' fin f bc
  have hm := m_zero hS χ fin
  have T := hT B D.K K D.N (n_pos B) reach φ φ' bc
  refine ⟨bc.2.1, fun _ => rfl, fun w hw τ => ?_, fun w n => ?_, hasInvariantVector_of_conductor_le (D := dat hK m c) L ⟨bc.2.1, bc.2.2.2.1⟩ (fun w h => le w h χ φ φ' f bc) (dat_le hK m c),
    fun v w o => ord _ _ _ hI hT reach hm f bc v.2 o, (·.elim0)⟩
  · have p := ((T.2.1 hK w.embedding _).1 (embeddingParameter_basicWeight (parOf_zero χ hm) f.2.2.1 _) w hw).1 rfl
    rw [parOf_zero (D := dat hK m c) (char _ _ _ χ) hm, map_neg_fst_Pb_eq]
    exact ⟨fun _ => p, fun _ => p⟩
  · obtain ⟨-, ψ, sp, ne, s, h⟩ := f.2.2.2.1 (AutomorphicTensorProduct.und hK w) fun ⟨v, h, o⟩ => by
      obtain ⟨u, o, e⟩ := exists_intermediate_liesOver D.hFK (D.hFK.trans hK) hK o
      exact n ⟨v, .inl ((mem_places m0).2 h), eq_of_liesOver_same_field e ▸ o⟩
    obtain ⟨d, o⟩ := exists_liesOverWithResidueDegree_below hK w
    obtain ⟨ψ, sp, ne, h⟩ := T.1 w _ d s o ⟨ψ, sp, ne, h⟩
    exact ⟨bc.2.2.2.1, ψ, sp, ne, _, h⟩

end Fm

def DatForm : Prop := ∀ [CanP] (J : ArtinGalois.Fam.Base) (D : Datum J) (A : ArtinGalois.Fam.F0 D) (R : ArtinGalois.ZW.Reached D A), D.SatisfiesStandingConditions →
  ∀ᶠ m in ArtinSoluble.NatHyperfilter, ∃ (D' : Datum J) (L : ArtinGalois.ChainDataNoPatchingPrimes.LiesOverAwayFromR D D'), D'.K = R.F R.m m ∧ D'.r = 0 ∧ ContainsBadPlacesAbove D D' ∧ D'.SatisfiesStandingConditions ∧
    L.ν.range.FiniteIndex ∧ (∀ v' i, ArtinGalois.Fam.PlaceLiesAbove v' (D.q i m) → v' ∈ D'.S0) ∧
    (∀ S : Set ArtinSoluble.QPlace, (∀ v ∉ S, ∀ w, ArtinGalois.Z.Under D.K v w → ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.P ∪ D.AuxiliaryPlaceSet₂ m) w) →
      ∀ v ∉ S, ∀ w, ArtinGalois.Z.Under D'.K v w → ¬ D'.LiesAbovePlaceSet₂ (↑D'.S0 ∪ D'.P) w) ∧
    ∃ nn hnn, nn ≤ D'.nn ∧ (D'.lv nn hnn).SatisfiesStandingConditions ∧ ∀ (χ : Arith D) φ (φ' : RamanujanSelberg.G D'.K D'.N → ℂ),
      IsOfFinOrder χ.μ → IsForm m χ φ → IsCuspidalBaseChange₃ φ φ' →
      ∃ (χ' : Arith (D'.lv nn hnn)), (∀ g : WeightGroup D', χ'.μ g = χ.μ (L.ν g)) ∧ IsForm 0 χ' φ'

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem DatForm_of (hI : AutomorphicInputs) (hS : WeightRingProperties) (cp : ArtinGalois.LocalGlobalCompatibilityInputs.Comp) : DatForm := by
  intro _ J D A R ok
  filter_upwards [R.chain, Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with m ch m0
  have := R.inst m
  have reach : Reach D.K (R.F R.m m) := ch.1 ▸ ArtinGaloisProofs.ReachedChainDatum.reach_chain (R.F · m) R.e R.m ch.2.1 R.m le_rfl
  have hK := ArtinGaloisProofs.ReachedChainDatum.reach_le reach
  obtain ⟨c, ok, form⟩ := ((Fm.eventually_datum_valid hK m ok).and (Fm.dat_form hK m hI hS cp reach m0)).exists
  refine ⟨Fm.dat hK m c, ⟨le_rfl, reach, fun v => ⟨fun h => ⟨v, h, liesOver_self_place v⟩, fun ⟨u, h, o⟩ => by rwa [eq_of_liesOver_same_field o]⟩, MonoidHom.id (WeightGroup D), continuous_id⟩, rfl, rfl,
    fun v u o h => Finset.mem_union_left _ (by rwa [eq_of_liesOver_same_field o]), ok, ?_, fun v i o => by simp [eq_of_liesOver_same_field o, Fm.places], ?_, _, (Fm.dat hK m c).hnn, le_rfl, ok,
    fun χ φ φ' fin f bc => ⟨Fm.char hK Finset.subset_union_left (Fm.dat hK m c).hnn χ, fun _ => rfl, form χ φ φ' fin f bc⟩⟩
  · show (MonoidHom.id (WeightGroup D)).range.FiniteIndex
    rw [MonoidHom.range_eq_top.2 fun x => ⟨x, rfl⟩]; infer_instance
  · rintro S h x n w u ⟨v, mem, o⟩
    exact h x n (AutomorphicTensorProduct.und hK w) (AutomorphicTensorProduct.under_eq_placeUnder_of_under u.symm).symm ⟨v, mem.elim (fun h => ((Fm.mem_places m0).1 h).imp_left .inl) (.inl ∘ .inr), Fm.liesOver_under₂ hK o⟩

theorem DatForm_holds (hI : AutomorphicInputs) : DatForm := @DatForm_of hI (@weightRingImplication_holds ⟨fun _ _ _ _ => True⟩ coefficientRingProperties_holds) ConductorStepBounds.Bd.ins.main.comp

end ArtinSoluble.X.ZV
