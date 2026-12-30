import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.RankinSelbergIsobaric
import Gln.Functoriality.Statements.Assembly.AutomorphicRepresentations.CuspidalityCriteria
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.LocalEigenvalues
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.UnitarySumTwists
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (satR)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm AutomorphicHypotheses IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem contra_contra (t : ℝ) (x : RamanujanSelberg.Pl K → Multiset ℂ) (v : RamanujanSelberg.Pl K) : contra t (contra t x) v = x v := by
  have hq : ((RamanujanSelberg.q v : ℝ) : ℂ) ^ ((t : ℂ) * I) ≠ 0 := CompletedLFunctionTheory.MatchedContragredients.q_ne v t
  simp only [contra, Multiset.map_map, Function.comp_def]
  conv_rhs => rw [← Multiset.map_id (x v)]
  refine Multiset.map_congr rfl fun z _ => ?_
  by_cases hz : z = 0
  · simp [hz]
  · simp only [id]
    field_simp

theorem contra_iso (t : ℝ) {x y : RamanujanSelberg.Pl K → Multiset ℂ} (h : TransferCuspidality.Iso x y) : TransferCuspidality.Iso (contra t x) (contra t y) := by
  filter_upwards [h] with v hv
  simp only [contra, hv]

theorem homPoleOrder_sum (D : TransferCuspidality.DecompositionFacts K) (R : TransferCuspidality.Pairing K) {r : ℕ} (d : RamanujanSelberg.Pl K → Multiset ℂ) (x : Fin r → RamanujanSelberg.Pl K → Multiset ℂ)
    (hd : TransferCuspidality.Aut d) (hx : ∀ i, TransferCuspidality.Aut (x i)) (s : Finset (Fin r)) :
    TransferCuspidality.Aut (∑ i ∈ s, x i) ∧ TransferCuspidality.homPoleOrder d (∑ i ∈ s, x i) = ∑ i ∈ s, TransferCuspidality.homPoleOrder d (x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using ⟨D.zero, R.zeroR d⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨D.add _ _ (hx i) ih.1, by rw [R.addR _ _ _ hd (hx i) ih.1, ih.2]⟩

theorem occurs_sum_iff_exists_iso (D : TransferCuspidality.DecompositionFacts K) (R : TransferCuspidality.Pairing K) {r : ℕ} (d b : RamanujanSelberg.Pl K → Multiset ℂ) (x : Fin r → RamanujanSelberg.Pl K → Multiset ℂ)
    (hd : TransferCuspidality.IsCuspidalFamily d) (hx : ∀ i, TransferCuspidality.IsCuspidalFamily (x i)) (hb : TransferCuspidality.Iso b (∑ i, x i)) : TransferCuspidality.IsCuspidalConstituent d b ↔ ∃ i, TransferCuspidality.Iso d (x i) := by
  have hA := fun i => D.ofCusp _ (hx i)
  have S := homPoleOrder_sum D R d x (D.ofCusp _ hd) hA Finset.univ
  have hB : TransferCuspidality.Aut b := D.isoA _ _ (hb.mono fun v h => h.symm) S.1
  rw [R.occ d b hd hB, R.iso d b d _ (Eventually.of_forall fun _ => rfl) hb, S.2]
  simp only [R.cusp d _ hd (hx _)]
  rw [Finset.sum_pos_iff]
  constructor
  · rintro ⟨i, -, h⟩
    exact ⟨i, by
      by_contra c
      simp [c] at h⟩
  · rintro ⟨i, h⟩
    exact ⟨i, Finset.mem_univ _, by simp [h]⟩

theorem core (kit : AutomorphicHypotheses) (xk : TransferCuspidality.CuspidalityInputs) (sc : IsobaricSumPairProperties) (cd : CDc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ}
    {ρ : ∀ i, Cusp k (Fin (m i))} (U : ∀ i, 0 < m i ∧ (ρ i).Unitary) {b : RamanujanSelberg.Pl K → Multiset ℂ}
    (hb : IsSatakeFrobeniusEigenvalueFamily σ (sumParameterFamily fun i => famC (ρ i)) b) {n' : ℕ} {R' : Rep K n'} {π₂ : Cusp k (Fin n')}
    {a' : RamanujanSelberg.Pl K → Multiset ℂ} (L' : IsRepresentationOfModelCuspForm rec σ R' π₂) (hu : R'.IsUnitaryCuspidalWithSatake a') :
    ∃ T, HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (ρ i)) (famC π₂)) T ∧ ∀ t, t ∈ T ↔ TransferCuspidality.IsCuspidalConstituent (contra t a') b := by
  have hn' : 0 < n' := hu.1.1
  have U' := L'.uni.1 hu.2.1
  choose R L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ (m i)).2 (U i).1 (ρ i)
  have cm := (AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂).1
  have fl := (AutomorphicRepComparison.unitarySumCuspidalIffFamily_and_famLink_and_poleCriterion kit xk.jacquetShalikaCriterion₂).2.1
  have Dc := xk.dec K
  have Pr := xk.pr K
  let x : Fin r → RamanujanSelberg.Pl K → Multiset ℂ := fun i v => satR (ρ i) (plE σ v)
  have UC : ∀ i, (R i).IsUnitaryCuspidalWithSatake (x i) := fun i => ⟨(L i).cusp, (L i).uni.2 (U i).2, CompletedLFunctionTheory.MatchedContragredients.sats (L i)⟩
  have hx : ∀ i, TransferCuspidality.IsCuspidalFamily (x i) := fun i => (fl K (x i)).2 ⟨_, _, UC i⟩
  have hS : ∀ i, IsSatakeFrobeniusEigenvalueFamily σ (famC (ρ i)) (x i) := fun i => AutomorphicRepComparison.TransferCuspidality₂.sat_of cm hL σ (L i) (UC i)
  have hbx : TransferCuspidality.Iso b (∑ i, x i) := by
    filter_upwards [hb, Filter.eventually_all.2 hS] with v h1 h2
    rw [Finset.sum_apply, ← h1.2]
    show SymmetricPowerDeduction.Loc.sat (∑ i, (famC (ρ i)).fin (plE σ v)) = _
    rw [TransferCuspidality.R.LocalEigenvalueOperations.satSum]
    exact Finset.sum_congr rfl fun i _ => (h2 i).2
  obtain ⟨T, hP, hT⟩ := sc k r m ρ 1 (fun _ => n') (fun _ => π₂) U fun _ => ⟨hn', U'⟩
  have hQ : HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (ρ i)) (sumParameterFamily fun _ : Fin 1 => famC π₂)) T := hP
  rw [RankinSelbergIsobaric.sum_one] at hQ
  refine ⟨T, hQ, fun t => ?_⟩
  have D := fun i => (cd a ε rec hL k K σ _ _ (R i) R' (ρ i) π₂ (L i) L' (U i).2 U' t).1
  have e1 : t ∈ T ↔ ∃ i, RankinSelbergTheory.Du (ρ i) π₂ t := by
    rw [← Multiset.count_ne_zero, hT t]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := Set.nonempty_of_ncard_ne_zero h
      exact ⟨p.1, hp⟩
    · rintro ⟨i, h⟩
      exact Set.ncard_ne_zero_of_mem (a := (i, (0 : Fin 1))) h (Set.toFinite _)
  rw [e1]
  have hR : R'.HasSatakeFamily a' := hu.2.2
  constructor
  · rintro ⟨i, h⟩
    obtain ⟨y, hy, hy'⟩ := (D i).2 h
    have e2 : TransferCuspidality.Iso y (x i) := by
      filter_upwards [hy] with v hv
      exact CompletedLFunctionTheory.MatchedContragredients.sat_eq (L i) hv
    have e3 : TransferCuspidality.Iso a' (contra t y) := by
      filter_upwards [hR, hy'] with v h1 h2
      rw [CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h1, CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h2]
    have e4 : TransferCuspidality.Iso (contra t a') (x i) := by
      filter_upwards [contra_iso t e3, e2] with v h1 h2
      rw [h1, contra_contra, h2]
    have hd : TransferCuspidality.IsCuspidalFamily (contra t a') := Dc.isoC _ _ (e4.mono fun v h => h.symm) (hx i)
    exact (occurs_sum_iff_exists_iso Dc Pr _ b x hd hx hbx).2 ⟨i, e4⟩
  · intro h
    obtain ⟨i, e4⟩ := (occurs_sum_iff_exists_iso Dc Pr _ b x h.1 hx hbx).1 h
    refine ⟨i, (D i).1 ⟨x i, (UC i).2.2, ?_⟩⟩
    filter_upwards [hR, contra_iso t e4] with v h1 h2
    rw [← h2, contra_contra]
    exact h1

theorem main : ComparisonImplication := by
  intro kit kd xk gx du sc dic ddc wk cd fi a ε rec hL k _ K _ _ σ hk n ψ ψ₀ b P hn hψ hS hb hP
  obtain ⟨r, m, ρ, y, hN, hρ, rfl⟩ := hS
  have U : ∀ i, 0 < m i ∧ (ρ i).Unitary := fun i => by
    obtain ⟨R, L⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ (m i)).2 (hρ i).1 (ρ i)
    have hy : y i = 0 := (hρ i).2.2
    have e := (hρ i).2.1
    rw [hy] at e
    exact ⟨(hρ i).1, L.uni.1 (RankinSelbergIsobaric.uni_of ((L.expo 0).2 e))⟩
  have E : HasBoundedInfiniteExponents (sumParameterFamily fun i => famC (ρ i)) (1 / 2) :=
    (gx k (sumParameterFamily fun i => famC (ρ i)) (1 / 2)).2.1 (Fin r) (fun i => famC (ρ i))
      fun i => ((gx k (famC (ρ i)) 0).2.2.2.2 _ (ρ i) (U i).1 (U i).2).1
  obtain ⟨o, ou, oten, osat⟩ := (du kit.sch k).2.2.2
  obtain ⟨Ro, Lo⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ 1).2 one_pos o
  refine ⟨?_, ?_⟩
  · have hs : Ro.IsUnitaryCuspidalWithSatake fun _ => {1} := ⟨Lo.cusp, Lo.uni.2 ou, Eventually.of_forall fun v => (Lo.sat v _).2 (osat _)⟩
    obtain ⟨T, hQ, hT⟩ := core kit xk sc cd hL σ U hb Lo hs
    rw [oten] at hQ
    exact ⟨T, (wk a ε rec hL k K σ n ψ _ T hn hψ hQ (RankinSelbergIsobaric.exp_mono E (by norm_num))).1.2
      ((dic k K σ n ψ _ hψ).1.2 E), hT⟩
  · intro n' π' a' φ' χ hu hr ht
    obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n').1 π' hu.1
    have U' := L'.uni.1 hu.2.1
    have hφ' := (L'.rc φ').1 hr
    have hχ := (ddc k K σ n ψ _ hψ).2.2.2 n' φ' _ χ hφ' ht
    have E' := (gx k (famC π₂) 0).2.2.2.2 n' π₂ hu.1.1 U'
    obtain ⟨T, hQ, hT⟩ := core kit xk sc cd hL σ U hb L' hu
    have G := (wk a ε rec hL k K σ _ χ _ T (Nat.mul_pos hn hu.1.1) hχ hQ (RankinSelbergIsobaric.expI_tenF_one_of_half gx E E'.1)).1
    refine ⟨T, G, fun h => G.2 ?_, hT⟩
    have tmp : ∀ t, IsTemperedAtEmbedding (sumParameterFamily fun i => famC (ρ i)) t ∨ IsTemperedAtEmbedding (famC π₂) t := by
      rcases h with h | h
      · exact fun t => Or.inl (hP h t)
      · have T' : AutomorphicRepComparison.IsTemperedFamily (famC π₂) := AutomorphicRepComparison.ramanujan_temperedness_hypotheses_model kit kd (AutomorphicRepComparison.cuspidalModelLifting_holds kit) a ε rec hL k K σ hk n' π' π₂ φ' L' U' hφ'
          (h.elim (fun c => Or.inr (Or.inl c)) Or.inl)
        have ot : ∀ t, IsTemperedAtEmbedding (famC o) t := ((gx k (famC o) 0).2.2.2.2 1 o one_pos ou).2 rfl
        exact fun t => Or.inr ((fi.2 k (famC o) (famC o) ot).2.2 _ T' t)
    exact (dic k K σ _ χ _ hχ).1.2 ((((gx k _ (1 / 2)).1 E).2.2.2 _).2 E'.1 tmp)
end CompletedLFunctionTheory.UnitarySumTwists
namespace CompletedLFunctionTheory
theorem tW : ComparisonImplication := UnitarySumTwists.main
end CompletedLFunctionTheory
