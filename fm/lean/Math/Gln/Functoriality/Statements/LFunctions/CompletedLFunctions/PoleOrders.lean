import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedFamilies
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PoleUniqueness
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PolePolynomials
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Twists
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.AdditiveCharacters
import Gln.Functoriality.Statements.LFunctions.ArtinLFunctions.GaloisFamilyUnique
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.LocalEigenvalues
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open RamanujanSelberg (satR)
open AdmissibleField.In (atEm)
open AutomorphicRepComparison (famC sumParameterFamily FamPar IsRepresentationOfModelCuspForm AutomorphicHypotheses IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily)
open AutomorphicRepresentation (Rep Fam)
open CompletedLFunctionResults
namespace InducedEpsilonFactor₂
section
variable {F : Type} [Field F] [NumberField F]
theorem aut_nsmul (D : TransferCuspidality.DecompositionFacts F) {a : RamanujanSelberg.Pl F → Multiset ℂ} (ha : TransferCuspidality.Aut a) (m : ℕ) : TransferCuspidality.Aut (m • a) := by
  induction m with
  | zero => simpa using D.zero
  | succ m ih => rw [succ_nsmul]; exact D.add _ _ ih ha
theorem homPoleOrder_nsmul (D : TransferCuspidality.DecompositionFacts F) (R : TransferCuspidality.Pairing F) {d a : RamanujanSelberg.Pl F → Multiset ℂ} (hd : TransferCuspidality.Aut d) (ha : TransferCuspidality.Aut a) (m : ℕ) :
    TransferCuspidality.homPoleOrder d (m • a) = m * TransferCuspidality.homPoleOrder d a := by
  induction m with
  | zero => simpa using R.zeroR d
  | succ m ih => rw [succ_nsmul, R.addR _ _ _ hd (aut_nsmul D ha m) ha, ih]; ring
theorem mult_iff (D : TransferCuspidality.DecompositionFacts F) (R : TransferCuspidality.Pairing F) {d b : RamanujanSelberg.Pl F → Multiset ℂ} (hd : TransferCuspidality.IsCuspidalFamily d) (hb : TransferCuspidality.Aut b) (m : ℕ) :
    OccursWithMultiplicity m d b ↔ m ≤ TransferCuspidality.homPoleOrder d b := by
  have hA := D.ofCusp _ hd
  have rf : ∀ x : RamanujanSelberg.Pl F → Multiset ℂ, TransferCuspidality.Iso x x := fun x => Eventually.of_forall fun _ => rfl
  have dd : TransferCuspidality.homPoleOrder d d = 1 := by rw [R.cusp d d hd hd, if_pos (rf d)]
  constructor
  · rintro ⟨r, hr, e⟩
    rw [R.iso d b d _ (rf d) e, R.addR _ _ _ hA (aut_nsmul D hA m) hr, homPoleOrder_nsmul D R hA hA, dd]
    omega
  · intro h
    refine R.le _ _ (aut_nsmul D hA m) hb fun e he => ?_
    rw [homPoleOrder_nsmul D R (D.ofCusp _ he) hA, R.cusp e d he hd]
    split_ifs with q
    · rw [R.iso e b d b q (rf b)]
      simpa using h
    · simp
end
section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec}
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
theorem t_eq {σ : k ≃+* K} {n : ℕ} {A : Aux K} {χ χ' : Fam K n} {χ₀ : TotallyRealAndCMFunctoriality.Fam k} {T T₀ : Multiset ℝ} {r : Multiset ℂ} {f : ℂ → ℂ}
    (hL : ∀ v s, InverseLocalLFactor₂ A χ (.inl v) s = LF χ₀ (plE σ v) s) (hI : ∀ s, InfiniteLFactorInv A χ s = LI χ₀ s)
    (h0 : ∀ z, LI χ₀ z = 0 → z.re < 1) (dI : Differentiable ℂ (LI χ₀)) (hP : IsEntireFinitePart χ₀ T₀ f)
    (hr : ∀ z ∈ r, z.re < 1) (F : CompletedFunctionalEquation₃ ε A χ χ' (edge T + r)) : T = T₀ := by
  obtain ⟨E, E', dE, -, -, -, hE, -, -, nE⟩ := F
  obtain ⟨df, -, ef, nf⟩ := hP
  simp only [VerticalStripDecay.cst, Multiset.map_map, Function.comp_def] at ef
  have nP : ∀ s : ℂ, 1 ≤ s.re → pol ((T.map fun t : ℝ => (t : ℂ) * I) + r) s ≠ 0 := fun s hs =>
    EntireFunctionGluing.pol_ne _ _ fun z hz e => by
      have hlt : z.re < 1 := by
        rcases Multiset.mem_add.1 hz with q | q
        · obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 q
          simp
        · exact hr z q
      rw [e] at hlt
      linarith
  have key : (fun s => (E s * LI χ₀ s) * pol (T₀.map fun t : ℝ => 1 + (t : ℂ) * I) s) =
      fun s => (pol ((T.map fun t : ℝ => (t : ℂ) * I) + r) s * f s) * pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s := by
    have a1 : AnalyticOnNhd ℂ (fun s => (E s * LI χ₀ s) * pol (T₀.map fun t : ℝ => 1 + (t : ℂ) * I) s) Set.univ :=
      ((dE.mul dI).mul (Du.diffPol _)).differentiableOn.analyticOnNhd isOpen_univ
    have a2 : AnalyticOnNhd ℂ (fun s => (pol ((T.map fun t : ℝ => (t : ℂ) * I) + r) s * f s) *
        pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s) Set.univ :=
      (((Du.diffPol _).mul df).mul (Du.diffPol _)).differentiableOn.analyticOnNhd isOpen_univ
    refine a1.eq_of_eventuallyEq a2 (z₀ := 2) ?_
    have hm : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hm] with s hs
    obtain ⟨x, x', l, -, e, -⟩ := hE s hs
    obtain ⟨y, hy, ey⟩ := ef s hs
    have q : x = y * (LI χ₀ s)⁻¹ := HasProd.unique l (PolePolynomials.lam_of (fun v => hL v s) (hI s) hy)
    have n1 : LI χ₀ s ≠ 0 := fun h => by have := h0 s h; linarith [show (1 : ℝ) < s.re from hs]
    rw [e, ey, q, PolePolynomials.pol_add, PolePolynomials.pol_edge, PolePolynomials.pol_add]
    generalize pol (T.map fun t : ℝ => (t : ℂ) * I) s = p1
    generalize pol (T.map fun t : ℝ => 1 + (t : ℂ) * I) s = p2
    generalize pol (T₀.map fun t : ℝ => 1 + (t : ℂ) * I) s = p3
    generalize pol r s = p4
    field_simp
  have m := PoleMultisetUniqueness.pol_uniq (fun s => E s * LI χ₀ s) (fun s => pol ((T.map fun t : ℝ => (t : ℂ) * I) + r) s * f s)
    (dE.mul dI).continuous ((Du.diffPol _).mul df).continuous (fun s => 1 ≤ s.re)
    (fun s hs => ⟨mul_ne_zero (nE s (Or.inr hs)) fun h => by have := h0 s h; linarith, mul_ne_zero (nP s hs) (nf s hs)⟩)
    (T.map fun t : ℝ => 1 + (t : ℂ) * I) (T₀.map fun t : ℝ => 1 + (t : ℂ) * I)
    (fun z hz => by obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz; simp)
    (fun z hz => by obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hz; simp) (fun s => congrFun key s)
  refine Multiset.map_injective (fun a b e => ?_) m
  have := congrArg Complex.im e
  simpa using this
theorem t_of (G : InfiniteLFactorGammaRealProduct) (DF : DFc) (DI : DIc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) {σ : k ≃+* K} {n : ℕ} {A : Aux K} {χ χ' : Fam K n}
    {χ₀ : TotallyRealAndCMFunctoriality.Fam k} {T T₀ : Multiset ℝ} {r : Multiset ℂ} (fχ : FamPar σ χ χ₀) (hQ : HasFunctionalEquationWithPoles χ₀ T₀) (e : HasBoundedInfiniteExponents χ₀ 1)
    (hr : ∀ z ∈ r, z.re < 1) (F : CompletedFunctionalEquation₃ ε A χ χ' (edge T + r)) : T = T₀ := by
  obtain ⟨f, -, -, -, p, -⟩ := hQ
  exact t_eq (fun v s => (DF a ε rec hL k K σ A n χ χ₀ fχ v s).1) (fun s => ((DI k K σ n χ χ₀ fχ).2.2.2 A s).2.1)
    ((G k χ₀ 1).1 e).2.1 (G k χ₀ 1).2.2.1 p hr F
theorem count_of (kit : AutomorphicHypotheses) (xk : TransferCuspidality.CuspidalityInputs) (sc : IsobaricSumPairProperties) (cd : CDc) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) {r : ℕ} {m : Fin r → ℕ}
    {ρ : ∀ i, Cusp k (Fin (m i))} (U : ∀ i, 0 < m i ∧ (ρ i).Unitary) {b : RamanujanSelberg.Pl K → Multiset ℂ}
    (hb : IsSatakeFrobeniusEigenvalueFamily σ (sumParameterFamily fun i => famC (ρ i)) b) {n' : ℕ} {R' : Rep K n'} {π₂ : Cusp k (Fin n')}
    {a' : RamanujanSelberg.Pl K → Multiset ℂ} (L' : IsRepresentationOfModelCuspForm rec σ R' π₂) (hu : R'.IsUnitaryCuspidalWithSatake a') :
    ∃ T, HasFunctionalEquationWithPoles (tenF (sumParameterFamily fun i => famC (ρ i)) (famC π₂)) T ∧ ∀ t j, j ≤ T.count t ↔ OccursWithMultiplicity j (contra t a') b := by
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
  refine ⟨T, hQ, fun t j => ?_⟩
  have hR : R'.HasSatakeFamily a' := hu.2.2
  have u₃ : ((π₂.twAbs (t * I)).dual).Unitary := (U'.abs t).dual
  obtain ⟨R₃, L₃⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k K σ n').2 hn' (π₂.twAbs (t * I)).dual
  have du : RankinSelbergTheory.Du (π₂.twAbs (t * I)).dual π₂ t := ⟨rfl, (Cusp.dual_dual _).symm⟩
  obtain ⟨y, hy, hy'⟩ := (cd a ε rec hL k K σ _ _ R₃ R' _ π₂ L₃ L' u₃ U' t).1.2 du
  let x₃ : RamanujanSelberg.Pl K → Multiset ℂ := fun v => satR (π₂.twAbs (t * I)).dual (plE σ v)
  have UC₃ : R₃.IsUnitaryCuspidalWithSatake x₃ := ⟨L₃.cusp, L₃.uni.2 u₃, CompletedLFunctionTheory.MatchedContragredients.sats L₃⟩
  have hx₃ : TransferCuspidality.IsCuspidalFamily x₃ := (fl K x₃).2 ⟨_, _, UC₃⟩
  have e2 : TransferCuspidality.Iso y x₃ := by
    filter_upwards [hy] with v hv
    exact CompletedLFunctionTheory.MatchedContragredients.sat_eq L₃ hv
  have e3 : TransferCuspidality.Iso a' (contra t y) := by
    filter_upwards [hR, hy'] with v h1 h2
    rw [CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h1, CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h2]
  have e4 : TransferCuspidality.Iso (contra t a') x₃ := by
    filter_upwards [UnitarySumTwists.contra_iso t e3, e2] with v h1 h2
    rw [h1, UnitarySumTwists.contra_contra, h2]
  have hd : TransferCuspidality.IsCuspidalFamily (contra t a') := Dc.isoC _ _ (e4.mono fun v h => h.symm) hx₃
  have D := fun i => (cd a ε rec hL k K σ _ _ (R i) R' (ρ i) π₂ (L i) L' (U i).2 U' t).1
  have iff : ∀ i, TransferCuspidality.Iso (contra t a') (x i) ↔ RankinSelbergTheory.Du (ρ i) π₂ t := fun i => by
    constructor
    · intro q
      refine (D i).1 ⟨x i, (UC i).2.2, ?_⟩
      filter_upwards [hR, UnitarySumTwists.contra_iso t q] with v h1 h2
      rw [← h2, UnitarySumTwists.contra_contra]
      exact h1
    · intro h
      obtain ⟨z, hz, hz'⟩ := (D i).2 h
      have f2 : TransferCuspidality.Iso z (x i) := by
        filter_upwards [hz] with v hv
        exact CompletedLFunctionTheory.MatchedContragredients.sat_eq (L i) hv
      have f3 : TransferCuspidality.Iso a' (contra t z) := by
        filter_upwards [hR, hz'] with v h1 h2
        rw [CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h1, CompletedLFunctionTheory.MatchedContragredients.sat_eq L' h2]
      filter_upwards [UnitarySumTwists.contra_iso t f3, f2] with v h1 h2
      rw [h1, UnitarySumTwists.contra_contra, h2]
  have S := UnitarySumTwists.homPoleOrder_sum Dc Pr (contra t a') x (Dc.ofCusp _ hd) (fun i => Dc.ofCusp _ (hx i)) Finset.univ
  have hB : TransferCuspidality.Aut b := Dc.isoA _ _ (hbx.mono fun v h => h.symm) S.1
  rw [mult_iff Dc Pr hd hB]
  have E : TransferCuspidality.homPoleOrder (contra t a') b = T.count t := by
    rw [Pr.iso _ b _ _ (Eventually.of_forall fun _ => rfl) hbx, S.2, hT t]
    simp only [Pr.cusp _ _ hd (hx _), iff]
    rw [Finset.sum_boole]
    have e : {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ p.1) π₂ t} = (fun i => (i, (0 : Fin 1))) '' {i | RankinSelbergTheory.Du (ρ i) π₂ t} := by
      ext ⟨i, c⟩
      have : c = 0 := Subsingleton.elim _ _
      subst this
      simp
    show _ = Set.ncard {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ p.1) π₂ t}
    rw [e, Set.ncard_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), Set.ncard_eq_toFinset_card']
    simp
  rw [E]
end
end InducedEpsilonFactor₂
theorem poleOrderReduction_holds : PoleOrderReduction := by
  intro kit xk G D C DF DI DD W CD a ε rec hL F _ _ n ψ b hf hb
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  obtain ⟨r, m, ρ', x, ⟨hS, hE⟩, hx⟩ := hf
  have hc : ∀ i, (ρ' i).Cuspidal := by
    obtain ⟨φ, h, -⟩ := hS
    exact fun i => (h i).1
  choose π L using fun i => (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ (m i)).1 (ρ' i) (hc i)
  have U : ∀ i, 0 < m i ∧ (π i).Unitary := fun i =>
    ⟨(hc i).1, (L i).uni.1 (RankinSelbergIsobaric.uni_of (by have := hE i; rwa [show x i = 0 from hx i] at this))⟩
  have fψ : FamPar σ ψ (sumParameterFamily fun i => famC (π i)) := ((AutomorphicRepComparison.formalSumModelLifting_holds kit a ε rec hL k F σ).2.2 n ψ r m ρ' π L hS).2
  have sb : IsSatakeFrobeniusEigenvalueFamily σ (sumParameterFamily fun i => famC (π i)) b := hb.mono fun v p => by
    have Q := TransferCuspidality.R.LocalFrobeniusEigenvalues.core σ v (ψ.fin v) _ (fψ.1 v)
    obtain ⟨Φ, hΦ⟩ := (LocalCorrespondence.Fin1.parameterFacts_holds LocalCorrespondence.dic).phi (LocalCorrespondence.lf v)
    exact ⟨Q.1.1 p.1, (Q.2 p.1 Φ hΦ).symm.trans (p.2 Φ hΦ)⟩
  obtain ⟨A, -⟩ := psiE F 1
  have Us : InducedFamilyEpsilon.IsUnitaryCuspSum (sumParameterFamily fun i => famC (π i)) := ⟨r, m, π, U, rfl⟩
  obtain ⟨o, ou, oten, osat⟩ := (D kit.sch k).2.2.2
  obtain ⟨Ro, Lo⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ 1).2 one_pos o
  have hs : Ro.IsUnitaryCuspidalWithSatake fun _ => {1} := ⟨Lo.cusp, Lo.uni.2 ou, Eventually.of_forall fun v => (Lo.sat v _).2 (osat _)⟩
  refine ⟨fun T hN t j => ?_, fun n' π' a' φ' χ T hu hr ht hw t j => ?_⟩
  · obtain ⟨T₀, hQ, hT⟩ := InducedEpsilonFactor₂.count_of kit xk C CD hL σ U sb Lo hs
    rw [oten] at hQ
    obtain ⟨χ', hd⟩ := (nV psiE F).2.1 n ψ
    have Fe := hN A χ' hd
    rw [← add_zero (edge T)] at Fe
    rw [InducedEpsilonFactor₂.t_of G DF DI hL fψ hQ (InducedFamilyEpsilon.exp_one (Us.exp G)) (by simp) Fe]
    exact hT t j
  · obtain ⟨π₂, L'⟩ := (AutomorphicRepComparison.cuspidalModelLifting_holds kit a ε rec hL k F σ n').1 π' hu.1
    have U' := L'.uni.1 hu.2.1
    have hφ' := (L'.rc φ').1 hr
    have hχ := (DD k F σ n ψ _ fψ).2.2.2 n' φ' _ χ hφ' ht
    obtain ⟨T₀, hQ, hT⟩ := InducedEpsilonFactor₂.count_of kit xk C CD hL σ U sb L' hu
    obtain ⟨χ', hd⟩ := (nV psiE F).2.1 _ χ
    obtain ⟨⟨r₁, h₁, Fe⟩, -⟩ := hw A χ' hd
    rw [InducedEpsilonFactor₂.t_of G DF DI hL hχ hQ (Us.infiniteExponents_lt_one_tensor_unitaryCuspSum G (InducedFamilyEpsilon.IsUnitaryCuspSum.cusp π₂ hu.1.1 U')) (fun z hz => (h₁ z hz).2.1) Fe]
    exact hT t j
end CompletedLFunctionTheory
end
