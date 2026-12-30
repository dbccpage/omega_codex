import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PoleUniqueness
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TransfersAdmissibleFields
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredients
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySumFamilies
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ParameterAlgebra
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.PoleMultisetUniqueness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open AdmissibleField.In (atEm cjC)
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily AutomorphicHypotheses AdmissibleModelClauses)
open SymmetricPowerDeduction.Loc (tenP dualP Unr sat)
open RamanujanSelberg (satR)
theorem sat_add {l : SymmetricPowerDeduction.Loc} (A B : l.Par) : sat (A + B) = sat A + sat B := Multiset.map_add _ _ _
section
variable {k : Fld} [NumberField k]
theorem isTemperedFamily_dual {φ : TotallyRealAndCMFunctoriality.Fam k} (h : IsTemperedFamily φ) : IsTemperedFamily (dualF φ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun v a ha => ?_, fun w a ha => ?_, fun w a ha => ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simp [h1 v b hb]
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simp [h2 w b hb]
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simp [h3 w b hb]
theorem atEm_add (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (addFamily φ ψ) t = atEm φ t + atEm ψ t := by
  unfold atEm
  split_ifs
  · exact ArchimedeanWeilGroup.ParameterAlgebra.res_add _ _
  · rfl
  · exact Multiset.map_add _ _ _
theorem sat_dual {K : Type} [Field K] [NumberField K] (S : SupercuspidalCorrespondenceExists) (σ : k ≃+* K) {n : ℕ} (π : Cusp k (Fin n))
    (e : famC π.dual = dualF (famC π)) {a : RamanujanSelberg.Pl K → Multiset ℂ} (h : IsSatakeFrobeniusEigenvalueFamily σ (famC π) a) :
    IsSatakeFrobeniusEigenvalueFamily σ (dualF (famC π)) fun v => (a v).map (·⁻¹) := by
  have t : Tendsto (plE σ) cofinite cofinite := (plE σ).injective.tendsto_cofinite
  filter_upwards [h, t.eventually (MatchedContragredients.ae_sph π.dual), t.eventually (MatchedContragredients.ae_sph π), t.eventually (MatchedContragredients.ae_dual π)]
    with v h0 p1 p2 p3
  obtain ⟨u, s⟩ := h0
  rw [← e]
  refine ⟨(AutomorphicRepComparison.IsModerateCuspFunction.par_sph S π.dual _).1.1 p1, ?_⟩
  rw [(AutomorphicRepComparison.IsModerateCuspFunction.par_sph S π.dual _).2 p1, p3, ← (AutomorphicRepComparison.IsModerateCuspFunction.par_sph S π _).2 p2, s]
theorem tensorFamily_singleton_unit {o : TotallyRealAndCMFunctoriality.Fam k} (h : ∀ φ, tenF φ o = φ) (φ : TotallyRealAndCMFunctoriality.Fam k) :
    tenF φ (sumParameterFamily fun _ : Fin 1 => o) = φ := by
  have e : (sumParameterFamily fun _ : Fin 1 => o) = o := by
    simp only [sumParameterFamily, Finset.univ_unique, Finset.sum_singleton]
  rw [e, h]
theorem split (Sm : IsobaricSumPairProperties) (o : Cusp k (Fin 1)) (oU : o.Unitary) (oT : ∀ φ, tenF φ (famC o) = φ) {X : TotallyRealAndCMFunctoriality.Fam k} {N : ℕ}
    (h0 : IsSumOfCuspidalParameters X N {0}) (pX : HasFunctionalEquationWithPoles X {0}) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (ρ : ∀ i, Cusp k (Fin (m i))) (a : ℕ) (ρ₀ : Cusp k (Fin a)), N = a + ∑ i, m i ∧
      (∀ i, 0 < m i ∧ (ρ i).Unitary) ∧ RankinSelbergTheory.Du ρ₀ o 0 ∧ X = addFamily (sumParameterFamily fun i => famC (ρ i)) (famC ρ₀) ∧
      HasFunctionalEquationWithPoles (sumParameterFamily fun i => famC (ρ i)) 0 := by
  obtain ⟨r, m, ρ, y, hN, hρ, rfl⟩ := h0
  have hu : ∀ i, 0 < m i ∧ (ρ i).Unitary := fun i => by
    obtain ⟨h1, h2, h3⟩ := hρ i
    have e : y i = 0 := h3
    rw [e] at h2
    refine ⟨h1, ?_⟩
    simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using h2
  have ou : ∀ i : Fin 1, 0 < (fun _ : Fin 1 => 1) i ∧ ((fun _ => o) i : Cusp k (Fin 1)).Unitary := fun _ => ⟨one_pos, oU⟩
  obtain ⟨T, pT, cT⟩ := Sm k r m ρ 1 (fun _ => 1) (fun _ => o) hu ou
  rw [tensorFamily_singleton_unit oT] at pT
  have eT : T = {0} := pre_uniq pT pX
  subst eT
  have c0 := cT 0
  rw [Multiset.count_singleton_self] at c0
  obtain ⟨⟨i₀, j⟩, hs⟩ := Set.ncard_eq_one.1 c0.symm
  have hi0 : RankinSelbergTheory.Du (ρ i₀) o 0 := by
    have : (i₀, j) ∈ {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ p.1) o 0} := by
      rw [hs]; rfl
    exact this
  have huniq : ∀ i, RankinSelbergTheory.Du (ρ i) o 0 → i = i₀ := fun i h => by
    have : (i, (0 : Fin 1)) ∈ {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ p.1) o 0} := h
    rw [hs] at this
    exact congrArg Prod.fst (Set.mem_singleton_iff.1 this)
  have hnone : ∀ i t, t ≠ 0 → ¬ RankinSelbergTheory.Du (ρ i) o t := fun i t ht h => by
    have c := cT t
    rw [Multiset.count_singleton, if_neg ht] at c
    have hf := (Set.ncard_eq_zero (Set.toFinite _)).1 c.symm
    have : (i, (0 : Fin 1)) ∈ {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ p.1) o t} := h
    rw [hf] at this
    exact this
  obtain _ | r := r
  · exact i₀.elim0
  refine ⟨r, fun j => m (i₀.succAbove j), fun j => ρ (i₀.succAbove j), m i₀, ρ i₀, ?_, fun j => hu _, hi0, ?_, ?_⟩
  · rw [hN, Fin.sum_univ_succAbove _ i₀]
  · refine AutomorphicRepComparison.IsModerateCuspFunction.fam_ext (fun v => ?_) (fun v => ?_) fun v => ?_
    · show ∑ i, (famC (ρ i)).fin v = ∑ i, (famC (ρ (i₀.succAbove i))).fin v + (famC (ρ i₀)).fin v
      rw [Fin.sum_univ_succAbove _ i₀, add_comm]
    · show ∑ i, (famC (ρ i)).re v = ∑ i, (famC (ρ (i₀.succAbove i))).re v + (famC (ρ i₀)).re v
      rw [Fin.sum_univ_succAbove _ i₀, add_comm]
    · show ∑ i, (famC (ρ i)).co v = ∑ i, (famC (ρ (i₀.succAbove i))).co v + (famC (ρ i₀)).co v
      rw [Fin.sum_univ_succAbove _ i₀, add_comm]
  · obtain ⟨T', pT', cT'⟩ := Sm k r (fun j => m (i₀.succAbove j)) (fun j => ρ (i₀.succAbove j)) 1 (fun _ => 1) (fun _ => o)
      (fun j => hu _) ou
    rw [tensorFamily_singleton_unit oT] at pT'
    have e0 : T' = 0 := by
      refine Multiset.ext.2 fun t => ?_
      rw [cT' t, Multiset.count_zero]
      have : {p : Fin r × Fin 1 | RankinSelbergTheory.Du (ρ (i₀.succAbove p.1)) o t} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun p hp => ?_
        have hp' : RankinSelbergTheory.Du (ρ (i₀.succAbove p.1)) o t := hp
        by_cases ht : t = 0
        · subst ht
          exact Fin.succAbove_ne i₀ p.1 (huniq _ hp')
        · exact hnone _ t ht hp'
      rw [this, Set.ncard_empty]
    rw [← e0]
    exact pT'
theorem eq_one_and_family_eq_dual_of_dual_rank_one (D1 : ∀ φ : TotallyRealAndCMFunctoriality.Fam k, dualF (dualF φ) = φ) (D2 : ∀ n (π : Cusp k (Fin n)), famC π.dual = dualF (famC π))
    {a : ℕ} {ρ : Cusp k (Fin a)} {o : Cusp k (Fin 1)} (d : RankinSelbergTheory.Du ρ o 0) : a = 1 ∧ famC ρ = dualF (famC o) := by
  obtain ⟨h, e⟩ := d
  subst h
  refine ⟨rfl, ?_⟩
  have e' : o = ρ.dual := by simpa [AutomorphicRepresentationsGL.twAbs_zero] using e
  rw [e', D2, D1]
end
end CompletedLFunctionTheory.PoleMultisetUniqueness
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open AutomorphicRepComparison (famC sumParameterFamily IsSumOfCuspidalParameters IsSatakeFrobeniusEigenvalueFamily IsTemperedFamily)
open SymmetricPowerDeduction.Loc (tenP dualP Unr sat)
theorem adX : AdX := fun kit kd D P Sm f2 k _ hk n π hn U hT => by
  obtain ⟨D1, D2, D3, o, oU, oT, oS⟩ := D kit.sch k
  have ed := (D2 n π).1
  have U' := (D2 n π).2 U
  have x0 : AutomorphicRepComparison.HasDeterminantExponent π 0 := by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using U
  have x0' : AutomorphicRepComparison.HasDeterminantExponent π.dual 0 := by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using U'
  obtain ⟨X, -, -, -, hten⟩ := (AutomorphicRepComparison.twJ kit.sch kit.df.dim k).2.1 (kd.c2 k hk) n n π π.dual 0 0 hn hn x0 x0'
  obtain ⟨h00, hi⟩ := hten (Or.inl (Eventually.of_forall hT.1))
  have h0 : IsSumOfCuspidalParameters X (n * n) {0} := by simpa using h00
  have eX : X = tenF (famC π) (dualF (famC π)) := by
    rw [← ed]
    obtain ⟨e1, e2, e3⟩ := hi
    exact AutomorphicRepComparison.IsModerateCuspFunction.fam_ext e1 e2 e3
  have du : RankinSelbergTheory.Du π π.dual 0 := ⟨rfl, by simp [AutomorphicRepresentationsGL.twAbs_zero]⟩
  have pX : HasFunctionalEquationWithPoles X {0} := by
    have := (P k n n π π.dual hn hn U U').2 0 du
    rw [ed] at this
    rw [eX]
    exact this
  obtain ⟨r, m, ρ, a, ρ₀, hN, hu, hd, eX', pψ⟩ := PoleMultisetUniqueness.split Sm o oU oT h0 pX
  obtain ⟨a1, eo⟩ := PoleMultisetUniqueness.eq_one_and_family_eq_dual_of_dual_rank_one (fun φ => (D1 φ φ).2) (fun n π => (D2 n π).1) hd
  subst a1
  have one : IsOne (famC ρ₀) := fun φ => by
    have e1 := congrArg dualF (oT (dualF φ))
    rw [(D1 (dualF φ) (famC o)).1, (D1 φ φ).2] at e1
    rw [eo]
    exact e1
  have tπ := TransfersAdmissibleFields.isTemperedAtEmbedding_of_isTemperedFamily f2 hT
  have tX : ∀ t, IsTemperedAtEmbedding X t := by
    rw [eX]
    exact (f2.2 k (famC π) (dualF (famC π)) tπ).2.1 (TransfersAdmissibleFields.isTemperedAtEmbedding_of_isTemperedFamily f2 (PoleMultisetUniqueness.isTemperedFamily_dual hT))
  refine ⟨sumParameterFamily fun i => famC (ρ i), famC ρ₀, one, eX.symm.trans eX', ⟨r, m, ρ, fun _ => 0, by omega,
    fun i => ⟨(hu i).1, by simpa [AutomorphicRepComparison.HasDeterminantExponent, AutomorphicRepresentationsGL.twAbs_zero] using (hu i).2, rfl⟩, rfl⟩, fun t p hp => ?_, fun _ => pψ,
    fun K _ _ σ b hs => ?_⟩
  · refine tX t p ?_
    rw [eX', PoleMultisetUniqueness.atEm_add]
    exact Multiset.mem_add.2 (Or.inl hp)
  · have h1 := PoleMultisetUniqueness.sat_dual kit.sch σ π ed hs
    have h2 := (AutomorphicRepComparison.satakeTensorSymmetricPower_holds kit.sch k K σ).1 (famC π) (dualF (famC π)) X b _ (fun v => by rw [eX]; rfl) hs h1
    have h3 : IsSatakeFrobeniusEigenvalueFamily σ (famC ρ₀) fun _ => {1} := by
      have h4 : IsSatakeFrobeniusEigenvalueFamily σ (famC o) fun _ => {1} := Eventually.of_forall fun v =>
        ⟨(AutomorphicRepComparison.IsModerateCuspFunction.par_sph kit.sch o _).1.1 (oS _).1, ((AutomorphicRepComparison.IsModerateCuspFunction.par_sph kit.sch o _).2 (oS _).1).trans (oS _).2⟩
      have h5 := PoleMultisetUniqueness.sat_dual kit.sch σ o (D2 1 o).1 h4
      rw [eo]
      simpa using h5
    rw [eX'] at h2
    filter_upwards [h2, h3] with v g2 g3
    obtain ⟨u2, s2⟩ := g2
    obtain ⟨u3, s3⟩ := g3
    refine ⟨fun c hc => u2 c (Multiset.mem_add.2 (Or.inl hc)), ?_⟩
    have e : TransferCuspidality.tensorSatake b (fun v => (b v).map (·⁻¹)) v = TransferCuspidality.hom b b v := by
      simp [TransferCuspidality.tensorSatake, TransferCuspidality.hom, CyclicBaseChange.pairs, Multiset.map_map, div_eq_mul_inv]
    show _ = (TransferCuspidality.hom b b v).erase 1
    rw [← e, ← s2]
    show _ = (sat ((sumParameterFamily fun i => famC (ρ i)).fin (plE σ v) + (famC ρ₀).fin (plE σ v))).erase 1
    rw [PoleMultisetUniqueness.sat_add, s3, add_comm, Multiset.singleton_add, Multiset.erase_cons_head]
end CompletedLFunctionTheory
end
