import Gln.Functoriality.AdmissibleClasses.IteratedClass.Defs
import Gln.Functoriality.Statements.AutomorphicForms.IsobaricSums.Statement
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.Archimedean
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.LocalComponent
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalTransfers
import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.ParameterExistence
import Gln.Functoriality.Statements.ArchimedeanParameters.StandardModules
import Gln.Functoriality.Statements.ArchimedeanExactness.WeakLifts
import Gln.Functoriality.Statements.ArchimedeanParameters.CuspFormStatement
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.BaseChangeInduction
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AdmissibleClasses.T
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers.N (wS IndS)
open SolubleTowers.N.DeepCharacterCandidates
open AdmissibleField.In (atEm isobaricFamily)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem weilInduction_of_system_eq₂ (ws : SolubleTowers.N.WsA) (h : k ≤ K) {A : Isob k} {B : Isob K} (e : wS A = IndS k K (wS B)) : TotallyRealFunctoriality.IsWeilInduction h B A := by
  intro v
  have hP := (ptV k v).max
  have sB := (ws K B 0).1
  have sA := (ws k A 0).1
  have hv : (PolarisedDeformation.pt k _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ hP).ov.symm.trans (ptV k v).ov)
  funext g
  rw [← weilSystem_placePoint_eq_localChar]
  by_cases hg : g ∈ WW k (ptV k v).P
  · have D := SolubleTowers.SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV k v) (ptV K w)) (fun w hw => by
      rw [hv] at hw
      have m := mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV K w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    rw [e]
    show ∑ᶠ t : Gal k ⧸ (Gal K).subgroupOf (Gal k), _ = _
    rw [D, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := mv_spec h v w hw
    have hg' : g ∈ (ptV k v).W := hg
    rw [restrictConjCharacter_of_mem hg', inv_inv, ← m.2, weilSystem_placePoint_eq_localChar]
    rfl
  · rw [isCharacterSystem_eq_zero_of_not_mem sA hP hg, Finset.sum_apply]
    refine (Finset.sum_eq_zero fun w _ => ?_).symm
    have hg' : g ∉ (ptV k v).W := hg
    simp [restrictConjCharacter, subgroupExtendByZero₃, hg']
theorem induced_parameter_nonempty {x y : Pt} {s : G} (o : WeilDeligneTheory.Ov x y s) (a : IrrF y) : ∃ c, c ∈ induceIndecomposable x y s a := by
  refine Multiset.exists_mem_of_ne_zero fun z => ?_
  have d := dim_induceParameter weil o {(a, 0)}
  obtain ⟨T, _, r, hr⟩ := o.reps weil
  obtain ⟨t, -⟩ := hr.ex 1 (one_mem _)
  have c : 0 < y.W.relIndex (WW x.k y.P) := hr.card ▸ Fintype.card_pos_iff.2 ⟨t⟩
  obtain ⟨n, n0, hn⟩ := a.1.isB (b := False)
  have p : 0 < SymmetricPowerDeduction.Loc.parameterDim (l := locOf y) {(a, 0)} := by
    show 0 < (Multiset.map (fun b : IrrF y × ℝ => ⌊(b.1.1.1 1).re⌋₊ * (b.1.2 + 1)) {(a, 0)}).sum
    rw [Multiset.map_singleton, Multiset.sum_singleton]
    show 0 < ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
    rw [hn.one]
    simpa using n0
  rw [induceParameter₂, Multiset.singleton_bind] at d
  simp only [z, Multiset.map_zero] at d
  exact (Nat.mul_pos c p).ne d
theorem D_ex (n : ℕ) (t : ℝ) : ∃ c, c ∈ SymmetricPowerDeduction.RI.D n t := by
  refine Multiset.exists_mem_of_ne_zero ?_
  unfold SymmetricPowerDeduction.RI.D
  split_ifs <;> simp
theorem atEm_ex (φ : TotallyRealAndCMFunctoriality.Fam K) (w : CP K) (τ : K →+* ℂ) (e : InfinitePlace.mk τ = w.1) {a} (ha : a ∈ φ.co w) :
    ∃ b ∈ atEm φ τ, b.2 = a.2 := by
  obtain ⟨w, hw⟩ := w
  subst e
  unfold atEm
  rw [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw)]
  split_ifs
  · exact ⟨a, ha, rfl⟩
  · exact ⟨(-a.1, a.2), Multiset.mem_map_of_mem _ ha, rfl⟩
theorem fin_ex (h : k ≤ K) (φ : ∀ w, Par (ptV K w)) (w : AutomorphicTensorProduct.Pl K) {a : IrrF (ptV K w) × ℝ} (ha : a ∈ φ w) :
    ∃ b ∈ AutomorphicRepresentationsGL.indFin h φ (und h w), b.2 = a.2 := by
  have mw : w ∈ (AutomorphicRepresentationsGL.finite_placeLiesOver h (und h w)).toFinset := by
    rw [← TotallyRealFunctoriality.x2.placesOver_eq_toFinset₂ h (und h w)]
    exact BaseChangeAndInduction.mem_placesOver₆.2 rfl
  have o : AutomorphicRepresentationsGL.PlaceLiesOver₆ h (und h w) w := by
    have := Finset.mem_coe.2 mw
    simpa using this
  obtain ⟨c, hc⟩ := induced_parameter_nonempty (_root_.AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) a.1
  exact ⟨(c, a.2), Multiset.mem_sum.2 ⟨w, mw, Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map_of_mem (fun c => (c, a.2)) hc⟩⟩, rfl⟩
theorem classPropertyAscends_of_supercuspidalCorrespondence (I : In) (Z : SupercuspidalCorrespondenceExists) (hr : LocalLanglandsCorrespondence.RecS) (hi : AdmissibleField.In.InfInd) : Q.ClassPropertyAscends := by
  intro k K _ _ h t4 ai _ π tp
  have u1 : AutomorphicTensorProduct.Unit {TotallyRealFunctoriality.ofUnitaryCusp π} := AutomorphicTensorProduct.unit_one.2 π.2.2
  obtain ⟨A, uA, eA⟩ := ai {TotallyRealFunctoriality.ofUnitaryCusp π} u1
  have W : IsWeakAutomorphicInduction h {TotallyRealFunctoriality.ofUnitaryCusp π} A := SolubleTowers.MixedArtinSystems.xa I Z h A _ eA
  have tA : CMBaseChange.IsTemperedAlmostEverywhere₃ A := SolubleTowers.AlmostEverywhereTempered.tempered_ae_of_isWeakInduction I uA tp W
  have tm : ∀ ρ (m : ρ ∈ A), TotallyRealAndCMFunctoriality.Tempered (⟨ρ.1, ρ.2, uA ρ m⟩ : UC k) := fun ρ m => t4 _ (SolubleTowers.AlmostEverywhereTempered.tempered_ae_of_mem m tA)
  obtain ⟨iR, iC⟩ := hi k K h _ A u1 uA W
  have tR : ∀ v, ∀ a ∈ (isobaricFamily A).re v, a.2 = 0 := fun v a ha => by
    obtain ⟨ρ, m, ha⟩ := Multiset.mem_bind.1 ha
    exact (tm ρ m).2.1 v a ha
  have tC : ∀ v, ∀ a ∈ (isobaricFamily A).co v, a.2.re = 0 := fun v a ha => by
    obtain ⟨ρ, m, ha⟩ := Multiset.mem_bind.1 ha
    exact (tm ρ m).2.2 v a ha
  refine ⟨fun w a ha => ?_, fun w a ha => ?_, fun w a ha => ?_⟩
  · have e := TotallyRealFunctoriality.x2.par_ind Z (TotallyRealFunctoriality.smf I) hr h π A uA (weilInduction_of_system_eq₂ (SolubleTowers.N.wsA I Z) h eA) (und h w)
    obtain ⟨b, m, eb⟩ := fin_ex h (fun w => π.1.2.par (ptV K w)) w ha
    rw [← e] at m
    obtain ⟨ρ, mρ, m⟩ := Multiset.mem_bind.1 m
    exact eb.symm.trans ((tm ρ mρ).1 (und h w) b m)
  · refine tR (ArchimedeanWeilGroup.ArchGammaFactorRegrouping.vReal h w) a ?_
    rw [iR]
    refine Multiset.mem_add.2 (.inl (Multiset.mem_sum.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, ?_⟩))
    exact Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, ha⟩
  · have ha' : a ∈ (isobaricFamily ({TotallyRealFunctoriality.ofUnitaryCusp π} : Isob K)).co w := Multiset.mem_bind.2 ⟨_, Multiset.mem_singleton_self _, ha⟩
    rcases (w.1.comap (incl h)).isReal_or_isComplex with r | r
    · obtain ⟨c, hc⟩ := D_ex a.1.natAbs a.2.im
      refine tR ⟨_, r⟩ (c, a.2.re) ?_
      rw [iR]
      refine Multiset.mem_add.2 (.inr (Multiset.mem_sum.2 ⟨w, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, ?_⟩))
      exact Multiset.mem_bind.2 ⟨a, ha', Multiset.mem_map_of_mem _ hc⟩
    · obtain ⟨b, hb, e⟩ := atEm_ex _ w _ (ArchimedeanWeilGroup.ArchGammaFactorRegrouping.mk_top h ⟨_, r⟩ w) ha'
      rw [← e]
      refine tC ⟨_, r⟩ b ?_
      rw [iC]
      exact Multiset.mem_sum.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ArchimedeanWeilGroup.ArchGammaFactorRegrouping.top_comp h rfl⟩, hb⟩
theorem classPropertyAscends_of_open (O : TotallyRealFunctoriality.Open) : Q.ClassPropertyAscends := classPropertyAscends_of_supercuspidalCorrespondence O.core.gl O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recS ArchimedeanWeilGroup.infAll.1
end AdmissibleClasses.T
