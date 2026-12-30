import Gln.ArtinConjecture.GaloisFields.Statements.FamilySystems.Defs
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFiniteParameters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Places
import Gln.Functoriality.Statements.PadicGroups.LocalLanglands.Part03
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.RankinSelbergWeights
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.EulerProductConvergence
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
namespace ArtinSoluble.X.A12
open ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.SmallnessUnderOperations Filter Topology
namespace MuellerSpehFixedFormBound
variable {x : LocalCorrespondence.LF} {n : ℕ} {U : LocalCorrespondence.WD x n} (M : LocalCorrespondence.LocalFieldModel x) {θ C : ℝ}

theorem root_le {t : Multiset ℂ} {R : ℝ} (pos : 0 < R) (h : ∀ m, 0 < m → ‖(t.map (· ^ m)).sum‖ ≤ C * R ^ m) {a} (m : a ∈ t) : ‖a‖ ≤ R := by
  have := LocalLanglandsCorrespondence.t3s.psum_bdd (t.map (· / (R : ℂ))) (max C t.card) (fun m => ?_) _ (Multiset.mem_map_of_mem _ m)
  · rwa [norm_div, Complex.norm_of_nonneg pos.le, div_le_one pos] at this
  obtain rfl | m0 := m.eq_zero_or_pos
  · simp
  simp only [Multiset.map_map, Function.comp_def, div_pow, Multiset.sum_map_div, norm_div, norm_pow, Complex.norm_of_nonneg pos.le]
  exact le_max_of_le_left ((div_le_iff₀ (by positivity)).2 (h m m0))

theorem of_tr (s : SmallF U) (u : U.Unr) {Φ} (d : LocalCorrespondence.LF.deg Φ = -1) (h : ∀ m : ℕ, 0 < m → ‖U.tr (Φ ^ m)‖ ≤ C * (x.q : ℝ) ^ (θ * m)) :
    ∀ a ∈ M.par U, |a.2| ≤ θ := by
  have q := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt x
  have eq : (WeilDeligneTheory.locOf M.pt).q = x.q := congrArg Nat.cast M.q
  have k (a) (m : a ∈ M.par U) : -a.2 ≤ θ := by
    obtain ⟨un, e⟩ := WeilDeligneDictionary.Fin1.pUnr x M n U
    have := root_le (t := SymmetricPowerDeduction.Loc.sat (M.par U)) (C := C) (R := x.q ^ θ) (by positivity) (fun m k => ?_) (Multiset.mem_map_of_mem _ m)
    · rwa [norm_mul, ((LocalCorrespondence.LocalFieldBasicFacts.laws _).unr_dim _ (un.1 u a m)).2, one_mul, eq, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Real.rpow_le_rpow_left_iff q] at this
    · rw [← e u Φ d, ← ArtinGaloisProofs.InductionFunctionalEquation.trace_pow_eq_sum_roots_of_isSemisimple _ (U.ss Φ), ← U.ρ.map_pow, ← Real.rpow_mul_natCast (by positivity)]
      exact h m k
  exact fun a m => abs_le'.2 ⟨by simpa using k (a.1, -a.2) (((smallF_iff M U).1 s).2 ▸ Multiset.mem_map_of_mem _ m), k a m⟩

theorem of_par (s : SmallF U) (h : ∀ a ∈ M.par U, |a.2| ≤ θ) : ∃ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, LocalCorrespondence.WD x (d i)) (t : Fin k → ℝ),
    (∀ i, (V i).IsEssentiallyDiscreteParameter 0 ∧ |t i| ≤ θ) ∧ LocalCorrespondence.WD.IsSum V (fun i => (t i : ℂ)) U := by
  obtain ⟨k, d, V, t, hV, s, -⟩ := s
  refine ⟨k, d, V, t, fun i => ⟨(hV i).1, ?_⟩, s⟩
  obtain ⟨b, e⟩ := ((WeilDeligneDictionary.Fin1.pSp x M).2.2 _ _ 0).1 (hV i).1
  refine h (b, t i) ?_
  rw [(WeilDeligneDictionary.Fin1.pSum x M _ d V t n U).1 s, Multiset.mem_sum]
  exact ⟨i, Finset.mem_univ _, by simp [e, SymmetricPowerDeduction.Loc.shift]⟩

theorem near {α : Type} {s : Multiset α} {f : α → ℝ} (h : ∀ a ∈ s, f a < C) : ∀ᶠ θ in 𝓝 C, ∀ a ∈ s, f a ≤ θ :=
  s.finite_toSet.eventually_all.2 fun a m => eventually_ge_nhds (h a m)

end MuellerSpehFixedFormBound

theorem fixedFormExponentBoundReduction_holds : ArtinGalois.BaseChangeLemmaOfInputs.FixedFormExponentBoundReduction := by
  intro T a ε r L F _ _ f φ hf h
  replace h := ArtinGaloisProofs.LocalParameterResInd.single_iff.2 h
  obtain ⟨sF, sR, sC⟩ := T.small a ε r L F (single f) φ ⟨fun _ => rfl, fun _ => hf⟩ h
  obtain ⟨-, dat, -⟩ := (T.comp a ε r L F (single f) fun _ => hf).2 φ h
  obtain ⟨ϑ, pos, C, bd⟩ := ArtinGaloisProofs.LuoRudnickSarnakBound₂.bound f hf
  obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.a12_ht.exists_frobs (F := F) T
  have M (v : RamanujanSelberg.Pl F) := (LocalCorrespondence.Fin0.modelNonempty_holds (LocalCorrespondence.lf v)).some
  have ae : ∀ᶠ v in cofinite, ∀ a ∈ (M v).par (φ.fin v), |a.2| ≤ 1 / 2 - ϑ := by
    filter_upwards [dat, φ.unr] with v dat u
    refine MuellerSpehFixedFormBound.of_tr _ (C := C) (sF v) u (hΦ v) fun m k => ?_
    rw [dat (Φ v ^ m) m (show m • LocalCorrespondence.LF.deg (Φ v) = -m by simp [hΦ v]) k, show ArtinGalois.Pair.isobaricSumDatum (single f) v m = _ from Fin.sum_univ_one _]
    exact le_trans (by simp [single]) (bd v m k)
  obtain ⟨θ, lt, le, fin, inf⟩ := ((eventually_ge_nhds (sub_lt_self (1 / 2) pos)).and <|
    ((eventually_cofinite.1 ae).eventually_all.2 fun v _ => MuellerSpehFixedFormBound.near ((smallF_iff (M v) _).1 (sF v)).1).and <|
    (eventually_all.2 fun w => eventually_all.2 fun k => MuellerSpehFixedFormBound.near (sR w k).1).and
    (eventually_all.2 fun w => eventually_all.2 fun k => MuellerSpehFixedFormBound.near (sC w k).1)).exists_lt
  exact ⟨θ, lt, fun v => MuellerSpehFixedFormBound.of_par (M v) (sF v) ((em _).symm.elim (fin v) fun h a m => (h a m).trans le), inf⟩

end ArtinSoluble.X.A12
