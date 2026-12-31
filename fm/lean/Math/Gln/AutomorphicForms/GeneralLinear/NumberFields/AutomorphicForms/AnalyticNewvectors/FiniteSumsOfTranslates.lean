import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.FinitePlaceNewvectors
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.TestVector

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}
open GeneralLinearForms.LocalLevelBound (IsWhittakerNormalForm IsFixedByLastRowCongruence Ord Row)
open GeneralLinearForms.LocalZetaFunction (HasScalarZetaCoefficients)
open GeneralLinearForms.WhittakerRays (spn)
open GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂ (adelicBlockEmbed_localEmbed comm1)
open GeneralLinearForms.Proofs₂.GammaRecurrenceRelation (localEmbedding_supported_singleton on_mul)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉ HasLevelAlong)
open GeneralLinearForms.GodementJacquet (localMatrixSize)
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS (KlS)

def Tr (S : Finset (Pl k)) (n : ℕ) : Subalgebra ℂ (AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n) := Algebra.adjoin ℂ (RightTranslationOperator₂ '' {y | IsTrivialOffPlaces S y})

theorem Tr.mem {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) (V : Submodule ℂ (AdelicBoundedContinuous k n)) (hV : ∀ y, IsTrivialOffPlaces S y → ∀ φ ∈ V, RightTranslationOperator₂ y φ ∈ V) : ∀ φ ∈ V, T φ ∈ V := by
  induction h using Algebra.adjoin_induction with
  | mem T h => obtain ⟨y, hy, rfl⟩ := h; exact hV y hy
  | algebraMap c => exact fun φ => V.smul_mem c
  | add _ _ _ _ a b => exact fun φ h => V.add_mem (a φ h) (b φ h)
  | mul _ _ _ _ a b => exact fun φ h => a _ (b φ h)

omit [AdeleTopologyProperties k] in
theorem on_comm {S : Finset (Pl k)} {x y : G k n} (hy : IsTrivialOffPlaces S y) (hx : Ofs S x) : x * y = y * x :=
  (adelicAnalysis_aux_three_holds k n).ext _ _ (by simp [hy.1]) fun v => by
    by_cases e : v ∈ S
    · simp [hx v e]
    · simp [hy.2 v e]

theorem Tr.comm {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) {x} (hx : Ofs S x) : T * RightTranslationOperator₂ x = RightTranslationOperator₂ x * T :=
  (Algebra.commute_of_mem_adjoin_of_forall_mem_commute h (by
    rintro _ ⟨y, hy, rfl⟩
    exact ((smooth_vectors_aux_one k n).mul.2 ..).symm.trans (on_comm hy hx ▸ (smooth_vectors_aux_one k n).mul.2 ..))).eq.symm

theorem Tr.fix {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) {x} (hx : Ofs S x) {φ : AdelicBoundedContinuous k n} (e : ∀ g, φ (g * x) = φ g) (g) : T φ (g * x) = T φ g := by
  have := congrArg (fun L : AdelicBoundedContinuous k n →L[ℂ] AdelicBoundedContinuous k n => L φ g) (Tr.comm h hx)
  simp only [ContinuousLinearMap.mul_apply, show RightTranslationOperator₂ x φ = φ from BoundedContinuousFunction.ext e] at this
  exact this.symm

theorem Tr.invq {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) {φ : AdelicBoundedContinuous k n} (e : IsInvariantRationalUnipotentFromRow n φ) : IsInvariantRationalUnipotentFromRow n (T φ) :=
  Tr.mem h ⟨⟨⟨{φ | IsInvariantRationalUnipotentFromRow n φ}, fun a b γ g h => by simp [a γ g h, b γ g h]⟩, fun _ _ _ => rfl⟩, fun c _ a γ g h => by simp [a γ g h]⟩
    (fun y _ φ a γ g h => (congrArg φ (mul_assoc ..)).trans (a γ _ h)) φ e

theorem Tr.in {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) {η α} {φ : AdelicBoundedContinuous k n} (e : In η S α φ) : In η S α (T φ) := by
  obtain ⟨⟨V, -, hV⟩, H⟩ := smooth_vectors_aux_two k n η S ∅ α 1 fun v hv => (e.2.2 v hv).1
  have l : ∀ w : AdelicBoundedContinuous k n, Lev ∅ 1 w := fun w y g hy => by
    rw [(adelicAnalysis_aux_three_holds k n).ext y 1 (Units.ext (by simpa [sub_eq_zero] using hy.1)) fun v => by simp [hy.2.1 v], mul_one]
  exact ((hV _).1 (Tr.mem h V (fun y hy ψ a => (hV _).2 ⟨(H ψ).1 y hy.2 ((hV _).1 a).1, l _⟩) φ ((hV _).2 ⟨e, l _⟩))).1

omit [AdeleTopologyProperties k] in
theorem lev_iff {φ : G k n → ℂ} : (∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ) ↔ ∀ᶠ y in 𝓝 (1 : G k n), glInfiniteComponent y = 1 → ∀ g, φ (g * y) = φ g := by
  have A := adelicAnalysis_aux_three_holds k n
  refine ⟨fun ⟨M, _, h⟩ => mem_of_superset (A.opn 1 M one_pos) fun y hy e g => h y g ⟨by simp [e], hy.2⟩, fun h => ?_⟩
  obtain ⟨ε, M, e, hM, h⟩ := A.nhd' _ h
  exact ⟨M, hM, fun y g hy => h y ⟨hy.1.trans e.le, hy.2⟩ (Units.ext (by simpa [sub_eq_zero] using hy.1)) g⟩

theorem exists_level_rightTranslate_of_level {φ : AdelicBoundedContinuous k n} (y) (e : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M (RightTranslationOperator₂ y φ) := by
  rw [lev_iff] at e ⊢
  have : Tendsto (fun x => y⁻¹ * x * y) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact (this.eventually e).mono fun x h e g => by simpa [RightTranslationOperator₂, mul_assoc] using h (by simp [e]) (g * y)

theorem Tr.lev {S : Finset (Pl k)} {T} (h : T ∈ Tr S n) {φ : AdelicBoundedContinuous k n} (e : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M (T φ) :=
  Tr.mem h ⟨⟨⟨{φ | ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ}, fun a b => lev_iff.2 (((lev_iff.1 a).and (lev_iff.1 b)).mono fun y h e g => by simp [h.1 e, h.2 e])⟩,
    lev_iff.2 (.of_forall fun _ _ _ => rfl)⟩, fun c _ a => lev_iff.2 ((lev_iff.1 a).mono fun y h e g => by simp [h e])⟩ (fun y _ _ => exists_level_rightTranslate_of_level y) φ e

theorem Tr.norCondition_map_of_mem_translateSums {S : Finset (Pl k)} {T} (h : T ∈ Tr S (m + 1)) {D v} (hv : v ∉ S) {φ : AdelicBoundedContinuous k (m + 1)} (e : Nor D v φ) : Nor D v (T φ) := by
  obtain ⟨L, -, hL⟩ := (s_Rw_St_co1 k (m + 1) 1).clm 0
  refine ⟨fun κ hκ => Tr.fix h (fun w hw => by simp [((adelicAnalysis_aux_three_holds k _).jF v _).2.2 w fun e => hv (e ▸ hw)]) (e.1 κ hκ), fun g x hg ne => by_contra fun no => ne ?_⟩
  rw [← hL]
  exact Tr.mem h ⟨⟨⟨{φ | ∀ g, gv v g = up m.le_succ x → L φ g = 0}, fun a b g h => by simp [a g h, b g h]⟩, fun _ _ => by simp⟩, fun c _ a g h => by simp [a g h]⟩
    (fun y hy ψ a g h => by rw [hL]; exact ((s_Rw_St_co1 k _ 1).rt 0 ψ y g).trans (hL ψ ▸ a _ (by simp [h, hy.2 v hv]))) φ
    (fun g h => hL φ ▸ by_contra fun ne => no (e.2 g x h ne)) g hg

omit [AdeleTopologyProperties k] in
theorem conjugation_law {v : Pl k} (g : GL (Fin n) (v.adicCompletion k)) {t t' : v.adicCompletion k} (h : localMatrixSize v g ^ 2 * ‖t'‖ ≤ ‖t‖) (ht : ‖t‖ ≤ 1) {κ} (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t') :
    g⁻¹ * κ * g ∈ PrincipalCongruenceSubgroup₉ v n t ∧ g * κ * g⁻¹ ∈ PrincipalCongruenceSubgroup₉ v n t := by
  have B := adelic_analysis_basis_statement k
  have ns := fun f : Fin n → _ => Proofs₂.TorusLaurentExpansion.norm_sum_le_adicCompletion₂ B v Finset.univ f (norm_nonneg t)
  have z : 0 ≤ localMatrixSize v g := zero_le_one.trans (le_max_left ..)
  have a : ∀ x : GL (Fin n) (v.adicCompletion k), (∀ a b, ‖x.val a b‖ ≤ localMatrixSize v g ∧ ‖(x⁻¹).val a b‖ ≤ localMatrixSize v g) → x⁻¹ * κ * x ∈ PrincipalCongruenceSubgroup₉ v n t := fun x hx => by
    have b : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', ∀ a b, ‖((x⁻¹ * κ * x).val - 1) a b‖ ≤ ‖t‖ := fun κ hκ a b => by
      rw [show (x⁻¹ * κ * x).val - 1 = (x⁻¹).val * (κ.val - 1) * x.val by rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl]
      simp only [mul_apply, Finset.sum_mul]
      refine ns _ fun i _ => ns _ fun j _ => le_trans ?_ h
      rw [norm_mul, norm_mul, sq, mul_right_comm (localMatrixSize v g)]
      gcongr; exacts [(hx _ _).2, hκ.2 _ _, (hx _ _).1]
    have c : ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t', ∀ a b, ‖(x⁻¹ * κ * x).val a b‖ ≤ 1 := fun κ hκ a c => by
      rw [← sub_add_cancel (x⁻¹ * κ * x).val 1]
      exact ((B.nrm v _).2.2 _).2.trans (max_le ((b κ hκ a c).trans ht) (by rw [one_apply]; split_ifs <;> simp))
    exact ⟨((adelicAnalysis_aux_three_holds k n).ko v _).2 fun i j => ⟨c κ hκ i j, by
      simpa [mul_assoc] using c κ⁻¹ ((KlS B (adelicAnalysis_aux_three_holds k n) v t').inv_mem hκ) i j⟩, b κ hκ⟩
  have e : ∀ a b, ‖g.val a b‖ ≤ localMatrixSize v g ∧ ‖(g⁻¹).val a b‖ ≤ localMatrixSize v g := fun a b =>
    ⟨le_max_of_le_right (le_max_of_le_left (norm_le_pi_norm (fun p : Fin n × Fin n => g.val p.1 p.2) (a, b))),
      le_max_of_le_right (le_max_of_le_right (norm_le_pi_norm (fun p : Fin n × Fin n => g.inv p.1 p.2) (a, b)))⟩
  exact ⟨a g e, by simpa using a g⁻¹ fun i j => by simpa using (e i j).symm⟩

theorem index (v : Pl k) (n : ℕ) : ∃ (b : ℕ) (C : ℝ), ∀ t : v.adicCompletion k, t ≠ 0 → ‖t‖ ≤ 1 →
    ∀ s : Finset (KO v n ⧸ (KlS (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k n) v t).subgroupOf (KO v n)), s.card ≤ C * ‖t‖⁻¹ ^ b := by
  have A := adelicAnalysis_aux_three_holds k n
  have O := reduction_theory_aux_two k n
  obtain ⟨c, b, c0, vol⟩ := reduction_theory_volume_statement k n
  obtain ⟨ε, M₀, e0, -, h⟩ := A.nhd' _ O.nhd
  have e1 : 0 < min ε (1 / 2) := by positivity
  refine ⟨b, Measure.haar.real (BoundedEntriesSet₂ 2 : Set (G k n)) / (c * min ε (1 / 2) ^ b), fun t t0 t1 s => ?_⟩
  obtain ⟨M, hM, rfl⟩ := s_LocalZetaFunction_modulusWithGivenComponent k v t t0 t1
  obtain ⟨ms, lo, -⟩ := vol _ M e1 (min_le_right ..) (TestVectorModel.univ hM)
  have n0 := norm_pos_iff.2 t0
  rw [(adelic_analysis_logarithm_statement k).fin M {v} hM.1 (by simpa using hM.2.2), Finset.sum_singleton, Real.exp_nat_mul, Real.exp_log n0] at lo
  have up := measure_mono (μ := Measure.haar) (show ⋃ x ∈ s, ((finitePlaceEmbedding v x.out.1)⁻¹ * ·) ⁻¹' {y : G k n | Near Set.univ (min ε (1 / 2)) M y} ⊆ BoundedEntriesSet₂ 2 by
    simp only [Set.iUnion_subset_iff]
    intro x _ y hy i j
    have := h (jE (glInfiniteComponent y)) ⟨by simpa [(A.jE _).1, (A.jF v _).1] using hy.1.trans (min_le_left ..), fun _ h => (h trivial).elim, fun w => by simp [(A.jE _).2]⟩ i j
    have ko : ∀ w, gv w y ∈ KO w n := fun w => by
      have := (hy.2.2 w).1
      by_cases e : w = v
      · subst e; rwa [map_mul, map_inv, (A.jF w _).2.1, mul_mem_cancel_left (inv_mem x.out.2)] at this
      · simpa [(A.jF v _).2.2 w e] using this
    exact ⟨⟨(congrArg (fun z => ‖z.val i j‖) (A.jE (glInfiniteComponent y)).1).ge.trans this.1.1, fun w => ((A.ko w _).1 (ko w) i j).1⟩,
      (congrArg (fun z => ‖z.inv i j‖) (A.jE (glInfiniteComponent y)).1).ge.trans this.2.1, fun w => ((A.ko w _).1 (ko w) i j).2⟩)
  rw [measure_biUnion_finset (fun x _ y _ ne => Set.disjoint_left.2 fun z hx hy => ne ?_) fun x _ => measurable_const_mul _ ms] at up
  · simp only [measure_preimage_mul, Finset.sum_const, nsmul_eq_mul] at up
    have := ENNReal.toReal_mono (O.cpt 2).measure_ne_top ((mul_le_mul_right lo _).trans up)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
    rw [inv_pow, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]; exact this
  · rw [← x.out_eq, ← y.out_eq]
    refine QuotientGroup.eq.2 ?_
    simpa [Subgroup.mem_subgroupOf, (A.jF v _).2.1, mul_assoc] using
      (KlS (adelic_analysis_basis_statement k) A v (pv v M.val)).mul_mem (hx.2.2 v) ((KlS (adelic_analysis_basis_statement k) A v (pv v M.val)).inv_mem (hy.2.2 v))

end GeneralLinearForms.Growth
