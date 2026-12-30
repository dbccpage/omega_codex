import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientVanishingCriterion
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.MeanAndLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientLowerBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.CompactOpen
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Multiplicativity.Pair
import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_good
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.AdelicAnalysis GeneralLinearForms.LocalZetaFunction

open GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.LocalSizeInequality GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS
open GeneralLinearForms.Proofs₂.MaximalCompactMean (compactMean_sum_of_level up_Kl)

variable {k : Type} [Field k] [NumberField k] {n m : ℕ} {v : Pl k}

def IsRightCongruenceInvariant (t : v.adicCompletion k) {α : Type} (f : GL (Fin n) (v.adicCompletion k) → α) : Prop := ∀ κ ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, f (g * κ) = f g
def fj (W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (j : ℤ) (h : GL (Fin m) (v.adicCompletion k)) : ℂ := if ‖h.val.det‖ = q v ^ (-j) then W (up m.le_succ h) else 0
def BoundedWeightsOfDegree (m D : ℕ) (j : ℤ) : Finset (Fin m → ℤ) := (Fintype.piFinset fun _ => Finset.Icc (-(D : ℤ)) (j + (m * D : ℕ))).filter fun l => ∑ i, l i = j
def Sp (ϖ : (v.adicCompletion k)ˣ) (D : ℕ) (W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) : Prop :=
  ∀ l : Fin m → ℤ, ∀ κ ∈ KO v m, W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) ≠ 0 → ∀ i, -(D : ℤ) ≤ l i

theorem mem_boundedWeightsOfDegree {D : ℕ} {j : ℤ} {l : Fin m → ℤ} (h : ∀ i, -(D : ℤ) ≤ l i) (e : ∑ i, l i = j) : l ∈ BoundedWeightsOfDegree m D j :=
  Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨h i, e ▸ upb D l h i⟩, e⟩

theorem IsRightCongruenceInvariant.cont (B : St_base) {t : v.adicCompletion k} (ht : t ≠ 0) {α : Type} [TopologicalSpace α] {f : GL (Fin n) (v.adicCompletion k) → α} (h : IsRightCongruenceInvariant t f) : Continuous f := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq f).2 fun y => ?_)
  have : (fun x => y⁻¹ * x) ⁻¹' (KlS (B.bas k) (B.cmp k n) v t : Set _) ∈ 𝓝 y :=
    ((isOpen_congruenceSubgroup₄ _ _ v ht).preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [this] with x hx
  rw [← h _ hx y, mul_inv_cancel_left]

theorem sp (B : St_base) (hU : UniformWhittakerSupportBound) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (ht : t ≠ 0) {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ}
    (W1 : IsLocalWhittakerType v 1 W) (S1 : IsRightCongruenceInvariant t W) : ∃ D, Sp ϖ D W := by
  obtain ⟨C, hC⟩ := hU k v (m + 1) 1 ϖ t one_ne_zero hϖ ht
  refine ⟨m * C.toNat, fun l κ hκ hw i => ?_⟩
  rw [map_mul, upperLeftEmbedding_diagonal_zpow B.mat] at hw
  have h1 := exponent_lower_bound m C.toNat (ex l) (by unfold ex; simp)
    (fun i j hij => (neg_le_neg (Int.self_le_toNat C)).trans (hC W W1 (fun κ a b => S1 κ ⟨a, b⟩) (ex l) _ (upperLeftEmbedding_mem_maximalCompact B.cmp B.mat v hκ) hw i j hij)) i.castSucc
  have h2 : ex l i.castSucc = l i := by unfold ex; simp
  rwa [h2] at h1

theorem det_uni (B : St_base) {R : Type} [CommRing R] {y : GL (Fin n) R} (hy : Uni y) : y.val.det = 1 := congrArg Units.val (((B.mat _ n).z0 y).2.2.2.2.2.2 hy)

theorem uni_up (B : St_base) {R : Type} [CommRing R] {y : GL (Fin m) R} (hy : Uni y) : Uni (up m.le_succ y) ∧ sup 0 (up m.le_succ y) = sup 0 y :=
  ⟨(((B.mat _ (m + 1)).up m m.le_succ y).2.2.1 0 (((B.mat _ m).z0 y).2.1.1 hy)).1, ((B.mat _ (m + 1)).up m m.le_succ y).2.2.2.1 0⟩

theorem wh_fj_of_wh (B : St_base) {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : IsLocalWhittakerType v 1 W) (j : ℤ) : IsLocalWhittakerType v 1 (fj W j) := fun y g hy => by
  unfold fj
  rw [Units.val_mul, det_mul, det_uni B hy, one_mul, map_mul, h _ _ (uni_up B hy).1, (uni_up B hy).2]
  split_ifs <;> simp

theorem lt_fj_of_lt (B : St_base) {t : v.adicCompletion k} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : IsRightCongruenceInvariant t W) (j : ℤ) : IsRightCongruenceInvariant t (fj W j) := fun κ hκ g => by
  haveI := B.adl k
  unfold fj
  have : ‖κ.val.det‖ = 1 := norm_det_eq_one_of_mem_maximalCompact₆ B.bas v hκ.1
  rw [Units.val_mul, det_mul, norm_mul, this, mul_one, map_mul, h _ (up_Kl B.cmp B.mat v hκ)]

theorem fj_diagonal_mul_eq_ite (B : St_base) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (j : ℤ) (l : Fin m → ℤ) {κ} (hκ : κ ∈ KO v m) :
    fj W j (dg (fun i => ϖ ^ l i) * κ) = if ∑ i, l i = j then W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) else 0 := by
  haveI := B.adl k
  unfold fj
  rw [GeneralLinearForms.Proofs₂.VanishingCriterionNormDet.nrm_det B.bas B.mat v hϖ l hκ]
  have := q_gt v
  simp only [zpow_right_inj₀ (show 0 < q v by linarith) this.ne', neg_inj]

theorem cn_fj_of_wh_of_sp (B : St_base) (hi : SymmetricFunctions.LocalIwasawaDecomposition₃) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (h : IsLocalWhittakerType v 1 W) (hs : Sp ϖ D W) (j : ℤ) : HasCompactSupportModUnipotent (fj W j) := by
  have hK : IsCompact (KO v m : Set (GL (Fin m) (v.adicCompletion k))) := GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods.isCompact_maximalCompact₉ B v
  have hK' : ∀ a : GL (Fin m) (v.adicCompletion k), IsCompact ((fun κ => a * κ) '' (KO v m : Set (GL (Fin m) (v.adicCompletion k)))) := fun a => hK.image (continuous_const_mul a)
  have hO : IsCompact (⋃ l ∈ BoundedWeightsOfDegree m D j, (fun κ => dg (fun i => ϖ ^ l i) * κ) '' (KO v m : Set (GL (Fin m) (v.adicCompletion k)))) := Finset.isCompact_biUnion _ fun l _ => hK' _
  refine ⟨_, hO, fun g hg => ?_⟩
  obtain ⟨l, ⟨y, x, hy, hx, rfl⟩, -⟩ := hi k v m ϖ hϖ g
  rw [mul_assoc, wh_fj_of_wh B h j y _ hy, fj_diagonal_mul_eq_ite B hϖ W j l hx] at hg
  have h2 := right_ne_zero_of_mul hg
  have e : ∑ i, l i = j := by by_contra e; exact h2 (if_neg e)
  rw [if_pos e] at h2
  refine ⟨y⁻¹, ((B.mat _ m).z0 _).1.2 (((B.mat _ m).qs 0).2.2 y (((B.mat _ m).z0 _).1.1 hy)), Set.mem_iUnion₂.2 ⟨l, mem_boundedWeightsOfDegree (hs l x hx h2) e, x, hx, ?_⟩⟩
  rw [mul_assoc, inv_mul_cancel_left]

variable [AdeleTopologyProperties k]

theorem lc_eq (B : St_base) {ϖ : (v.adicCompletion k)ˣ} {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hs : Sp ϖ D W) (g : GL (Fin m) (v.adicCompletion k) → ℂ) (j : ℤ) :
    AdaptedFunctions.cf v ϖ W g j = ∑ l ∈ BoundedWeightsOfDegree m D j, (q v : ℂ) ^ twoRhoPairing l * mK v fun κ => W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) * g (dg (fun i => ϖ ^ l i) * κ) := by
  unfold AdaptedFunctions.cf GammaMultiplicativity.Lc
  rw [finsum_eq_sum_of_support_subset _ (s := (BoundedWeightsOfDegree m D j).subtype _) fun l hl => ?_]
  · exact Finset.sum_subtype_of_mem (fun l => (q v : ℂ) ^ twoRhoPairing l * mK v fun κ => W (up m.le_succ (dg (fun i => ϖ ^ l i) * κ)) * g (dg (fun i => ϖ ^ l i) * κ)) fun l hl => (Finset.mem_filter.1 hl).2
  · rw [Finset.mem_coe, Finset.mem_subtype]
    by_contra hn
    refine hl ?_
    show _ * mK v _ = 0
    rw [compactMean_eq_zero B.cmp v fun κ hκ => ?_, mul_zero]
    by_contra h0
    exact hn (mem_boundedWeightsOfDegree (hs l.1 κ hκ (left_ne_zero_of_mul h0)) l.2)

theorem localZeta_mul_eq_coeff (B : St_base) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hs : Sp ϖ D W) (g : GL (Fin m) (v.adicCompletion k) → ℂ) (j : ℤ) :
    LocalTorusSeries v ϖ (fun h => fj W j h * g h) = AdaptedFunctions.cf v ϖ W g j := by
  rw [lc_eq B hs]
  unfold LocalTorusSeries
  rw [tsum_eq_sum (s := BoundedWeightsOfDegree m D j) fun l hn => ?_]
  · refine Finset.sum_congr rfl fun l hl => ?_
    congr 1
    refine compactMean_congr B.cmp v fun κ hκ => ?_
    beta_reduce
    rw [fj_diagonal_mul_eq_ite B hϖ W j l hκ, if_pos (Finset.mem_filter.1 hl).2]
  · rw [compactMean_eq_zero B.cmp v fun κ hκ => ?_, mul_zero]
    beta_reduce
    rw [fj_diagonal_mul_eq_ite B hϖ W j l hκ]
    split_ifs with e
    · by_contra h0
      exact hn (mem_boundedWeightsOfDegree (hs l κ hκ (left_ne_zero_of_mul h0)) e)
    · exact zero_mul _

theorem adaptedCoeff_sum_smul (B : St_base) {ϖ : (v.adicCompletion k)ˣ} {t : v.adicCompletion k} (ht : t ≠ 0) {D : ℕ} {W : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ} (hs : Sp ϖ D W) (hW : IsRightCongruenceInvariant t W)
    {N : ℕ} (g : Fin N → GL (Fin m) (v.adicCompletion k) → ℂ) (hg : ∀ r, IsRightCongruenceInvariant t (g r)) (z : Fin N → ℂ) (j : ℤ) :
    AdaptedFunctions.cf v ϖ W (∑ r, z r • g r) j = ∑ r, AdaptedFunctions.cf v ϖ W (g r) j * z r := by
  simp only [lc_eq B hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [mul_assoc, ← compactMean_mul_const]
  rw [← Finset.mul_sum, ← compactMean_sum_of_level B.om B.bas B.cmp v ht _ _ fun r _ κ hκ x => by
    rw [← mul_assoc _ x, map_mul, hW _ (up_Kl B.cmp B.mat v hκ), hg r κ hκ]]
  congr 2; funext κ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

end GeneralLinearForms.Proofs₂.FiniteTemperedness_good
