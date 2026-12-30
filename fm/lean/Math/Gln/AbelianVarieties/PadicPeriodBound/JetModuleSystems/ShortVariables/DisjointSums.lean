import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.EndpointAtPrime
import Gln.AbcConjecture.Foundations.JetTheory.Lifts.RationalFiltrations.Rounding

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace Sh
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem bij_iff {t : Matrix ι ι K} : Bij t ↔ IsUnit t :=
  ⟨fun h => mulVec_injective_iff_isUnit.1 h.1, fun h => ⟨mulVec_injective_iff_isUnit.2 h, mulVec_surjective_iff_isUnit.2 h⟩⟩
theorem bij_inv {t : Matrix ι ι K} (h : Bij t) : Bij t⁻¹ ∧ t⁻¹ * t = 1 ∧ t * t⁻¹ = 1 :=
  have u := (isUnit_iff_isUnit_det _).1 (bij_iff.1 h)
  ⟨bij_iff.2 (isUnit_nonsing_inv_iff.2 (bij_iff.1 h)), nonsing_inv_mul _ u, mul_nonsing_inv _ u⟩
theorem cast_vandermonde_consecutive (ν s : ℕ) : intCastMatrix₂ K (vd ν s) = vandermonde fun c : Fin (ν + 1) => ((s : K) + (c : ℕ)) := by
  ext a b; simp [intCastMatrix₂, vd]
theorem bijective_vandermonde_consecutive (p : ℕ) [CharP K p] {ν : ℕ} (h : ν < p) (s : ℕ) : Bij (intCastMatrix₂ K (vd ν s)) := by
  rw [bij_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, cast_vandermonde_consecutive, det_vandermonde_ne_zero_iff]
  exact fun a b e => Fin.ext (CharP.natCast_injOn_Iio K p (show (a : ℕ) < p by omega) (show (b : ℕ) < p by omega) (add_left_cancel e))
end
variable {A : Arith} {dg : Degree A} {C : ℕ}
theorem entries_vandermonde_consecutive_le {ν p s : ℕ} (h : ν < p) (l : s ≤ p) {H : ℝ} (b : (ν + 1) * Real.log (2 * p) ≤ H) : Ent H (vd ν s) := fun a c => by
  have p1 : (1 : ℝ) ≤ 2 * p := by exact_mod_cast (show 1 ≤ 2 * p by omega)
  refine le_trans ?_ (Real.exp_le_exp.2 b)
  rw [← Nat.cast_add_one, Real.exp_nat_mul, Real.exp_log (by linarith), vd, vandermonde_apply, Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (show s + a ≤ 2 * p by omega)) _).trans (pow_le_pow_right₀ p1 c.2.le)
theorem at_p (hT : BasicLawsStatement) (k : HeightReductionLaws dg C) (p : Nat.Primes) {ν : ℕ} (h : ν < p.1) {g : ℕ → Ren} (ga : ∀ v v', g (v + v') = g v * g v') (u : A.M.F) :
    dist (A.reduceFiltration p u) (g p.1 • A.reduceFiltration p u) ≤ dv ν p.1 g u := by
  have T := hT _ (A.res p)
  have e : ∀ s (x : IndexedFiltrationSpace A.toLeveledPartitionPartyModel (Fin (ν + 1))), rd p (op (intCastMatrix₂ ℚ (vd ν s))⁻¹ x) = op (intCastMatrix₂ _ (vd ν s))⁻¹ (rd p x) := fun s x => by
    have b := bijective_vandermonde_consecutive (K := Kbar p) p.1 h s
    obtain ⟨b', e⟩ := k.rd_op p _ b
    have := e (op (intCastMatrix₂ ℚ (vd ν s))⁻¹ x)
    rw [← (hT _ _).op_mul _ _ b' (bij_inv b').1, (bij_inv b').2.2, (hT _ _).op_one] at this
    rw [this, ← T.op_mul _ _ (bij_inv b).1 b, (bij_inv b).2.1, T.op_one]
  obtain ⟨r, -, er⟩ := k.reduction_eq_filtrationMap p (Fin (ν + 1))
  refine le_trans (le_of_eq ?_) ((r.lip.dist_le_mul _ _).trans_eq (one_mul _))
  rw [← er, e, e, show intCastMatrix₂ (Kbar p) (vd ν p.1) = intCastMatrix₂ _ (vd ν 0) by simp [cast_vandermonde_consecutive],
    (T.op_iso _ (bij_inv (bijective_vandermonde_consecutive p.1 h 0)).1).1.dist_eq, k.reduction_directSum₂, k.reduction_directSum₂, ← sq_eq_sq₀ dist_nonneg dist_nonneg, T.dist_sq_directSum]
  simp only [red_g, add_comm p.1, ga, mul_smul, _root_.dist_smul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ (by positivity)]
theorem sum_orth {I : ℕ → Finset Name} (d : Pairwise fun i k => Disjoint (I i) (I k)) {x : ℕ → A.M.F} (n : ℕ) (h : ∀ i < n, LivesOn (I i) (x i) ∧ (x i).mean = 0) :
    LivesOn ((Finset.range n).biUnion I) (JetTheory.boxSum x n) ∧ nrm (JetTheory.boxSum x n) ^ 2 = ∑ i ∈ Finset.range n, nrm (x i) ^ 2 := by
  induction n with
  | zero => exact ⟨(cone_livesOn _).1.zero, by simp [JetTheory.boxSum]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i l => h i (by omega)
    obtain ⟨c, m⟩ := h n n.lt_succ_self
    refine ⟨(cone_livesOn _).1.box _ (a.mono (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono n.le_succ))) _
      (c.mono (Finset.subset_biUnion_of_mem _ (Finset.self_mem_range_succ n))), ?_⟩
    rw [JetTheory.boxSum, nrm_box_sq, b, Finset.sum_range_succ, coneInner_comm, inner_eq_zero_of_inN_of_livesOn ((Finset.disjoint_biUnion_right _ _ _).2 fun i l =>
      d (Finset.mem_range.1 l).ne') (inInvariantPolarCone_of_mean_eq_zero A.prod m) c a]; ring
theorem f2 (p : Nat.Primes) (z : FzLaws (A.res p)) {I : ℕ → Finset Name} (d : Pairwise fun i k => Disjoint (I i) (I k)) {x : ℕ → A.M.F} {n : ℕ}
    (h : ∀ i < n, LivesOn (I i) (x i) ∧ (x i).mean = 0) {Z : ℕ → NameSampleSpace → ℕ} (hZ : ∀ i, DependsOn (Z i) (I i : Set Name)) {ε B : ℝ} (n0 : 0 < n) (B0 : 0 < B) (εB : ε ≤ B)
    (e : ∀ i < n, n * dist (A.reduceFiltration p (x i)) (FZ _ (Z i)) ≤ ε) {Γ : Type} {Y : NameSampleSpace → Γ} (f₁ : FunOf Y fun ω (i : Fin n) => Z i ω) (f₂ : ∀ i < n, FunOf (Z i) Y)
    (b : JetTheory.H Y ≤ B ^ 2) : nrm (JetTheory.boxSum x n) ≤ 2 * B ∧ dist (A.reduceFiltration p (JetTheory.boxSum x n)) (FZ _ Y) ^ 2 ≤ 6 * ε * B := by
  obtain ⟨𝒦, f, m, o, s⟩ := z.flat (fun i : Fin n => Z i) (indepF_of_disjoint (fun i => hZ i) fun a b l => d fun e => l (Fin.ext e))
  have lY : Loc Y := (Loc.pi fun i : Fin n => ⟨_, hZ i⟩).funOf f₁
  have eY : FZ (A.res p) Y = finsetBoxSum Finset.univ fun i : Fin n => FZ _ (Z i) := ((s _).trans (fz_congr (fun a b e => funext fun i => f₂ _ i.1.2 a b e)
    fun a b e => f₁ a b (funext fun i => congrFun e ⟨i, Finset.mem_univ _⟩))).symm
  have nY := (z.nrm Y lY).1
  have n1 : nrm (FZ (A.res p) Y) ^ 2 = ∑ i ∈ Finset.range n, nrm (FZ (A.res p) (Z i)) ^ 2 := by
    rw [← coneInner_self, eY, f.inner_boxF_boxF_eq_sum (fun i _ => m i) fun i _ => m i, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (Finset.sum_eq_single i (fun k _ l => o _ _ l.symm) (by simp)).trans (coneInner_self _)
  have nS := (sum_orth d n h).2
  have lS := fun i => JetTheory.sum_inner_le_inner_boxSum (x i) x n
  generalize JetTheory.boxSum x n = S at *
  have n0' : (0 : ℝ) < n := by positivity
  have sm : ∀ c : ℝ, ∑ _i ∈ Finset.range n, ε / n * c = ε * c := fun c => by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have e' := fun i l => (le_div_iff₀' n0').2 (e i l)
  have ε0 : 0 ≤ ε := le_trans (by positivity) (e 0 n0)
  have a1 : nrm S ^ 2 - ε * nrm S ≤ ip (A.reduceFiltration p S) (FZ _ Y) := by
    rw [eY, nS, ← sm, ← Finset.sum_sub_distrib, Finset.sum_range]
    refine (Finset.sum_le_sum fun i _ => ?_).trans (inner_finsetBoxSum _ _ _)
    have := lS i
    rw [Finset.sum_eq_single i.1 (fun k l q => inner_eq_zero_of_inN_of_livesOn (d q.symm) (inInvariantPolarCone_of_mean_eq_zero A.prod (h i i.2).2) (h i i.2).1 (h k (Finset.mem_range.1 l)).1) (by simp), coneInner_self, coneInner_comm] at this
    have t := product_sub_product_le (A.reduceFiltration p S) (A.reduceFiltration p (x i)) (FZ _ (Z i))
    rw [red_nrm] at t
    nlinarith [inner_le_inner_reduction p S (x i), mul_le_mul_of_nonneg_left (e' i i.2) (nrm_nonneg S)]
  have a2 : nrm (FZ (A.res p) Y) ^ 2 - ε * (2 * B) ≤ nrm S ^ 2 := by
    rw [n1, nS, ← sm, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i l => ?_
    have l := Finset.mem_range.1 l
    have t : nrm (FZ (A.res p) (Z i)) ≤ _ + nrm (A.reduceFiltration p (x i)) := dist_triangle_left _ _ _
    have t' : nrm (FZ (A.res p) (Z i)) ≤ B := abs_le_of_sq_le_sq' ((z.nrm _ ⟨_, hZ i⟩).1.trans_le ((H_mono lY (f₂ i l)).trans b)) B0.le |>.2
    rw [red_nrm] at t
    have t0 := nrm_nonneg (FZ (A.res p) (Z i))
    nlinarith [e' i l, mul_le_mul_of_nonneg_left (t.trans (add_le_add_left (e' i l) _)) t0, sq_nonneg (nrm (FZ (A.res p) (Z i)) - nrm (x i)),
      mul_le_mul_of_nonneg_left t' (div_nonneg ε0 n0'.le)]
  have a3 : nrm (FZ (A.res p) Y) ≤ B := (abs_le_of_sq_le_sq' (nY.trans_le b) B0.le).2
  have a4 := (le_abs_self _).trans (abs_coneInner_le (A.reduceFiltration p S) (FZ _ Y))
  rw [red_nrm] at a4
  have S0 := nrm_nonneg S
  have a5 : nrm S ≤ 2 * B := by nlinarith [mul_le_mul_of_nonneg_left a3 S0, mul_le_mul_of_nonneg_left εB S0]
  exact ⟨a5, by rw [dist_sq_eq, red_nrm]; nlinarith [mul_le_mul_of_nonneg_left a5 ε0]⟩
theorem mk_le {H : ℝ} {f : Nat.Primes → ℝ} (h : HasTotalWeightAtMost H fun q => f q ^ 2) (𝒬 : Finset Nat.Primes) : ∑ q ∈ 𝒬, f q ^ 2 ≤ 2 * H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h 𝒬) zero_le_two)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q _ => ?_
  have := Real.log_le_log two_pos (show (2 : ℝ) ≤ q.1 by exact_mod_cast q.2.two_le)
  nlinarith [Real.log_two_gt_d9, sq_nonneg (f q)]
theorem ex_le {𝒬 : Finset Nat.Primes} {k : Type} [Fintype k] [Nonempty k] {f g : Nat.Primes → k → ℝ} {φ : Nat.Primes → ℝ} {c : ℝ} (n : (0 : ℝ) < 𝒬.card)
    (h : ∀ q ∈ 𝒬, ∀ a, f q a ≤ g q a + φ q) (s : ∑ q ∈ 𝒬, φ q ≤ c * 𝒬.card) : MeanOverPrimesAndTests 𝒬 f ≤ MeanOverPrimesAndTests 𝒬 g + c := by
  have k0 : (0 : ℝ) < card k := Nat.cast_pos.2 card_pos
  have := Finset.sum_le_sum fun q l => Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h q l a
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at this
  rw [MeanOverPrimesAndTests, MeanOverPrimesAndTests, div_add' _ _ _ (by positivity)]
  gcongr; nlinarith
end Sh
end JetModuleSystems.U
