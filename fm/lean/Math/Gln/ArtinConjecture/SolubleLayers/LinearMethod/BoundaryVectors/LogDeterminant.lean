import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.StationaryPhaseAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Logarithm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.Vec.MatrixStationaryPhase
open Loc
variable {p : ℕ} [hp : Fact p.Prime]

open Cardinal in
variable (p) in
theorem exists_iso : Nonempty (ℂ_[p] ≃+* ℂ) := by
  have le {D X : Type} [MetricSpace X] {f : D → X} (h : DenseRange f) (k : #D ≤ 𝔠) : #X ≤ 𝔠 := by
    choose s a b using fun x => mem_closure_iff_seq_limit.1 (h x)
    choose d e using a
    refine (mk_le_of_injective (f := d) fun x y c => tendsto_nhds_unique (b x) ((b y).congr fun n => by rw [← e, ← e, c])).trans ?_
    simpa using power_le_power_right (c := ℵ₀) k
  have : #ℂ_[p] = 𝔠 := le_antisymm (le (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans
    (max_le (le (Padic.denseRange_ratCast p) (mk_le_aleph0.trans aleph0_le_continuum)) aleph0_le_continuum)))
    (continuum_le_cardinal_of_nontriviallyNormedField _)
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (this ▸ aleph0_lt_continuum) (Cardinal.eq.1 (by rw [this, mk_complex]))

theorem exists_sqrt (two : ‖(2 : ℚ_[p])‖ = 1) {u : ℚ_[p]} (h : ‖u‖ = 1) : ∃ c : (Z2 p)ˣ, c.1.1 ^ 2 = algebraMap _ _ u := by
  suffices H : ∃ x ∈ Q2 p, x ^ 2 = algebraMap _ _ u by
    obtain ⟨x, m, e⟩ := H
    have n : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, e, norm_algebraMap', h])
    have x0 := norm_ne_zero_iff.1 (ne_zero_of_eq_one n)
    exact ⟨.mkOfMulEqOne ⟨x, m, n.le⟩ ⟨x⁻¹, inv_mem m, by simp [n]⟩ (Subtype.ext (mul_inv_cancel₀ x0)), e⟩
  obtain ⟨u, rfl⟩ : ∃ y : ℤ_[p], ↑y = u := ⟨⟨u, h.le⟩, rfl⟩
  have z (x : ℤ_[p]) : ‖x‖ < 1 ↔ x.toZMod = 0 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod]; exact PadicInt.mem_nonunits.symm
  have u0 : u.toZMod ≠ 0 := fun c => ((z u).2 c).ne h
  have sq (u : ℤ_[p]) (u0 : u.toZMod ≠ 0) : IsSquare u.toZMod → ∃ x ∈ Q2 p, x ^ 2 = algebraMap ℚ_[p] _ u := fun ⟨a, e⟩ => by
    obtain ⟨a, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) a
    have n : ‖a‖ = 1 := a.norm_le_one.eq_of_not_lt fun c => u0 (by simp [e, (z a).1 c])
    obtain ⟨x, k, -⟩ := hensels_lemma (F := Polynomial.X ^ 2 - Polynomial.C u) (a := a) (by
      simp [one_add_one_eq_two, n, show ‖(2 : ℤ_[p])‖ = 1 from two, z, e, ← sq])
    exact ⟨_, (Q2 p).algebraMap_mem x, by simp [← show x ^ 2 = u by simpa [sub_eq_zero] using k]⟩
  by_cases c : IsSquare u.toZMod
  · exact sq u u0 c
  obtain ⟨d, hd⟩ := ZMod.intCast_surjective u.toZMod
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (d : PadicAlgCl p) two_pos
  obtain ⟨x, m, e⟩ := sq (u * d) (by simp [hd, u0]) (by simp [hd])
  have d0 : d ≠ 0 := by rintro rfl; simp [← hd] at u0
  exact ⟨x / y, div_mem m (unramifiedQuadratic_eq_adjoin hy (hd ▸ c) ▸ IntermediateField.mem_adjoin_simple_self _ y), by simp [div_pow, e, hy, d0]⟩

theorem det_near {k ι : Type} [NormedField k] [IsUltrametricDist k] [Fintype ι] [DecidableEq ι] {c : k} (c0 : c ≠ 0) (c1 : ‖c‖ ≤ 1)
    {z : Matrix ι ι k} (h : ∀ i j, ‖z i j‖ ≤ ‖c‖) : ‖(1 + z).det - 1 - z.trace‖ ≤ ‖c‖ ^ 2 ∧ ‖(1 + z).det - 1‖ ≤ ‖c‖ := by
  obtain ⟨O, hO⟩ : ∃ O : Subring k, ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨(NormedField.valuation (K := k)).integer, fun _ => .rfl⟩
  let y : Matrix ι ι O := .of fun i j => ⟨z i j / c, by rw [hO, norm_div]; exact div_le_one_of_le₀ (h i j) (norm_nonneg _)⟩
  have e := congrArg O.subtype (Matrix.det_one_add_smul ⟨c, (hO c).2 c1⟩ y)
  generalize Polynomial.eval (R := O) _ _ = r at e
  rw [RingHom.map_det, show O.subtype.mapMatrix (1 + _ • y) = 1 + z by rw [map_add, map_one]; ext; simp [y, mul_div_cancel₀ _ c0]] at e
  have : ‖(1 + z).det - 1 - z.trace‖ ≤ ‖c‖ ^ 2 := by
    simpa [e, y, Matrix.trace, ← Finset.sum_div, c0, sub_sub] using (hO _).1 r.2
  exact ⟨this, by simpa using ule (y := z.trace) (this.trans (pow_le_of_le_one (norm_nonneg _) c1 two_ne_zero)) (
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => h i i)⟩

variable {A : Type} [NormedRing A] [NormedAlgebra ℚ_[p] A] [IsUltrametricDist A]

theorem second (two : ‖(2 : ℚ_[p])‖ = 1) {τ : A →ₗ[ℚ_[p]] ℚ_[p]} (le : ∀ x, ‖τ x‖ ≤ ‖x‖) (N : A →* ℚ_[p])
    (h : ∀ (c : ℚ_[p]) (z : A), c ≠ 0 → ‖c‖ ≤ 1 → ‖z‖ ≤ ‖c‖ → ‖N (1 + z) - 1 - τ z‖ ≤ ‖c‖ ^ 2) {z : A} {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1)
    (hz : p * ‖z‖ ≤ r) : ‖P.padicLogarithm (N (1 + z)) - (τ z + -2⁻¹ * τ (z * z))‖ ≤ r ^ 3 := by
  have p1 : (1 : ℝ) < p := mod_cast hp.out.one_lt
  have h' (c : ℚ_[p]) (z : A) (c0 : c ≠ 0) (c1 : ‖c‖ ≤ 1) (k : ‖z‖ ≤ ‖c‖) : ‖N (1 + z) - 1‖ ≤ ‖c‖ := by
    simpa using ule ((h c z c0 c1 k).trans (pow_le_of_le_one (norm_nonneg _) c1 two_ne_zero)) ((le z).trans k)
  have hl : HasLog p (N (1 + z)) := .of_lt p ((h' p z (NeZero.ne _) Padic.norm_p_lt_one.le (by
    rw [Padic.norm_p, ← one_div, le_div_iff₀' (by positivity)]; exact hz.trans r1)).trans_lt Padic.norm_p_lt_one)
  obtain ⟨m, n, e, hn⟩ : ∃ (m : ℕ) (n : ℚ_[p]), ((m + 2 : ℕ) : ℚ_[p]) = n ∧ p * ‖n‖ ≤ r ^ 3 := by
    obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one (show 0 < r ^ 3 / p by positivity) (Padic.norm_p_lt_one (p := p))
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_mul_of_pos_right 2 (pow_pos hp.out.pos k))
    exact ⟨m, _, rfl, by rw [← e, ← le_div_iff₀' (by positivity)]; simpa [two] using l.le⟩
  have n0 : n ≠ 0 := e ▸ Nat.cast_ne_zero.2 (by omega)
  have n1 : ‖n‖ ≤ (p : ℝ)⁻¹ := by rw [← one_div, le_div_iff₀' (by positivity)]; exact hn.trans (pow_le_one₀ r0.le r1)
  have n2 := n1.trans (inv_le_one_of_one_le₀ p1.le)
  have n3 : p * ‖n‖ ^ 2 ≤ ‖n‖ * r ^ 3 := by nlinarith [norm_nonneg n]
  have n4 := (le_mul_of_one_le_left (by positivity) p1.le).trans n3
  let T (i : ℕ) : A := ((m + 2).choose (i + 1) : ℚ_[p]) • z ^ (i + 1)
  have hT (i j) (l : j ≤ i + 1) : ‖T i‖ ≤ ‖n‖ * r ^ j := by
    have a : ‖((m + 2).choose (i + 1) : ℚ_[p])‖ * ‖((i + 1 : ℕ) : ℚ_[p])‖ ≤ ‖n‖ := by
      rw [← norm_mul, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq, Nat.cast_mul, e]
      exact rmul le_rfl (IsUltrametricDist.norm_natCast_le_one _ _)
    have b : ((p : ℝ) ^ (i + 1))⁻¹ ≤ ‖((i + 1 : ℕ) : ℚ_[p])‖ := le_of_not_ge fun c =>
      (Nat.lt_pow_self hp.out.one_lt).not_ge (Nat.le_of_dvd i.succ_pos (Int.natCast_dvd_natCast.1
        ((Padic.norm_int_le_pow_iff_dvd (p := p) (i + 1 : ℕ) (i + 1)).1 (by rwa [zpow_neg, zpow_natCast, Int.cast_natCast]))))
    grw [← b, mul_inv_le_iff₀ (by positivity)] at a
    grw [norm_smul, a, norm_pow_le' z i.add_one_pos, mul_assoc, ← mul_pow, hz, pow_le_pow_of_le_one r0.le r1 l]
  have bin : 1 + ∑ i ∈ Finset.range (m + 2), T i = (1 + z) ^ (m + 2) := by
    rw [add_comm 1, add_comm 1, (Commute.one_right z).add_pow, Finset.sum_range_succ' _ (m + 2)]
    simp [T, Nat.cast_smul_eq_nsmul, Nat.cast_comm]
  have s1 : ‖∑ i ∈ Finset.range (m + 2), T i‖ ≤ ‖n‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => by simpa using hT i 0
  have s2 : ‖∑ i ∈ Finset.range m, T (i + 1 + 1)‖ ≤ ‖n‖ * r ^ 3 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => hT _ _ (by omega)
  have a := h' n _ n0 n2 s1
  have b := (HasLog.norm_padicLog_sub_le (a.trans n1)).trans (le_trans (by gcongr) n3)
  have z1 : ‖z‖ ≤ 1 := by nlinarith
  have c : ‖n ^ 2 / 2 * τ (z * z)‖ ≤ ‖n‖ * r ^ 3 := rmul (by simpa [two] using n4) ((le _).trans (lmul z1 z1))
  rw [← mul_le_mul_iff_right₀ (norm_pos_iff.2 n0), ← norm_mul]
  refine (congrArg norm ?_).trans_le (ule (ule b ((h n _ n0 n2 s1).trans n4)) (ule ((le _).trans s2) c))
  rw [bin, map_pow, hl.padicLog_pow, Finset.sum_range_succ', Finset.sum_range_succ', ← e]
  generalize ∑ i ∈ Finset.range m, T (i + 1 + 1) = y
  simp [T, Nat.cast_choose_two, sq z]; ring

theorem ev_small [FiniteDimensional ℚ_[p] A] {I : Type} [Fintype I] [DecidableEq I] (b₀ : Module.Basis I ℚ_[p] A) :
    ∀ᶠ j : ℕ in atTop, ∃ (b : Module.Basis I ℚ_[p] A) (ε : ℝ), (∀ i, (p : ℚ_[p]) ^ (2 * j) • b₀ i = b i) ∧ 0 < ε ∧ ε < 1 ∧
      (∀ x ∈ lat b, ‖x‖ ≤ ε) ∧ ∀ x, ‖x‖ ≤ ε * ε → x ∈ lat b := by
  obtain ⟨C, C0, hC⟩ := b₀.equivFunL.toContinuousLinearMap.bound
  have T (c : ℝ) : ∀ᶠ j : ℕ in atTop, ‖(p : ℚ_[p]) ^ (2 * j)‖ * c < 1 :=
    (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).comp (tendsto_id.const_mul_atTop' two_pos)).norm.mul_const c).eventually_lt_const (by simp)
  filter_upwards [T (‖⇑b₀‖ + 1), T (C * (‖⇑b₀‖ + 1) ^ 2)] with j a b
  have c0 : (p : ℚ_[p]) ^ (2 * j) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  generalize (p : ℚ_[p]) ^ (2 * j) = c at a b c0
  have n0 := norm_pos_iff.2 c0
  let B := b₀.unitsSMul fun _ => .mk0 c c0
  have e (i) : c • b₀ i = B i := by simp [B, Module.Basis.unitsSMul_apply]
  refine ⟨B, _, e, by positivity, a, fun x k => ?_, fun x k => mem_lat.2 fun i => ?_⟩
  · rw [← B.sum_equivFun x]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    grw [← e, norm_smul, norm_smul, mem_lat.1 k i, norm_le_pi_norm (⇑b₀) i]; linarith
  · have : ‖b₀.repr x i‖ ≤ ‖c‖ := ((norm_le_pi_norm _ i).trans (hC x)).trans (by grw [k]; nlinarith)
    simpa [B, Units.smul_def, inv_mul_le_iff₀ n0]

end ArtinSoluble.L.Vec.MatrixStationaryPhase
