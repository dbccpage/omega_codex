import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TwoVariableSeries.Evaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.CoefficientSubring
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section G
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem laurent_ext_coeff {x y : K} (h : ∀ j n, L.co x j n = L.co y j n) : x = y := by
  have := (L.nr (x - y) 0 le_rfl).2 fun j n => by rw [map_sub, Pi.sub_apply, Pi.sub_apply, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

theorem co_of_eq_of_bounded_of_tendsto {f : LaurentCoefficientFamily r S} (hb : ∃ M : ℝ, ∀ j i, ‖f j i‖ ≤ M) (ht : ∀ j, Tendsto (f j) atBot (𝓝 0)) : L.co (L.of f) = f :=
  epsilon_spec ((L.rg f).2 ⟨hb, ht⟩)

theorem norm_co_le_norm (x : K) (j : Fin (r + 1)) (n : ℤ) : ‖L.co x j n‖ ≤ ‖x‖ := (L.nr x ‖x‖ (norm_nonneg x)).1 le_rfl j n

theorem co_one_apply_eq_ite (j : Fin (r + 1)) (n : ℤ) : L.co 1 j n = if n = 0 then 1 else 0 := by
  rw [← map_one L.c, L.cs]
end G
section P
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)

theorem hasSum_co_mul_pow_ev (x : K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => L.co x j n * z ^ n) (L.ev x j z) := by
  refine (Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖x‖) fun n => ?_).hasSum
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_co_le_norm L x j n) (pow_nonneg (norm_nonneg z) n)

theorem norm_laurentEval_le (x : K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : ‖L.ev x j z‖ ≤ ‖x‖ := by
  unfold Lr.ev
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg x) fun n => ?_
  rw [norm_mul, norm_pow]
  calc ‖L.co x j n‖ * ‖z‖ ^ n ≤ ‖x‖ * 1 :=
        mul_le_mul (norm_co_le_norm L x j n) (pow_le_one₀ (norm_nonneg z) hz.le) (pow_nonneg (norm_nonneg z) n) (norm_nonneg x)
    _ = ‖x‖ := mul_one _

theorem laurentEval_add (x y : K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : L.ev (x + y) j z = L.ev x j z + L.ev y j z := by
  refine (hasSum_co_mul_pow_ev L (x + y) j hz).unique ?_
  convert (hasSum_co_mul_pow_ev L x j hz).add (hasSum_co_mul_pow_ev L y j hz) using 1
  funext n; rw [map_add, Pi.add_apply, Pi.add_apply, add_mul]

def DiscEvalAddHom (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : K →+ ℂ_[l] where
  toFun x := L.ev x j z
  map_zero' := by unfold Lr.ev; simp
  map_add' x y := laurentEval_add L x y j hz

theorem discEvalAddHom_apply (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (x : K) : DiscEvalAddHom L j hz x = L.ev x j z := rfl

theorem discEvalAddHom_cont (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : Continuous (DiscEvalAddHom L j hz) := by
  refine (LipschitzWith.of_dist_le_mul fun x y => ?_).continuous (K := 1)
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub]
  exact norm_laurentEval_le L (x - y) j hz

theorem laurentEval_const (s : ℂ_[l]) (j : Fin (r + 1)) (z : ℂ_[l]) : L.ev (L.c s) j z = s := by
  unfold Lr.ev
  rw [tsum_eq_single 0]
  · simp [L.cs]
  · intro n hn
    rw [L.cs]; simp [hn]
end P

section D
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')

theorem co_partialEval (x : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (j' : Fin (r' + 1)) (n : ℤ) :
    S'.C.co (PT_ev W x j z) j' n = S.C.ev (W.C.co x j' n) j z := by
  unfold PT_ev
  rw [co_of_eq_of_bounded_of_tendsto S'.C.toLr ⟨‖x‖, fun j' n => (norm_laurentEval_le S.C.toLr _ j hz).trans (norm_co_le_norm W.C.toLr x j' n)⟩ fun j' => ?_]
  have h1 := ((W.C.rg (W.C.co x)).1 ⟨x, rfl⟩).2 j'
  have h2 := ((discEvalAddHom_cont S.C.toLr j hz).tendsto 0).comp h1
  rw [map_zero] at h2
  exact h2

theorem norm_partialEval_le (x : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : ‖PT_ev W x j z‖ ≤ ‖x‖ :=
  (S'.C.nr _ ‖x‖ (norm_nonneg x)).2 fun j' n => by
    rw [co_partialEval W x j hz]; exact (norm_laurentEval_le S.C.toLr _ j hz).trans (norm_co_le_norm W.C.toLr x j' n)

theorem partialEval_add (x y : W.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (x + y) j z = PT_ev W x j z + PT_ev W y j z := by
  refine laurent_ext_coeff S'.C.toLr fun j' n => ?_
  rw [map_add, Pi.add_apply, Pi.add_apply]
  simp only [co_partialEval W _ j hz, map_add, Pi.add_apply]
  exact laurentEval_add S.C.toLr _ _ j hz

theorem partialEval_const (s : S.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (W.C.c s) j z = S'.C.c (S.C.ev s j z) := by
  refine laurent_ext_coeff S'.C.toLr fun j' n => ?_
  rw [co_partialEval W _ j hz]
  rw [W.C.cs, S'.C.cs]
  split_ifs
  · rfl
  · exact map_zero (DiscEvalAddHom S.C.toLr j hz)

theorem partialEval_one (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W 1 j z = 1 := by
  rw [← map_one W.C.c, partialEval_const W 1 j hz, ← map_one S.C.c, laurentEval_const, map_one]

theorem partialEval_psi (x : S'.K) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (W.ψ x) j z = x := by
  refine laurent_ext_coeff S'.C.toLr fun j' n => ?_
  rw [co_partialEval W _ j hz, W.ok.2 x j' n, laurentEval_const]

theorem partialEval_mul_of_coeff_mem_B (hL1 : L1) {x y : W.K} (hx : ∀ j n, W.C.co x j n ∈ S.C.B) (hy : ∀ j n, W.C.co y j n ∈ S.C.B)
    (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : PT_ev W (x * y) j z = PT_ev W x j z * PT_ev W y j z := by
  refine laurent_ext_coeff S'.C.toLr fun j' n => ?_
  have h1 := (W.C.mu x y j' n).map (DiscEvalAddHom S.C.toLr j hz) (discEvalAddHom_cont S.C.toLr j hz)
  have h2 := S'.C.mu (PT_ev W x j z) (PT_ev W y j z) j' n
  rw [co_partialEval W _ j hz]
  refine h1.unique ?_
  convert h2 using 1
  funext i
  rw [Function.comp_apply, discEvalAddHom_apply, co_partialEval W _ j hz, co_partialEval W _ j hz]
  exact ((hL1 r ℂ_[l] S.K S.C.toLr).2.2.1 _ _ j z ((S.C.ft _).2.1.1 (hx j' i)) ((S.C.ft _).2.1.1 (hy j' (n - i))) hz).2

def DiscPointEvalRingHom (hL1 : L1) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2 →+* S'.K where
  toFun x := PT_ev W x.1 j z
  map_one' := partialEval_one W j hz
  map_mul' x y := partialEval_mul_of_coeff_mem_B W hL1 x.2 y.2 j hz
  map_zero' := by
    have := partialEval_add W 0 0 j hz
    simp only [add_zero] at this
    change PT_ev W 0 j z = 0
    exact (add_eq_left.mp this.symm)
  map_add' x y := partialEval_add W x.1 y.1 j hz

theorem discPointEvalRingHom_apply (hL1 : L1) (j : Fin (r + 1)) {z : ℂ_[l]} (hz : ‖z‖ < 1) (x : CoeffSubringSeries W.C S.C.B S.C.um.2.2.2) :
    DiscPointEvalRingHom W hL1 j hz x = PT_ev W x.1 j z := rfl
end D
end PadicSections.G.LocalCurveModels
