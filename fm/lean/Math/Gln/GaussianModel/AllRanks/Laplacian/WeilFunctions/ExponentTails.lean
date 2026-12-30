import Gln.GaussianModel.AllRanks.Weight.LatticeLaw
import Gln.GaussianModel.AllRanks.Weight.Points.Compact
import Gln.GaussianModel.AllRanks.Weight.Points.GenericSubspace
import Gln.GaussianModel.AllRanks.Weight.Sections.Zeros

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G}

def Laplace.sat (Y : (lin E).Sub Unit) : 𝒪 E := .mk _ (exists_int_idem Y).choose_spec.1

theorem Laplace.sat_idem (Y : (lin E).Sub Unit) : (sat Y : E) * sat Y = sat Y := (exists_int_idem Y).choose_spec.2.1
@[simp] theorem Laplace.ran_sat (Y : (lin E).Sub Unit) : ran (sat Y : E) = Y := (exists_int_idem Y).choose_spec.2.2

namespace FunField.System
variable (S : F.System) {a b : 𝒪 E} {x : F.Space} {Z : Set F.Space} {r s t τ m D : ℝ}

def OntoAt (a : 𝒪 E) (x : F.Space) : Prop := Tendsto (S.tail a · x) atTop (𝓝 0)

theorem ontoAt_iff (y : F.VPoint E') : S.OntoAt a y.space ↔ exc (linEmb y.hom.toOpHom (ran (a : E))) (y.pt S.B) = S.unit := by
  have t := S.tendsto_tail a y
  rw [linEmb_ran, ← div_eq_one_iff_eq S.unit_pos.ne', eq_comm, ← sub_eq_zero]
  exact ⟨tendsto_nhds_unique t, fun e => by rw [OntoAt, ← e]; exact t⟩

theorem exponent_sub_mem (a x) (p : 0 ≤ s) (l : s ≤ t) : S.exponent a t x - S.exponent a s x ∈ Icc ((t - s) * S.tail a t x) ((t - s) * S.tail a s x) := by
  have i {s t} := (S.antitone_tail x a).intervalIntegrable (μ := volume) (a := s) (b := t)
  rw [S.exponent_eq x p, S.exponent_eq x (p.trans l), intervalIntegral.integral_interval_sub_left i i]
  exact ⟨by simpa using intervalIntegral.integral_mono_on l intervalIntegrable_const i fun _ h => S.antitone_tail x a h.2,
    by simpa using intervalIntegral.integral_mono_on l i intervalIntegrable_const fun _ h => S.antitone_tail x a h.1⟩

theorem exponent_le_cap (n : ran (a : E) ≤ S.N) (x) (p : 0 ≤ s) (l : s ≤ t) : S.exponent a s x ≤ S.exponent a t x :=
  sub_nonneg.1 ((mul_nonneg (sub_nonneg.2 l) (S.tail_nonneg x n)).trans (S.exponent_sub_mem a x p l).1)

theorem mul_tail_le_cap (n : ran (a : E) ≤ S.N) (x) (p : 0 ≤ s) (l : s ≤ t) : s * S.tail a s x ≤ S.exponent a t x :=
  le_trans (by simpa [S.exponent_eq x le_rfl] using (S.exponent_sub_mem a x le_rfl p).1) (S.exponent_le_cap n x p l)

theorem eventually_exponent_le (n : ran (a : E) ≤ S.N) (c : IsClosed Z) (o : ∀ x ∈ Z, S.OntoAt a x) (p : 0 < τ) :
    ∀ᶠ t in atTop, ∀ x ∈ Z, S.exponent a t x < τ * t := by
  have k {s τ : ℝ} (q : 0 ≤ s) (p : 0 < τ) : ∀ᶠ t in atTop, ∀ x, S.tail a s x ≤ τ / 2 → S.exponent a t x < τ * t := by
    filter_upwards [eventually_ge_atTop s, (tendsto_id.const_mul_atTop p).eventually_gt_atTop (2 * s)] with t l (big : _ < τ * t) x h
    nlinarith [(S.exponent_sub_mem a x q l).2, S.exponent_le x (a := a) (η := s)]
  refine (Eventually.curry (p := fun i : ℝ × F.Space => S.exponent a i.1 i.2 < τ * i.1) (c.isCompact.mem_prod_nhdsSet_of_forall fun x m => ?_)).mono
    fun _ h => h.self_of_nhdsSet
  obtain ⟨r, r0, h⟩ := ((eventually_ge_atTop 0).and ((o x m).eventually_le_const (half_pos (half_pos p)))).exists
  obtain ⟨s, s0, l⟩ := ((eventually_gt_atTop 0).and (k r0 (half_pos p))).exists
  filter_upwards [(k s0.le p).prod_mk (((S.exponent a s).continuous.tendsto x).eventually_lt_const (l x h))] with i h
  exact h.1 _ (le_of_mul_le_mul_left (by linarith [h.2, S.mul_tail_le_cap n i.2 s0.le le_rfl]) s0)

theorem eventually_tail_le (n : ran (a : E) ≤ S.N) (c : IsClosed Z) (o : ∀ x ∈ Z, S.OntoAt a x) (p : 0 < τ) : ∀ᶠ t in atTop, ∀ x ∈ Z, S.tail a t x ≤ τ := by
  filter_upwards [S.eventually_exponent_le n c o p, eventually_gt_atTop 0] with t h q x m
  exact le_of_mul_le_mul_left (by linarith [h x m, S.mul_tail_le_cap n x q.le le_rfl]) q

structure Trims (τ : ℝ) (a b : 𝒪 E) : Prop where
  le : ran (b : E) ≤ S.N
  exc_le : exc (ran (b : E)) (ran (a : E)) ≤ τ * S.unit
  tail {s : ℝ} (x : F.Space) : 0 ≤ s → S.tail b s x = max (S.tail a s x - τ) 0

theorem exists_trims (n : ran (a : E) ≤ S.N) (p : 0 ≤ τ) (q : τ ≤ 1) : ∃ b, S.Trims τ a b := by
  obtain ⟨H, b, l, r, e, -, h⟩ := S.exists_trim n p q
  refine ⟨b, e ▸ sup_le n l, by rw [e, ← r]; exact (excess_sup_le₂ ..).trans (by simpa using excess_le_rk₂ ..), fun x s => ?_⟩
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have u := S.unit_pos
  simp [tail_space, h _ y _ s, ← min_div_div_right u.le, ← max_sub_sub_left, add_div, u.ne', sub_sub, max_comm]

variable {S}

def cap (n : ran (a : E) ≤ S.N) (k : ℕ) : F.Weight := F.cappedLattices.basic ⟨S, a, k + 1, n, k.cast_add_one_pos⟩

variable (n : ran (a : E) ≤ S.N) (k : ℕ)

theorem cap_fn : (cap n k).fn = S.exponent a (k + 1) := rfl
@[simp] theorem cap_sys : (cap n k).sys = .single S 1 := rfl
@[simp] theorem cap_deg : (cap n k).deg = S.deg := CappedLatticeSystems.Weight.basic_deg _
theorem cap_nonneg (x) : 0 ≤ cap n k x := S.exponent_nonneg x n k.cast_add_one_pos.le
theorem cap_le (x) : cap n k x ≤ k + 1 := S.exponent_le x
theorem cap_mono (x) : Monotone (cap n · x) := fun j _ l => S.exponent_le_cap n x j.cast_add_one_pos.le (by simpa)

theorem sub_le_cap_innerMass (z : S.Zeros (ran (a : E)) m D) (p : 0 < τ) : m - τ * D ≤ (cap n k).trap {x | τ * (k + 1) ≤ cap n k x} :=
  Capped.le_capturedWeight ⟨S, a, k + 1, n, k.cast_add_one_pos⟩ z le_rfl p le_rfl

namespace Trims
variable (T : S.Trims τ a b)

theorem le_cap (x) (p : 0 ≤ s) (l : s ≤ k + 1) : s * (S.tail a s x - τ) ≤ cap T.le k x :=
  le_trans (by rw [T.tail x p]; gcongr; exact le_max_left ..) (S.mul_tail_le_cap T.le x p l)

theorem deep {j k : ℕ} (p : 0 < r) (l : r ≤ cap T.le k x - cap T.le j x) : j + r ≤ k ∧ τ < S.tail a (j + r) x := by
  have jk : (j + 1 : ℝ) ≤ k + 1 := by simpa using ((cap_mono T.le x).reflect_lt (sub_pos.1 (p.trans_le l))).le
  have h {t} (q : (j + 1 : ℝ) ≤ t) := (S.exponent_sub_mem b x j.cast_add_one_pos.le q).2.trans (mul_le_of_le_one_right (sub_nonneg.2 q) (S.tail_le_one x))
  rw [cap_fn, cap_fn] at l
  refine ⟨by linarith [h jk], not_le.1 fun e => ?_⟩
  have := (S.exponent_sub_mem b x (s := max (j + 1) (j + r)) (by positivity) (max_le jk (by linarith [h jk]))).2
  rw [T.tail x (by positivity), max_eq_right (sub_nonpos.2 ((S.antitone_tail x a (le_max_right ..)).trans e))] at this
  linarith [h (le_max_left _ (j + r)), show max (j + 1 : ℝ) (j + r) < j + 1 + r from max_lt (by linarith) (by linarith)]

theorem sub_le_cap_trap_tail (z : StableZeros F.var (F.emb S.N) S.B (F.emb (ran (a : E))) m D) (p : 0 < τ) : m - 2 * τ * D ≤ (cap T.le k).trap {x | τ * (k + 1) ≤ cap T.le k x} := by
  have h := z _ (F.const_emb _) ((Emb.le_iff _).2 T.le)
  refine le_trans ?_ (sub_le_cap_innerMass T.le k h p)
  have := (div_le_iff₀ S.unit_pos).2 T.exc_le
  simp only [Emb.excess_hom_eq, Emb.rk_eq]
  rw [unit] at this; nlinarith [h.nonneg]

theorem bounded (n : ran (a : E) ≤ S.N) (o : ∀ x ∉ Z, S.OntoAt a x) (p : 0 < τ) {U} (u : U ∈ 𝓝ˢ Z) : ∃ C, ∀ k, ∀ x ∉ U, cap T.le k x ≤ C := by
  obtain ⟨s, h, s0⟩ := ((S.eventually_tail_le n isOpen_interior.isClosed_compl
    (fun x m => o x fun z => m (subset_interior_iff_mem_nhdsSet.2 u z)) p).and (eventually_gt_atTop 0)).exists
  refine ⟨s + 1, fun k x m => le_of_not_ge fun l => (h x fun i => m (interior_subset i)).not_gt ?_⟩
  simpa using (T.deep (j := 0) (k := k) (x := x) s0 (by linarith [(cap_le T.le 0 x).trans_eq (by simp : _ = (1 : ℝ))])).2

end Grand.FunField.System.Trims
