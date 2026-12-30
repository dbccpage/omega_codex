import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.AdmissiblePolarisations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SheafSequences.FirstAveraging
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.LimitIdentities
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Covers
open Filter Short Diagonal Double Diagonal.PartialClassEmbedding Diagonal.PartialClassEmbedding.Test
open Grand.Limit (Divisors IsConvex)
open scoped NNReal

variable {G : Main.Given} {C : Main.Choices G} {P I J α : Type} [Divisors P] [Fintype α] {d N N' N₀ o s k₀ : ℕ} [NeZero d] {X : Summit.Model P d} {turn : (α → Cover.Model.Special G.n) → P → P}
  {R : True.Footed C.𝓖 X turn} {H : (convex P).Convex} {Z W : P → ℝ} {K δ ε M a : ℝ} {β : Scales.Band P} {k : List (Scales.LinePolynomialData d β)} {g : J → P → ℝ} {h : IsApt R H.1 Z W ∅ N₀ β g}
  {E : Sequence X H.1 Z W ∅ K} {l : Filter I} {φ : I → ℕ} {lim : Tendsto φ l atTop} {m η size : ℝ≥0} (c : Covers N E o δ ε m η size) (T : ApproximateTestSequence h E lim k M a) (n t : ℕ)
  (A : ∀ i, Deg (E.h (φ i))) (x : I → X.self.Ring)

abbrev doubledCoverFamily : Slow.LatticeQuotientFamily (T.scales.forwardShiftedScales n) where
  A i := power (Fin 4) (c.native (φ i))
  L _ := (Slow.exists_lifting _).choose
  Γ i D := along {0, 1} (c.top (φ i) t D)
  Z i := c.repeated {0, 1} ![1, x i, 0, x i * 0] (A i) t
  y i := value E ((T.T i).forwardShiftedTest n) t

theorem mul_doubledCoverFamily_eq_value (i) : Transport.cost d n * (c.doubledCoverFamily T n t A x).y i = value E (T.T i) (t + n) := by
  change _ * ∑ _ ∈ _, _ = _
  rw [((T.T i).isShiftedMultiple_shift n).eq, mul_inv_cancel_left₀ (Transport.cost_twist_constant_pos ..).ne']
  refine Finset.sum_congr rfl fun a _ => congrArg ((T.T i).t a * ·) (congrArg (E.E (φ i)).obj.chi ?_)
  change a + n • (convex P).polar (E.h (φ i)) + (3 * d + t + 1 : ℝ) • (convex P).polar (E.h (φ i)) = _; module

theorem isFree (i) : Boxes.IsFree (power (Fin 4) (c.native i)) (along {0, 1} <| Free.rows (E.Y i) (c.pos i) ·) ((2 : ℕ) * c.r i) := isFree_along (J := {0, 1}) (Boxes.isFree ..) (by simp)

variable {t A x}

theorem doubledCoverFamily_estimate (mem : 2 ≤ t ∧ t + k₀ ≤ o) (bears : ∀ i, Bears ε E (φ i) (A i)) (scalar : ∀ i, x i ∈ Wide.scalars X (A i)) (narrow : δ ∈ Set.Ioc 0 1)
    (far : more d (PartialClassEmbedding.Test.next d N') ≤ N) : (c.doubledCoverFamily T n (t + k₀) A x).AreVeryRegular k₀ N' δ ((2 : ℕ) * m) (Double.cost d N' 2 * η) (η + size) := by
  have plain (i) := (T.scales.forwardShiftedScales n).plain i
  have each (i) {t} (mem : t ∈ Set.Icc 2 o) := c.multiple (J := {0, 1}) (s := ![1, x i, 0, x i * 0]) (j := 2) (g := h.killer E (φ i)) mem (bears i) ⟨0, by simp, rfl⟩
    (fun j => have k : ![1, x i, 0, x i * 0] j ∈ Wide.scalars X (A i) := (by fin_cases j; exacts [Wide.one_scalars (bears i).nonneg, scalar i, zero_mem _, by simp])
      ⟨k.2, Subring.mem_center_iff.1 k.1⟩) narrow le_rfl far (plain i) fun j => smul_le_smul_of_nonneg_left (h.base j).1.1 (by positivity)
  have first (i) := each i ⟨le_add_right mem.1, mem.2⟩
  refine ⟨first, fun i D => (Slow.exists_lifting _).choose_spec.1 _ ((c.isFree _).full _) ((first i).tame.choose_spec.1.finite D), fun j i => ?_⟩
  obtain ⟨_, u, v⟩ := (each i ⟨mem.1, le_self_add.trans mem.2⟩).tame
  have same {U V : Deg (E.h (φ i)) → (power (Fin 4) (c.native (φ i))).Sub} {T m η y} (e : ∀ D, U D = V D) : Native.Tame _ T N' δ m η V y → Native.Tame _ T N' δ m η U y := funext e ▸ id
  cases j
  exacts [⟨_, _, (plain i).1, same (c.repeated_earlier (J := {0, 1}) (s := ![1, x i, 0, x i * 0]) (G := A i) (t := t) k₀) v⟩,
    ⟨_, _, (plain i).1, same (fun D => congrArg (along ({0, 1} : Finset (Fin 4))) (c.top_earlier (t := t) k₀ D)) u⟩]

theorem rank_le (two : 2 ≤ o) (i : I) (T : ApproximateTestSequence h E lim k M a) : c.r (φ i) * X.vol (E.h (φ i)) ≤ m := by
  have le := (c.quotient (φ i) 2 ⟨le_rfl, two⟩ (g := Empty.elim) (T.plain i) nofun).tame.choose_spec.1.bounded
  rw [← add_smul, Submodule.coe_smul, show ((convex P).polar (E.h (φ i))).1 = E.h (φ i) from rfl, (Boxes.isFree ..).size (Boxes.isConvex_smul (E.h _).2 _), X.vol_smul (E.h _).2 (by positivity), mul_left_comm, ENNReal.ofReal_le_coe] at le
  exact (le_mul_of_one_le_left (zero_le_one.trans (c.large _)) (one_le_pow₀ (mod_cast by omega))).trans le

variable (t A x) in
def free (two : 2 ≤ o) : (c.doubledCoverFamily T n t A x).Free t ((2 : ℕ) * m) :=
  ⟨_, _, fun _ => .of (Slow.exists_lifting _).choose_spec.1, (c.isFree <| φ ·), fun _ => Second.IsKoszul.along (Second.isKoszul _ _) _,
    fun i => by have := c.large (φ i); have := c.rank_le two i T; constructor <;> push_cast <;> linarith, fun _ _ => rfl⟩

end FormsAsCovers.Summit.Far.Long.Covers
