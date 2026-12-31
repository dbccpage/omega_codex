import Gln.GaussianModel.Cohomology.Rank.Defs
import Gln.GaussianModel.Foundations.Laurent.Series.Completion

noncomputable section
namespace GaussianCohomology
open Filter Topology

structure PreNeumann (A : Type) [Ring A] where
  rank : A → ℝ
  zero : rank 0 = 0
  one : rank 1 = 1
  add_le (x y) : rank (x + y) ≤ rank x + rank y
  mul_le_left (x y) : rank (x * y) ≤ rank x
  mul_le_right (x y) : rank (x * y) ≤ rank y
  frobenius (x y z) : rank (x * y) + rank (y * z) ≤ rank y + rank (x * y * z)
  regular (x) : ∀ ε > 0, ∃ y, rank (x - x * y * x) < ε
  prime (x y) : ∀ ε > 0, ∃ θ, rank x * rank y ≤ rank (x * θ * y) + ε

theorem topologicalRing_of_rank {A : Type} [Ring A] [PseudoMetricSpace A] [IsTopologicalAddGroup A] (l : ∀ x y z : A, dist (x * z) (y * z) ≤ dist x y)
    (r : ∀ x y z : A, dist (z * x) (z * y) ≤ dist x y) : IsTopologicalRing A where
  continuous_mul := continuous_prod_of_continuous_lipschitzWith _ 1 (fun z => (LipschitzWith.mk_one (r · · z)).continuous) fun z => .mk_one (l · · z)

theorem Neumann.topologicalRing (R : Type) [Ring R] [Norm R] [Neumann R] : letI := normed R; IsTopologicalRing R :=
  letI := normed R
  topologicalRing_of_rank (fun x y z => show ‖_‖ ≤ _ from sub_mul x y z ▸ mul_le_left ..) fun x y z => show ‖_‖ ≤ _ from mul_sub z x y ▸ mul_le_right ..

namespace PreNeumann
variable {A : Type} [Ring A] (P : PreNeumann A)

structure Hull where
  carrier : Type
  [ring : Ring carrier]
  [norm : Norm carrier]
  neumann : Neumann carrier
  of : A →+* carrier
  norm_of (x) : ‖of x‖ = P.rank x
  dense (z) : ∀ ε > 0, ∃ x, ‖z - of x‖ < ε

class Carrier (K : Type) extends Norm K, Ring K, MetricSpace K where
  dist_eq (x y : K) : dist x y = ‖-x + y‖

local instance Carrier.normed {K : Type} [h : Carrier K] : NormedAddCommGroup K := { h with }

theorem hull_of {K : Type} [Carrier K] [CompleteSpace K] [ContinuousMul K] (i : A →+* K) (d : DenseRange i) (n : ∀ x, ‖i x‖ = P.rank x) : Nonempty P.Hull := by
  have left (a b : K) : ‖a * b‖ ≤ ‖a‖ := d.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (by simp [← map_mul, n, P.mul_le_left]) a b
  have right (a b : K) : ‖a * b‖ ≤ ‖b‖ := d.induction_on₂ (isClosed_le (by fun_prop) (by fun_prop)) (by simp [← map_mul, n, P.mul_le_right]) a b
  have frob (a b c : K) : ‖a * b‖ + ‖b * c‖ ≤ ‖b‖ + ‖a * b * c‖ :=
    d.induction_on₃ (isClosed_le (by fun_prop) (by fun_prop)) (by simp [← map_mul, n, P.frobenius]) a b c
  have dense (z : K) : ∀ ε > 0, ∃ x, ‖z - i x‖ < ε := by simpa only [dist_eq_norm] using Metric.denseRange_iff.1 d z
  have move (x y x' y' θ : K) : ‖x * θ * y - x' * θ * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ :=
    le_of_eq_of_le (by congr 1; noncomm_ring) (norm_add_le_of_le (left (x - x') (θ * y)) (right (x' * θ) (y - y')))
  have near (x : K) (ε) (p : 0 < ε) : ∃ y, ‖x - x * y * x‖ < ε := by
    obtain ⟨a, h⟩ := dense x (ε / 4) (by positivity)
    obtain ⟨y, k⟩ := P.regular a (ε / 4) (by positivity)
    rw [← n, map_sub, map_mul, map_mul] at k
    have := (norm_sub_norm_le ..).trans (sub_sub_sub_comm x (i a) _ _ ▸ norm_sub_le_of_le h.le (move x x (i a) (i a) (i y)))
    exact ⟨i y, by linarith⟩
  refine ⟨K, ?_, i, n, dense⟩
  refine { norm_one := by simpa [P.one] using n 1, eq_zero := norm_eq_zero.1, add_le := norm_add_le, mul_le_left := left, mul_le_right := right,
           add := fun {e f} a b c _ => (norm_add_le ..).antisymm (by simpa [mul_add, add_mul, a, b, c] using frob e (e + f) f),
           regular := ?regular, complete := ?complete, prime := ?prime }
  case regular =>
    intro x
    obtain ⟨y, -, l⟩ := GaussianFoundations.Laurent.exists_of_improvements (f := fun y => ‖x - x * y * x‖) 1 isClosed_univ (by fun_prop) Set.univ_nonempty fun y _ ε p l => by
      generalize e : x - x * y * x = z at l
      obtain ⟨w, h⟩ := near z (ε / 2) (by positivity)
      refine ⟨y + (1 - y * x) * w * z * (w * (1 - x * y)), trivial, lt_of_eq_of_lt ?_ ((left _ (1 + w * z)).trans_lt h), ?_⟩
      · subst e; congr 1; noncomm_ring
      · simpa [dist_eq_norm] using (left _ _).trans ((right _ z).trans l.le)
    exact ⟨y, (sub_eq_zero.1 (norm_le_zero_iff.1 l)).symm⟩
  case complete =>
    exact fun x h => (cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := x) 2⁻¹ 1 (by norm_num) fun n => by
      simpa only [dist_eq_norm', one_mul] using h n)).imp fun _ => tendsto_iff_norm_sub_tendsto_zero.1
  case prime =>
    intro x y a b
    obtain ⟨⟨u, v⟩, h : ‖x - i u‖ + ‖y - i v‖ < ‖i u‖ * ‖i v‖⟩ := (d.prodMap d).exists_mem_open
      (isOpen_lt (f := fun p : K × K => ‖x - p.1‖ + ‖y - p.2‖) (g := fun p => ‖p.1‖ * ‖p.2‖) (by fun_prop) (by fun_prop)) ⟨(x, y), by simp [a, b]⟩
    obtain ⟨θ, l⟩ := P.prime u v _ (half_pos (sub_pos.2 h))
    simp only [← n, map_mul] at l
    exact ⟨i θ, fun z => by have := move x y (i u) (i v) (i θ); rw [z, zero_sub, norm_neg] at this; linarith⟩

open UniformSpace in
theorem nonempty_hull : Nonempty P.Hull := by
  let _ : SeminormedAddCommGroup A := AddGroupSeminorm.toSeminormedAddCommGroup
    ⟨P.rank, P.zero, P.add_le, fun x => le_antisymm (by simpa using P.mul_le_left x (-1)) (by simpa using P.mul_le_left (-x) (-1))⟩
  have := topologicalRing_of_rank (A := A) (fun x y z => by simp only [dist_eq_norm, ← sub_mul]; exact P.mul_le_left ..)
    fun x y z => by simp only [dist_eq_norm, ← mul_sub]; exact P.mul_le_right ..
  let c : Carrier (Completion A) := { dist_eq := NormedAddCommGroup.dist_eq }
  exact @hull_of A _ P _ c (Completion.completeSpace A) Completion.topologicalRing.toContinuousMul Completion.coeRingHom Completion.denseRange_coe Completion.norm_coe

def Completion : Type := P.nonempty_hull.some.carrier

instance : Ring P.Completion := P.nonempty_hull.some.ring
instance : Norm P.Completion := P.nonempty_hull.some.norm
instance : Neumann P.Completion := P.nonempty_hull.some.neumann

def of : A →+* P.Completion := P.nonempty_hull.some.of

@[simp] theorem norm_of (x) : ‖P.of x‖ = P.rank x := P.nonempty_hull.some.norm_of x
theorem dense (z) : ∀ ε > 0, ∃ x, ‖z - P.of x‖ < ε := P.nonempty_hull.some.dense z
theorem of_eq_of {x y} : P.of x = P.of y ↔ P.rank (x - y) = 0 := by rw [← norm_of, Neumann.eq_zero_iff, map_sub, sub_eq_zero]

variable {R : Type} [Ring R] [Norm R] [Neumann R]

theorem exists_lift (f : A →+* R) (h : ∀ x, ‖f x‖ ≤ P.rank x) : ∃ φ : P.Completion →+* R, ∀ x, φ (P.of x) = f x := by
  let _ := Neumann.normed R; let _ := Neumann.normed P.Completion; let _ := PseudoMetricSpace.induced P.of inferInstance
  have := Neumann.completeSpace R; have := Neumann.topologicalRing R; have := Neumann.topologicalRing P.Completion
  have d : DenseRange P.of := Metric.denseRange_iff.2 P.dense
  have u : IsUniformInducing P.of := (Isometry.of_dist_eq (f := P.of) fun _ _ => rfl).isUniformInducing
  have c : UniformContinuous f := (LipschitzWith.mk_one fun x y => show _ ≤ dist (P.of x) (P.of y) by simpa only [dist_eq_norm, ← map_sub, norm_of] using h (x - y)).uniformContinuous
  exact ⟨IsDenseInducing.extendRingHom u d c, uniformly_extend_of_ind u d c⟩

theorem commute_of (φ : P.Completion →+* R) (l : ∀ z, ‖φ z‖ = ‖z‖) {y : R} (h : ∀ x, Commute y (φ (P.of x))) (z) : Commute y (φ z) :=
  sub_eq_zero.1 <| Neumann.eq_zero <| (Neumann.nonneg _).antisymm' <| le_of_forall_gt fun ε p => by
    obtain ⟨x, k⟩ := P.dense z _ (half_pos p)
    have := (Neumann.sub_le ..).trans (add_le_add (Neumann.mul_le_right y (φ (z - P.of x))) (Neumann.mul_le_left (φ (z - P.of x)) y))
    rw [l, map_sub, mul_sub, sub_mul, h x, sub_sub_sub_cancel_right] at this; linarith

variable {k k' : Type*} [CommSemiring k] [Algebra k A] [CommSemiring k'] [Algebra k' A]

instance (priority := 90) : Algebra k P.Completion :=
  (P.of.comp (algebraMap k A)).toAlgebra' fun c => P.commute_of (.id _) (fun _ => rfl) fun x => (Algebra.commute_algebraMap_left c x).map P.of

instance instIsScalarTowerCompletion [Algebra k k'] [IsScalarTower k k' A] : IsScalarTower k k' P.Completion :=
  .of_algebraMap_eq fun c => congrArg P.of (IsScalarTower.algebraMap_apply k k' A c)

variable (k) in
def alg : A →ₐ[k] P.Completion := ⟨P.of, fun _ => rfl⟩

@[simp] theorem coe_alg : ⇑(P.alg k) = P.of := rfl

theorem exists_algLift [Algebra k R] (f : A →ₐ[k] R) (h : ∀ x, ‖f x‖ ≤ P.rank x) : ∃ φ : P.Completion →ₐ[k] R, ∀ x, φ (P.of x) = f x :=
  let ⟨φ, e⟩ := P.exists_lift f.toRingHom h; ⟨⟨φ, fun c => (e _).trans (f.commutes c)⟩, e⟩

end PreNeumann
end GaussianCohomology
