import Gln.ArtinConjecture.AllFields.EveryField.Operators.LocalMeasure.AdicIntegral
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
noncomputable section
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op
open ArtinSoluble.L ArtinSoluble.L.Bdry
variable {R R' ι : Type} [CommRing R] [CommRing R'] {I : Ideal R} {T : R} {I' : Ideal R'} {T' : R'} {x y : Bdry I T} {u v : ι → Bdry I T} {c e j : ℕ} {l : Filter ι}
namespace Weak

variable (I T) in
def weakNeighbourhood (e j : ℕ) : Submodule R (Bdry I T) where
  carrier := {x | ∃ r, x - algebraMap R _ (T ^ j * r) ∈ ideal I T ^ e}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by rw [mul_add, map_add, add_sub_add_comm]; exact add_mem h k⟩
  smul_mem' := fun c _ ⟨a, h⟩ => ⟨c * a, by rw [Algebra.smul_def, mul_left_comm, map_mul, ← mul_sub]; exact Ideal.mul_mem_left _ _ h⟩

theorem mem_nbd_iff_exists_sub_mem_pow : x ∈ weakNeighbourhood I T e j ↔ ∃ r, x - algebraMap R _ (T ^ j * r) ∈ ideal I T ^ e := .rfl
theorem mem_nbd_of_mem_ideal_pow (h : x ∈ ideal I T ^ e) : x ∈ weakNeighbourhood I T e j := ⟨0, by simpa⟩
theorem algebraMap_mem_nbd_of_pow_dvd {r : R} (h : T ^ j ∣ r) : algebraMap R _ r ∈ weakNeighbourhood I T e j := h.imp fun a k => by rw [k, sub_self]; exact zero_mem _

theorem nbd_le_nbd_of_le {e' j' : ℕ} (a : e ≤ e') (b : j ≤ j') : weakNeighbourhood I T e' j' ≤ weakNeighbourhood I T e j := fun _ ⟨r, h⟩ =>
  ⟨T ^ (j' - j) * r, by rw [← mul_assoc, pow_mul_pow_sub T b]; exact Ideal.pow_le_pow_right a h⟩

theorem mul_mem_nbd_of_sub_mem_pow {a : R} {m : ℕ} (h : x - algebraMap R _ a * inv I T ^ m ∈ ideal I T ^ e) (k : y ∈ weakNeighbourhood I T e (j + m)) : x * y ∈ weakNeighbourhood I T e j := by
  obtain ⟨r, k⟩ := k
  refine ⟨a * r, ?_⟩
  convert Ideal.mul_sub_mul_mem _ h k using 2
  simp only [map_mul, map_pow]
  linear_combination -(algebraMap R (Bdry I T) T ^ j * algebraMap R _ a * algebraMap R _ r) * pow_mul_inv_pow (I := I) (T := T) m

theorem mem_nbd_of_over (h : Over c 0 (inv I T ^ (j + c * e) * x)) : x ∈ weakNeighbourhood I T e j := by
  obtain ⟨b, h⟩ := h
  have := mul_mem_nbd_of_sub_mem_pow (j := j) (Ideal.pow_le_pow_right e.le_succ (h.sub_term_mem e)) (algebraMap_mem_nbd_of_pow_dvd dvd_rfl)
  rwa [add_zero, map_pow, mul_comm, ← mul_assoc, pow_mul_inv_pow, one_mul] at this

variable [IsNoetherianRing R] [IsNoetherianRing R']

variable (I T) in
theorem basis : RingSubgroupsBasis fun n : ℕ × ℕ => (weakNeighbourhood I T n.1 n.2).toAddSubgroup := by
  refine .of_comm _ (fun a b => ⟨a ⊔ b, fun _ h => ⟨nbd_le_nbd_of_le le_sup_left le_sup_left h, nbd_le_nbd_of_le le_sup_right le_sup_right h⟩⟩) (fun n => ⟨n, ?_⟩) fun x n => ?_
  · rintro _ ⟨x, ⟨r, h⟩, y, k, rfl⟩
    exact mul_mem_nbd_of_sub_mem_pow (m := 0) (by rwa [pow_zero, mul_one]) k
  · obtain ⟨a, m, h⟩ := approx x n.1
    exact ⟨(n.1, n.2 + m), fun _ => mul_mem_nbd_of_sub_mem_pow h⟩

scoped instance top : TopologicalSpace (Bdry I T) := (basis I T).topology
scoped instance nonarch : NonarchimedeanRing (Bdry I T) := (basis I T).nonarchimedean
scoped instance unif : UniformSpace (Bdry I T) := IsTopologicalAddGroup.rightUniformSpace _
scoped instance unifGroup : IsUniformAddGroup (Bdry I T) := isUniformAddGroup_of_addCommGroup

theorem hasBasis (x : Bdry I T) : (𝓝 x).HasBasis (fun _ => True) fun n : ℕ × ℕ => {y | y - x ∈ weakNeighbourhood I T n.1 n.2} := (basis I T).hasBasis_nhds x
theorem hasBasis_zero : (𝓝 (0 : Bdry I T)).HasBasis (fun _ => True) fun n : ℕ × ℕ => weakNeighbourhood I T n.1 n.2 := (basis I T).hasBasis_nhds_zero
theorem isOpen_coe_nbd : IsOpen (weakNeighbourhood I T e j : Set (Bdry I T)) := ((basis I T).openAddSubgroup (e, j)).isOpen
theorem isClosed_coe_nbd : IsClosed (weakNeighbourhood I T e j : Set (Bdry I T)) := ((basis I T).openAddSubgroup (e, j)).isClosed

scoped instance linear {S : Type} [CommRing S] [Algebra S R] : IsLinearTopology S (Bdry I T) :=
  .mk_of_hasBasis S (s := fun n : ℕ × ℕ => (weakNeighbourhood I T n.1 n.2).restrictScalars S) hasBasis_zero

theorem tendsto_iff : Tendsto u l (𝓝 x) ↔ ∀ e j, ∀ᶠ i in l, x - u i ∈ weakNeighbourhood I T e j := by
  simp [(hasBasis x).tendsto_right_iff, sub_mem_comm_iff (a := x)]

theorem of_tends (h : Tends c u l x) : Tendsto u l (𝓝 x) := tendsto_iff.2 fun e j => (h (j + c * e)).mono fun _ k => sub_mem_comm_iff.1 (mem_nbd_of_over k)

theorem of_null (h : Null c u) : Tendsto u cofinite (𝓝 0) := tendsto_iff.2 fun _ _ => (h.null _).mono fun _ k => sub_mem (zero_mem _) (mem_nbd_of_over k)
theorem of_sums (h : Vec.Sums c u x) : HasSum u x := tendsto_iff.2 fun _ _ => (h _).mono fun _ => mem_nbd_of_over

theorem continuous_of_extends {F : Bdry I T →+* Bdry I' T'} {f : R →+* R'} (h : Extends F f) (hT : f T ∈ (Ideal.span {T'} ⊔ I').radical) : Continuous F := by
  obtain ⟨m, hT⟩ := hT
  refine continuous_of_continuousAt_zero F ?_
  rw [ContinuousAt, map_zero, hasBasis_zero.tendsto_iff hasBasis_zero]
  refine fun n _ => ⟨(n.1, m * (n.2 + n.1)), trivial, fun x ⟨r, k⟩ => ?_⟩
  obtain ⟨a, ha, b, hb, q⟩ := Submodule.mem_sup.1 (Ideal.mul_mem_right (f r) _ (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow hT (n.2 + n.1))))
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
  have := mem_nbd_of_mem_ideal_pow (j := n.2) (h.mem_pow k)
  rw [map_sub, h.eq, f.map_mul, f.map_pow, pow_mul, ← q, map_add] at this
  exact (Submodule.sub_mem_iff_left _ (add_mem (algebraMap_mem_nbd_of_pow_dvd ha) (mem_nbd_of_mem_ideal_pow (algebraMap_mem hb)))).1 this

variable [IsAdicComplete (Ideal.span {T}) R]

theorem isClosed_ideal (𝔞 : Ideal (Bdry I T)) : IsClosed (𝔞 : Set (Bdry I T)) := isClosed_of_closure_subset fun x h => LocalMeasure.krull (ideal I T) fun e => by
  have (j : ℕ) : ∃ r, x - algebraMap R _ (T ^ j * r) ∈ 𝔞 ⊔ ideal I T ^ e := by
    obtain ⟨y, a, b⟩ := (mem_closure_iff_nhds_basis (hasBasis x)).1 h (e, j) trivial
    exact (mem_nbd_iff_exists_sub_mem_pow.1 (sub_mem_comm_iff.1 b)).imp fun r k => Submodule.mem_sup.2 ⟨_, a, _, k, by ring⟩
  choose r k using this
  refine (Submodule.sub_mem_iff_left _ (Ideal.mem_comap.1 (LocalMeasure.krull (.span {T}) fun j => ?_))).1 (k 0)
  refine Submodule.mem_sup.2 ⟨_, Ideal.mem_comap.2 ?_, T ^ j * r j, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self T) j), sub_add_cancel ..⟩
  simpa only [sub_sub_sub_cancel_left, map_sub] using sub_mem (k j) (k 0)

scoped instance t2 : T2Space (Bdry I T) := IsTopologicalAddGroup.t2Space_iff_zero_closed.2 (isClosed_ideal ⊥)

theorem mem_ideal_pow_of_forall_mem_nbd (h : ∀ j, x ∈ weakNeighbourhood I T e j) : x ∈ ideal I T ^ e := (isClosed_ideal _).closure_subset <| (mem_closure_iff_nhds_basis (hasBasis x)).2 fun n _ =>
  (h n.2).elim fun r k => ⟨_, k, by rw [Set.mem_setOf, sub_sub_cancel_left]; exact neg_mem (algebraMap_mem_nbd_of_pow_dvd ⟨r, rfl⟩)⟩

scoped instance complete : CompleteSpace (Bdry I T) := ⟨fun {L} h => by
  have := h.1
  have (e j : ℕ) : ∃ s, ∀ᶠ x in L, s - x ∈ weakNeighbourhood I T e j := by
    obtain ⟨t, a, b⟩ := (hasBasis_zero.uniformity_of_nhds_zero.cauchy_iff.1 h).2 (e, j) trivial
    exact (L.nonempty_of_mem a).imp fun s k => mem_of_superset a fun x m => b x m s k
  choose s hs using this
  have two {e j e' j' a b} (h : ∀ᶠ x in L, a - x ∈ weakNeighbourhood I T e j) (k : ∀ᶠ x in L, b - x ∈ weakNeighbourhood I T e' j') (u : e ≤ e') (v : j ≤ j') : a - b ∈ weakNeighbourhood I T e j :=
    (h.and k).exists.elim fun x h => by simpa using sub_mem h.1 (nbd_le_nbd_of_le u v h.2)
  have (e : ℕ) : ∃ y, ∀ j, ∀ᶠ x in L, y - x ∈ weakNeighbourhood I T e j := by
    choose r hr using fun j => mem_nbd_iff_exists_sub_mem_pow.1 (two (hs e j) (hs e (j + 1)) le_rfl j.le_succ)
    obtain ⟨t, ht⟩ := LocalMeasure.exists_lim (.span {T}) (fun n => ∑ j ∈ Finset.range n, T ^ j * r j) fun a b l => by
      rw [sub_mem_comm_iff, ← Finset.sum_Ico_eq_sub _ l, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact Finset.dvd_sum fun j k => (pow_dvd_pow T (Finset.mem_Ico.1 k).1).mul_right _
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ht
    refine ⟨s e 0 - algebraMap R _ t, fun j => (hs e j).mono fun x k => ?_⟩
    convert add_mem (add_mem k (algebraMap_mem_nbd_of_pow_dvd (ht j))) (mem_nbd_of_mem_ideal_pow (sum_mem (t := .range j) fun i _ => hr i)) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub', map_sub, map_sum]; ring
  choose y hy using this
  obtain ⟨z, hz⟩ := LocalMeasure.exists_lim (ideal I T) y fun a b l => mem_ideal_pow_of_forall_mem_nbd fun j => two (hy a j) (hy b j) l le_rfl
  exact ⟨z, (tendsto_iff (u := id)).2 fun e j => (hy e j).mono fun x k => by simpa using sub_mem k (mem_nbd_of_mem_ideal_pow (hz e))⟩⟩

section
open ArtinSoluble (PComplete IsFiniteZpModule)
variable {p : ℕ} [Fact p.Prime] {G H Λ Λ' : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ'] [PComplete p Λ'] {E : Edge p G} {E' : Edge p H}

theorem continuous_map {φ : G →ₜ* H} (h : E.IsHom E' φ) (f : Λ →+* Λ') [IsLocalHom f] : Continuous (Edge.map h f) :=
  continuous_of_extends (Edge.extends_map f h) (Ideal.le_radical (by simpa [Edge.T] using E'.of_sub_one_mem_sup Λ' (h.mem _ E.γ_mem)))

theorem continuous_twist [IsAdicComplete (maximalIdeal Λ) Λ] (η : G →* Λˣ) (hη) : Continuous (E.twist η hη) := continuous_of_extends (E.extends_twist η hη)
  (Ideal.le_radical (Submodule.mem_sup.2 ⟨_, Ideal.mem_span_singleton_self _, _, E.twist₀_sub_mem η hη (E.T Λ), add_sub_cancel ..⟩))

variable (E Λ)
theorem max_le : maximalIdeal Λ ≤ (E.𝕀 Λ).comap (algebraMap Λ _) := fun _ h => Ideal.mem_map_of_mem (algebraMap (ArtinSoluble.Iwasawa Λ G) _) (E.algebraMap_mem_I h)
theorem p_mem : (p : E.𝔸 Λ) ∈ E.𝕀 Λ := by simpa using max_le Λ E (PComplete.mem_maximalIdeal p Λ)
end
end Weak

open scoped Weak
variable [IsNoetherianRing R] [IsNoetherianRing R']

theorem wSum_iff_hasSum : HasAdicSumModPowers u x ↔ HasSum u x := Weak.tendsto_iff.symm

namespace HasAdicSumModPowers
theorem hasSum (h : HasAdicSumModPowers u x) : HasSum u x := wSum_iff_hasSum.1 h
theorem of_sums (h : Vec.Sums c u x) : HasAdicSumModPowers u x := wSum_iff_hasSum.2 (Weak.of_sums h)
theorem add (h : HasAdicSumModPowers u x) (k : HasAdicSumModPowers v y) : HasAdicSumModPowers (fun i => u i + v i) (x + y) := wSum_iff_hasSum.2 (h.hasSum.add k.hasSum)
theorem sub (h : HasAdicSumModPowers u x) (k : HasAdicSumModPowers v y) : HasAdicSumModPowers (fun i => u i - v i) (x - y) := wSum_iff_hasSum.2 (h.hasSum.sub k.hasSum)
theorem mul_left (h : HasAdicSumModPowers u x) (y) : HasAdicSumModPowers (fun i => y * u i) (y * x) := wSum_iff_hasSum.2 (h.hasSum.mul_left y)
protected theorem map (h : HasAdicSumModPowers u x) {F : Bdry I T →+* Bdry I' T'} (k : Continuous F) : HasAdicSumModPowers (fun i => F (u i)) (F x) := wSum_iff_hasSum.2 (h.hasSum.map F k)
variable [IsAdicComplete (Ideal.span {T}) R]
theorem unique (h : HasAdicSumModPowers u x) (k : HasAdicSumModPowers u y) : x = y := h.hasSum.unique k.hasSum
theorem mem (h : HasAdicSumModPowers u x) {𝔞 : Ideal (Bdry I T)} (k : ∀ i, u i ∈ 𝔞) : x ∈ 𝔞 := (Weak.isClosed_ideal 𝔞).mem_of_tendsto h.hasSum (.of_forall fun _ => sum_mem fun i _ => k i)
theorem of_tendsto (h : Tendsto u cofinite (𝓝 0)) : HasAdicSumModPowers u (∑' i, u i) := wSum_iff_hasSum.2 (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero h).hasSum
end HasAdicSumModPowers

end ArtinAllFields.EF.Op
