import Gln.ForMathlib.CatZeroCone.Associativity

open Set CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {X : Type*} [CatZeroCone X] {K S C : Set X}

variable (K) in
def commutant : Set X := {z | ∀ ⦃x⦄, x ∈ K → ∀ ⦃y⦄, y ∈ K → ⟪z, x ∔ y⟫ = ⟪z, x⟫ + ⟪z, y⟫}

variable (K) in
structure IsFlat : Prop where
  zero_mem : 0 ∈ K
  coneAdd_mem ⦃x y⦄ : x ∈ K → y ∈ K → x ∔ y ∈ K
  subset_commutant : K ⊆ commutant K

variable (S C) in
def centre : Set X := {q ∈ C | ∀ x ∈ C, ∀ y ∈ C,
  (∀ k ∈ S, ⟪k, x ∔ y⟫ = ⟪k, x⟫ + ⟪k, y⟫) → ⟪q, x ∔ y⟫ = ⟪q, x⟫ + ⟪q, y⟫}

theorem isFlat_centre (zero_mem : 0 ∈ C) (subset : S ⊆ C) (le : C ⊆ commutant S)
    (closed : ∀ x ∈ C, ∀ y ∈ C, (∀ k ∈ S, ⟪k, x ∔ y⟫ = ⟪k, x⟫ + ⟪k, y⟫) → x ∔ y ∈ C) :
    IsFlat (centre S C) := by
  have commute {z q} (hz : z ∈ C) (hq : q ∈ centre S C) (k) (hk : k ∈ S) :
      ⟪k, z ∔ q⟫ = ⟪k, z⟫ + ⟪k, q⟫ :=
    inner_coneAdd_rotate <| hq.2 k (subset hk) z hz fun _ hl => inner_coneAdd_rotate (le hz hl hk)
  have additive {z} (hz : z ∈ C) : z ∈ commutant (centre S C) := fun p hp q hq =>
    inner_coneAdd_rotate (hq.2 z hz p hp.1 (commute hz hp))
  refine ⟨⟨zero_mem, by simp⟩, fun p q hp hq => ?_, fun z hz => additive hz.1⟩
  refine ⟨closed p hp.1 q hq.1 (commute hp.1 hq), fun x hx y hy h => ?_⟩
  simp only [inner_comm (p ∔ q), additive (closed x hx y hy h) hp hq, additive hx hp hq,
    additive hy hp hq]
  simp only [inner_comm _ p, inner_comm _ q, hp.2 x hx y hy h, hq.2 x hx y hy h]
  ring

theorem IsFlat.isFlat_centre (hK : IsFlat K) : IsFlat (centre K (commutant K)) := by
  refine EuclideanCone.isFlat_centre (by simp [commutant]) hK.subset_commutant le_rfl
    fun x hx y hy h p hp q hq => ?_
  simp only [inner_comm (x ∔ y), h _ (hK.coneAdd_mem hp hq), h p hp, h q hq]
  simp only [inner_comm _ x, inner_comm _ y, hx hp hq, hy hp hq]
  ring

theorem exists_isFlat_of_norm_sq_le {ι : Type*} [Fintype ι] {u : ι → X} {s : X}
    (above : ∀ z, ∑ i, ⟪u i, z⟫ ≤ ⟪s, z⟫) (short : ‖s‖ ^ 2 ≤ ∑ j, ∑ i, ⟪u i, u j⟫) :
    ∃ K, IsFlat K ∧ ∀ i, u i ∈ K := by
  let C := {z | ⟪s, z⟫ = ∑ i, ⟪u i, z⟫}
  have u_mem (j) : u j ∈ C := (above _).eq_of_not_lt' fun lt => short.not_gt <|
    calc ∑ j, ∑ i, ⟪u i, u j⟫ < ∑ j, ⟪s, u j⟫ :=
          Finset.sum_lt_sum (fun _ _ => above _) ⟨j, Finset.mem_univ j, lt⟩
      _ ≤ ‖s‖ ^ 2 := by simpa only [inner_comm s, inner_self] using above s
  have s_mem : s ∈ C := (above s).antisymm' <|
    calc ⟪s, s⟫ ≤ ∑ j, ∑ i, ⟪u i, u j⟫ := (inner_self s).trans_le short
      _ = ∑ j, ⟪u j, s⟫ := by simp only [inner_comm _ s, (u_mem _).out]
  have central (i) : u i ∈ centre {s} C := by
    refine ⟨u_mem i, fun x hx y hy h => ?_⟩
    have total := calc ∑ j, ⟪u j, x ∔ y⟫
      _ ≤ ⟪s, x⟫ + ⟪s, y⟫ := (above _).trans_eq (h s rfl)
      _ = ∑ j, (⟪u j, x⟫ + ⟪u j, y⟫) := by rw [hx.out, hy.out, Finset.sum_add_distrib]
    exact (inner_add_inner_le ..).eq_of_not_lt' fun lt => total.not_gt <|
      Finset.sum_lt_sum (fun _ _ => inner_add_inner_le ..) ⟨i, Finset.mem_univ i, lt⟩
  have double : s ∔ s = (1 + 1 : ℝ≥0) • s := by simp [← smul_coneAdd_smul]
  refine ⟨_, isFlat_centre (by simp [C]) (by simpa) ?_ fun x hx y hy h => ?_, central⟩
  · simp [commutant, double, inner_smul_right, add_mul]
  · simp [C, h s rfl, (central _).2 x hx y hy h, hx.out, hy.out, Finset.sum_add_distrib]

end EuclideanCone
