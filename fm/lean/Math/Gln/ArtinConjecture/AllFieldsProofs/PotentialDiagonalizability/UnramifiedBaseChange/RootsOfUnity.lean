import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RootOfUnityAdjunction
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem norm_eq_one_of_pow_eq_one₇ {η : Qp p} {M : ℕ} (hM : 0 < M) (h : η ^ M = 1) : ‖η‖ = 1 := by
  have h1 : ‖η‖ ^ M = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 h1

theorem norm_rootOfUnity_sub_one_eq_one {η : Qp p} {M : ℕ} (hM : 0 < M) (hp : ¬ p ∣ M) (h : η ^ M = 1) (hη : η ≠ 1) :
    ‖η - 1‖ = 1 := by
  have hη1 := norm_eq_one_of_pow_eq_one₇ hM h
  have hle : ‖η - 1‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hη1.le (by simp))
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  set t := η - 1 with ht
  have ht0 : t ≠ 0 := sub_ne_zero.2 hη
  have hgeom : t * ∑ j ∈ Finset.range M, η ^ j = 0 := by
    rw [ht, mul_comm, geom_sum_mul, h, sub_self]
  have hs : ∑ j ∈ Finset.range M, η ^ j = 0 := (mul_eq_zero.1 hgeom).resolve_left ht0
  have hsmall : ∀ j, ‖η ^ j - 1‖ ≤ ‖t‖ := by
    intro j
    have e : η ^ j - 1 = t * ∑ i ∈ Finset.range j, η ^ i := by rw [ht, mul_comm, geom_sum_mul]
    rw [e, norm_mul]
    have : ‖∑ i ∈ Finset.range j, η ^ i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
        rw [norm_pow, hη1, one_pow]
    calc ‖t‖ * ‖∑ i ∈ Finset.range j, η ^ i‖ ≤ ‖t‖ * 1 := by gcongr
      _ = ‖t‖ := mul_one _
  have hsum : ∑ j ∈ Finset.range M, η ^ j = (M : Qp p) + ∑ j ∈ Finset.range M, (η ^ j - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  have hb : ‖∑ j ∈ Finset.range M, (η ^ j - 1)‖ < 1 :=
    lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg t)
      fun j _ => hsmall j) hlt
  have hMn : ‖(M : Qp p)‖ = 1 := WeilDeligneTheory.norm_nat_one hp
  have : ‖(M : Qp p) + ∑ j ∈ Finset.range M, (η ^ j - 1)‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hMn]; exact hb.ne'), hMn]
    exact max_eq_left hb.le
  rw [← hsum, hs, norm_zero] at this
  exact zero_ne_one this

theorem norm_sub_eq_one_of_pow_eq_one_of_ne {ζ η : Qp p} {M : ℕ} (hM : 0 < M) (hp : ¬ p ∣ M) (hζ : ζ ^ M = 1) (hη : η ^ M = 1)
    (hne : ζ ≠ η) : ‖ζ - η‖ = 1 := by
  have hη1 := norm_eq_one_of_pow_eq_one₇ hM hη
  have hη0 : η ≠ 0 := fun e => by rw [e, norm_zero] at hη1; exact zero_ne_one hη1
  have e : ζ - η = η * (ζ / η - 1) := by field_simp
  rw [e, norm_mul, hη1, one_mul]
  exact norm_rootOfUnity_sub_one_eq_one hM hp (by rw [div_pow, hζ, hη, div_one])
    (fun h => hne (by rwa [div_eq_one_iff_eq hη0] at h))

theorem rootOfUnity_eq_of_norm_sub_lt_one {ζ η : Qp p} {M : ℕ} (hM : 0 < M) (hp : ¬ p ∣ M) (hζ : ζ ^ M = 1) (hη : η ^ M = 1)
    (h : ‖ζ - η‖ < 1) : ζ = η := by
  by_contra hne
  rw [norm_sub_eq_one_of_pow_eq_one_of_ne hM hp hζ hη hne] at h
  exact lt_irrefl _ h

end ArtinAllFieldsProofs.RootOfUnityAdjunction
