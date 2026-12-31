import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Overconvergence
namespace ArtinSoluble.L.Bdry
open Finset
variable {ι R : Type} [CommRing R] [IsNoetherianRing R] {I : Ideal R} {T : R} {x : Bdry I T}

variable (I T) in
theorem exists_linear_torsion (𝔞 : Ideal R) : ∃ e, ∀ k j b, T ^ j * b ∈ 𝔞 ⊔ I ^ k → T ^ (e * k) * b ∈ 𝔞 ⊔ I ^ k := by
  let J (j : ℕ) : Ideal (reesAlgebra I) :=
    { carrier := {f | ∀ k, T ^ j * f.1.coeff k ∈ 𝔞 ⊔ I ^ (k + 1)}
      zero_mem' := by simp
      add_mem' a b k := by simpa [mul_add] using add_mem (a k) (b k)
      smul_mem' g f h k := by
        simp only [smul_eq_mul, Subalgebra.coe_mul, Polynomial.coeff_mul, mul_sum]
        refine sum_mem fun z m => ?_
        have := Ideal.mul_mem_mul (g.2 z.1) (h z.2)
        rw [Ideal.mul_sup, ← pow_add, ← add_assoc, mem_antidiagonal.1 m, mul_left_comm] at this
        exact sup_le_sup_right (Ideal.mul_le_inf.trans inf_le_right) (I ^ (k + 1)) this }
  have mono : Monotone J := monotone_nat_of_le_succ fun j f h k => by rw [pow_succ' T, mul_assoc]; exact Ideal.mul_mem_left _ _ (h k)
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ⟨J, mono⟩
  refine ⟨e, fun k j b h => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨a, ha, i, hi, eq⟩ := Submodule.mem_sup.1 (ih (sup_le_sup_left (Ideal.pow_le_pow_right k.le_succ) 𝔞 h))
    have key (j) : (⟨_, reesAlgebra.monomial_mem.2 hi⟩ : reesAlgebra I) ∈ J j ↔ T ^ j * (T ^ (e * k) * b) ∈ 𝔞 ⊔ I ^ (k + 1) := by
      rw [← eq, mul_add, Ideal.add_mem_iff_right _ (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))]
      exact ⟨fun h => by simpa using h k, fun h n => by obtain rfl | ne := eq_or_ne k n <;> simp only [Polynomial.coeff_monomial] <;> simp [*]⟩
    rw [mul_add_one, add_comm _ e, pow_add T, mul_assoc, ← key]
    exact (he _ (le_max_left e j)).ge (mono (le_max_right e j) ((key j).2 (by rw [mul_left_comm]; exact Ideal.mul_mem_left _ _ h)))

theorem IsOver.exists_approx (h : IsOver x) {𝔞 : Ideal R} (m : x ∈ 𝔞.map (algebraMap R _)) :
    ∃ c, ∀ k, ∃ a ∈ 𝔞, x - algebraMap R _ a * inv I T ^ (c * k) ∈ ideal I T ^ k := by
  obtain ⟨c, b, h⟩ := h.eventually.exists
  obtain ⟨e, he⟩ := exists_linear_torsion I T 𝔞
  have up (a : R) (i j) : algebraMap R _ (T ^ j * a) * inv I T ^ (i + j) = algebraMap R _ a * inv I T ^ i := by
    simpa only [Nat.add_sub_cancel_left] using term_eq (I := I) (T := T) a (i.le_add_right j)
  have sum (a b : R) (i j) : algebraMap R _ (T ^ j * a + T ^ i * b) * inv I T ^ (i + j) =
      algebraMap R _ a * inv I T ^ i + algebraMap R _ b * inv I T ^ j := by rw [map_add, add_mul, up, add_comm i, up]
  refine ⟨c + e, fun k => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, x - algebraMap R _ n * inv I T ^ (c * k) ∈ ideal I T ^ k := k.casesOn (by simp) fun k => ⟨_, h.sub_term_mem k⟩
  obtain ⟨a, ha, j, hj⟩ : ∃ a ∈ 𝔞, ∃ j, x - algebraMap R _ a * inv I T ^ j ∈ ideal I T ^ k := by
    refine Submodule.span_induction ?_ ⟨0, zero_mem _, 0, by simp⟩ ?_ ?_ m
    · rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, 0, by simp⟩
    · rintro x y - - ⟨a, ha, i, hx⟩ ⟨b, hb, j, hy⟩
      exact ⟨_, add_mem (𝔞.mul_mem_left (T ^ j) ha) (𝔞.mul_mem_left (T ^ i) hb), i + j, by rw [sum, add_sub_add_comm]; exact add_mem hx hy⟩
    · rintro y x - ⟨a, ha, i, hx⟩
      obtain ⟨b, j, hy⟩ := approx y k
      exact ⟨_, 𝔞.mul_mem_left b ha, j + i, by rw [map_mul, pow_add, mul_mul_mul_comm]; exact Ideal.mul_sub_mul_mem _ hy hx⟩
  have := sub_mem hj hn
  rw [sub_sub_sub_cancel_left, sub_eq_add_neg, ← neg_mul, ← map_neg, ← sum, Ideal.mul_unit_mem_iff_mem _ (isUnit_inv.pow _)] at this
  obtain ⟨l, hl⟩ := exists_of_algebraMap_mem this
  obtain ⟨a, ha, i, hi, eq⟩ := Submodule.mem_sup.1 (he k (l + j) n (Submodule.mem_sup.2 ⟨_, 𝔞.mul_mem_left (T ^ (l + c * k)) ha, _, hl, by ring⟩))
  rw [← up _ _ (e * k), ← eq, ← add_mul, map_add, add_mul (algebraMap R _ a), ← sub_sub] at hn
  exact ⟨a, ha, (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ (algebraMap_mem hi))).1 hn⟩

variable [Regular I T] [Fintype ι]

theorem IsOver.exists_sum (h : IsOver x) (f : ι → R) (m : x ∈ (Ideal.span (.range f)).map (algebraMap R _)) :
    ∃ y : ι → Bdry I T, (∀ i, IsOver (y i)) ∧ x = ∑ i, y i * algebraMap R _ (f i) := by
  choose c a ha hx using h.exists_approx m
  obtain ⟨r, hr⟩ := I.exists_pow_inf_eq_pow_smul (Ideal.span (.range f))
  let t (k) : Bdry I T := algebraMap R _ (a (r + k)) * inv I T ^ (c * (r + k))
  have step (k) : ∃ b : ι → R, (∀ i, b i ∈ I ^ k) ∧ algebraMap R _ (∑ i, b i * f i) * inv I T ^ (c * k + c * (r + 1)) = t (k + 1) - t k := by
    have e : algebraMap R _ (a (r + (k + 1)) - T ^ c * a (r + k)) * inv I T ^ (c * k + c * (r + 1)) = t (k + 1) - t k := by
      simp only [t, map_sub, map_mul, map_pow]
      linear_combination -(algebraMap R _ (a (r + k)) * inv I T ^ (c * (r + k))) * pow_mul_inv_pow (I := I) (T := T) c
    have : x - t k - (x - t (k + 1)) ∈ _ := sub_mem (hx (r + k)) (Ideal.pow_le_pow_right (r + k).le_succ (hx _))
    rw [sub_sub_sub_cancel_left, ← e, term_mem_iff, ← Ideal.mul_top (I ^ _)] at this
    obtain ⟨b, hb, eq⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ f _).1 (((hr _ (r.le_add_right k)).trans_le
      (smul_mono_right _ inf_le_right)) (Submodule.mem_inf.2 ⟨this, sub_mem (ha _) (Ideal.mul_mem_left _ _ (ha _))⟩))
    exact ⟨b, by simpa using hb, by rw [← e, ← eq, Finsupp.sum_fintype _ _ (by simp)]; rfl⟩
  choose b hb e using step
  choose y hy using fun i => exists_hasExp (T := T) c (c * (r + 1)) (hb · i)
  obtain ⟨z, hz⟩ := Ideal.mem_span_range_iff_exists_fun.1 (ha r)
  refine ⟨fun i => algebraMap R _ (z i) * inv I T ^ (c * r) + y i,
    fun i => ((isOver_algebraMap _).mul (over_inv_pow (c := 0) _).isOver).add ⟨_, _, _, hy i⟩, (IsHausdorff.eq_iff_smodEq (I := ideal I T)).2 fun k => ?_⟩
  rw [smul_eq_mul, Ideal.mul_top, SModEq.sub_mem]
  have : x - t k ∈ _ := Ideal.pow_le_pow_right (k.le_add_left r) (hx _)
  convert sub_mem this (sum_mem (t := univ) fun i _ => Ideal.mul_mem_right (algebraMap R _ (f i)) _ ((hy i).sub_mem k)) using 1
  rw [sub_sub, eq_sum_range_sub t k]
  simp only [← e, map_sum, sum_mul]
  rw [sum_comm]
  simp only [t, add_zero, ← hz, map_sum, map_mul, sum_mul, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib, mul_right_comm _ (algebraMap R _ (f _))]
  ring

end ArtinSoluble.L.Bdry
