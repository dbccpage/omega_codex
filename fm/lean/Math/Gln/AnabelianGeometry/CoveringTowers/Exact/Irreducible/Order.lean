import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Local

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility

open Filter

variable {p : ℕ} [hp : Fact p.Prime]

section Binomial

variable {R : Type*} [Ring R] {t : R} {h : ℕ}

theorem exists_one_add_pow_prime_pow (t : R) (h : ℕ) : ∃ r, (1 + t) ^ p ^ h = 1 + (t ^ p ^ h + t * p * r) := by
  obtain ⟨r, hr⟩ := (Commute.one_left t).exists_add_pow_prime_pow_eq hp.out h
  exact ⟨r, by rw [hr, one_pow, mul_one, Nat.cast_comm, add_assoc]⟩

theorem pow_dvd_prime (ht : (1 + t) ^ p ^ h - 1 ∣ p) {j : ℕ} (hj : j ≤ p ^ h) : t ^ j ∣ p := by
  obtain ⟨r, hr⟩ := exists_one_add_pow_prime_pow (p := p) t h
  rw [hr, add_sub_cancel_left] at ht
  induction j with
  | zero => simp
  | succ j ih =>
    exact (dvd_add (pow_dvd_pow t hj) (pow_succ' t j ▸ (mul_dvd_mul_left t (ih (by omega))).mul_right r)).trans ht

theorem exists_one_add_pow {k : ℕ} {a : R} (ha : t ∣ a - 1) (m : ℕ) :
    ∃ r, (1 + t ^ (k + 1) * a) ^ m = 1 + t ^ (k + 1) * r ∧ t ∣ r - m := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, hr, hm⟩ := ih
    refine ⟨r + a + a * t ^ (k + 1) * r, by rw [pow_succ' _ m, hr]; noncomm_ring, ?_⟩
    convert dvd_add (dvd_add hm ha) ((dvd_add (ha.mul_right (t ^ (k + 1)))
      (dvd_pow_self t k.succ_ne_zero)).mul_right r) using 1
    push_cast
    noncomm_ring

theorem sub_one_dvd_prime {A : Type*} [Ring A] [Algebra (PadicAlgCl p) A] (f : R →+* A)
    (hf : Function.Injective f) {ζ : PadicAlgCl p} (hζ : IsPrimitiveRoot ζ (p ^ (h + 1)))
    (ht : f (1 + t) = algebraMap _ A ζ) : (1 + t) ^ p ^ h - 1 ∣ p := by
  have sum := congrArg (algebraMap _ A)
    ((hζ.pow (pow_pos hp.out.pos _) (pow_succ p h)).geom_sum_eq_zero hp.out.one_lt)
  have zero : ∑ i ∈ Finset.range p, ((1 + t) ^ p ^ h) ^ i = 0 :=
    hf (by simpa only [map_sum, map_pow, ht, map_zero] using sum)
  simpa [zero] using Finset.dvd_sum (s := Finset.range p) fun i _ => sub_one_dvd_pow_sub_one ((1 + t) ^ p ^ h) i

end Binomial

variable {H A : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [IsProP p H]
  [Ring A] [Algebra ℤ_[p] A] {V : H →* A} (hV : IsOpen (V.ker : Set H))

variable (p) in
theorem exists_eval_eq_pow_smul : ∃ N > 0, ∀ q, ∀ a ∈ Iwasawa.augmentationIdeal p H ^ (N * q),
    ∃ b, Iwasawa.eval p V hV a = p ^ q • Iwasawa.eval p V hV b := by
  let U : OpenNormalSubgroup H := ⟨⟨V.ker, hV⟩, V.normal_ker⟩
  obtain ⟨N, hN, pos⟩ := ((Iwasawa.eventually_ideal_pow_subset (J := Iwasawa.augmentationIdeal p H)
    Ideal.IsPrime.ne_top' ((Iwasawa.isOpen_openIdeal (p := p) U 1).mem_nhds (zero_mem _))).and
      (eventually_gt_atTop 0)).exists
  refine ⟨N, pos, fun q => ?_⟩
  induction q with
  | zero => exact fun a _ => ⟨a, by simp⟩
  | succ q ih =>
    intro a ha
    rw [Nat.mul_succ, Ideal.IsTwoSided.pow_add] at ha
    refine Submodule.mul_induction_on ha (fun a ha a' ha' => ?_) fun _ _ ⟨b, hb⟩ ⟨b', hb'⟩ =>
      ⟨b + b', by rw [map_add, map_add, hb, hb', smul_add]⟩
    obtain ⟨b, hb⟩ := ih a ha
    obtain ⟨b', hb'⟩ := Iwasawa.exists_proj_eq_smul (Iwasawa.mem_openIdeal.1 (hN ha'))
    have := Iwasawa.eval_eq_lift_proj V hV U le_rfl a'
    rw [hb', ← Iwasawa.eval_eq_lift_proj V hV, map_smul, pow_one, Nat.cast_smul_eq_nsmul] at this
    exact ⟨b * b', by rw [map_mul, map_mul, hb, this, smul_mul_smul_comm, pow_succ]⟩

variable [Algebra (PadicAlgCl p) A] [IsScalarTower ℤ_[p] (PadicAlgCl p) A]

include hV

variable (p) in
theorem exists_order : ∃ N : ℕ, ∀ (O : Subalgebra ℤ_[p] (PadicAlgCl p)) (τ : O), O.toSubmodule.FG →
    τ ^ N ∣ p → ∃ R : Subalgebra ℤ_[p] A, R.toSubmodule.FG ∧ (∀ c ∈ O, algebraMap _ A c ∈ R) ∧
      ∀ u, ∃ r ∈ R, V u = 1 + τ.1 • r := by
  obtain ⟨N, pos, hN⟩ := exists_eval_eq_pow_smul p hV
  refine ⟨N, fun O τ hO ⟨e, he⟩ => ?_⟩
  replace he : (p : PadicAlgCl p) = τ.1 ^ N * e := by simpa using congrArg Subtype.val he
  have hτ : τ.1 ≠ 0 := fun h => by simp [h, pos.ne', hp.out.ne_zero] at he
  let S : Submonoid A :=
    { carrier := {x | ∃ k, ∃ c ∈ O, ∃ a ∈ Iwasawa.augmentationIdeal p H ^ k,
        x = (c / τ.1 ^ k) • Iwasawa.eval p V hV a}
      one_mem' := ⟨0, 1, one_mem _, 1, by simp [Submodule.pow_zero]⟩
      mul_mem' := by
        rintro _ _ ⟨k, c, hc, a, ha, rfl⟩ ⟨k', c', hc', a', ha', rfl⟩
        refine ⟨k + k', _, mul_mem hc hc', a * a', ?_, ?_⟩
        · rw [Ideal.IsTwoSided.pow_add]
          exact Ideal.mul_mem_mul ha ha'
        · rw [map_mul, smul_mul_smul_comm, pow_add, div_mul_div_comm] }
  refine ⟨Algebra.adjoin ℤ_[p] S, ?_, fun c hc => Algebra.subset_adjoin
    ⟨0, c, hc, 1, by simp [Submodule.pow_zero, Algebra.algebraMap_eq_smul_one]⟩, fun u =>
    ⟨_, Algebra.subset_adjoin ⟨1, 1, one_mem _, _, (Submodule.pow_one _).ge (Iwasawa.of_sub_one_mem u), rfl⟩,
      by simp [hτ]⟩⟩
  have := V.ker.quotient_finite_of_isOpen hV
  let f := (Algebra.lsmul (A := PadicAlgCl p) ℤ_[p] ℤ_[p] A).toLinearMap ∘ₗ LinearMap.mulRight ℤ_[p] (τ.1 ^ N)⁻¹
  let l := (MonoidAlgebra.lift ℤ_[p] A (H ⧸ V.ker) (QuotientGroup.lift V.ker V le_rfl)).toLinearMap
  refine (hO.map₂ f (Submodule.fg_range l)).of_le ?_
  rw [Algebra.adjoin_eq_span, S.closure_eq, Submodule.span_le]
  rintro _ ⟨k, c, hc, a, ha, rfl⟩
  obtain ⟨b, hb⟩ := hN (k / N) a (Ideal.pow_le_pow_right (Nat.mul_div_le k N) ha)
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.lt_mul_div_succ k pos).le
  have : c / τ.1 ^ k * p ^ (k / N) = c * τ.1 ^ j * e.1 ^ (k / N) * (τ.1 ^ N)⁻¹ := by
    have := congrArg (τ.1 ^ ·) hj
    rw [he]
    field_simp
    linear_combination c * e.1 ^ (k / N) * this
  rw [hb, ← Nat.cast_smul_eq_nsmul (PadicAlgCl p), smul_smul, Nat.cast_pow, this]
  exact Submodule.apply_mem_map₂ f (O.mul_mem (mul_mem hc (pow_mem τ.2 j)) (pow_mem e.2 _))
    (LinearMap.mem_range_self l _)

variable (p) in
theorem eventually_exists_order : ∀ᶠ h in atTop, ∀ ζ : PadicAlgCl p, IsPrimitiveRoot ζ (p ^ (h + 1)) →
    ∃ (R : Subalgebra ℤ_[p] A) (t : R), R.toSubmodule.FG ∧ t.1 = algebraMap _ A (ζ - 1) ∧
      ∀ u, ∃ r : R, V u = (1 + t ^ 2 * r : R) := by
  obtain ⟨N, hN⟩ := exists_order p hV
  filter_upwards [eventually_ge_atTop (2 * N)] with h hh ζ hζ
  let O := Algebra.adjoin ℤ_[p] {ζ}
  let t : O := ⟨ζ - 1, sub_mem (Algebra.self_mem_adjoin_singleton _ ζ) (one_mem _)⟩
  obtain ⟨R, hR, hO, hr⟩ := hN O (t ^ 2) (hζ.isIntegral (pow_pos hp.out.pos _)).tower_top.fg_adjoin_singleton
    (pow_mul t 2 N ▸ pow_dvd_prime (sub_one_dvd_prime O.val.toRingHom Subtype.val_injective hζ (by simp [t]))
      (hh.trans (Nat.lt_pow_self hp.out.one_lt).le))
  refine ⟨R, ⟨_, hO _ t.2⟩, hR, rfl, fun u => ?_⟩
  obtain ⟨r, hr, e⟩ := hr u
  exact ⟨⟨r, hr⟩, by simpa [Algebra.smul_def] using e⟩

end MainClauses.AnabelianReciprocity.Tower.Exact.Irreducibility
