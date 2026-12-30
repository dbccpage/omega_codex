import Gln.AnabelianGeometry.Foundations.EtaleCohomology.ArtinSchreierTwist.TraceDualBasis
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear.PeriodicOrbitPlancherel
open Finset Function FunctionFieldLanglands
theorem per {α : Type} {φ : α → α} (hφ : Injective φ) {Z : Finset α} (hZ : ∀ z ∈ Z, φ z ∈ Z) {z : α} (hz : z ∈ Z) : 0 < minimalPeriod φ z := by
  obtain ⟨a, b, h, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun i : ℕ => φ^[i] z) (fun i => Set.MapsTo.iterate (s := (Z : Set α)) hZ i hz) Z.finite_toSet
  exact IsPeriodicPt.minimalPeriod_pos (Nat.sub_pos_of_lt h) (iterate_cancel hφ e.symm)
theorem orb {α M : Type} [AddCommMonoid M] {φ : α → α} (hφ : Injective φ) (Z : Finset α) (hZ : ∀ z ∈ Z, φ z ∈ Z) :
    ∃ T ⊆ Z, ∀ g : α → M, (∀ z, g (φ z) = g z) → ∑ z ∈ Z, g z = ∑ z ∈ T, minimalPeriod φ z • g z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨∅, by simp⟩
  have p := per hφ hZ hz
  let O := (range (minimalPeriod φ z)).image fun i => φ^[i] z
  have o : ∀ i, φ^[i] z ∈ O := fun i => mem_image.2 ⟨_, mem_range.2 (Nat.mod_lt i p), iterate_mod_minimalPeriod_eq⟩
  have s : O ⊆ Z := image_subset_iff.2 fun i _ => Set.MapsTo.iterate (s := (Z : Set α)) hZ i hz
  obtain ⟨T, t1, t2⟩ := ih (Z \ O) (sdiff_ssubset s ⟨z, o 0⟩) fun y hy => mem_sdiff.2 ⟨hZ y (mem_sdiff.1 hy).1, fun c => (mem_sdiff.1 hy).2 (by
    obtain ⟨i, -, e⟩ := mem_image.1 c
    have : y = φ^[i + (minimalPeriod φ z - 1)] z := hφ (by
      rw [← e, ← iterate_succ_apply' φ, ← iterate_add_minimalPeriod_eq (n := i)]; congr 1; omega)
    exact this ▸ o _)⟩
  have n : z ∉ T := fun c => (mem_sdiff.1 (t1 c)).2 (o 0)
  refine ⟨insert z T, insert_subset hz (t1.trans sdiff_subset), fun g hg => ?_⟩
  have : ∀ i, g (φ^[i] z) = g z := fun i => by
    induction i with
    | zero => rfl
    | succ i h => rw [iterate_succ_apply', hg, h]
  rw [sum_insert n, ← t2 g hg, ← sum_sdiff s, add_comm, sum_image (by rw [coe_range]; exact iterate_injOn_Iio_minimalPeriod)]
  simp [this]
variable {l : ℕ} [Fact l.Prime]
theorem exists_multiset_powerSum_scaled_roots (io : LadicAlgebraicClosure₂ l →+* ℂ) (q : ℕ) {e : ℕ} (he : 0 < e) (B : Multiset (LadicAlgebraicClosure₂ l)) (hB : ∀ x ∈ B, ‖io x‖ = 1) :
    ∃ X : Multiset (LadicAlgebraicClosure₂ l), (∀ x ∈ X, ‖io x‖ = q) ∧ ∀ n, psm X n = q ^ n * e • if e ∣ n then psm B (n / e) else 0 := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, by simp [psm]⟩
  | cons x B ih =>
  obtain ⟨X, x1, x2⟩ := ih fun y hy => hB y (Multiset.mem_cons_of_mem hy)
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (LadicAlgebraicClosure₂ l) e
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x he
  have k : ∀ w, ‖io (w ^ e)‖ = 1 → ‖io w‖ = 1 := fun w h => by
    rwa [map_pow, norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) he.ne'] at h
  refine ⟨(range e).1.map (fun i => q * y * ζ ^ i) + X, fun w hw => ?_, fun n => ?_⟩
  · rcases Multiset.mem_add.1 hw with h | h
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
      simp [k y (hB _ (Multiset.mem_cons_self _ _)), k ζ (by simp [hζ.pow_eq_one])]
    · exact x1 w h
  · have : psm ((range e).1.map (fun i => q * y * ζ ^ i) + X) n = q ^ n * y ^ n * ∑ i ∈ range e, (ζ ^ n) ^ i + psm X n := by
      rw [psm, Multiset.map_add, Multiset.sum_add, Multiset.map_map, mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by simp only [comp]; ring
    rw [this, x2]
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      simp [pow_mul, hζ.pow_eq_one, psm, Nat.mul_div_cancel_left _ he]; ring
    · have := mul_geom_sum (ζ ^ n) e
      rw [← pow_mul, mul_comm n, pow_mul, hζ.pow_eq_one, one_pow, sub_self, mul_eq_zero, sub_eq_zero, hζ.pow_eq_one_iff_dvd] at this
      simp [this.resolve_left h]
theorem plancherel_addChar_sum_sq_le {k α : Type} [Field k] [Fintype k] (χ : AddChar k ℂ) (hχ : χ ≠ 1) (Z : Finset α) (a : α → ℂ) (y : α → k) (d : ℝ) (M : ℕ)
    (ha : ∀ z ∈ Z, ‖a z‖ ≤ d) (hM : ∀ z, (Z.filter fun w => y z = y w).card ≤ M) :
    ∑ t, ‖∑ z ∈ Z, a z * χ (t * y z)‖ ^ 2 ≤ Z.card * (M * (d * d * Fintype.card k)) := by
  have e : ((∑ t, ‖∑ z ∈ Z, a z * χ (t * y z)‖ ^ 2 : ℝ) : ℂ) = ∑ z ∈ Z, ∑ w ∈ Z with y z = y w, a z * starRingEnd ℂ (a w) * Fintype.card k := by
    push_cast
    simp only [← Complex.mul_conj', map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    have := AddChar.sum_mulShift (y z - y w) (AddChar.IsPrimitive.of_ne_one hχ)
    rw [sum_congr rfl (g := fun t => a z * starRingEnd ℂ (a w) * χ (t * (y z - y w))) fun t _ => by
      rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]; ring, ← mul_sum, this]
    simp [sub_eq_zero]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e, ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ fun z hz => (norm_sum_le _ _).trans ?_)
  have d0 := (norm_nonneg _).trans (ha z hz)
  refine (sum_le_card_nsmul _ _ (d * d * Fintype.card k) fun w hw => ?_).trans ?_
  · have := ha z hz
    have := ha w (mem_filter.1 hw).1
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_natCast]
    gcongr
  · rw [nsmul_eq_mul]
    have := hM z
    gcongr
variable {ka kb : Type} [Field ka] [Finite ka] [Field kb] [Algebra ka kb]
variable (ka kb) in
def fr : kb →ₐ[ka] kb := let _ := Fintype.ofFinite ka; FiniteField.frobeniusAlgHom ka kb
theorem frobenius_pow_apply_eq_pow_natCard (n : ℕ) (x : kb) : (fr ka kb ^ n) x = x ^ Nat.card ka ^ n := by
  let _ := Fintype.ofFinite ka; rw [AlgHom.coe_pow, fr, FiniteField.coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]
theorem fr_ap (x : kb) : fr ka kb x = x ^ Nat.card ka := by simpa using frobenius_pow_apply_eq_pow_natCard (ka := ka) 1 x
open Polynomial in
theorem lev [IsAlgClosed kb] (ψ : AddChar kb (LadicAlgebraicClosure₂ l)) (hψ : ∃ c : ka, ψ (algebraMap ka kb c) ≠ 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (k : IntermediateField ka kb) (_ : Fintype k) (χ : AddChar k (LadicAlgebraicClosure₂ l)), (∀ t, t ∈ k ↔ t ^ Nat.card ka ^ n = t) ∧ Fintype.card k = Nat.card ka ^ n ∧ χ ≠ 1 ∧
      ∀ t : k, χ t = ψ (∑ i ∈ range n, (t : kb) ^ Nat.card ka ^ i) := by
  let k := (AlgHom.equalizer (fr ka kb ^ n) (AlgHom.id _ _)).toIntermediateField fun x hx => by
    rw [AlgHom.mem_equalizer] at *; rw [map_inv₀, map_inv₀, hx]
  have m : ∀ t, t ∈ k ↔ t ^ Nat.card ka ^ n = t := fun t => by rw [← frobenius_pow_apply_eq_pow_natCard]; rfl
  have q1 : 1 < Nat.card ka := Finite.one_lt_card
  have h : 1 < Nat.card ka ^ n := Nat.one_lt_pow (by omega) q1
  obtain ⟨p, hp⟩ := CharP.exists ka
  have c : Nat.card k = Nat.card ka ^ n := by
    have := Fintype.ofFinite ka
    have d : p ∣ Nat.card ka ^ n := ((CharP.cast_eq_zero_iff ka p _).1 (by rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero ka)).trans (dvd_pow_self _ (by omega))
    have := card_rootSet_eq_natDegree (K := kb) (galois_poly_separable (K := ka) p _ d) (IsAlgClosed.splits _)
    rw [FiniteField.X_pow_card_sub_X_natDegree_eq ka h, ← Nat.card_eq_fintype_card] at this
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)) this
    rw [m, mem_rootSet_of_ne (FiniteField.X_pow_card_sub_X_ne_zero ka h)]; simp [sub_eq_zero]
  have : Finite k := Nat.finite_of_card_ne_zero (by omega)
  have r : Module.finrank ka k = n := Nat.pow_right_injective q1 ((Module.natCard_eq_pow_finrank (K := ka)).symm.trans c)
  refine ⟨k, Fintype.ofFinite k, ψ.compAddMonoidHom ((algebraMap ka kb).toAddMonoidHom.comp (Algebra.trace ka k).toAddMonoidHom), m, (@Nat.card_eq_fintype_card _ (Fintype.ofFinite k)).symm.trans c, fun e => ?_, fun t => ?_⟩
  · obtain ⟨c, hc⟩ := hψ
    obtain ⟨t, rfl⟩ := Algebra.trace_surjective ka k c
    exact hc (DFunLike.congr_fun e t)
  · show ψ (algebraMap ka kb (Algebra.trace ka k t)) = _
    rw [IsScalarTower.algebraMap_apply ka k kb, FiniteField.algebraMap_trace_eq_sum_pow, r]
    simp
end PadicSections.G.PurityGeneralLinear.PeriodicOrbitPlancherel
