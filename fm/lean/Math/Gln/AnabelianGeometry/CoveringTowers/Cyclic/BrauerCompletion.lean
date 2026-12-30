import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerDefs

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing

theorem isDomain_of_isHausdorff {V : Type} [CommRing V] [IsLocalRing V] {π : V}
    (h : IsHausdorff (maximalIdeal V) V) (hm : maximalIdeal V = Ideal.span {π})
    (hπ : IsSMulRegular V π) : IsDomain V := by
  have : NoZeroDivisors V := ⟨fun {a b} hab => or_iff_not_imp_right.2 fun hb => by
    have hd : ∀ k : ℕ, π ^ k ∣ a := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        obtain ⟨c, rfl⟩ := ih
        have hc : c * b = 0 := hπ.pow k (by simpa [mul_assoc] using hab)
        rw [pow_succ]
        refine mul_dvd_mul_left _ (Ideal.mem_span_singleton.1 ?_)
        rw [← hm]
        exact fun hu : IsUnit c => hb (hu.mul_right_eq_zero.1 hc)
    exact h.haus a fun k => by
      simpa [SModEq.zero, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hd k⟩
  exact NoZeroDivisors.to_isDomain V

theorem exists_complete_of_local {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsLocalRing A] {π : A} (hπ : π ≠ 0) (hm : maximalIdeal A = Ideal.span {π}) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V) (i : A →+* V),
      Function.Injective i ∧ IsLocalHom i ∧ maximalIdeal V = Ideal.span {i π} ∧
        IsAdicComplete (maximalIdeal V) V ∧ ∀ v, ∃ a, v - i a ∈ maximalIdeal V := by
  have h : maximalIdeal (AdicCompletion (maximalIdeal A) A) = Ideal.span {algebraMap A _ π} := by
    rw [AdicCompletion.maximalIdeal_eq_map, ← Set.image_singleton, ← Ideal.map_span, ← hm]
  refine ⟨AdicCompletion (maximalIdeal A) A, inferInstance,
    isDomain_of_isHausdorff inferInstance h (IsSMulRegular.of_flat (.of_ne_zero hπ)), inferInstance,
    algebraMap A _, AdicCompletion.of_injective (maximalIdeal A) A, inferInstance, h, inferInstance,
    fun v => ?_⟩
  obtain ⟨a, ha⟩ := (AdicCompletion.residueField_map_bijective A).2 (residue _ v)
  obtain ⟨a, rfl⟩ := residue_surjective a
  exact ⟨a, by rw [← residue_eq_zero_iff, map_sub, ← ha, ResidueField.map_residue, sub_self]⟩

theorem exists_isCompletion {S R : Type} [CommRing S] [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {φ : S →+* R} (hφ : Function.Surjective φ) {t : S} (ht : Prime (φ t)) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsLocalRing V) (_ : Algebra S V),
      IsCompletion V t ∧ RingHom.ker (algebraMap S V) = RingHom.ker φ ∧
        ∀ s, algebraMap S V s ∈ maximalIdeal V ↔ φ t ∣ φ s := by
  obtain ⟨q, hq⟩ : ∃ q, q = Ideal.span {φ t} := ⟨_, rfl⟩
  have : q.IsPrime := hq ▸ (Ideal.span_singleton_prime ht.ne_zero).2 ht
  have hj := IsLocalization.injective (Localization.AtPrime q) q.primeCompl_le_nonZeroDivisors
  have h₀ := (map_ne_zero_iff _ hj).2 ht.ne_zero
  obtain ⟨V, _, _, _, i, hi, _, hm, hc, hd⟩ := exists_complete_of_local h₀ (by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Set.image_singleton, ← Ideal.map_span, ← hq])
  let _ := (i.comp ((algebraMap R _).comp φ)).toAlgebra
  have he : ∀ s, algebraMap S V s = i (algebraMap R _ (φ s)) := fun _ => rfl
  have hv : ∀ v, algebraMap S V t ∣ v ↔ v ∈ maximalIdeal V := fun v => by
    rw [hm, Ideal.mem_span_singleton, he]
  have hs : ∀ s, algebraMap S V s ∈ maximalIdeal V ↔ φ t ∣ φ s := fun s => by
    rw [he, mem_maximalIdeal, map_mem_nonunits_iff, ← mem_maximalIdeal,
      IsLocalization.AtPrime.to_map_mem_maximal_iff _ q, hq, Ideal.mem_span_singleton]
  refine ⟨V, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨(map_ne_zero_iff _ hi).2 h₀, hm, hc, fun s h => ?_, fun v => ?_⟩, ?_, hs⟩
  · obtain ⟨c, hc⟩ := (hs s).1 ((hv _).1 h)
    obtain ⟨c, rfl⟩ := hφ c
    exact ⟨c, by simp only [he, hc, map_mul]⟩
  · obtain ⟨x, hx⟩ := hd v
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj q.primeCompl x
    obtain ⟨a, rfl⟩ := hφ a
    obtain ⟨c, hc⟩ := hφ b
    refine ⟨a, c, ?_, (hv _).2 ?_⟩
    · rw [he, hc]
      exact (IsLocalization.map_units _ b).map i
    · dsimp only at h
      rw [he, he, hc, ← h, map_mul, mul_comm _ v, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hx
  · ext s
    simp only [RingHom.mem_ker, he, map_eq_zero_iff _ hi, map_eq_zero_iff _ hj]

theorem isPrecomplete_of_le {S : Type} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
    [IsAdicComplete (maximalIdeal S) S] {I : Ideal S} (h : I ≤ maximalIdeal S) :
    IsPrecomplete I S := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := maximalIdeal S) f fun hmn =>
    (hf hmn).mono (Submodule.smul_mono_left (Ideal.pow_right_mono h _))
  refine ⟨L, fun n => ?_⟩
  change (I ^ n • ⊤ : Submodule S S).mkQ (f n) = (I ^ n • ⊤ : Submodule S S).mkQ L
  refine (IsHausdorff.eq_iff_smodEq (I := maximalIdeal S)).2 fun k => ?_
  rw [show (I ^ n • ⊤ : Submodule S S).mkQ (f n) = (I ^ n • ⊤ : Submodule S S).mkQ (f (n + k)) from
    hf (Nat.le_add_right n k)]
  refine ((hL (n + k)).map _).mono ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono (Ideal.pow_le_pow_right (Nat.le_add_left k n)) le_top

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
