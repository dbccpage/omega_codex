import Mathlib
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open IsLocalRing Polynomial

section
variable {R T : Type} [CommRing R] [IsLocalRing R] [CommRing T] [Algebra R T]

theorem artinian_quot [Module.Finite R T] :
    IsArtinianRing (T ⧸ (maximalIdeal R).map (algebraMap R T)) := by
  have : Module.Finite R (T ⧸ (maximalIdeal R).map (algebraMap R T)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) (T ⧸ (maximalIdeal R).map (algebraMap R T)) :=
    Module.Finite.of_restrictScalars_finite R _ _
  let _ : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
  exact IsArtinianRing.of_finite (R ⧸ maximalIdeal R) _

end

section
variable {T : Type} [CommRing T] [IsDomain T] (I : Ideal T) [HenselianRing T I]

theorem idem_triv (e : T ⧸ I) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨a0, rfl⟩ := Ideal.Quotient.mk_surjective e
  have hm : (X ^ 2 - X : T[X]).Monic := by
    have : (X ^ 2 - X : T[X]) = X ^ 2 + (-X) := sub_eq_add_neg _ _
    rw [this]
    exact Polynomial.monic_X_pow_add (by rw [degree_neg, degree_X]; norm_num)
  have h1 : (X ^ 2 - X : T[X]).eval a0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simp only [eval_sub, eval_pow, eval_X, map_sub, map_pow]
    rw [sq, he.eq, sub_self]
  have h2 : IsUnit (Ideal.Quotient.mk I ((X ^ 2 - X : T[X]).derivative.eval a0)) := by
    have hdv : (X ^ 2 - X : T[X]).derivative.eval a0 = 2 * a0 - 1 := by
      simp
      exact .inl one_add_one_eq_two
    have : (Ideal.Quotient.mk I ((X ^ 2 - X : T[X]).derivative.eval a0)) *
        (Ideal.Quotient.mk I ((X ^ 2 - X : T[X]).derivative.eval a0)) = 1 := by
      rw [hdv, map_sub, map_mul, map_one, map_ofNat]
      have h := he.eq
      linear_combination (4 : T ⧸ I) * h
    exact ⟨⟨_, _, this, this⟩, rfl⟩
  obtain ⟨a, ha, hd⟩ := HenselianRing.is_henselian _ hm a0 h1 h2
  have ha' : a * a = a := by
    have := ha.eq_zero
    simp only [eval_sub, eval_pow, eval_X] at this
    rw [← sq]; exact sub_eq_zero.1 this
  have hq : Ideal.Quotient.mk I a0 = Ideal.Quotient.mk I a := by
    rw [Ideal.Quotient.eq]; rw [← neg_sub]; exact I.neg_mem hd
  rcases (IsIdempotentElem.iff_eq_zero_or_one).1 ha' with h | h
  · left; rw [hq, h, map_zero]
  · right; rw [hq, h, map_one]

theorem local_of [IsArtinianRing (T ⧸ I)] : IsLocalRing T := by
  have hjac := HenselianRing.jac (R := T) (I := I)
  have hne : I ≠ ⊤ := fun h => by
    have : (⊥ : Ideal T).jacobson = ⊤ := top_le_iff.1 (h ▸ hjac)
    rw [Ideal.jacobson_eq_top_iff] at this
    exact bot_ne_top this
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hne
  have hl : IsLocalRing (T ⧸ I) := by
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (T ⧸ I)
    refine IsLocalRing.of_unique_max_ideal ⟨M, hM, fun M' hM' => ?_⟩
    by_contra hne'
    obtain ⟨r, hr, hid, hq⟩ := IsArtinianRing.exists_not_mem_forall_mem_of_ne (p := M') (R := T ⧸ I)
    have hrM := hq M hM.isPrime (Ne.symm hne')
    rcases idem_triv I r hid with h | h
    · exact hr (h ▸ M'.zero_mem)
    · exact hM.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ hrM))
  have hlh := isLocalHom_of_le_jacobson_bot I hjac
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rcases hl.isUnit_or_isUnit_one_sub_self (Ideal.Quotient.mk I a) with h | h
  · exact .inl (isUnit_of_map_unit _ _ h)
  · exact .inr (isUnit_of_map_unit (Ideal.Quotient.mk I) _ (by rwa [map_sub, map_one]))

end

section
variable {T : Type} [CommRing T]

theorem smod_iff (N : Ideal T) (x y : T) (n : ℕ) :
    x ≡ y [SMOD (N ^ n • ⊤ : Submodule T T)] ↔ x - y ∈ N ^ n := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]

theorem adic_of_le {I J : Ideal T} [IsAdicComplete I T] (hIJ : I ≤ J) (k : ℕ) (hk : J ^ (k + 1) ≤ I) :
    IsAdicComplete J T := by
  have hpow : ∀ n, J ^ ((k + 1) * n) ≤ I ^ n := fun n => by
    rw [pow_mul]; exact Ideal.pow_right_mono hk n
  have hIJn : ∀ n, I ^ n ≤ J ^ n := fun n => Ideal.pow_right_mono hIJ n
  have hH : IsHausdorff J T := by
    rw [isHausdorff_iff]
    intro x hx
    apply IsHausdorff.haus' (I := I) x
    intro n
    rw [smod_iff]
    exact hpow n ((smod_iff J _ _ _).1 (hx _))
  have hP : IsPrecomplete J T := by
    rw [isPrecomplete_iff]
    intro f hf
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun n => f ((k + 1) * n)) (fun {m n} hmn => by
      rw [smod_iff]
      have := (smod_iff J _ _ _).1 (hf (Nat.mul_le_mul_left (k + 1) hmn))
      exact hpow m this)
    refine ⟨L, fun n => ?_⟩
    have h1 := (smod_iff J _ _ _).1 (hf (show n ≤ (k + 1) * n from Nat.le_mul_of_pos_left n (Nat.succ_pos k)))
    have h2 := hIJn n ((smod_iff I _ _ _).1 (hL n))
    rw [smod_iff]
    have : f n - L = (f n - f ((k + 1) * n)) + (f ((k + 1) * n) - L) := by ring
    rw [this]
    exact add_mem h1 h2
  exact { toIsHausdorff := hH, toIsPrecomplete := hP }

end

section
variable {R T : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing T] [IsDomain T] [Algebra R T]
  [Module.Finite R T]

theorem complete_noetherian_local_of_finite_domain₂ [hc : IsAdicComplete (maximalIdeal R) T] :
    ∃ _ : IsLocalRing T, IsNoetherianRing T ∧ IsAdicComplete (maximalIdeal T) T ∧
      (Finite (ResidueField R) → Finite (ResidueField T)) ∧
      (maximalIdeal R).map (algebraMap R T) ≤ maximalIdeal T := by
  set I := (maximalIdeal R).map (algebraMap R T) with hIdef
  have : IsAdicComplete I T := by rw [hIdef, IsAdicComplete.map_algebraMap_iff]; exact hc
  have : IsArtinianRing (T ⧸ I) := artinian_quot
  have hl : IsLocalRing T := local_of I
  have hjac := HenselianRing.jac (R := T) (I := I)
  have hIm : I ≤ maximalIdeal T := hjac.trans (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).le
  have : Nontrivial (T ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal T).ne_top hIm)
  have hlq : IsLocalRing (T ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hlh := isLocalHom_of_le_jacobson_bot I hjac
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := T ⧸ I)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
  have hmk : (maximalIdeal T) ^ k ≤ I := by
    have h1 : ((maximalIdeal T) ^ k).map (Ideal.Quotient.mk I) ≤ ⊥ := by
      rw [Ideal.map_pow]
      calc ((maximalIdeal T).map (Ideal.Quotient.mk I)) ^ k ≤ (maximalIdeal (T ⧸ I)) ^ k :=
            Ideal.pow_right_mono (map_maximalIdeal_le _) k
        _ = ⊥ := hk
    rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at h1
    exact h1
  have hmk' : (maximalIdeal T) ^ (k + 1) ≤ I := (Ideal.pow_le_pow_right (Nat.le_succ k)).trans hmk
  have hnoe : IsNoetherianRing T := isNoetherian_of_tower R inferInstance
  refine ⟨hl, hnoe, adic_of_le hIm k hmk', fun hf => ?_, hIm⟩
  have : Module.Finite R (T ⧸ I) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R _).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (R ⧸ maximalIdeal R) (T ⧸ I) := Module.Finite.of_restrictScalars_finite R _ _
  have : Finite (R ⧸ maximalIdeal R) := hf
  have : Finite (T ⧸ I) := Module.finite_of_finite (R ⧸ maximalIdeal R)
  exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hIm)

end

end ArtinGaloisProofs.DeformationModelRings
