import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Image

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G} {M : Model Φ}

local notation "Λ" => Iwasawa p (Layer (Extension.kernel Φ))
local notation "𝔞" => Iwasawa.augmentationIdeal p (Layer (Extension.kernel Φ))
local notation "ι" => Iwasawa.map p (ContinuousMonoidHom.inv (Layer (Extension.kernel Φ)))

namespace Transvections

theorem det_one_add {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {N : Module.End L V} (h : IsNilpotent N) : (1 + N).det = 1 := by
  simpa [h.neg.charpoly_eq_X_pow_finrank] using (LinearMap.eval_charpoly (-N) 1).symm

theorem det_transvection {T : Type} [CommGroup T] [TopologicalSpace T] (K : Crowell p T)
    (l : Module.Dual (Iwasawa p T) K.module) (x : K.module) :
    K.det (LinearMap.transvection l x) = 1 + l x := by
  have := K.isFree
  apply IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  rw [K.algebraMap_det, LinearMap.transvection.baseChange, LinearMap.transvection.det]
  simp [Algebra.algebraMap_eq_smul_one, add_smul]

theorem exists_transvection_pow {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (l : Module.Dual R V) (x : V) (n : ℕ) :
    ∃ c : R, ∀ v, (LinearMap.transvection l x ^ n) v = v + ((n + l x * c) * l v) • x := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + n + l x * c, fun v => ?_⟩
    rw [pow_succ', Module.End.mul_apply, hc, LinearMap.transvection.apply, map_add, map_smul, smul_eq_mul]
    push_cast
    module

variable (B : M.Pairing ρ)

theorem map_form (v w : M.complex.module) : ι (B.form v w) = -B.form w v := by
  rw [B.skew v w, neg_neg]

noncomputable def pairWith (x : M.complex.module) : Module.Dual Λ M.complex.module where
  toFun v := B.form v x
  map_add' v w := by simp
  map_smul' a v := B.smul_left a v x

@[simp]
theorem pairWith_apply (x v : M.complex.module) : pairWith B x v = B.form v x := rfl

theorem exists_special (x : M.complex.module) {b : Λ} (hb : b - ι b = b * ι b * B.form x x) :
    ∃ (u : Module.End Λ M.complex.module) (c : Λ), (∀ v w, B.form (u v) (u w) = B.form v w) ∧
      M.complex.det u = 1 ∧ ∀ v, u v = v - (ι b * B.form x x) • v +
        (b * ((M.complex.rank - 2 : ℕ) + B.form x x * c) * B.form v x) • x := by
  set R := LinearMap.transvection (b • pairWith B x) x with hR
  have hd : (1 - ι b * B.form x x) * (1 + b * B.form x x) = 1 := by linear_combination B.form x x * hb
  have hunitary (n : ℕ) (v w) : B.form ((R ^ n) v) ((R ^ n) w) = B.form v w := by
    induction n generalizing v w with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      simp only [hR, LinearMap.transvection.apply, LinearMap.smul_apply, pairWith_apply, smul_eq_mul, map_add,
        AddMonoidHom.add_apply, B.smul_left, Hermitian.smul_right, map_mul, map_form]
      linear_combination B.form v x * B.form x w * hb
  obtain ⟨c, hc⟩ := exists_transvection_pow (b • pairWith B x) x (M.complex.rank - 2)
  refine ⟨(1 - ι b * B.form x x) • R ^ (M.complex.rank - 2),
    b * c - ι b * ((M.complex.rank - 2 : ℕ) + b * B.form x x * c), fun v w => ?_, ?_, fun v => ?_⟩
  · simp only [LinearMap.smul_apply, B.smul_left, Hermitian.smul_right, hunitary, map_sub, map_one, map_mul, map_form,
      Hermitian.inv_inv]
    linear_combination B.form v w * hd
  · rw [M.complex.det_smul, map_pow, det_transvection, LinearMap.smul_apply, pairWith_apply, smul_eq_mul,
      ← mul_pow, hd, one_pow]
  · rw [LinearMap.smul_apply, hc]
    simp only [LinearMap.smul_apply, pairWith_apply, smul_eq_mul]
    module

theorem exists_parameter {t c : Λ} (ht : ι t = t) (hc : ι c = -c) (hp : (p : Λ) ∣ c) :
    ∃ b : Λ, b - ι b = b * ι b * c ∧ b = t * (2 + b * c) := by
  obtain ⟨b, hb⟩ := (IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (t * c)
    (Ideal.mem_of_dvd _ (hp.mul_left t) (Iwasawa.p_mem_maximalIdeal p _))).exists_left_inv
  have hb' := congrArg ι hb
  simp only [map_mul, map_sub, map_one, ht, hc] at hb'
  refine ⟨2 * t * b, ?_, by linear_combination 2 * t * hb⟩
  simp only [map_mul, map_ofNat, ht]
  linear_combination 2 * t * ι b * hb - 2 * t * b * hb'

end Transvections

open Transvections

theorem exists_unipotent (h : Setting ρ Φ) (B : M.Pairing ρ) (O : OpenSubgroup Φ.group) :
    ∃ j : ℕ, ∀ N ∈ 𝔞 ^ j • (⊤ : Submodule Λ (Module.End Λ M.complex.module)), IsNilpotent N →
      (∀ v w, B.form (v + N v) (w + N w) = B.form v w) →
      ∃ e ∈ O, ρ.hom (Φ.proj e) = 1 ∧ ∀ v, ∃ w : M.complex.module,
        M.action.rep e v = v + N v + p • w := by
  refine (imageStep h M B O).imp fun j hj N hN hn hu => hj (1 + N) (by rwa [add_sub_cancel_left]) hu ?_
  rw [LinearMap.baseChange_add, LinearMap.baseChange_one]
  exact det_one_add (hn.map (Module.End.baseChangeHom Λ (FractionRing Λ) M.complex.module))

theorem exists_transvection (h : Setting ρ Φ) (B : M.Pairing ρ) (O : OpenSubgroup Φ.group) :
    ∃ j : ℕ, ∀ a ∈ 𝔞 ^ j, (p : Λ) ∣ ι a - a → ∀ x, (p : Λ) ∣ B.form x x →
      ∃ e ∈ O, ρ.hom (Φ.proj e) = 1 ∧ ∀ v, ∃ w : M.complex.module,
        M.action.rep e v = v + (a * B.form v x) • x + p • w := by
  refine (imageStep h M B O).imp fun j hj a ha ⟨a', ha'⟩ x ⟨d, hd⟩ => ?_
  obtain ⟨m, k, hk⟩ : IsCoprime (p : ℤ) (4 * (M.complex.rank - 2) : ℕ) := by
    have := h.genus
    have := h.prime
    have := M.rank_eq
    exact Nat.isCoprime_iff_coprime.2 (.mul_right (Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out)
      (Nat.coprime_of_lt_prime (by omega) (by omega) Fact.out))
  obtain ⟨b, hb, hbt⟩ := exists_parameter (t := (k : Λ) * (a + ι a))
    (by rw [map_mul, map_intCast, map_add, Hermitian.inv_inv, add_comm]) (map_form B x x) ⟨d, hd⟩
  have hbj : b ∈ 𝔞 ^ j := hbt ▸ Ideal.mul_mem_right _ _
    (Ideal.mul_mem_left _ _ (add_mem ha (Iwasawa.map_mem_augmentationIdeal_pow _ ha)))
  obtain ⟨u, c, hu, hdet, huv⟩ := exists_special B x hb
  generalize M.complex.rank - 2 = r at hk huv
  have hu₁ : u - 1 = b • (r + B.form x x * c) • (pairWith B x).smulRight x - ι b • B.form x x • 1 := by
    ext v
    simp only [LinearMap.sub_apply, huv, LinearMap.smul_apply, LinearMap.smulRight_apply, pairWith_apply,
      Module.End.one_apply]
    module
  obtain ⟨e, he, hρ, hev⟩ := hj u (hu₁ ▸ sub_mem (Submodule.smul_mem_smul hbj trivial)
    (Submodule.smul_mem_smul (Iwasawa.map_mem_augmentationIdeal_pow _ hbj) trivial)) hu
    (by rw [← M.complex.algebraMap_det, hdet, map_one])
  obtain ⟨z, hz⟩ : ∃ z, b * (r + B.form x x * c) = a + p * z := by
    have hk' := congrArg (Int.cast : ℤ → Λ) hk
    push_cast at hk'
    rw [hd] at hbt ⊢
    exact ⟨b * d * c + r * k * ((a + ι a) * b * d + 2 * a') - m * a,
      by linear_combination r * hbt + 2 * r * k * ha' + a * hk'⟩
  refine ⟨e, he, hρ, fun v => ?_⟩
  obtain ⟨w, hw⟩ := hev v
  refine ⟨w - (ι b * d) • v + (z * B.form v x) • x, ?_⟩
  rw [hw, huv, hz, hd]
  module

end MainClauses.AnabelianReciprocity.Tower.Exact.Image
