import Gln.AnabelianGeometry.CoveringTowers.Exact.Image.Transvections
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Depth
import Gln.AnabelianGeometry.CoveringTowers.Exact.Pairing.Main

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Iwasawa
open Image.Hermitian (smul_right)
open Image.Transvections (map_form)

variable {p g : ℕ} [Fact p.Prime]

section Involution

variable {T : Type} [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T]

theorem map_inv_map_inv (a : Iwasawa p T) : map p (.inv T) (map p (.inv T) a) = a :=
  map_leftInverse (fun x => inv_inv x) a

theorem map_inv_of (x : T) : map p (.inv T) (of p x) = of p x⁻¹ := map_of ..

theorem dvd_map_inv_iff {a : Iwasawa p T} : (p : Iwasawa p T) ∣ map p (.inv T) a ↔ (p : Iwasawa p T) ∣ a :=
  ⟨fun h => by simpa only [map_natCast, map_inv_map_inv] using map_dvd (map p (.inv T)) h,
    fun h => by simpa only [map_natCast] using map_dvd (map p (.inv T)) h⟩

omit [IsTopologicalGroup T] in
theorem not_dvd_two (hp : p ≠ 2) : ¬(p : Iwasawa p T) ∣ 2 := fun h => by
  have := map_dvd PadicInt.toZMod (map_dvd (augmentation p T) h)
  simp only [map_natCast, map_ofNat, ZMod.natCast_self, zero_dvd_iff] at this
  exact Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]) this

omit [IsTopologicalGroup T] in
theorem not_dvd_of_sub_inv [IsFree p T] (hp : p ≠ 2) {x : T} (hx : ¬(p : Iwasawa p T) ∣ of p x - 1) :
    ¬(p : Iwasawa p T) ∣ of p x - of p x⁻¹ := fun h => by
  have e : of p x * of p x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have := ((prime_p p T).dvd_or_dvd (b := of p x + 1)
    (h.trans ⟨of p x, by linear_combination e⟩)).resolve_left hx
  exact not_dvd_two (T := T) hp <| by
    simpa [one_add_one_eq_two, map_ofNat] using
      map_dvd (algebraMap _ (Iwasawa p T)) (map_dvd (augmentation p T) this)

end Involution

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {Φ : Extension (SurfaceGroup p g) G}
  {M : Model Φ} (B : M.Pairing ρ)

local notation "Λ" => Iwasawa p (Layer Φ.kernel)

theorem exists_eq_smul_of_dvd_form {u} (h : ∀ v, (p : Λ) ∣ B.form v u) : ∃ w, u = p • w := by
  simp only [← Nat.cast_smul_eq_nsmul Λ]
  refine M.complex.exists_eq_smul_of_dvd fun l => ?_
  obtain ⟨w, hw, -⟩ := B.perfect l
  rw [← hw, B.skew, dvd_neg, dvd_map_inv_iff]
  exact h w

theorem exists_orthogonal (hp : p ≠ 2) : ∃ u v w, B.form u u = 0 ∧ B.form w u = 0 ∧
    ¬(p : Λ) ∣ B.form v u ∧ ¬(p : Λ) ∣ B.form w w := by
  have prime := prime_p p (Layer Φ.kernel)
  obtain ⟨u, hu, free⟩ := B.isotropic
  have key (a b : Λ) (h : ∀ v, (p : Λ) ∣ a * B.form v (u 0) + b * B.form v (u 1)) :
      (p : Λ) ∣ a ∧ (p : Λ) ∣ b := by
    obtain ⟨w, hw⟩ := exists_eq_smul_of_dvd_form B (u := ∑ i, map p (.inv _) (![a, b] i) • u i)
      (by simpa [smul_right, map_inv_map_inv] using h)
    exact ⟨dvd_map_inv_iff.1 (free _ w hw 0), dvd_map_inv_iff.1 (free _ w hw 1)⟩
  obtain ⟨v, hv⟩ := not_forall.1 fun h => prime.not_dvd_one (key 1 0 h).1
  rw [one_mul, zero_mul, add_zero] at hv
  obtain ⟨w, hw, hd⟩ : ∃ w, B.form w (u 0) = 0 ∧ ¬(p : Λ) ∣ B.form w (u 1) := by
    obtain ⟨v', hv'⟩ := not_forall.1 fun h => hv (key (-B.form v (u 1)) _ h).2
    use B.form v (u 0) • v' - B.form v' (u 0) • v
    simp only [map_sub, AddMonoidHom.sub_apply, B.smul_left]
    exact ⟨by ring, fun h => hv' (h.trans (dvd_of_eq (by ring)))⟩
  by_cases hw' : (p : Λ) ∣ B.form w w
  · let i : Fin M.complex.rank := ⟨0, M.complex.rank_pos⟩
    refine ⟨u 0, v, w + (B.form w (u 1) * of p (M.complex.basis i)) • u 1, hu 0 0,
      by simp [B.smul_left, hw, hu], hv, fun h => ?_⟩
    refine prime.not_dvd_mul (prime.not_dvd_mul hd (dvd_map_inv_iff.not.2 hd))
      (not_dvd_of_sub_inv hp (not_dvd_param M.complex i)) ((dvd_sub hw' h).trans (dvd_of_eq ?_))
    simp only [map_add, AddMonoidHom.add_apply, B.smul_left, smul_right, hu, map_mul, map_inv_of,
      map_form]
    ring
  · exact ⟨u 0, v, w, hu 0 0, hw, hv, hw'⟩

theorem exists_skew (hp : p ≠ 2) : ∃ N : Module.End Λ M.complex.module,
    (∀ v w, B.form (N v) w = -B.form v (N w)) ∧ (∀ v, N (N (N v)) = 0) ∧
      ∃ (l : Module.Dual Λ M.complex.module) (v : M.complex.module), ¬(p : Λ) ∣ l (N (N v)) := by
  have prime := prime_p p (Layer Φ.kernel)
  obtain ⟨u, v, w, hu, hwu, hv, hw⟩ := exists_orthogonal B hp
  have huw : B.form u w = 0 := by rw [B.skew, hwu, map_zero, neg_zero]
  let l (w) : Module.Dual Λ M.complex.module := ⟨⟨(B.form · w), by simp⟩, (B.smul_left · · w)⟩
  obtain ⟨N, hN⟩ : ∃ N : Module.End Λ M.complex.module, ∀ v, N v = B.form v u • w + B.form v w • u :=
    ⟨(l u).smulRight w + (l w).smulRight u, fun _ => rfl⟩
  have sq (v) : N (N v) = B.form v u • B.form w w • u := by
    rw [hN v, map_add, map_smul, map_smul]
    simp [hN, hu, hwu, huw]
  refine ⟨N, fun a b => ?_, fun a => ?_, l v, v, ?_⟩
  · simp only [hN, map_add, AddMonoidHom.add_apply, B.smul_left, smul_right, map_form]
    ring
  · rw [sq a, map_smul, map_smul]
    simp [hN, hu, huw]
  · rw [sq, map_smul, map_smul]
    refine prime.not_dvd_mul hv (prime.not_dvd_mul hw (show ¬_ ∣ B.form u v from ?_))
    rwa [B.skew, dvd_neg, dvd_map_inv_iff]

theorem exists_eichler (h : Setting ρ Φ) (M : Model Φ) (O : OpenSubgroup Φ.group) :
    ∃ N : Module.End Λ M.complex.module,
      (∃ (l : Module.Dual Λ M.complex.module) (v : M.complex.module), ¬(p : Λ) ∣ l (N (N v))) ∧
      ∀ a : Λ, map p (.inv _) a = a → ∃ e ∈ O, ρ.hom (Φ.proj e) = 1 ∧ ∀ v, ∃ w : M.complex.module,
        M.action.rep e v = v + (2 * a) • N v + (2 * a ^ 2) • N (N v) + p • w := by
  have prime := prime_p p (Layer Φ.kernel)
  obtain ⟨B⟩ := pairingStep h M
  obtain ⟨j, hj⟩ := Image.exists_unipotent h B O
  obtain ⟨N, skew, cube, l, v, hv⟩ := exists_skew B h.ne_two
  obtain ⟨d, mem, symm, hd⟩ : ∃ d ∈ augmentationIdeal p (Layer Φ.kernel) ^ j,
      map p (.inv _) d = d ∧ ¬(p : Λ) ∣ d := by
    let i : Fin M.complex.rank := ⟨0, M.complex.rank_pos⟩
    have := mt (prime.dvd_of_dvd_pow (n := j)) (not_dvd_param M.complex i)
    exact ⟨_, Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (M.complex.param_mem i) j),
      by rw [map_mul, map_inv_map_inv, mul_comm], prime.not_dvd_mul this (dvd_map_inv_iff.not.2 this)⟩
  refine ⟨d • N, ⟨l, v, by simpa using prime.not_dvd_mul hd (prime.not_dvd_mul hd hv)⟩, fun a ha => ?_⟩
  obtain ⟨e, he, hρ, H⟩ := hj (d • ((2 * a) • N + (2 * a ^ 2 * d) • (N * N)))
    (Submodule.smul_mem_smul mem trivial) (.smul ⟨3, by ext; simp [pow_three, cube]⟩ d) fun v w => by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, map_add,
        AddMonoidHom.add_apply, B.smul_left, smul_right, skew, cube, map_zero, map_mul, map_pow,
        map_ofNat, N.map_smul, ha, symm]
      ring
  refine ⟨e, he, hρ, fun v => (H v).imp fun w hw => hw.trans (congrArg (· + p • w) ?_)⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, map_smul]
  module

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
