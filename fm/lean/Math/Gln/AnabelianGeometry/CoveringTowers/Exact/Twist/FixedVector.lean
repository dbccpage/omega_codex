import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Defs
import Gln.AnabelianGeometry.CoveringTowers.First.Symplectic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix Symplectic Topology

namespace FixedVector

variable {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]

theorem exists_transvections [IsLocalRing R] {m : ℕ} (hm : ¬ IsUnit (m : R)) {x : l ⊕ l → R}
    (hx : ∃ i, IsUnit (x i)) (y : l ⊕ l → R) : ∃ u w a, u ≠ 0 ∧ w ≠ 0 ∧
      (Symplectic.transvection w a ^ m * Symplectic.transvection u 1 ^ m) *ᵥ (x + (m : R) ^ 2 • y) = x := by
  have pow (v : l ⊕ l → R) (a : R) (k : ℕ) :
      Symplectic.transvection v a ^ k = Symplectic.transvection v (k * a) := by
    induction k with
    | zero => simp [Symplectic.transvection]
    | succ k ih => rw [pow_succ, ih, transvection_mul, Nat.cast_succ, add_one_mul]
  obtain ⟨u, hu⟩ := exists_form_eq_one hx
  obtain ⟨w, hw⟩ : ∃ w, w = (m : R) • y + (1 + m ^ 2 * form u y) • u := ⟨_, rfl⟩
  have hwx : IsUnit (form w x) := by
    convert (IsLocalRing.isUnit_or_isUnit_one_sub_self (m * -(form y x + m * form u y))).resolve_left
      (mt isUnit_of_mul_isUnit_left hm)
    rw [hw, form_add_left, form_smul_left, form_smul_left, hu]
    ring
  obtain ⟨a, ha⟩ := hwx.exists_left_inv
  have first : Symplectic.transvection u 1 ^ m *ᵥ (x + (m : R) ^ 2 • y) = x + (m : R) • w := by
    rw [pow, transvection_mulVec, form_add_right, form_smul_right, hu, hw]
    module
  refine ⟨u, w, -a, fun h => by simp [h, form] at hu, fun h => by simp [h, form] at ha, ?_⟩
  rw [← mulVec_mulVec, first, pow, transvection_mulVec, form_add_right, form_smul_right, form_self]
  simp [mul_assoc, ha]

theorem exists_subgroup {E : ProfiniteGrp} {P : E → Prop} (h : ∀ᶠ c in 𝓝 1, P c) :
    ∃ U : OpenNormalSubgroup E, ∀ c ∈ U, P c :=
  have ⟨_, hs, ho, h1⟩ := eventually_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1).imp fun _ hU c hc => hs c (hU hc)

end FixedVector

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem exists_mem_fixer_of_mulVec_eq (h : Φ.LiesOver ρ) {e : Φ.group} {x : Fin g ⊕ Fin g → ℤ_[p]}
    (hx : x ≠ 0) (he : ρ.hom (Φ.proj e) *ᵥ x = x) :
    ∃ v : Φ.kernel →ₜ* Multiplicative ℤ_[p], v ≠ 1 ∧ e ∈ fixer v := by
  obtain ⟨f, hf, hfe⟩ := h
  obtain ⟨w, hw, hwe⟩ : ∃ w ≠ 0, w ᵥ* (ρ.hom (Φ.proj e) - 1) = 0 :=
    exists_vecMul_eq_zero_iff.2 (exists_mulVec_eq_zero_iff.1 ⟨x, hx, by simp [sub_mulVec, he]⟩)
  rw [vecMul_sub, vecMul_one, sub_eq_zero] at hwe
  refine ⟨⟨.mk' (fun y => .ofAdd (w ⬝ᵥ (f y).toAdd)) fun _ _ => by simp,
    continuous_ofAdd.comp (continuous_const.dotProduct (continuous_toAdd.comp f.continuous))⟩,
    fun hv => hw (dotProduct_eq_zero _ fun z => ?_), fun y => congrArg Multiplicative.ofAdd ?_⟩
  · obtain ⟨y, rfl⟩ := (Multiplicative.toAdd.surjective.comp hf) z
    exact DFunLike.congr_fun hv y
  · rw [hfe, dotProduct_mulVec, hwe]

theorem exists_pow_mem_of_fixer (h : Setting ρ Φ) (U : OpenNormalSubgroup Φ.group) {Z : Subgroup Φ.group}
    (hZ : ∀ c ∈ U, ∀ v : Φ.kernel →ₜ* Multiplicative ℤ_[p], v ≠ 1 → c ∈ fixer v → c ∈ Z) (e : Φ.group) :
    ∃ k ≠ 0, e ^ k ∈ Z := by
  obtain ⟨m, hm₀, hm, hmU⟩ : ∃ m : ℕ, m ≠ 0 ∧ ¬ IsUnit (m : ℤ_[p]) ∧ ∀ c : Φ.group, c ^ m ∈ U :=
    ⟨p * U.toSubgroup.index, mul_ne_zero (NeZero.ne p) Subgroup.index_ne_zero_of_finite,
      by simp [PadicInt.prime_p.not_isUnit], fun c => pow_mul c .. ▸ U.toSubgroup.pow_index_mem _⟩
  have lift (u) (hu : u ≠ 0) (a) : ∃ c ∈ U, c ∈ Z ∧ ρ.hom (Φ.proj c) = Symplectic.transvection u a ^ m := by
    obtain ⟨c, hc⟩ := Φ.proj_surjective.exists.1 (ρ.full _ (transvection_mem u a))
    obtain ⟨v, hv, hcv⟩ := exists_mem_fixer_of_mulVec_eq (e := c) h.liesOver hu <| by
      simp [hc, transvection_mulVec, form_self]
    exact ⟨c ^ m, hmU c, hZ _ (hmU c) v hv (pow_mem hcv m), by rw [map_pow, map_pow, hc]⟩
  have near : ∀ᶠ c in 𝓝 1, ∀ i, (ρ.hom (Φ.proj c) *ᵥ 1 - 1) i ∈ Ideal.span {(m : ℤ_[p]) ^ 2} :=
    Filter.eventually_all.2 fun i => Continuous.continuousAt (by fun_prop) |>.eventually_mem <|
      (IsDedekindDomain.isOpen_of_ne_bot (by simpa)).mem_nhds (by simp)
  obtain ⟨U', hU'⟩ := FixedVector.exists_subgroup (near.and U.mem_nhds_one)
  refine ⟨U'.toSubgroup.index, Subgroup.index_ne_zero_of_finite, ?_⟩
  obtain ⟨he, heU⟩ := hU' _ (U'.toSubgroup.pow_index_mem e)
  generalize e ^ U'.toSubgroup.index = c at he heU ⊢
  choose y hy using fun i => Ideal.mem_span_singleton.1 (he i)
  have hc : ρ.hom (Φ.proj c) *ᵥ 1 = 1 + (m : ℤ_[p]) ^ 2 • y := eq_add_of_sub_eq' (funext hy)
  have : Nonempty (Fin g) := ⟨1, h.genus⟩
  obtain ⟨u, w, a, hu, hw, huw⟩ := FixedVector.exists_transvections hm (x := 1) (by simp) y
  obtain ⟨s, hsU, hsZ, hs⟩ := lift w hw a
  obtain ⟨t, htU, htZ, ht⟩ := lift u hu 1
  obtain ⟨v, hv, hcv⟩ := exists_mem_fixer_of_mulVec_eq (e := s * t * c) h.liesOver one_ne_zero <| by
    simp only [map_mul, hs, ht]
    rw [← mulVec_mulVec, hc, huw]
  exact (mul_mem_cancel_left (mul_mem hsZ htZ)).1 (hZ _ (mul_mem (mul_mem hsU htU) heU) v hv hcv)

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
