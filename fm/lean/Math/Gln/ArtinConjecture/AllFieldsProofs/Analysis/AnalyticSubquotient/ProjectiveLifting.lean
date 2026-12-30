import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

open TensorProduct
open scoped Pointwise

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubAlgExt

theorem lift_of_projective {O Q X Y : Type} [CommRing O] (c : O)
    [AddCommGroup Q] [Module O Q] [AddCommGroup X] [Module O X] [AddCommGroup Y] [Module O Y]
    [Module.Projective (O ⧸ Ideal.span {c}) ((O ⧸ Ideal.span {c}) ⊗[O] Q)]
    (hX : ∀ x : X, c • x = 0) (hY : ∀ y : Y, c • y = 0)
    (p : Y →ₗ[O] X) (hp : Function.Surjective p) (f : Q →ₗ[O] X) :
    ∃ g : Q →ₗ[O] Y, p ∘ₗ g = f := by
  have tX : Module.IsTorsionBySet O X ((Ideal.span {c} : Ideal O) : Set O) :=
    (Module.isTorsionBySet_span_singleton_iff c).2 hX
  have tY : Module.IsTorsionBySet O Y ((Ideal.span {c} : Ideal O) : Set O) :=
    (Module.isTorsionBySet_span_singleton_iff c).2 hY
  let _ : Module (O ⧸ Ideal.span {c}) X := tX.module
  let _ : Module (O ⧸ Ideal.span {c}) Y := tY.module
  have : IsScalarTower O (O ⧸ Ideal.span {c}) X := inferInstance
  have : IsScalarTower O (O ⧸ Ideal.span {c}) Y := inferInstance
  let p' : Y →ₗ[O ⧸ Ideal.span {c}] X :=
    p.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  let f' : (O ⧸ Ideal.span {c}) ⊗[O] Q →ₗ[O ⧸ Ideal.span {c}] X := f.liftBaseChange _
  obtain ⟨h, hh⟩ := Module.projective_lifting_property p' f' hp
  refine ⟨(h.restrictScalars O) ∘ₗ TensorProduct.mk O (O ⧸ Ideal.span {c}) Q 1, ?_⟩
  ext q
  have := congrArg (fun F => F ((1 : O ⧸ Ideal.span {c}) ⊗ₜ[O] q)) hh
  simpa [p', f'] using this


theorem exists_extend_mod {O V X : Type} [CommRing O] (c : O) [AddCommGroup V] [Module O V]
    [AddCommGroup X] [Module O X] {M : Submodule O V} (sat : ∀ v, c • v ∈ M → v ∈ M)
    [Module.Projective (O ⧸ Ideal.span {c}) ((O ⧸ Ideal.span {c}) ⊗[O] (V ⧸ M))]
    (hX : ∀ x : X, c • x = 0) (f : M →ₗ[O] X) :
    ∃ g : V →ₗ[O] X, ∀ m : M, g m = f m := by
  let S : Submodule O V := c • ⊤
  let T : Submodule O (V ⧸ M) := c • ⊤
  have hST : S ≤ T.comap M.mkQ := by
    intro v hv
    obtain ⟨w, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hv
    rw [Submodule.mem_comap, map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  let π : (V ⧸ S) →ₗ[O] (V ⧸ M) ⧸ T := S.mapQ T M.mkQ hST
  have hπmk : ∀ v : V, π (S.mkQ v) = T.mkQ (M.mkQ v) := fun v => rfl
  have hπ : Function.Surjective π := by
    intro y
    obtain ⟨q, rfl⟩ := T.mkQ_surjective y
    obtain ⟨v, rfl⟩ := M.mkQ_surjective q
    exact ⟨S.mkQ v, hπmk v⟩
  have kS : ∀ y : V ⧸ S, c • y = 0 := by
    intro y
    obtain ⟨v, rfl⟩ := S.mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  have kT : ∀ y : (V ⧸ M) ⧸ T, c • y = 0 := by
    intro y
    obtain ⟨v, rfl⟩ := T.mkQ_surjective y
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  obtain ⟨s, hs⟩ := lift_of_projective c kT kS π hπ T.mkQ
  have hsq : ∀ q, π (s q) = T.mkQ q := fun q => LinearMap.congr_fun hs q
  let j : M →ₗ[O] V ⧸ S := S.mkQ ∘ₗ M.subtype
  let u : V →ₗ[O] V ⧸ S := S.mkQ - s ∘ₗ M.mkQ
  have hker : ∀ v : V, π (S.mkQ v) = 0 → S.mkQ v ∈ LinearMap.range j := by
    intro v hv
    have hT : M.mkQ v ∈ T := by
      rw [hπmk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hv
      exact hv
    obtain ⟨q', -, hq'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hT
    obtain ⟨v', rfl⟩ := M.mkQ_surjective q'
    have hm : v - c • v' ∈ M := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      simp only [Submodule.mkQ_apply] at hq'
      rw [← hq', sub_self]
    refine ⟨⟨_, hm⟩, ?_⟩
    have h0 : S.mkQ (c • v') = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
    simp only [j, LinearMap.comp_apply, Submodule.subtype_apply, map_sub, h0, sub_zero]
  have hu : ∀ v, u v ∈ LinearMap.range j := by
    intro v
    obtain ⟨w, hw⟩ := S.mkQ_surjective (u v)
    rw [← hw]
    apply hker
    rw [hw]
    show π (S.mkQ v - s (M.mkQ v)) = 0
    rw [map_sub, hπmk, hsq, sub_self]
  have hjker : LinearMap.ker j ≤ LinearMap.ker f := by
    intro m hm
    have hmS : (m : V) ∈ S := by
      rw [LinearMap.mem_ker] at hm
      simpa [j, Submodule.Quotient.mk_eq_zero] using hm
    obtain ⟨v', -, hv'⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hmS
    have hv'M : v' ∈ M := sat v' (hv' ▸ m.2)
    have hm' : m = c • (⟨v', hv'M⟩ : M) := Subtype.ext (by simp [hv'])
    rw [LinearMap.mem_ker, hm', map_smul, hX]
  let F : LinearMap.range j →ₗ[O] X :=
    (LinearMap.ker j).liftQ f hjker ∘ₗ j.quotKerEquivRange.symm.toLinearMap
  refine ⟨F ∘ₗ u.codRestrict (LinearMap.range j) hu, ?_⟩
  intro m
  have hum : u m = j m := by
    have : M.mkQ (m : V) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact m.2
    simp [u, j, this]
  have hc : u.codRestrict (LinearMap.range j) hu (m : V) = ⟨j m, LinearMap.mem_range_self j m⟩ :=
    Subtype.ext hum
  simp only [LinearMap.comp_apply, hc, F, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  rw [Submodule.mkQ_apply, Submodule.liftQ_apply]

theorem sat_pow {O V : Type} [CommRing O] [AddCommGroup V] [Module O V] {a : O} {M : Submodule O V}
    (sat : ∀ v, a • v ∈ M → v ∈ M) (n : ℕ) : ∀ v, a ^ n • v ∈ M → v ∈ M := by
  induction n with
  | zero => intro v h; simpa using h
  | succ n ih =>
    intro v h
    apply ih
    apply sat
    rw [smul_smul, ← pow_succ']
    exact h

theorem dvd_pow_of_ne_zero {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {a c : O}
    (ha : a ≠ 0) (hu : ¬ IsUnit a) (hc : c ≠ 0) : ∃ j : ℕ, c ∣ a ^ j := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
  obtain ⟨k, w, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc hϖ
  have he : e ≠ 0 := by
    rintro rfl
    exact hu (by simp)
  refine ⟨k, ?_⟩
  rw [mul_pow, ← pow_mul]
  have h1 : (w : O) * ϖ ^ k ∣ ϖ ^ (e * k) :=
    Units.mul_left_dvd.2 (pow_dvd_pow ϖ (Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero he)))
  exact h1.trans (dvd_mul_left _ _)

theorem flat_quot {O V : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [AddCommGroup V] [Module O V]
    {a : O} (ha : a ≠ 0) (hu : ¬ IsUnit a) {M : Submodule O V} (sat : ∀ v, a • v ∈ M → v ∈ M) :
    Module.Flat O (V ⧸ M) := by
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
  intro q hq
  obtain ⟨⟨c, hc⟩, hcq⟩ := (Submodule.mem_torsion_iff q).1 hq
  obtain ⟨v, rfl⟩ := M.mkQ_surjective q
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  obtain ⟨j, d, hd⟩ := dvd_pow_of_ne_zero ha hu hc0
  have hcv : c • v ∈ M := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact hcq
  have hjv : a ^ j • v ∈ M := by
    rw [hd, mul_comm, mul_smul]
    exact M.smul_mem d hcv
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact sat_pow sat j v hjv

theorem isLocalRing_quot {O : Type} [CommRing O] [IsLocalRing O] {c : O} (hc : ¬ IsUnit c) :
    IsLocalRing (O ⧸ Ideal.span {c}) := by
  have : Nontrivial (O ⧸ Ideal.span {c}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rwa [Ne, Ideal.span_singleton_eq_top])
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

theorem isNilpotent_maximalIdeal_quot {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {c : O}
    (hc0 : c ≠ 0) [IsLocalRing (O ⧸ Ideal.span {c})] :
    IsNilpotent (IsLocalRing.maximalIdeal (O ⧸ Ideal.span {c})) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 hϖ
  refine ⟨k, ?_⟩
  rw [Submodule.zero_eq_bot, ← le_bot_iff]
  have h1 : IsLocalRing.maximalIdeal (O ⧸ Ideal.span {c}) ≤
      Ideal.map (Ideal.Quotient.mk (Ideal.span {c})) (Ideal.span {ϖ}) := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hy
      exact (IsLocalRing.mem_maximalIdeal _).1 hx (hy.map _)
    rw [hϖ.maximalIdeal_eq] at hy
    exact Ideal.mem_map_of_mem _ hy
  calc IsLocalRing.maximalIdeal (O ⧸ Ideal.span {c}) ^ k
      ≤ (Ideal.map (Ideal.Quotient.mk (Ideal.span {c})) (Ideal.span {ϖ})) ^ k := Ideal.pow_right_mono h1 k
    _ = Ideal.map (Ideal.Quotient.mk (Ideal.span {c})) (Ideal.span {ϖ} ^ k) := (Ideal.map_pow _ _ _).symm
    _ ≤ ⊥ := by
      rw [Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.span_singleton_pow,
        Ideal.span_singleton_le_span_singleton, hk]
      exact Units.mul_left_dvd.2 dvd_rfl

theorem subsingleton_of_isUnit {O W : Type} [CommRing O] [AddCommGroup W] [Module O W] {a : O} (h : IsUnit a)
    [IsHausdorff (Ideal.span {a}) W] : Subsingleton W := by
  refine ⟨fun x y => ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := Ideal.span {a})]
  intro n
  rw [Ideal.span_singleton_eq_top.2 h, Ideal.top_pow, Submodule.top_smul]
  exact (Submodule.Quotient.eq _).2 trivial

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubAlgExt
