import Gln.AnabelianGeometry.RiemannExistence.FiniteEtale.Statement

noncomputable section

namespace NonPolarizableAndCovers

open Polynomial Topology Filter

theorem norm_root_le_one_add_sum_map_coeff {R : Type} [CommRing R] (ψ : R →+* ℂ) {P : R[X]} (hP : P.Monic) {r : ℂ}
    (hr : eval₂ ψ r P = 0) :
    ‖r‖ ≤ 1 + ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases h1 : ‖r‖ ≤ 1
  · linarith
  have h1 : 1 < ‖r‖ := lt_of_not_ge h1
  have hN0 : P.natDegree ≠ 0 := by
    intro h0
    have h3 := eval₂_eq_sum_range (p := P) ψ r
    rw [h0, zero_add, Finset.sum_range_one, pow_zero, mul_one] at h3
    have hc0 : P.coeff 0 = 1 := by rw [← h0]; exact hP.coeff_natDegree
    rw [hc0, map_one, hr] at h3
    exact zero_ne_one h3
  obtain ⟨M, hM⟩ : ∃ M, P.natDegree = M + 1 := Nat.exists_eq_succ_of_ne_zero hN0
  have hsum := eval₂_eq_sum_range (p := P) ψ r
  rw [Finset.sum_range_succ, hP.coeff_natDegree, map_one, one_mul, hr] at hsum
  have key : r ^ P.natDegree = -∑ i ∈ Finset.range P.natDegree, ψ (P.coeff i) * r ^ i := by
    linear_combination -hsum
  have hb : ‖r‖ ^ P.natDegree ≤ (∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖) * ‖r‖ ^ M := by
    calc ‖r‖ ^ P.natDegree = ‖r ^ P.natDegree‖ := (norm_pow _ _).symm
      _ = ‖∑ i ∈ Finset.range P.natDegree, ψ (P.coeff i) * r ^ i‖ := by rw [key, norm_neg]
      _ ≤ ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i) * r ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖ * ‖r‖ ^ M := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, norm_pow]
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact pow_le_pow_right₀ h1.le (by have := Finset.mem_range.1 hi; omega)
      _ = _ := by rw [Finset.sum_mul]
  have hpos : 0 < ‖r‖ ^ M := pow_pos (by linarith) _
  have h2 : ‖r‖ ^ M * ‖r‖ ≤ ‖r‖ ^ M * ∑ i ∈ Finset.range P.natDegree, ‖ψ (P.coeff i)‖ := by
    rw [← pow_succ, ← hM, mul_comm]; exact hb
  have := le_of_mul_le_mul_left h2 hpos
  linarith

section LocP

variable {A : Type} [CommRing A] [Algebra ℂ A] {A' : Type} [CommRing A'] [Algebra ℂ A'] [Algebra A A']
  [IsScalarTower ℂ A A'] {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  (p : C(Y, Pts A)) (p' : C(Y', Pts A')) (j : C(Y', Y))

theorem hom_eq_hom_algebraMap_of_res (hres : ∀ y', p (j y') = Pts.res (p' y')) (y' : Y') (a : A) :
    (p (j y')).hom a = (p' y').hom (algebraMap A A' a) := by
  rw [hres]; rfl

theorem toIntFun_apply {B : Type} [CommRing B] [Algebra ℂ B] {Z : Type} [TopologicalSpace Z]
    (q : C(Z, Pts B)) (a : B) (z : Z) : ((toIntFun q a : IntFun q) : C(Z, ℂ)) z = (q z).hom a := rfl

theorem pull_comp_algebraMap_eq_compRight_comp_pull (hres : ∀ y', p (j y') = Pts.res (p' y')) :
    (pull p').comp (algebraMap A A') =
      (ContinuousMap.compRightAlgHom ℂ ℂ j).toRingHom.comp (pull p) := by
  refine RingHom.ext fun a => ContinuousMap.ext fun y' => ?_
  change (p' y').hom (algebraMap A A' a) = (p (j y')).hom a
  exact (hom_eq_hom_algebraMap_of_res p p' j hres y' a).symm

theorem comp_mem_intFun_of_res (hres : ∀ y', p (j y') = Pts.res (p' y')) (f : C(Y, ℂ)) (hf : f ∈ IntFun p) :
    f.comp j ∈ IntFun p' := by
  have hf' : (pull p).IsIntegralElem f := hf
  obtain ⟨P, hm, hP⟩ := hf'
  refine ⟨P.map (algebraMap A A'), hm.map _, ?_⟩
  have e : f.comp j = (ContinuousMap.compRightAlgHom ℂ ℂ j).toRingHom f := rfl
  rw [eval₂_map, pull_comp_algebraMap_eq_compRight_comp_pull p p' j hres, e, ← hom_eval₂, hP, map_zero]

def integralFunRestrict (hres : ∀ y', p (j y') = Pts.res (p' y')) : IntFun p →ₐ[ℂ] IntFun p' :=
  ((ContinuousMap.compRightAlgHom ℂ ℂ j).comp (IntFun p).val).codRestrict (IntFun p')
    (fun f => comp_mem_intFun_of_res p p' j hres f.1 f.2)

theorem integralFunRestrict_apply (hres : ∀ y', p (j y') = Pts.res (p' y')) (f : IntFun p) (y' : Y') :
    ((integralFunRestrict p p' j hres f : IntFun p') : C(Y', ℂ)) y' = (f : C(Y, ℂ)) (j y') := rfl

theorem integralFunRestrict_toIntFun (hres : ∀ y', p (j y') = Pts.res (p' y')) (a : A) :
    integralFunRestrict p p' j hres (toIntFun p a) = toIntFun p' (algebraMap A A' a) := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y' => ?_
  change (p (j y')).hom a = (p' y').hom (algebraMap A A' a)
  exact hom_eq_hom_algebraMap_of_res p p' j hres y' a

theorem hom_eq_zero_of_notMem_range (g : A) (hr : Set.range j = {y | (p y).hom g ≠ 0}) (y : Y) (hy : y ∉ Set.range j) :
    (p y).hom g = 0 := by
  rw [hr] at hy
  simpa using hy

theorem toIntFun_mul_eq_zero_of_integralFunRestrict_eq_zero (hres : ∀ y', p (j y') = Pts.res (p' y')) (g : A)
    (hr : Set.range j = {y | (p y).hom g ≠ 0}) (b : IntFun p) (hb : integralFunRestrict p p' j hres b = 0) :
    toIntFun p g * b = 0 := by
  apply Subtype.ext
  refine ContinuousMap.ext fun y => ?_
  change (p y).hom g * (b : C(Y, ℂ)) y = 0
  by_cases hy : y ∈ Set.range j
  · obtain ⟨y', rfl⟩ := hy
    have h0 : ((integralFunRestrict p p' j hres b : IntFun p') : C(Y', ℂ)) y' = 0 := by rw [hb]; rfl
    rw [integralFunRestrict_apply] at h0
    rw [h0, mul_zero]
  · rw [hom_eq_zero_of_notMem_range p j g hr y hy, zero_mul]

theorem exists_integralFunRestrict_eq_mul_pow (hres : ∀ y', p (j y') = Pts.res (p' y')) (g : A) [IsLocalization.Away g A']
    (hj : IsEmbedding j) (hr : Set.range j = {y | (p y).hom g ≠ 0}) (f' : IntFun p') :
    ∃ (b : IntFun p) (n : ℕ),
      integralFunRestrict p p' j hres b = f' * integralFunRestrict p p' j hres (toIntFun p g) ^ n := by
  classical
  have hc : ∀ a : A, Continuous fun y => (p y).hom a := fun a =>
    (Pts.continuous_eval a).comp p.continuous
  obtain ⟨n, Q, hQm, hQ⟩ : ∃ (n : ℕ) (Q : A[X]), Q.Monic ∧
      eval₂ ((pull p').comp (algebraMap A A'))
        (pull p' (algebraMap A A' g) ^ n * (f' : C(Y', ℂ))) Q = 0 := by
    let _ : Algebra A' C(Y', ℂ) := (pull p').toAlgebra
    let _ : Algebra A C(Y', ℂ) := ((pull p').comp (algebraMap A A')).toAlgebra
    have _ : IsScalarTower A A' C(Y', ℂ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hf : IsIntegral A' (f' : C(Y', ℂ)) := f'.2
    obtain ⟨⟨m, hm⟩, hmi⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Submonoid.powers g) (Rₘ := A') (f' : C(Y', ℂ)) hf
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hm
    rw [Submonoid.smul_def, Algebra.smul_def] at hmi
    obtain ⟨Q, hQm, hQ⟩ := hmi
    refine ⟨n, Q, hQm, ?_⟩
    have e : algebraMap A C(Y', ℂ) (g ^ n) = pull p' (algebraMap A A' g) ^ n := by
      change (pull p') (algebraMap A A' (g ^ n)) = _
      rw [map_pow, map_pow]
    rw [e] at hQ
    exact hQ
  set F : C(Y', ℂ) := pull p' (algebraMap A A' g) ^ n * (f' : C(Y', ℂ)) with hFdef
  set Q1 : A[X] := X * Q with hQ1
  have hQ1m : Q1.Monic := monic_X.mul hQm
  have hF : ∀ y', eval₂ (p (j y')).hom.toRingHom (F y') Q1 = 0 := by
    intro y'
    have e1 := hom_eval₂ Q ((pull p').comp (algebraMap A A')) (ContinuousMap.evalAlgHom ℂ ℂ y').toRingHom F
    have e2 : (ContinuousMap.evalAlgHom ℂ ℂ y').toRingHom.comp ((pull p').comp (algebraMap A A')) =
        (p (j y')).hom.toRingHom :=
      RingHom.ext fun a => (hom_eq_hom_algebraMap_of_res p p' j hres y' a).symm
    rw [e2, hQ, map_zero] at e1
    rw [hQ1, eval₂_mul, eval₂_X]
    have e3 : (ContinuousMap.evalAlgHom ℂ ℂ y').toRingHom F = F y' := rfl
    rw [e3] at e1
    rw [← e1, mul_zero]
  let b0 : Y → ℂ := fun y => if h : y ∈ Set.range j then (p y).hom g * F h.choose else 0
  have hb0j : ∀ y', b0 (j y') = (p (j y')).hom g * F y' := by
    intro y'
    have h : j y' ∈ Set.range j := ⟨y', rfl⟩
    change (if h : j y' ∈ Set.range j then (p (j y')).hom g * F h.choose else 0) = _
    rw [dif_pos h, hj.injective h.choose_spec]
  have hzeroOffRange : ∀ y, y ∉ Set.range j → b0 y = 0 := fun y hy => dif_neg hy
  let H : Y → ℝ := fun y => ‖(p y).hom g‖ *
    (1 + ∑ i ∈ Finset.range Q1.natDegree, ‖(p y).hom.toRingHom (Q1.coeff i)‖)
  have hHcont : Continuous H :=
    (hc g).norm.mul (continuous_const.add (continuous_finsetSum _ fun i _ => (hc _).norm))
  have hbound : ∀ y, ‖b0 y‖ ≤ H y := by
    intro y
    by_cases hy : y ∈ Set.range j
    · obtain ⟨y', rfl⟩ := hy
      rw [hb0j, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_root_le_one_add_sum_map_coeff _ hQ1m (hF y')) (norm_nonneg _)
    · rw [hzeroOffRange y hy, norm_zero]
      exact mul_nonneg (norm_nonneg _)
        (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hopen : IsOpen (Set.range j) := by
    rw [hr]; exact isOpen_ne_fun (hc g) continuous_const
  have hoe : IsOpenEmbedding j := ⟨hj, hopen⟩
  have hb0c : Continuous b0 := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ Set.range j
    · obtain ⟨y', rfl⟩ := hy
      have e : b0 ∘ j = fun y' => (p (j y')).hom g * F y' := funext hb0j
      have hcj : ContinuousAt (b0 ∘ j) y' := by
        rw [e]; exact (((hc g).comp j.continuous).mul F.continuous).continuousAt
      exact hoe.continuousAt_iff.1 hcj
    · have hg0 := hom_eq_zero_of_notMem_range p j g hr y hy
      have hH0 : H y = 0 := by simp only [H, hg0, norm_zero, zero_mul]
      show Tendsto b0 (𝓝 y) (𝓝 (b0 y))
      rw [hzeroOffRange y hy]
      apply squeeze_zero_norm hbound
      have := hHcont.tendsto y
      rwa [hH0] at this
  let bc : C(Y, ℂ) := ⟨b0, hb0c⟩
  have hbi : bc ∈ IntFun p := by
    refine ⟨Q1.scaleRoots g, (monic_scaleRoots_iff g).2 hQ1m, ?_⟩
    refine ContinuousMap.ext fun y => ?_
    have e1 := hom_eval₂ (Q1.scaleRoots g) (pull p) (ContinuousMap.evalAlgHom ℂ ℂ y).toRingHom bc
    have e2 : (ContinuousMap.evalAlgHom ℂ ℂ y).toRingHom.comp (pull p) = (p y).hom.toRingHom :=
      RingHom.ext fun a => rfl
    rw [e2] at e1
    rw [ContinuousMap.zero_apply]
    refine e1.trans ?_
    change eval₂ (p y).hom.toRingHom (b0 y) (Q1.scaleRoots g) = 0
    by_cases hy : y ∈ Set.range j
    · obtain ⟨y', rfl⟩ := hy
      rw [hb0j]
      exact scaleRoots_eval₂_eq_zero _ (hF y')
    · rw [hzeroOffRange y hy, eval₂_at_zero, coeff_scaleRoots, hQ1, coeff_X_mul_zero, zero_mul, map_zero]
  refine ⟨⟨bc, hbi⟩, n + 1, ?_⟩
  rw [integralFunRestrict_toIntFun]
  apply Subtype.ext
  refine ContinuousMap.ext fun y' => ?_
  change b0 (j y') = _
  rw [hb0j, hom_eq_hom_algebraMap_of_res p p' j hres y' g, hFdef]
  simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, toIntFun_apply]
  change (p' y').hom (algebraMap A A' g) * ((p' y').hom (algebraMap A A' g) ^ n * (f' : C(Y', ℂ)) y') =
    (f' : C(Y', ℂ)) y' * (p' y').hom (algebraMap A A' g) ^ (n + 1)
  ring

end LocP

theorem ringHom_property_iff_of_ringEquiv {P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R R' S S' : Type} [CommRing R] [CommRing R'] [CommRing S]
    [CommRing S'] (f : R →+* S) (f' : R' →+* S') (e1 : R ≃+* R') (e2 : S ≃+* S')
    (h : f'.comp e1.toRingHom = e2.toRingHom.comp f) : P f ↔ P f' := by
  constructor
  · intro hf
    have h2 : P ((e2.toRingHom.comp f).comp e1.symm.toRingHom) := hP.2 _ e1.symm (hP.1 f e2 hf)
    have e : (e2.toRingHom.comp f).comp e1.symm.toRingHom = f' := by
      rw [← h]; ext x; simp
    rwa [e] at h2
  · intro hf
    have h2 : P (e2.symm.toRingHom.comp (f'.comp e1.toRingHom)) := hP.1 _ e2.symm (hP.2 f' e1 hf)
    have e : e2.symm.toRingHom.comp (f'.comp e1.toRingHom) = f := by
      rw [h]; ext x; simp
    rwa [e] at h2

theorem riemannExistence_iff_local {A : Type} [CommRing A] [Algebra ℂ A] (g : A) (A' : Type) [CommRing A']
    [Algebra ℂ A'] [Algebra A A'] [IsScalarTower ℂ A A'] [IsLocalization.Away g A']
    {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] (p : C(Y, Pts A)) (p' : C(Y', Pts A'))
    (j : Y' → Y) (hj : IsEmbedding j) (hr : Set.range j = {y | (p y).hom g ≠ 0})
    (hres : ∀ y', p (j y') = Pts.res (p' y')) : REp p' ↔ LocalRiemannExistence p g := by
  classical
  let jc : C(Y', Y) := ⟨j, hj.continuous⟩
  have hres' : ∀ y', p (jc y') = Pts.res (p' y') := hres
  have hj' : IsEmbedding jc := hj
  have hr' : Set.range jc = {y | (p y).hom g ≠ 0} := hr
  let gB : IntFun p := toIntFun p g
  let Φ : IntFun p →ₐ[ℂ] IntFun p' := integralFunRestrict p p' jc hres'
  have hunit : IsUnit (Φ gB) := by
    change IsUnit (integralFunRestrict p p' jc hres' (toIntFun p g))
    rw [integralFunRestrict_toIntFun]
    exact (IsLocalization.Away.algebraMap_isUnit g).map _
  letI alg : Algebra (IntFun p) (IntFun p') := Φ.toRingHom.toAlgebra
  haveI hloc : IsLocalization.Away gB (IntFun p') := by
    refine IsLocalization.Away.mk gB hunit (fun s => ?_) (fun a b hab => ⟨1, ?_⟩)
    · obtain ⟨b, n, hb⟩ := exists_integralFunRestrict_eq_mul_pow p p' jc hres' g hj' hr' s
      exact ⟨n, b, hb.symm⟩
    · have h0 : Φ (a - b) = 0 := by rw [map_sub]; exact sub_eq_zero.2 hab
      have h1 := toIntFun_mul_eq_zero_of_integralFunRestrict_eq_zero p p' jc hres' g hr' (a - b) h0
      rw [mul_sub] at h1
      rw [pow_one]; exact sub_eq_zero.1 h1
  let Ψ : Localization.Away gB ≃ₐ[IntFun p] IntFun p' :=
    IsLocalization.algEquiv (Submonoid.powers gB) _ _
  let ι : Localization.Away g ≃ₐ[A] A' := IsLocalization.algEquiv (Submonoid.powers g) _ _
  have hsq : (toIntFun p').comp ι.toRingEquiv.toRingHom =
      Ψ.toRingEquiv.toRingHom.comp (Localization.awayMap (toIntFun p) g) := by
    refine IsLocalization.ringHom_ext (Submonoid.powers g) (RingHom.ext fun a => ?_)
    change toIntFun p' (ι (algebraMap A _ a)) =
      Ψ (Localization.awayMap (toIntFun p) g (algebraMap A _ a))
    rw [AlgEquiv.commutes ι, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq,
      AlgEquiv.commutes Ψ]
    exact (integralFunRestrict_toIntFun p p' jc hres' a).symm
  have hEt := ringHom_property_iff_of_ringEquiv RingHom.Etale.respectsIso
    (Localization.awayMap (toIntFun p) g) (toIntFun p') ι.toRingEquiv Ψ.toRingEquiv hsq
  have hFin := ringHom_property_iff_of_ringEquiv RingHom.finite_respectsIso
    (Localization.awayMap (toIntFun p) g) (toIntFun p') ι.toRingEquiv Ψ.toRingEquiv hsq
  have hmem : ∀ y', (p (j y')).hom g ≠ 0 := fun y' => by
    have h : j y' ∈ Set.range j := ⟨y', rfl⟩
    rw [hr] at h; exact h
  have hpre : ∀ y : {y : Y // (p y).hom g ≠ 0}, ∃ y', j y' = y.1 := fun y => by
    have h : y.1 ∈ {y | (p y).hom g ≠ 0} := y.2
    rw [← hr] at h; exact h
  have hinvc : Continuous (j ∘ fun y : {y : Y // (p y).hom g ≠ 0} => (hpre y).choose) := by
    have e : (j ∘ fun y : {y : Y // (p y).hom g ≠ 0} => (hpre y).choose) = Subtype.val :=
      funext fun y => (hpre y).choose_spec
    rw [e]; exact continuous_subtype_val
  let eU : Y' ≃ₜ {y : Y // (p y).hom g ≠ 0} :=
    { toFun := fun y' => ⟨j y', hmem y'⟩
      invFun := fun y => (hpre y).choose
      left_inv := fun y' => hj.injective (hpre ⟨j y', hmem y'⟩).choose_spec
      right_inv := fun y => Subtype.ext (hpre y).choose_spec
      continuous_toFun := hj.continuous.subtype_mk _
      continuous_invFun := hj.isInducing.continuous_iff.2 hinvc }
  have hφ : ∀ φ : {φ : Pts (IntFun p) // φ.hom gB ≠ 0}, ∀ y : Submonoid.powers gB,
      IsUnit (φ.1.hom.toRingHom (y : IntFun p)) := by
    rintro φ ⟨y, hy⟩
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 hy
    rw [map_pow]; exact (isUnit_iff_ne_zero.2 φ.2).pow n
  let Lr : {φ : Pts (IntFun p) // φ.hom gB ≠ 0} → (IntFun p' →+* ℂ) := fun φ =>
    IsLocalization.lift (M := Submonoid.powers gB) (S := IntFun p') (hφ φ)
  have hLr : ∀ φ x, Lr φ (Φ x) = φ.1.hom x := fun φ x =>
    IsLocalization.lift_eq (M := Submonoid.powers gB) (S := IntFun p') (hφ φ) x
  let L : {φ : Pts (IntFun p) // φ.hom gB ≠ 0} → Pts (IntFun p') := fun φ =>
    ({ Lr φ with
      commutes' := fun c => by
        have e : algebraMap ℂ (IntFun p') c = Φ (algebraMap ℂ (IntFun p) c) := (Φ.commutes c).symm
        change Lr φ (algebraMap ℂ (IntFun p') c) = c
        rw [e, hLr]; exact φ.1.hom.commutes c } : IntFun p' →ₐ[ℂ] ℂ)
  have hL : ∀ φ x, (L φ).hom (Φ x) = φ.1.hom x := hLr
  let fw : Pts (IntFun p') → {φ : Pts (IntFun p) // φ.hom gB ≠ 0} := fun φ' =>
    ⟨(φ'.hom.comp Φ : IntFun p →ₐ[ℂ] ℂ), (hunit.map φ'.hom).ne_zero⟩
  have hLfw : ∀ φ', L (fw φ') = φ' := by
    intro φ'
    have e : (L (fw φ')).hom.toRingHom = φ'.hom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers gB) (RingHom.ext fun x => hL (fw φ') x)
    exact AlgHom.coe_ringHom_injective e
  have hfwL : ∀ φ, fw (L φ) = φ := fun φ => Subtype.ext (AlgHom.ext fun x => hL φ x)
  have hfwc : Continuous fw := by
    refine Continuous.subtype_mk (continuous_induced_rng.2 (continuous_pi fun b => ?_)) _
    exact Pts.continuous_eval (Φ b)
  have hLc : Continuous L := by
    refine continuous_induced_rng.2 (continuous_pi fun b' => ?_)
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj gB b'
    have e : ∀ φ, (L φ).hom b' = φ.1.hom a / φ.1.hom gB ^ n := by
      intro φ
      have h1 := congrArg (L φ).hom ha
      rw [map_mul, map_pow] at h1
      change (L φ).hom b' * (L φ).hom (Φ gB) ^ n = (L φ).hom (Φ a) at h1
      rw [hL, hL] at h1
      exact eq_div_of_mul_eq (pow_ne_zero _ φ.2) h1
    change Continuous fun φ => (L φ).hom b'
    simp only [e]
    exact ((Pts.continuous_eval a).comp continuous_subtype_val).div
      (((Pts.continuous_eval gB).comp continuous_subtype_val).pow n) fun φ => pow_ne_zero _ φ.2
  let eP : Pts (IntFun p') ≃ₜ {φ : Pts (IntFun p) // φ.hom gB ≠ 0} :=
    { toFun := fw, invFun := L, left_inv := hLfw, right_inv := hfwL,
      continuous_toFun := hfwc, continuous_invFun := hLc }
  let Fm : {y : Y // (p y).hom g ≠ 0} → {φ : Pts (IntFun p) // φ.hom (toIntFun p g) ≠ 0} :=
    fun y => ⟨ev p y.1, y.2⟩
  have hcomm : ∀ y', Fm (eU y') = eP (ev p' y') := fun y' => Subtype.ext (AlgHom.ext fun b => rfl)
  have hHom : IsHomeomorph (ev p') ↔ IsHomeomorph Fm := by
    constructor
    · intro h
      have e : Fm = eP ∘ ev p' ∘ eU.symm := funext fun y => by
        simp only [Function.comp_apply]; rw [← hcomm, Homeomorph.apply_symm_apply]
      rw [e]; exact eP.isHomeomorph.comp (h.comp eU.symm.isHomeomorph)
    · intro h
      have e : ev p' = eP.symm ∘ Fm ∘ eU := funext fun y' => by
        simp only [Function.comp_apply]; rw [hcomm, Homeomorph.symm_apply_apply]
      rw [e]; exact eP.symm.isHomeomorph.comp (h.comp eU.isHomeomorph)
  exact and_congr hEt.symm (and_congr hFin.symm hHom)

theorem loc_proof : LOC := by
  intro A _ _ _ g A' _ _ _ _ _ Y Y' _ _ p p' j hj hr hres
  exact riemannExistence_iff_local g A' p p' j hj hr hres

end NonPolarizableAndCovers

end
