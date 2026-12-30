import Gln.AnabelianGeometry.CoveringTowers.Cyclic.BrauerDefs
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.GoldmanBasic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer

open IsLocalRing TensorProduct

variable {V B : Type} [CommRing V] [Ring B] [Algebra V B] {I J : Ideal V}

theorem apply_mem_of_mem_smul_top (φ : B →ₗ[V] V) {x : B} (h : x ∈ I • (⊤ : Submodule V B)) :
    φ x ∈ I := by
  simpa using Submodule.smul_top_le_comap_smul_top I φ h

theorem mul_mem_smul_top_left (a : B) {x : B} (h : x ∈ I • (⊤ : Submodule V B)) :
    a * x ∈ I • (⊤ : Submodule V B) :=
  Submodule.smul_top_le_comap_smul_top I (LinearMap.mulLeft V a) h

theorem mul_mem_smul_top_right (a : B) {x : B} (h : x ∈ I • (⊤ : Submodule V B)) :
    x * a ∈ I • (⊤ : Submodule V B) :=
  Submodule.smul_top_le_comap_smul_top I (LinearMap.mulRight V a) h

theorem mul_mem_mul_smul_top {x y : B} (hx : x ∈ I • (⊤ : Submodule V B))
    (hy : y ∈ J • (⊤ : Submodule V B)) : x * y ∈ (I * J) • (⊤ : Submodule V B) := by
  refine Submodule.smul_induction_on hx (fun a ha b _ => ?_) fun a b ha hb => ?_
  · rw [smul_mul_assoc, Submodule.mul_smul]
    exact Submodule.smul_mem_smul ha (mul_mem_smul_top_left b hy)
  · rw [add_mul]
    exact add_mem ha hb

variable (I B) in
theorem isAdicComplete_of_free [IsAdicComplete I V] [Module.Free V B] [Module.Finite V B] :
    IsAdicComplete I B := by
  let b := Module.Free.chooseBasis V B
  have h : ∀ (J : Ideal V) (x y : B), x ≡ y [SMOD (J • ⊤ : Submodule V B)] ↔
      ∀ i, b.equivFun x i ≡ b.equivFun y i [SMOD (J • ⊤ : Submodule V V)] := fun J x y => by
    simp only [SModEq.sub_mem]
    refine ⟨fun h i => by simpa using apply_mem_of_mem_smul_top (b.coord i) h, fun h => ?_⟩
    rw [← b.sum_repr (x - y)]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (by simpa using h i) trivial
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · exact b.equivFun.injective <| funext fun i =>
      (IsHausdorff.eq_iff_smodEq (I := I)).2 fun k => (h _ _ _).1 (hx k) i
  · choose L hL using fun i => IsPrecomplete.prec' (I := I) (fun k => b.equivFun (f k) i)
      fun hmn => (h _ _ _).1 (hf hmn) i
    exact ⟨b.equivFun.symm L, fun k => (h _ _ _).2 fun i => by
      rw [LinearEquiv.apply_symm_apply]; exact hL i k⟩

theorem exists_idempotent_lift [IsAdicComplete I B] {x : B}
    (hx : x * x - x ∈ I • (⊤ : Submodule V B)) :
    ∃ e : B, e * e = e ∧ x - e ∈ I • (⊤ : Submodule V B) := by
  obtain ⟨f, rfl, hf⟩ : ∃ f : ℕ → B, f 0 = x ∧
      ∀ k, f (k + 1) = f k - (f k + f k - 1) * (f k * f k - f k) :=
    ⟨fun k => Nat.rec x (fun _ y => y - (y + y - 1) * (y * y - y)) k, rfl, fun _ => rfl⟩
  have hle : ∀ {m n : ℕ}, m ≤ n → (I ^ n • ⊤ : Submodule V B) ≤ I ^ m • ⊤ := fun h =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right h)
  have hd : ∀ k, f k * f k - f k ∈ (I ^ (k + 1) • ⊤ : Submodule V B) := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      have h := mul_mem_mul_smul_top ih ih
      rw [← pow_add] at h
      convert mul_mem_smul_top_left (4 • (f k * f k - f k) - 3 • 1)
        (hle (by omega : k + 1 + 1 ≤ _) h) using 1
      simp only [hf, mul_sub, sub_mul, add_mul, mul_add, smul_mul_assoc, one_mul, mul_assoc, smul_sub]
      abel
  have hc : ∀ {m n : ℕ}, m ≤ n → f m ≡ f n [SMOD (I ^ (m + 1) • ⊤ : Submodule V B)] := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, hf, sub_sub_cancel]
      exact mul_mem_smul_top_left _ (hle (by omega) (hd n))
  obtain ⟨e, he⟩ := IsPrecomplete.prec' (I := I) f fun h => (hc h).mono (hle (Nat.le_succ _))
  refine ⟨e, (IsHausdorff.eq_iff_smodEq (I := I)).2 fun k => ?_, ?_⟩
  · have h := SModEq.sub_mem.1 (he k)
    rw [SModEq.sub_mem]
    convert add_mem (sub_mem (sub_mem (hle k.le_succ (hd k)) (mul_mem_smul_top_left e h))
      (mul_mem_smul_top_right (f k) h)) h using 1
    noncomm_ring
  · simpa using SModEq.sub_mem.1 ((hc (Nat.zero_le 1)).trans (he 1))

variable [IsLocalRing V] [Module.Finite V B] {tr : B →ₗ[V] V}

theorem exists_idempotent_rankOne [IsDomain V] [IsAdicComplete (maximalIdeal V) V]
    (h2 : IsUnit (2 : V)) (hc : ∀ a b, tr (a * b) = tr (b * a)) (hg : 1 ∈ goldmanIdeal tr)
    (hs : IsSplitAt tr (maximalIdeal V)) :
    ∃ e : B, tr e = 1 ∧ ∀ w, e * w * e = tr (e * w) • e := by
  have := Goldman.projective hg
  have : Module.Free V B := Module.free_of_flat_of_isLocalRing
  have := isAdicComplete_of_free B (maximalIdeal V)
  obtain ⟨x, h1, hx⟩ : ∃ x : B, tr x = 1 ∧
      ∀ w, x * w * x - tr (x * w) • x ∈ maximalIdeal V • (⊤ : Submodule V B) := by
    obtain ⟨x, hu, hx⟩ := hs
    obtain ⟨c, hc⟩ := (notMem_maximalIdeal.1 hu).exists_left_inv
    refine ⟨c • x, by simpa using hc, fun w => ?_⟩
    convert Submodule.smul_mem _ (c * c) (hx w) using 1
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
    module
  obtain ⟨e, he, hxe⟩ := exists_idempotent_lift (I := maximalIdeal V) (x := x) (by simpa [h1] using hx 1)
  have ht : 1 - tr e ∈ maximalIdeal V := by simpa [h1] using apply_mem_of_mem_smul_top tr hxe
  obtain ⟨c, hce⟩ := (isUnit_of_mem_nonunits_one_sub_self _ ht).exists_left_inv
  have he' : ∀ w, e * (e * w) = e * w := fun w => by rw [← mul_assoc, he]
  let D : B →ₗ[V] B := LinearMap.mulLeftRight V (e, e) - (c • tr ∘ₗ LinearMap.mulLeft V e).smulRight e
  have hD : ∀ w, D w = e * w * e - (c * tr (e * w)) • e := fun _ => rfl
  have hDD : ∀ w, D (D w) = D w := fun w => by
    have h : D e = 0 := by simp [hD, he, hce]
    rw [hD w, map_sub, map_smul, h, smul_zero, sub_zero, hD, ← mul_assoc e _ e, he', hc _ e, he',
      mul_assoc _ e e, he]
  have hDm : ∀ w, D w ∈ maximalIdeal V • (⊤ : Submodule V B) := fun w => by
    have a₁ := sub_mem (sub_mem (hx w) (mul_mem_smul_top_left (e * w) hxe))
      (mul_mem_smul_top_right x (mul_mem_smul_top_right w hxe))
    have a₂ := Submodule.smul_mem_smul (sub_mem (apply_mem_of_mem_smul_top tr
      (mul_mem_smul_top_right w hxe)) (Ideal.mul_mem_left _ (c * tr (e * w)) ht))
      (Submodule.mem_top (R := V) (x := e))
    convert add_mem (add_mem a₁ a₂) (Submodule.smul_mem _ (tr (x * w)) hxe) using 1
    simp only [hD, mul_sub, sub_mul, map_sub]
    linear_combination (norm := module) -(hce • tr (e * w) • e)
  have hD0 : D = 0 := by
    refine LinearMap.range_eq_bot.1 (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal V) _
      (Submodule.fg_range D) ?_ (maximalIdeal_le_jacobson _))
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.range_eq_map, ← Submodule.map_smul'']
    exact ⟨D w, hDm w, hDD w⟩
  have hsq : tr e * tr e = 1 := by
    rw [← Goldman.trace_mulLeftRight hc hg, sub_eq_zero.1 hD0, LinearMap.trace_smulRight]
    simpa [he] using hce
  have ht1 : tr e = 1 := (mul_self_eq_one_iff.1 hsq).resolve_right fun h => by
    rw [h, sub_neg_eq_add, one_add_one_eq_two] at ht
    exact ht h2
  rw [ht1, mul_one] at hce
  exact ⟨e, ht1, fun w => by simpa [hD0, hce, sub_eq_zero] using (hD w).symm⟩

theorem exists_surjective_of_rankOne (hc : ∀ a b, tr (a * b) = tr (b * a)) (hg : 1 ∈ goldmanIdeal tr)
    {e : B} (h1 : tr e = 1) (he : ∀ w, e * w * e = tr (e * w) • e) :
    ∃ (n : ℕ) (ρ : B →ₐ[V] Matrix (Fin n) (Fin n) V),
      Function.Surjective ρ ∧ ∀ z, (ρ z).trace = tr z := by
  have := Goldman.projective hg
  have : Module.Free V B := Module.free_of_flat_of_isLocalRing
  have hee : e * e = e := by simpa [h1] using he 1
  obtain ⟨W, _, _, i, q, hqi, hiq⟩ : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module V W)
      (i : W →ₗ[V] B) (q : B →ₗ[V] W), (∀ w, q (i w) = w) ∧ ∀ x, i (q x) = x * e := by
    refine ⟨LinearMap.range (LinearMap.mulRight V e), inferInstance, inferInstance,
      Submodule.subtype _, LinearMap.rangeRestrict _, ?_, fun _ => rfl⟩
    rintro ⟨_, x, rfl⟩
    exact Subtype.ext (by simp [mul_assoc, hee])
  have : Module.Projective V W := .of_split i q (LinearMap.ext hqi)
  have : Module.Finite V W := .of_surjective q fun w => ⟨_, hqi w⟩
  have : Module.Free V W := Module.free_of_flat_of_isLocalRing
  have hi : ∀ w, i w * e = i w := fun w => by rw [← hiq, hqi]
  let ρ : B →ₐ[V] Module.End V W := .ofLinearMap (((LinearMap.mul V B).compl₂ i).compr₂ q)
    (by ext; simp [hqi]) fun x y => by ext; simp [hiq, mul_assoc, hi]
  have hρ : ∀ x, ρ x = q ∘ₗ LinearMap.mulLeft V x ∘ₗ i := fun _ => rfl
  let b := Module.finBasis V W
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ,
    (LinearMap.toMatrixAlgEquiv b).surjective.comp fun f => ?_, fun z => ?_⟩
  · obtain ⟨ι, _, z, z', h⟩ := hg
    refine ⟨∑ a, i (f (q (z a))) * z' a, LinearMap.ext fun w => ?_⟩
    have key : ∀ v y, i v * y * i w = tr (y * i w) • i v := fun v y => calc
      i v * y * i w = i v * e * y * (i w * e) := by rw [hi, hi]
      _ = i v * (e * (y * i w) * e) := by simp only [mul_assoc]
      _ = _ := by rw [he, hc e, mul_assoc, hi, mul_smul_comm, hi]
    change q ((∑ a, i (f (q (z a))) * z' a) * i w) = f w
    simpa [Finset.sum_mul, key, hqi] using congrArg (fun x => f (q x)) (h (i w)).2
  · refine (LinearMap.trace_eq_matrix_trace V b (ρ z)).symm.trans ?_
    rw [hρ, LinearMap.trace_comp_comm', ← mul_one (tr z), ← h1, ← Goldman.trace_mulLeftRight hc hg]
    congr 1
    ext x
    simp [hiq, mul_assoc]

theorem exists_isSplitting [IsDomain V] [IsAdicComplete (maximalIdeal V) V] {S O : Type} [CommRing S]
    [Algebra S V] [Ring O] [Algebra S O] [Module.Finite S O] {tr : O →ₗ[S] S} {P : Ideal S}
    (hP : ∀ s, algebraMap S V s ∈ maximalIdeal V ↔ s ∈ P) (h2 : 2 ∉ P)
    (hc : ∀ a b, tr (a * b) = tr (b * a)) (hg : ¬ goldmanIdeal tr ≤ P) (hs : IsSplitAt tr P) :
    ∃ (n : ℕ) (ρ : O →ₐ[S] Matrix (Fin n) (Fin n) V), n ≠ 0 ∧ IsSplitting tr ρ := by
  have hu : ∀ s ∉ P, IsUnit (algebraMap S V s) := fun s h => notMem_maximalIdeal.1 (mt (hP s).1 h)
  obtain ⟨s, hg, hsP⟩ := SetLike.not_le_iff_exists.1 hg
  have hg' := Goldman.one_mem_baseChange V hg (hu s hsP)
  have hc' := Goldman.baseChange_comm V hc
  have ht : ∀ (v : V) z, Module.Dual.baseChange V tr (v ⊗ₜ z) = tr z • v := fun v z => by simp
  have hs' : IsSplitAt (Module.Dual.baseChange V tr) (maximalIdeal V) := by
    obtain ⟨e, h1, he⟩ := hs
    have hm : ∀ v : V, ∀ x ∈ P • (⊤ : Submodule S O),
        v ⊗ₜ x ∈ maximalIdeal V • (⊤ : Submodule V (V ⊗[S] O)) := fun v x hx => by
      refine Submodule.smul_induction_on hx (fun a ha y _ => ?_) fun a b ha hb => ?_
      · rw [tmul_smul, ← algebraMap_smul V a]
        exact Submodule.smul_mem_smul ((hP a).2 ha) trivial
      · rw [tmul_add]
        exact add_mem ha hb
    refine ⟨1 ⊗ₜ e, by rwa [ht, ← Algebra.algebraMap_eq_smul_one, hP], fun w => ?_⟩
    induction w using TensorProduct.inductionOn with
    | tmul v w => simpa [tmul_sub, smul_tmul'] using hm v _ (he w)
    | add a b ha hb =>
      convert add_mem ha hb using 1
      simp only [mul_add, add_mul, map_add, add_smul]
      abel
  obtain ⟨e, h1, he⟩ := exists_idempotent_rankOne (by simpa only [map_ofNat] using hu 2 h2) hc' hg' hs'
  obtain ⟨n, ρ, hρ, htr⟩ := exists_surjective_of_rankOne hc' hg' h1 he
  refine ⟨n, (ρ.restrictScalars S).comp Algebra.TensorProduct.includeRight, ?_, fun z => ?_, ?_⟩
  · rintro rfl
    simpa [h1] using htr e
  · exact (htr _).trans ((ht 1 z).trans (Algebra.algebraMap_eq_smul_one _).symm)
  · refine Submodule.eq_top_iff'.2 (hρ.forall.2 fun w => ?_)
    induction w using TensorProduct.inductionOn with
    | tmul v w =>
      rw [tmul_eq_smul_one_tmul, map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
    | add a b ha hb =>
      rw [map_add]
      exact add_mem ha hb

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Brauer
