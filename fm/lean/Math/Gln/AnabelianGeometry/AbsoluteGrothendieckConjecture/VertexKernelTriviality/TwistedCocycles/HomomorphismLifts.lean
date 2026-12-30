import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.CocycleCount

namespace AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.ProLQuotients
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] (U : Subgroup F)

theorem finite_locallyConstant_hom_of_free {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (hU : IsOpen (U : Set F))
    (P : Type) [Group P] [Finite P] : Finite {s : U →* P // IsLocallyConstant s} := by
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have := gr_W_finite (F ⧸ U) P
  refine Finite.of_injective (fun (s : {s : U →* P // IsLocallyConstant s}) (i : Fin (r + 1)) =>
    gr_hom (cosetCocycle U s.1) (subgroup_hom_cocycle_mul U s.1) (e i)) fun s s' h => ?_
  obtain ⟨T0, -, hu⟩ := he (gr_W (F ⧸ U) P) fun i => gr_hom (cosetCocycle U s.1) (subgroup_hom_cocycle_mul U s.1) (e i)
  have h1 := hu _ ⟨gr_T_lc U hU s.1 s.2, fun i => rfl⟩
  have h2 := hu _ ⟨gr_T_lc U hU s'.1 s'.2, fun i => (congrFun h i).symm⟩
  have h3 := h1.trans h2.symm
  refine Subtype.ext (MonoidHom.ext fun u => ?_)
  rw [← cosetCocycle_base_coset U s.1 u, ← cosetCocycle_base_coset U s'.1 u]
  exact congrArg (fun w : gr_W (F ⧸ U) P => w.left ((1 : F) : F ⧸ U)) (DFunLike.congr_fun h3 (u : F))

theorem left_eq_section_mul_restriction {P : Type} [Group P] (S : F →* gr_W (F ⧸ U) P) (hS : ∀ f : F, (S f).right = gr_rho f)
    (f : F) (a : F ⧸ U) : (S f).left a = (S (gr_sec U a)).left a *
      gr_res S hS U ((1 : F) : F ⧸ U) (gr_fix U) ⟨_, gr_mem U f a⟩ *
        ((S (gr_sec U (f⁻¹ • a))).left (f⁻¹ • a))⁻¹ := by
  apply eq_mul_inv_of_mul_eq
  have e1 : f * gr_sec U (f⁻¹ • a) = gr_sec U a * ((gr_sec U a)⁻¹ * f * gr_sec U (f⁻¹ • a)) := by group
  have e2 := wreath_hom_left_mul_cocycle S hS f (gr_sec U (f⁻¹ • a)) a
  rw [e1, wreath_hom_left_mul_cocycle S hS, gr_sec_inv] at e2
  exact e2.symm

theorem exists_lift_with_prescribed_generators {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (hU : IsOpen (U : Set F))
    (P Q : Type) [Group P] [Group Q] [Finite P] [Finite Q] (π : P →* Q)
    (t : U →* Q) (ht : IsLocallyConstant t) (v : Fin (r + 1) → (F ⧸ U) → P)
    (hv : ∀ (i : Fin (r + 1)) (a : F ⧸ U), π (v i a) = cosetCocycle U t (e i) a) :
    ∃ S : F →* gr_W (F ⧸ U) P, IsLocallyConstant S ∧ (∀ f : F, (S f).right = gr_rho f) ∧
      (∀ i : Fin (r + 1), (S (e i)).left = v i) ∧ ∀ (f : F) (a : F ⧸ U), π ((S f).left a) = cosetCocycle U t f a := by
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have := gr_W_finite (F ⧸ U) P
  have := gr_W_finite (F ⧸ U) Q
  set T := gr_hom (cosetCocycle U t) (subgroup_hom_cocycle_mul U t) with hT
  have hTl : IsLocallyConstant T := gr_T_lc U hU t ht
  obtain ⟨S, ⟨hSl, hSe⟩, -⟩ := he (gr_W (F ⧸ U) P) fun i => ⟨v i, (T (e i)).right⟩
  let Pm : gr_W (F ⧸ U) P →* gr_W (F ⧸ U) Q :=
    SemidirectProduct.map (π.compLeft (F ⧸ U)) (MonoidHom.id _) (fun g => by ext n a; rfl)
  have hPm : Pm.comp S = T := by
    obtain ⟨T0, -, hu⟩ := he (gr_W (F ⧸ U) Q) fun i => T (e i)
    have h1 := hu (Pm.comp S) ⟨by rw [MonoidHom.coe_comp]; exact hSl.comp _, fun i => by
      rw [MonoidHom.comp_apply, hSe i]
      refine SemidirectProduct.ext (funext fun a => ?_) rfl
      exact hv i a⟩
    have h2 := hu T ⟨hTl, fun i => rfl⟩
    rw [h1, h2]
  refine ⟨S, hSl, fun f => ?_, fun i => by rw [hSe i], fun f a => ?_⟩
  · exact congrArg (fun w : gr_W (F ⧸ U) Q => w.right) (DFunLike.congr_fun hPm f)
  · exact congrArg (fun w : gr_W (F ⧸ U) Q => w.left a) (DFunLike.congr_fun hPm f)

theorem transferCocycle_section_eq_one {Q : Type} [Group Q] (t : U →* Q) (a : F ⧸ U) : cosetCocycle U t (gr_sec U a) a = 1 := by
  unfold cosetCocycle
  rw [← map_one t]
  congr 1
  apply Subtype.ext
  simp only
  rw [gr_sec_inv, gr_sec_one]
  simp

theorem card_ker_pow_le_card_lifts {r : ℕ} (e : Fin (r + 1) → F) (he : FreeAll e) (hU : IsOpen (U : Set F))
    (P Q : Type) [Group P] [Group Q] [Finite P] [Finite Q] (π : P →* Q) (hπ : Function.Surjective π)
    (t : U →* Q) (ht : IsLocallyConstant t) : Nat.card π.ker ^ (U.index * r + 1) ≤
      Nat.card {s : U →* P // IsLocallyConstant s ∧ ∀ u : U, π (s u) = t u} := by
  classical
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have := finite_locallyConstant_hom_of_free U e he hU P
  have : Finite {s : U →* P // IsLocallyConstant s ∧ ∀ u : U, π (s u) = t u} :=
    Finite.of_injective (fun s => (⟨s.1, s.2.1⟩ : {s : U →* P // IsLocallyConstant s}))
      fun s s' h => Subtype.ext (Subtype.mk.inj h)
  have hex := fun k : Fin (r + 1) → (F ⧸ U) → π.ker => exists_lift_with_prescribed_generators U e he hU P Q π t ht
    (fun i a => (k i a : P) * Function.surjInv hπ (cosetCocycle U t (e i) a)) fun i a => by
      rw [map_mul, MonoidHom.mem_ker.1 (k i a).2, one_mul, Function.surjInv_eq hπ]
  choose S hSl hSr hSe hSp using hex
  let Φ : (Fin (r + 1) → (F ⧸ U) → π.ker) → {s : U →* P // IsLocallyConstant s ∧ ∀ u : U, π (s u) = t u} ×
      ({a : F ⧸ U // a ≠ ((1 : F) : F ⧸ U)} → π.ker) := fun k =>
    (⟨gr_res (S k) (hSr k) U ((1 : F) : F ⧸ U) (gr_fix U),
      ((hSl k).comp_continuous continuous_subtype_val).comp
        (fun w : gr_W (F ⧸ U) P => w.left ((1 : F) : F ⧸ U)),
      fun u => by rw [gr_res_apply, hSp, cosetCocycle_base_coset]⟩,
    fun a => ⟨(S k (gr_sec U a)).left a, by rw [MonoidHom.mem_ker, hSp, transferCocycle_section_eq_one]⟩)
  have hΦ : Function.Injective Φ := by
    intro k k' h
    have h1 : gr_res (S k) (hSr k) U ((1 : F) : F ⧸ U) (gr_fix U) =
      gr_res (S k') (hSr k') U ((1 : F) : F ⧸ U) (gr_fix U) := congrArg (fun z => z.1.1) h
    have h2 : ∀ a : F ⧸ U, (S k (gr_sec U a)).left a = (S k' (gr_sec U a)).left a := fun a => by
      by_cases ha : a = ((1 : F) : F ⧸ U)
      · rw [ha, gr_sec_one, map_one, map_one]
      · exact congrArg (fun z => (z.2 ⟨a, ha⟩ : P)) h
    funext i a
    have h3 : (S k (e i)).left a = (S k' (e i)).left a := by
      rw [left_eq_section_mul_restriction U _ (hSr k), left_eq_section_mul_restriction U _ (hSr k'), h1, h2, h2]
    rw [hSe, hSe] at h3
    exact Subtype.ext (mul_right_cancel h3)
  have hc := Nat.card_le_card_of_injective Φ hΦ
  have hd1 : 1 ≤ U.index := Nat.one_le_iff_ne_zero.2 (Subgroup.index_ne_zero_of_finite)
  have hX : Nat.card (F ⧸ U) = U.index := rfl
  have hX' : Nat.card {a : F ⧸ U // a ≠ ((1 : F) : F ⧸ U)} = U.index - 1 := by
    have := Fintype.ofFinite (F ⧸ U)
    rw [← hX, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun, hX, hX', Nat.card_fin, ← pow_mul] at hc
  have he2 : U.index * (r + 1) = (U.index * r + 1) + (U.index - 1) := by
    rw [Nat.mul_succ]; generalize U.index * r = k; omega
  rw [he2, pow_add] at hc
  exact Nat.le_of_mul_le_mul_right hc (pow_pos Nat.card_pos _)

end
end AbsoluteGrothendieck.VertexKernelTriviality.TwistedCocycles₂
