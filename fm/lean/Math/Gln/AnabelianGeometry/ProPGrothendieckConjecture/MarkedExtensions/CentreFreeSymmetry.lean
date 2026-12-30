import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Extension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n r : ℕ} {X : HyperbolicMarkedExtension p g n} {Y : HyperbolicMarkedExtension p g (n + r)} {A A' : Type}
theorem conjugateByFibre_of_eq {α β : A → X.E} (h : ∀ a, α a = β a) : X.ConjugateByFibre α β := ⟨1, fun a => by simp [h]⟩
theorem towerProjection_tr {α β γ : A → X.E} (h : X.ConjugateByFibre α β) (h' : X.ConjugateByFibre β γ) : X.ConjugateByFibre α γ := by
  obtain ⟨q, h⟩ := h; obtain ⟨q', h'⟩ := h'
  exact ⟨q * q', fun a => by rw [h, h', map_mul]; group⟩
theorem Sm_symm₂ {α β : A → X.E} (h : X.ConjugateByFibre α β) : X.ConjugateByFibre β α := by
  obtain ⟨q, h⟩ := h
  exact ⟨q⁻¹, fun a => by rw [h, map_inv]; group⟩
theorem towerProjection_co {α β : A → X.E} (h : X.ConjugateByFibre α β) (f : A' → A) : X.ConjugateByFibre (α ∘ f) (β ∘ f) := h.imp fun _ h a => h (f a)
theorem towerProjection_up (h : X.HasInfiniteOrderExponent) (U : Up X) : U.fo.HasInfiniteOrderExponent := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨e, rfl⟩ := X.M.surj x
  exact ⟨e, hx⟩
theorem towerProjection_in (t : MovingCuspTower X r Y) (h : X.HasInfiniteOrderExponent) : Y.HasInfiniteOrderExponent := by
  induction t with
  | base => exact h
  | up t U ih => exact towerProjection_up ih U
theorem proj_eq_of_ne_last_of_image_eq (t : MovingCuspTower X r Y) : (∀ i k e e', Y.M.π e = Y.M.π e' → X.M.π (t.pj i e) = X.M.π (t.pj k e')) ∧
    ∀ i, i ≠ Fin.last r → ∀ e e', Y.M.π e = Y.M.π e' → t.pj i e = t.pj i e' := by
  induction t with
  | base => exact ⟨fun _ _ _ _ h => h, fun i h => (h (Fin.eq_zero i)).elim⟩
  | up t U ih =>
    constructor
    · intro i k e e' h
      have h : U.A.N.π e = U.A.N.π e' := h
      have b := U.A.base e
      have b' := U.A.base e'
      simp only [MonoidHom.id_apply] at b b'
      induction i using Fin.lastCases <;> induction k using Fin.lastCases <;> simp only [pj_up_castSucc, pj_up_last] <;> refine ih.1 _ _ _ _ ?_
      exacts [b.trans ((congrArg _ h).trans b'.symm), b.trans (congrArg _ h), (congrArg _ h).trans b'.symm, congrArg _ h]
    · intro i hi e e' h
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      rw [pj_up_castSucc]
      exact congrArg (t.pj i) h
theorem Sm_pj_comp_of_conj (t : MovingCuspTower X r Y) {α β : A → Y.E} {y : Y.E} (hy : X.M.π (t.pj 0 y) = 1) (h : ∀ a, α a = y * β a * y⁻¹) (i) : X.ConjugateByFibre (t.pj i ∘ α) (t.pj i ∘ β) := by
  obtain ⟨q, hq⟩ := (X.M.ex (t.pj i y)).1 (((proj_eq_of_ne_last_of_image_eq t).1 i 0 y y rfl).trans hy)
  exact ⟨q, fun a => by simp [h, hq]⟩
theorem base_proj_zero_fibre_eq_one (t : MovingCuspTower X r Y) (q : Y.F) : X.M.π (t.pj 0 (Y.M.j q)) = 1 := by
  rw [(proj_eq_of_ne_last_of_image_eq t).1 0 0 _ 1 (by rw [Mx_proj_comp_j, map_one]), map_one, map_one]
theorem Sm_pj_comp_of_Sm (t : MovingCuspTower X r Y) {α β : A → Y.E} (h : Y.ConjugateByFibre α β) (i) : X.ConjugateByFibre (t.pj i ∘ α) (t.pj i ∘ β) :=
  let ⟨q, h⟩ := h; Sm_pj_comp_of_conj t (base_proj_zero_fibre_eq_one t q) h i
theorem pj_f_eq_pj_pi_of_ne_last (t : MovingCuspTower X r Y) (U : Up Y) (i) (hi : i ≠ Fin.last r) (e) : t.pj i (U.A.f e) = t.pj i (U.A.N.π e) := (proj_eq_of_ne_last_of_image_eq t).2 i hi _ _ (U.A.base e)
theorem proj_zero_up_eq (t : MovingCuspTower X r Y) (U : Up Y) (e) : (t.up U).pj 0 e = t.pj 0 (U.A.N.π e) := by
  have := pj_up_castSucc t U 0
  rw [Fin.castSucc_zero] at this
  rw [this]; rfl
theorem eq_one_of_forall_commute_tower (t : MovingCuspTower X r Y) (y : Y.E) (hy : X.M.π (t.pj 0 y) = 1) (h : ∀ b, Commute (Y.M.π y) b) : Y.M.π y = 1 := by
  induction t with
  | base => exact hy
  | @up r Y t U ih =>
    rw [proj_zero_up_eq] at hy
    have h : ∀ b, Commute (U.A.N.π y) b := h
    refine Mx_eq_one_of_centralizes_j Y.M (unitriangular_CU_holds p g _ Y.F Y.M.S Y.hy).1 _ (ih _ hy fun b => ?_) fun q => by rw [mul_inv_eq_iff_eq_mul]; exact h _
    obtain ⟨e, rfl⟩ := Y.M.surj b
    exact (h e).map Y.M.π
theorem Is_refl₂ : IsMarkedExtensionIso₂ X X (.refl _) (.refl _) := ⟨fun _ => rfl, fun _ => rfl, .refl _, fun _ => rfl, fun i => ⟨i, IsConj.refl _⟩, fun _ _ _ _ => rfl⟩
theorem swapAdjacentPoints_of_lemmas (l1 : L1) (l2 : L2) : SwapAdjacentPoints := by
  intro p _ g n X r Y t k hi hU
  have lo : ∀ {r} {Y : HyperbolicMarkedExtension p g (n + r)} (t : MovingCuspTower X r Y) (U : Up Y) (s : U.E → U.E), (∀ x, U.A.N.π (s x) = U.A.f x) → Y.ConjugateByFibre (U.A.f ∘ s) U.A.N.π →
      ∀ i, X.ConjugateByFibre ((t.up U).pj (Equiv.swap (Fin.last r).castSucc (Fin.last _) i) ∘ s) ((t.up U).pj i) := by
    intro r Y t U s h1 h2 i
    induction i using Fin.lastCases with
    | last => rw [Equiv.swap_apply_right, pj_up_castSucc, pj_up_last]; exact conjugateByFibre_of_eq fun a => congrArg (t.pj _) (h1 a)
    | cast i =>
      by_cases h : i = Fin.last r
      · rw [h, Equiv.swap_apply_left, pj_up_castSucc, pj_up_last]; exact Sm_pj_comp_of_Sm t h2 _
      · rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h) (Fin.castSucc_ne_last i), pj_up_castSucc]
        exact conjugateByFibre_of_eq fun a => (congrArg (t.pj i) (h1 a)).trans (pj_f_eq_pj_pi_of_ne_last t U i h a)
  have hi' : ∀ {r} {Y : HyperbolicMarkedExtension p g (n + r)} (t : MovingCuspTower X r Y) (U : Up Y) (a b : Fin (r + 1)) (s : Y.E → Y.E) (Θ : U.E → U.E), (∀ x, U.A.N.π (Θ x) = s (U.A.N.π x)) →
      (∀ i, X.ConjugateByFibre (t.pj (Equiv.swap a b i) ∘ s) (t.pj i)) → X.ConjugateByFibre (t.pj (Fin.last _) ∘ U.A.f ∘ Θ) (t.pj (Fin.last _) ∘ U.A.f) →
      ∀ i, X.ConjugateByFibre ((t.up U).pj (Equiv.swap a.castSucc b.castSucc i) ∘ Θ) ((t.up U).pj i) := by
    intro r Y t U a b s Θ h1 h2 h3 i
    induction i using Fin.lastCases with
    | last => rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last a).symm (Fin.castSucc_ne_last b).symm, pj_up_last]; exact h3
    | cast i =>
      rw [(Fin.castSucc_injective _).swap_apply, pj_up_castSucc, pj_up_castSucc]
      exact towerProjection_tr (conjugateByFibre_of_eq fun x => congrArg (t.pj _) (h1 x)) (towerProjection_co (h2 i) U.A.N.π)
  induction t with
  | base => exact k.elim0
  | @up r Y t U ih =>
    induction k using Fin.lastCases with
    | last =>
      obtain ⟨V⟩ := hU
      obtain ⟨s, -, h1, h2, -⟩ := l1 p g _ Y U V (towerProjection_in t hi)
      exact ⟨s, lo t U s h1 h2, fun h => (h rfl).elim⟩
    | cast k =>
      rw [Fin.succ_castSucc]
      by_cases h : k.succ = Fin.last r
      · cases t with
        | base => exact k.elim0
        | @up r Y t U' =>
          obtain rfl : k = Fin.last r := Fin.succ_injective _ h
          obtain ⟨s, Θ, h1, h2, h3, h4⟩ := l1 p g _ Y U' U (towerProjection_in t hi)
          refine ⟨Θ, hi' (r := r + 1) (t.up U') U (Fin.last r).castSucc (Fin.last _) s Θ h3.2.1 (lo t U' s h1 h2) ?_, fun _ => ⟨s, h3⟩⟩
          rw [pj_up_last]
          exact conjugateByFibre_of_eq fun a => congrArg (t.pj _) (h4 a)
      · obtain ⟨s, h1, h2⟩ := ih k ⟨U⟩
        obtain ⟨b, h2⟩ := h2 h
        obtain ⟨Θ, h3, h4⟩ := l2 p g _ Y Y U U b s (towerProjection_in t hi) h2
        refine ⟨Θ, hi' t U _ _ s Θ h3.2.1 h1 ?_, fun _ => ⟨s, h3⟩⟩
        have := h1 (Fin.last r)
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last k).symm (Ne.symm h)] at this
        exact towerProjection_tr (conjugateByFibre_of_eq fun a => congrArg (t.pj _) (h4 a)) (towerProjection_co this U.A.f)
theorem Tg_ker_comp {G H K : Type} [Group G] [TopologicalSpace G] [Pf G] [Group H] [TopologicalSpace H] [Pf H] [Group K] [TopologicalSpace K] [Pf K]
    (β : G →ₜ* H) (π : H →ₜ* K) (hs : Function.Surjective β) (h1 : IsTopologicallyFinitelyGenerated₂ β.toMonoidHom.ker) (h2 : IsTopologicallyFinitelyGenerated₂ π.toMonoidHom.ker) : IsTopologicallyFinitelyGenerated₂ (π.comp β).toMonoidHom.ker := by
  classical
  obtain ⟨S, h1⟩ := h1; obtain ⟨T, h2⟩ := h2
  choose s hs using hs
  refine ⟨S ∪ T.image s, Set.Subset.antisymm (fun x hx => ?_) (closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le _).2 fun x hx => ?_))
    (isClosed_singleton.preimage (π.comp β).continuous))⟩
  · let D := (Subgroup.closure ((S ∪ T.image s : Finset G) : Set G)).topologicalClosure
    have c : IsClosed (D.map β.toMonoidHom : Set H) := ((Subgroup.isClosed_topologicalClosure _).isCompact.image β.continuous).isClosed
    obtain ⟨d, d1, d2⟩ : β x ∈ D.map β.toMonoidHom := closure_minimal (SetLike.coe_subset_coe.2 ((Subgroup.closure_le (D.map β.toMonoidHom)).2 fun y hy =>
      ⟨s y, subset_closure (Subgroup.subset_closure (by simp; exact .inr ⟨y, hy, rfl⟩)), hs y⟩)) c (h2.le hx)
    have d2 : β d = β x := d2
    have : d⁻¹ * x ∈ D := closure_mono (SetLike.coe_subset_coe.2 (Subgroup.closure_mono (by simp))) (h1.le (show β (d⁻¹ * x) = 1 by simp [d2]))
    have := D.mul_mem d1 this
    rwa [mul_inv_cancel_left] at this
  · rcases Finset.mem_union.1 hx with h | h
    · have : β x = 1 := h1.ge (subset_closure (Subgroup.subset_closure h))
      change π (β x) = 1
      rw [this, map_one]
    · obtain ⟨y, a, rfl⟩ := Finset.mem_image.1 h
      change π (β (s y)) = 1
      rw [hs]; exact h2.ge (subset_closure (Subgroup.subset_closure a))
theorem Tg_ker_projection (X : HyperbolicMarkedExtension p g n) : IsTopologicallyFinitelyGenerated₂ X.M.π.toMonoidHom.ker := by
  classical
  have d := surfaceGroupBasicProperties_holds.1 p g n X.F X.M.S
  have f : (Set.range X.M.S.a ∪ Set.range X.M.S.b ∪ Set.range fun i => X.M.S.c i (ofAdd 1)).Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  refine ⟨f.toFinset.image X.M.j, ?_⟩
  rw [Finset.coe_image, Set.Finite.coe_toFinset]
  erw [← MonoidHom.map_closure X.M.j.toMonoidHom, Subgroup.coe_map, X.M.j.continuous.isClosedMap.closure_image_eq_of_continuous X.M.j.continuous, d.closure_eq]
  ext e; simpa using X.M.ex e
theorem movingCuspTowerStatement_of (uf : MovingCuspBasicProperties) (l1 : L1) (r1 : R1) : MovingCuspTowerStatement := by
  intro p _ g n X r Y t A _ _ _ α β hi hU hs hk h
  induction t with
  | base =>
    obtain ⟨q, hq⟩ := h 0
    exact ⟨X.M.j q, Mx_proj_comp_j _ _, hq⟩
  | @up r Y t U ih =>
    obtain ⟨V⟩ := hU
    obtain ⟨s, -, h1, -⟩ := l1 p g _ Y U V (towerProjection_in t hi)
    have e : U.A.f = U.A.N.π.comp (s : U.E →ₜ* U.E) := by ext x; exact (h1 x).symm
    have k1 := Tg_ker_projection U.fo
    have k2 : IsTopologicallyFinitelyGenerated₂ U.A.f.toMonoidHom.ker := e ▸ Tg_ker_comp (s : U.E →ₜ* U.E) _ s.surjective ⟨∅, by rw [(MonoidHom.ker_eq_bot_iff _).2 s.injective]; simp⟩ k1
    have sf : Function.Surjective U.A.f := e ▸ U.A.N.surj.comp s.surjective
    have lo : ∀ i, X.ConjugateByFibre (t.pj i ∘ U.A.N.π.comp α) (t.pj i ∘ U.A.N.π.comp β) := fun i => by
      have := h i.castSucc; rwa [pj_up_castSucc] at this
    obtain ⟨u, u1, u2⟩ := ih (U.A.N.π.comp α) (U.A.N.π.comp β) ⟨U⟩ (U.A.N.surj.comp hs) (Tg_ker_comp β _ hs hk k1) lo
    obtain ⟨v, v1, v2⟩ := ih (U.A.f.comp α) (U.A.f.comp β) ⟨U⟩ (sf.comp hs) (Tg_ker_comp β _ hs hk k2) fun i => by
      by_cases c : i = Fin.last r
      · have := h (Fin.last _); rw [pj_up_last] at this; rw [c]; exact this
      · exact towerProjection_tr (conjugateByFibre_of_eq fun a => pj_f_eq_pj_pi_of_ne_last t U i c _) (towerProjection_tr (lo i) (conjugateByFibre_of_eq fun a => (pj_f_eq_pj_pi_of_ne_last t U i c _).symm))
    have u2 : ∀ a, U.A.N.π (α a) = u * U.A.N.π (β a) * u⁻¹ := u2
    have v2 : ∀ a, U.A.f (α a) = v * U.A.f (β a) * v⁻¹ := v2
    have uv : Y.M.π (v⁻¹ * u) = 1 := eq_one_of_forall_commute_tower t _ (by simp [u1, v1]) fun b => by
      obtain ⟨a, rfl⟩ := (Y.M.surj.comp (U.A.N.surj.comp hs)) b
      have b1 : Y.M.π (U.A.f (α a)) = Y.M.π (U.A.N.π (α a)) := U.A.base _
      have b2 : Y.M.π (U.A.f (β a)) = Y.M.π (U.A.N.π (β a)) := U.A.base _
      rw [u2, v2] at b1
      simp only [map_mul, map_inv, b2] at b1
      change Y.M.π _ * Y.M.π (U.A.N.π (β a)) = Y.M.π (U.A.N.π (β a)) * _
      rw [map_mul, map_inv, mul_assoc, ← inv_mul_cancel_right (Y.M.π u * _) (Y.M.π u), ← b1]; group
    obtain ⟨y, y1, y2⟩ := (uf p g _ Y U).1 u v (by rw [map_mul, map_inv, inv_mul_eq_one] at uv; exact uv.symm)
    let α' : A →ₜ* U.E := ⟨(MulAut.conj y⁻¹).toMonoidHom.comp α.toMonoidHom, (continuous_const.mul α.continuous).mul continuous_const⟩
    have ea : ∀ a, α' a = y⁻¹ * α a * y⁻¹⁻¹ := fun _ => rfl
    obtain ⟨q, hq⟩ := r1 p g _ Y U A α' β (towerProjection_in t hi) hs hk fun a => by
      simp only [ea, map_mul, map_inv, y1, y2, u2, v2]; constructor <;> group
    refine ⟨y * U.A.N.j q, by rw [proj_zero_up_eq, map_mul, Mx_proj_comp_j, mul_one, y1, u1], fun a => ?_⟩
    have : y⁻¹ * α a * y⁻¹⁻¹ = U.A.N.j q * β a * (U.A.N.j q)⁻¹ := hq a
    rw [show α a = y * (y⁻¹ * α a * y⁻¹⁻¹) * y⁻¹ by group, this]; group
theorem movingCuspTower_unique_up_to_iso (l2 : L2) (hi : X.HasInfiniteOrderExponent) (t : MovingCuspTower X r Y) : ∀ Y' (t' : MovingCuspTower X r Y'), ∃ b Θ, IsMarkedExtensionIso₂ Y Y' b Θ ∧ ∀ i e, t'.pj i (Θ e) = t.pj i e := by
  induction t with
  | base => intro Y' t'; cases t'; exact ⟨_, _, Is_refl₂, fun _ _ => rfl⟩
  | @up r Y t U ih =>
    intro Y' t'
    cases t' with
    | @up _ Y' t' U' =>
    obtain ⟨b, s, h1, h2⟩ := ih Y' t'
    obtain ⟨Θ, h3, h4⟩ := l2 p g _ Y Y' U U' b s (towerProjection_in t hi) h1
    refine ⟨s, Θ, h3, fun i e => ?_⟩
    induction i using Fin.lastCases with
    | last => rw [pj_up_last, pj_up_last]; exact (congrArg (t'.pj _) (h4 e)).trans (h2 _ _)
    | cast i => rw [pj_up_castSucc, pj_up_castSucc]; exact (congrArg (t'.pj _) (h3.2.1 e)).trans (h2 _ _)
theorem sym_of (l2 : L2) (aj : SwapAdjacentPoints) (rg : MovingCuspTowerStatement) : TowersUniqueAndSymmetric := by
  intro p _ g n X r Y Y' t t' σ hi hU
  obtain ⟨-, Θ, -, h⟩ := movingCuspTower_unique_up_to_iso l2 hi t Y' t'
  have k : ∃ Ξ : Y.E ≃ₜ* Y.E, ∀ i, X.ConjugateByFibre (t.pj (σ i) ∘ Ξ) (t.pj i) := by
    have m : σ ∈ Submonoid.closure (Set.range fun i : Fin r => Equiv.swap i.castSucc i.succ) := by rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction m using Submonoid.closure_induction with
    | mem _ h => obtain ⟨k, rfl⟩ := h; exact (aj p g n X r Y t k hi hU).imp fun _ h => h.1
    | one => exact ⟨.refl _, fun i => conjugateByFibre_of_eq fun _ => rfl⟩
    | mul a b _ _ ha hb =>
      obtain ⟨u, ha⟩ := ha; obtain ⟨v, hb⟩ := hb
      exact ⟨v.trans u, fun i => towerProjection_tr (towerProjection_co (ha (b i)) v) (hb i)⟩
  obtain ⟨Ξ, k⟩ := k
  have k1 : ∀ i, X.ConjugateByFibre (t'.pj (σ i) ∘ Ξ.trans Θ) (t.pj i) := fun i => towerProjection_tr (conjugateByFibre_of_eq fun a => h _ _) (k i)
  refine ⟨Ξ.trans Θ, k1, fun Θ' h' => ?_⟩
  obtain ⟨y, y1, y2⟩ := rg p g n X r Y t Y.E (ContinuousMonoidHom.comp (Θ.symm : Y'.E →ₜ* Y.E) Θ') (Ξ : Y.E →ₜ* Y.E) hi hU Ξ.surjective
    ⟨∅, by rw [(MonoidHom.ker_eq_bot_iff _).2 Ξ.injective]; simp⟩ fun i => by
      obtain ⟨i, rfl⟩ := σ.surjective i
      exact towerProjection_tr (towerProjection_tr (conjugateByFibre_of_eq fun a => (h _ _).symm.trans (congrArg _ (Θ.apply_symm_apply _))) (h' i)) (Sm_symm₂ (k i))
  refine ⟨Θ y, by rw [h, y1], fun e => ?_⟩
  have : Θ.symm (Θ' e) = y * Ξ e * y⁻¹ := y2 e
  rw [← Θ.apply_symm_apply (Θ' e), this, map_mul, map_mul, map_inv]; rfl
end ProPGrothendieck.MarkedExtensions₂
