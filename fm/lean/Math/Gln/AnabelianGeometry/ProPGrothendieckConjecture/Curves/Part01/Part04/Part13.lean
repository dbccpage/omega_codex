import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part04.Part12

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S
open scoped Pointwise
variable {p : ℕ} {X : S.CharPTower p} {V : Subgroup X.F} {W W' : ValuationSubring X.E} {a b s s' t : X.E} {γ : X.F} {I : Type} {S : I → ValuationSubring X.E} {σ : X.k ≃+* X.k} {β : X.E → X.E}
def carriesPlaceOnLevel (V : Subgroup X.F) (β : X.E → X.E) (W W' : ValuationSubring X.E) : Prop := ∀ a ∈ levelSubfield X V, β a ∈ W' ↔ a ∈ W
def levelRingHom (B : IsLevelMapOver X V σ β) : levelSubfield X V →+* X.E where
  toFun a := β a
  map_one' := by simpa using B.2.1 1
  map_zero' := by simpa using B.2.1 0
  map_mul' a b := (B.2.2 _ _ a.2 b.2).2
  map_add' a b := (B.2.2 _ _ a.2 b.2).1
theorem valuation_eq_one_of_mem_of_inv_mem₇ (n : a ≠ 0) (u : a ∈ W) (v : a⁻¹ ∈ W) : W.valuation a = 1 := ((W.valuation_le_one_iff _).2 u).eq_of_not_lt fun l => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).elim n (· v)
theorem exists_smul_eq_or_of_not_mem {A C : ValuationSubring X.E} (w : IsPlaceTrivialOnConstants X.k W) (r : ∀ W, PlaceCondition X V ![A, C] W → a ∈ W) (n : a ∉ W) : (∃ γ ∈ V, γ • A = W) ∨ ∃ γ ∈ V, γ • C = W :=
  ((placeCondition_or_exists_smul_eq V ![A, C] w).resolve_left fun o => n (r W o)).elim (Fin.forall_fin_two.2 ⟨.inl, .inr⟩)
section
variable (B : IsLevelMapOver X V σ β) (u : a ∈ levelSubfield X V)
include B u
theorem beta_sub_algebraMap (c : X.k) : β (a - algebraMap _ _ c) = β a - algebraMap _ _ (σ c) := (map_sub (levelRingHom B) ⟨a, u⟩ ⟨_, algebraMap_mem_levelSubfield c⟩).trans (congrArg _ (B.2.1 c))
theorem levelMap_div (v : b ∈ levelSubfield X V) : β (a / b) = β a / β b := map_div₀ (levelRingHom B) ⟨a, u⟩ ⟨b, v⟩
theorem levelMap_inv : β a⁻¹ = (β a)⁻¹ := map_inv₀ (levelRingHom B) ⟨a, u⟩
theorem beta_pow₂ (n : ℕ) : β (a ^ n) = β a ^ n := map_pow (levelRingHom B) ⟨a, u⟩ n
theorem beta_zpow (n : ℤ) : β (a ^ n) = β a ^ n := map_zpow₀ (levelRingHom B) ⟨a, u⟩ n
theorem levelMap_eq_zero_iff : β a = 0 ↔ a = 0 := (map_eq_zero (levelRingHom B) (a := ⟨a, u⟩)).trans Subtype.ext_iff
variable (r : carriesPlaceOnLevel V β W W')
include r
theorem valuation_beta_lt_one_iff : W'.valuation (β a) < 1 ↔ W.valuation a < 1 := by rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, ← levelMap_inv B u, r _ (inv_mem u), levelMap_eq_zero_iff B u]
theorem hasValueAt_beta {c} (e : hasValueAt₂ W a c) : hasValueAt₂ W' (β a) (σ c) := by
  rw [hasValueAt₂, ← beta_sub_algebraMap B u]; exact (valuation_beta_lt_one_iff B (sub_mem u (algebraMap_mem_levelSubfield c)) r).2 e
theorem valuation_levelMap_eq_one (e : W.valuation a = 1) : W'.valuation (β a) = 1 := ((W'.valuation_le_one_iff _).2 ((r a u).2 (mem_and_inv_mem_of_valuation_eq_one e).1)).eq_of_not_lt fun l => ((valuation_beta_lt_one_iff B u r).1 l).ne e
end
namespace lhK
variable (h : lhK X t) (B : IsLevelMapOver X V σ β)
include h B
theorem br (r : carriesPlaceOnLevel V β W W') (w w') (u : a ∈ levelSubfield X V) (e : β a = a) (m : a ∈ W) : a ∈ valueAgreementSubring (W := W) (W' := W') w w' σ := (h.ev W w a m).imp fun _ v => ⟨v, e ▸ hasValueAt_beta B u r v⟩
theorem bp (r : carriesPlaceOnLevel V β W W') (u : X.IsParameterAtPlace W s) (u' : X.IsParameterAtPlace W' s') : W'.valuation (β s) = W'.valuation s' := by
  have f := mem_levelSubfield_of_mem_top (V := V) u.2.1
  obtain ⟨a, m, rfl⟩ := B.1.surjOn (mem_levelSubfield_of_mem_top (V := V) u'.2.1)
  exact le_antisymm (u'.2.2.2 _ ((valuation_beta_lt_one_iff B f r).2 u.2.2.1)) (valuation_le_of_div_mem (levelMap_div B m f ▸ (r _ (div_mem m f)).2 (div_mem_of_valuation_le₂ (u.2.2.2 _ ((valuation_beta_lt_one_iff B m r).1 u'.2.2.1)))) (mt (levelMap_eq_zero_iff B f).1 (h.s0 u)))
theorem tr (w : IsPlaceTrivialOnConstants X.k W') : ∃ W, IsPlaceTrivialOnConstants X.k W ∧ carriesPlaceOnLevel V β W W' := by
  have := Fact.mk h.pp
  obtain ⟨W, e⟩ := PadicSimpsonCocycles.exists_valuationSubring_comap_eq₄ (levelSubfield X V).subtype (W'.comap (levelRingHom B))
  have r : carriesPlaceOnLevel V β W W' := fun a u => (SetLike.ext_iff.1 e ⟨a, u⟩).symm
  refine ⟨W, place_of_ne_top h.ok.1 fun o => ?_, r⟩
  obtain ⟨s, u⟩ := h.pa W' w
  obtain ⟨a, m, e⟩ := B.1.surjOn (inv_mem (mem_levelSubfield_of_mem_top (V := V) u.2.1))
  exact ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 u.2.2.1).elim (h.s0 u) (· (e ▸ (r a m).2 (o.ge trivial)))
theorem kp {d : I → ℤ} (v : HasDivisor₂ X V S d a) (n : a ≠ 0) (r : ∀ i, IsPlaceTrivialOnConstants X.k (S i) ∧ carriesPlaceOnLevel V β (S i) (S i)) : ∃ c, β a / a = algebraMap X.k X.E c := h.ct _ fun W' w => by
  have f : a ∈ levelSubfield X V := v.1
  have f' : β a ∈ levelSubfield X V := B.1.mapsTo f
  obtain o | ⟨i, γ, m, rfl⟩ := placeCondition_or_exists_smul_eq V S w
  · have x := mem_and_inv_mem_of_valuation_eq_one (v.2.2 W' o)
    obtain ⟨W, y, q⟩ := h.tr B w
    refine div_eq_mul_inv _ a ▸ mul_mem ((q a f).2 ?_) x.2
    obtain o | ⟨i, γ, m, rfl⟩ := placeCondition_or_exists_smul_eq V S y
    · exact (mem_and_inv_mem_of_valuation_eq_one (v.2.2 W o)).1
    obtain ⟨b, g, rfl⟩ := B.1.surjOn f
    exact (mem_smul_iff_of_mem_levelSubfield f m).2 (((r i).2 b g).2 ((mem_smul_iff_of_mem_levelSubfield g m).1 ((q b g).1 x.1)))
  obtain ⟨s, u⟩ := h.pa _ (r i).1
  have g := mem_levelSubfield_of_mem_top (V := V) u.2.1
  have z : (S i).valuation s ^ d i ≠ 0 := zpow_ne_zero _ (by simpa using h.s0 u)
  have := valuation_levelMap_eq_one B (div_mem f (zpow_mem g (d i))) (r i).2 (by rw [map_div₀, map_zpow₀, v.2.1 i s u, div_self z])
  rw [levelMap_div B f (zpow_mem g _), beta_zpow B g, map_div₀, map_zpow₀, h.bp B (r i).2 u u, ← v.2.1 i s u, ← map_div₀] at this
  exact (mem_smul_iff_of_mem_levelSubfield (div_mem f' f) m).2 (mem_and_inv_mem_of_valuation_eq_one this).1
variable (cm : ∀ a ∈ levelSubfield X V, ∀ δ : X.F, β (δ • a) = δ • β a)
include cm
theorem top : IsLevelMapOver X ⊤ σ β := by
  refine ⟨⟨fun a u γ m => by rw [← cm a (mem_levelSubfield_of_mem_top u), u γ m], B.1.injOn.mono fun _ => mem_levelSubfield_of_mem_top, fun a u => ?_⟩, B.2.1, fun a b u v => B.2.2 a b (mem_levelSubfield_of_mem_top u) (mem_levelSubfield_of_mem_top v)⟩
  obtain ⟨b, v, rfl⟩ := B.1.surjOn (mem_levelSubfield_of_mem_top (V := V) u)
  exact ⟨b, fun γ m => B.1.injOn (h.fs γ v) v (by rw [cm b v, u γ m]), rfl⟩
theorem fx {d : I → ℤ} (v : HasDivisor₂ X ⊤ S d a) (r : ∀ i, IsPlaceTrivialOnConstants X.k (S i) ∧ carriesPlaceOnLevel ⊤ β (S i) (S i)) (w : IsPlaceTrivialOnConstants X.k W) (q : carriesPlaceOnLevel V β W W) (f : b ∈ levelSubfield X V) (e : β b = b) (o : hasValueAt₂ W (a / b) (1 : X.k)) : β a = a := by
  have n : a ≠ 0 := fun z => by simp [z, hasValueAt₂] at o
  obtain ⟨c, x⟩ := h.kp (h.top B cm) v n r
  have g := mem_levelSubfield_of_mem_top (V := V) v.1
  have y := hasValueAt_beta B (div_mem g f) q o
  rw [levelMap_div B g f, e, (div_eq_iff n).1 x, mul_div_assoc] at y
  have := hasValueAt_unique₂ (algebraMap_mem_of_place w) (hasValueAt_mul (algebraMap_mem_of_place w) (hasValueAt_algebraMap c) o) y
  rw [(div_eq_iff n).1 x, show c = 1 by simpa using this, map_one, one_mul]
omit B in
theorem sh (r : carriesPlaceOnLevel V β W W') (δ : X.F) : carriesPlaceOnLevel V β (δ • W) (δ • W') := fun a u => by
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← cm a u, r _ (h.fs _ u)]
end lhK
theorem eq_of_smul_place_eq {O : ValuationSubring X.E} (h : lhK X t) (o : IsPlaceTrivialOnConstants X.k O) {δ δ' : X.F} (e : δ • O = δ' • O) : δ = δ' :=
  (inv_mul_eq_one.1 (h.ok.2.2.2.2.2.2.2.1 O _ o (by rw [mul_smul, e, inv_smul_smul]))).symm
section
variable (h : lhK X t) {V : OpenSubgroup X.F} {O : ValuationSubring X.E} (o : IsPlaceTrivialOnConstants X.k O) {ζ : X.E} (z : HasTwoPoles X V.toSubgroup t O (γ • O) ζ)
include h o z
theorem not_mem_smul_origin : ζ ∉ γ • O := fun m => by
  have f := h.fl z.1
  obtain ⟨c, e⟩ := h.one o f (fun s u => h.sp u z.1) fun W w => by_contra fun n => (exists_smul_eq_or_of_not_mem w.1 z.1.2 n).elim (fun ⟨δ, u, v⟩ => w.2 0 δ u v) fun ⟨δ, u, v⟩ => n (v ▸ (mem_smul_iff_of_mem_levelSubfield f u).2 m)
  exact z.2 (e ▸ algebraMap_mem_of_place o c)
omit h o in
theorem smul_mem_of_placeCondition_origin (w : PlaceCondition X ⊤ ![O] W) (δ : X.F) : δ • ζ ∈ W := by
  have := z.1.2 (δ⁻¹ • W) ⟨place_smul_group_element _ w.1, Fin.forall_fin_two.2 ⟨fun ε _ e => w.2 0 (δ * ε) trivial ((mul_smul _ _ _).trans (eq_inv_smul_iff.1 e)),
    fun ε _ e => w.2 0 (δ * ε * γ) trivial (by rw [mul_smul, mul_smul]; exact eq_inv_smul_iff.1 e)⟩⟩
  rwa [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, inv_inv] at this
theorem carriesPlaceOnLevel_self_of_valueAgreement (ix : 6 < V.toSubgroup.index) (gV : γ ∉ V) (B : IsLevelMapOver X V.toSubgroup σ β) (cm : ∀ a ∈ levelSubfield X V, ∀ δ : X.F, β (δ • a) = δ • β a) (bz : β ζ = ζ) (r : carriesPlaceOnLevel V β O O) {C : ValuationSubring X.E} {g : X.E}
    (y : HasTwoPoles X V.toSubgroup t C O g) (c : PlaceCondition X ⊤ ![O] C) (w : IsPlaceTrivialOnConstants X.k W) (w' : PlaceCondition X ⊤ ![O] W') (q : carriesPlaceOnLevel V β W W') (e : ∀ δ : X.F, δ • g ∈ valueAgreementSubring w w'.1 σ) : carriesPlaceOnLevel V β C C := by
  have fz := h.fl z.1
  have fg := h.fl y.1
  have zc : ζ ∈ C := one_smul X.F ζ ▸ smul_mem_of_placeCondition_origin z c 1
  have pg : ∀ U, IsPlaceTrivialOnConstants X.k U → ζ ∈ U → g ∉ U → ∃ δ ∈ V.toSubgroup, δ • C = U := fun U u m n => (exists_smul_eq_or_of_not_mem u y.1.2 n).resolve_right fun ⟨δ, x, v⟩ => z.2 ((mem_smul_iff_of_mem_levelSubfield fz x).1 (v ▸ m))
  suffices β g = g by
    obtain ⟨U, u, x⟩ := h.tr B c.1
    obtain ⟨δ, m, rfl⟩ := pg U u ((x ζ fz).1 (bz.symm ▸ zc)) fun n => y.2 (this ▸ (x g fg).2 n)
    exact fun a f => (x a f).trans (mem_smul_iff_of_mem_levelSubfield f m)
  obtain ⟨κ, k⟩ := h.ev C c.1 ζ zc
  have fa := sub_mem fz (algebraMap_mem_levelSubfield (V := V) κ)
  have fb : β g ∈ levelSubfield X V := B.1.mapsTo fg
  have b1 : ∀ U, IsPlaceTrivialOnConstants X.k U → ζ ∈ U → g * (ζ - algebraMap _ _ κ) ∈ U := fun U u m => by
    by_cases n : g ∈ U
    · exact mul_mem n (sub_mem m (algebraMap_mem_of_place u _))
    obtain ⟨δ, x, rfl⟩ := pg U u m n
    obtain ⟨s, v⟩ := h.pa C c.1
    have := mul_mem (h.sp v y.1) (div_mem_of_valuation_le₂ (v.2.2.2 _ k))
    rw [mul_assoc, mul_div_cancel₀ _ (h.s0 v)] at this
    exact (mem_smul_iff_of_mem_levelSubfield (mul_mem fg fa) x).2 this
  have b2 : ∀ U, IsPlaceTrivialOnConstants X.k U → ζ ∈ U → β g * (ζ - algebraMap _ _ (σ κ)) ∈ U := fun U u m => by
    obtain ⟨U', u', x⟩ := h.tr B u
    have := (x _ (mul_mem fg fa)).2 (b1 U' u' ((x ζ fz).1 (bz.symm ▸ m)))
    rwa [(B.2.2 _ _ fg fa).2, beta_sub_algebraMap B fz, bz] at this
  have nz : ∀ c, ζ - algebraMap X.k X.E c ≠ 0 := fun c e => z.2 (sub_eq_zero.1 e ▸ algebraMap_mem_of_place o c)
  by_contra n
  have : Finite (X.F ⧸ V.toSubgroup) := Nat.finite_of_card_ne_zero (Nat.ne_zero_of_lt ix)
  let _ := Fintype.ofFinite (X.F ⧸ V.toSubgroup)
  have of : ∀ δ ε : X.F, δ • O ≠ ε • W' := fun δ ε e => w'.2 0 (ε⁻¹ * δ) trivial ((mul_smul _ _ _).trans (inv_smul_eq_iff.2 e))
  have := h.dg (V := V) (S := Sum.elim (fun i : Fin 2 => ![1, γ] i • O) fun x : X.F ⧸ V.toSubgroup => x.out • W') (d := Sum.elim (fun _ => 3) fun _ => -1) ?_ (mul_ne_zero (mul_ne_zero (sub_ne_zero.2 n) (nz κ)) (nz (σ κ)))
    (mul_mem (mul_mem (sub_mem fb fg) fa) (sub_mem fz (algebraMap_mem_levelSubfield _))) ?_ fun U u => ?_
  · rw [Subgroup.index, Nat.card_eq_fintype_card] at ix
    simp at this
    omega
  · rintro (i | i) <;> refine ⟨place_smul_group_element _ (by first | exact o | exact w'.1), ?_⟩ <;> rintro (j | j) δ m e <;> simp only [Sum.elim_inl, Sum.elim_inr, ← mul_smul] at e
    · have := eq_of_smul_place_eq h o e
      fin_cases i <;> fin_cases j
      exacts [rfl, (gV (by simpa [show δ = γ by simpa using this] using m)).elim, (gV (by simpa [eq_inv_of_mul_eq_one_left this] using m)).elim, rfl]
    · exact (of _ _ e).elim
    · exact (of _ _ e.symm).elim
    · rw [← QuotientGroup.out_eq' i, ← QuotientGroup.out_eq' j, ← eq_of_smul_place_eq h w'.1 e, h.cm, QuotientGroup.mk_mul_of_mem _ m]
  · rintro (i | i) s u <;> simp only [Sum.elim_inl, Sum.elim_inr] at u ⊢
    · have fs := mem_levelSubfield_of_mem_top (V := V) u.2.1
      have x := h.sh cm r (![1, γ] i)
      have a1 := mul_mem ((x _ (mul_mem fg fs)).2 (h.sp u y.1)) (div_mem_of_valuation_le₂ (h.bp B x u u).ge)
      rw [(B.2.2 _ _ fg fs).2, mul_assoc, mul_div_cancel₀ _ (mt (levelMap_eq_zero_iff B fs).1 (h.s0 u))] at a1
      have a2 := fun c => sub_mem (h.sp u z.1) (mul_mem (algebraMap_mem_of_place u.1 c) (mem_of_valuation_lt_one u.2.2.1))
      convert mul_mem (mul_mem (sub_mem a1 (h.sp u y.1)) (a2 κ)) (a2 (σ κ)) using 1
      rw [zpow_ofNat]; ring
    · have a2 : ∀ c, ζ - algebraMap X.k X.E c ∈ i.out • W' := fun c => sub_mem (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 (smul_mem_of_placeCondition_origin z w' _)) (algebraMap_mem_of_place u.1 c)
      obtain ⟨c, e1, e2⟩ := e i.out⁻¹
      have := (valuation_smul_lt_one_iff₂ i.out _ _).2 (hasValueAt_add (hasValueAt_beta B (h.fs _ fg) q e1) (hasValueAt_neg e2))
      rw [add_neg_cancel, map_zero, sub_zero, cm g fg, ← sub_eq_add_neg, ← smul_sub, smul_inv_smul] at this
      rw [zpow_neg_one, ← div_eq_mul_inv]
      exact div_mem_of_valuation_le₂ (u.2.2.2 _ (valuation_mul_lt_one_of_lt_one_of_mem₂ (valuation_mul_lt_one_of_lt_one_of_mem₂ this (a2 _)) (a2 _)))
  · have m : ζ ∈ U := z.1.2 U ⟨u.1, Fin.forall_fin_two.2 ⟨by simpa using u.2 (.inl 0), u.2 (.inl 1)⟩⟩
    convert sub_mem (mul_mem (b2 U u.1 m) (sub_mem m (algebraMap_mem_of_place u.1 κ))) (mul_mem (b1 U u.1 m) (sub_mem m (algebraMap_mem_of_place u.1 (σ κ)))) using 1
    ring
theorem exists_trace_eq_const_ne_zero [Fintype (X.F ⧸ V.toSubgroup)] {Z : X.E} (fZ : Z ∈ levelSubfield X V) (mv : ∀ δ : X.F, ∃ c, δ • Z - Z = algebraMap X.k X.E c) (gZ : γ • Z ≠ Z) : ∃ c ≠ 0, ∑ q : X.F ⧸ V.toSubgroup, q.out • ζ = algebraMap X.k X.E c := by
  classical
  have fz := h.fl z.1
  have iv : ∀ a ∈ levelSubfield X V, ∑ q : X.F ⧸ V.toSubgroup, q.out • a ∈ levelSubfield X (⊤ : OpenSubgroup X.F) := fun a f δ _ => by
    simp only [Finset.smul_sum, ← out_smul_smul_of_fixed f]
    exact Equiv.sum_comp (MulAction.toPerm δ) fun q : X.F ⧸ V.toSubgroup => q.out • a
  have sp : ∀ s, X.IsParameterAtPlace O s → ∀ δ : X.F, δ • ζ * s ∈ O := fun s u δ => by
    have := ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.1 (h.sp (extendsImageOnConstants_smul δ⁻¹ u) z.1)
    rwa [inv_inv, smul_mul', u.2.1 δ trivial] at this
  obtain ⟨c, e⟩ := h.one o (iv ζ fz) (fun s u => Finset.sum_mul _ _ s ▸ sum_mem fun q _ => sp s u _) fun W w => sum_mem fun q _ => smul_mem_of_placeCondition_origin z w _
  refine ⟨c, fun n => ?_, e⟩
  choose l hl using mv
  have e2 : ∑ q : X.F ⧸ V.toSubgroup, q.out • (Z * ζ) = ∑ q : X.F ⧸ V.toSubgroup, algebraMap _ _ (l q.out) * q.out • ζ := by
    simp only [← hl, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, e, n, smul_mul', map_zero, mul_zero, sub_zero]
  obtain ⟨c', e'⟩ := h.one o (e2 ▸ iv _ (mul_mem fZ fz)) (fun s u => Finset.sum_mul _ _ s ▸ sum_mem fun q _ => mul_assoc _ _ s ▸ mul_mem (algebraMap_mem_of_place o _) (sp s u _)) fun W w => sum_mem fun q _ => mul_mem (algebraMap_mem_of_place w.1 _) (smul_mem_of_placeCondition_origin z w _)
  have m := e' ▸ algebraMap_mem_of_place o c'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup)), add_mem_cancel_right (sum_mem fun q x => ?_), out_mk_smul_of_fixed fz] at m
  · have n : l ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup).out ≠ 0 := fun x => gZ (by
      have := hl ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup).out
      rw [x, out_mk_smul_of_fixed fZ, map_zero, sub_eq_zero, inv_smul_eq_iff] at this
      exact this.symm)
    have := mul_mem (algebraMap_mem_of_place o (l ((γ⁻¹ : X.F) : X.F ⧸ V.toSubgroup).out)⁻¹) m
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    exact not_mem_smul_origin h o z (ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 this)
  by_cases y : q.out • ζ ∈ O
  · exact mul_mem (algebraMap_mem_of_place o _) y
  rw [← inv_inv q.out, ← ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem] at y
  obtain ⟨δ, u, v⟩ | ⟨δ, u, v⟩ := exists_smul_eq_or_of_not_mem (place_smul_group_element _ o) z.1.2 y
  · rw [← hl, fZ q.out (inv_mem_iff.1 (eq_of_smul_place_eq h o v ▸ u)), sub_self, zero_mul]
    exact zero_mem _
  · rw [← mul_smul] at v
    refine (Finset.ne_of_mem_erase x ?_).elim
    rw [← QuotientGroup.out_eq' q, ← inv_inv q.out, ← eq_of_smul_place_eq h o v, mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (inv_mem u)]
end
end ProPGrothendieck.CurveTowers.A.H
