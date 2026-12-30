import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf map_apply_ofAdd_eq_conj_of_one)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {B D E W D₁ E₁ : Type} [Group B] [TopologicalSpace B] [Pf B] [Group D] [TopologicalSpace D] [Pf D] [Group E] [TopologicalSpace E] [Pf E]
  [Group D₁] [TopologicalSpace D₁] [Pf D₁] [Group E₁] [TopologicalSpace E₁] [Pf E₁] [Nonempty W] {χ : B →* ℤ_[p]ˣ} {j : D →ₜ* E} {π : E →ₜ* B} {m : Fin n → Multiplicative ℤ_[p] →ₜ* D}
  {a a' : Fin n → ℤ_[p]} {L : W → Lo p n} {f : ∀ w, (L w).E →ₜ* E}

omit [Pf B] [Nonempty W] in
theorem reflexivity_refl (h : HasEnoughLocalCurves χ j π m a L f) : Up χ j π m a L f := ⟨D, E, _, _, ‹_›, _, _, ‹_›, j, .id E, m, f, h, fun _ _ => rfl, fun _ _ => rfl⟩

omit [Pf B] [Pf D] [Pf E] [Pf D₁] [Pf E₁] [Nonempty W] in
theorem reflexivity_trans {j₁ : D₁ →ₜ* E₁} {γ : E₁ →ₜ* E} {m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁} {f₁ : ∀ w, (L w).E →ₜ* E₁}
    (h1 : ∀ w e, γ (f₁ w e) = f w e) (h2 : ∀ i t, γ (j₁ (m₁ i t)) = j (m i t)) (h : Up χ j₁ (π.comp γ) m₁ a L f₁) : Up χ j π m a L f := by
  obtain ⟨D₂, E₂, _, _, _, _, _, _, j₂, γ', m₂, f₂, k, k1, k2⟩ := h
  exact ⟨D₂, E₂, _, _, ‹_›, _, _, ‹_›, j₂, γ.comp γ', m₂, f₂, k, fun w e => (congrArg γ (k1 w e)).trans (h1 w e), fun i t => (congrArg γ (k2 i t)).trans (h2 i t)⟩

omit [Pf B] [Pf E] in
theorem torsion_eq_conj_mark_of_isOfFinOrder (hT : OrbifoldQuotientLemma2) (h : HasEnoughLocalCurves χ j π m a L f) (hn : 0 < n) (x : D) (hx : IsOfFinOrder x) : ∃ i q t, x = q * m i (ofAdd t) * q⁻¹ := by
  obtain ⟨w⟩ := ‹Nonempty W›
  obtain ⟨φ, h1, -, -, -, h2⟩ := h.2.2.2.1 w
  obtain ⟨i, q, t, rfl⟩ := (hT p _ n _ D _ φ a h1 h.2.1 hn).2.1 x hx
  obtain ⟨u, hu⟩ := h2 i
  obtain ⟨r, hr⟩ := isConj_iff.1 hu
  have := map_apply_ofAdd_eq_conj_of_one _ _ φ.toMonoidHom φ.continuous_toFun _ r hr.symm t.toAdd
  refine ⟨i, φ q * r, u * t.toAdd, ?_⟩
  rw [map_mul φ, map_mul φ, map_inv φ, show φ ((L w).N.S.c i t) = _ from this]
  group

omit [Pf B] [Pf E₁] in
theorem exists_continuous_hom_of_markedOrbifoldExtension {j₁ : D₁ →ₜ* E₁} {γ : E₁ →ₜ* E} {m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁} (h : IsMarkedOrbifoldExtension χ j π m) (h₁ : IsMarkedOrbifoldExtension χ j₁ (π.comp γ) m₁) :
    ∃ δ : D₁ →* D, Continuous δ ∧ ∀ x, j (δ x) = γ (j₁ x) := by
  choose δ hδ using fun x => (h.2.2.1 (γ (j₁ x))).1 ((h₁.2.2.1 _).2 ⟨x, rfl⟩)
  refine ⟨.mk' δ fun x y => h.1 (by simp only [hδ, map_mul]), (j.continuous_toFun.isClosedEmbedding h.1).isEmbedding.continuous_iff.2 ?_, hδ⟩
  exact (γ.continuous_toFun.comp j₁.continuous_toFun).congr fun x => (hδ x).symm

omit [Pf B] [Pf D] [Pf E] in
theorem Ob_exists_eq_conj (h : IsMarkedOrbifoldExtension χ j π m) (e : E) (x : D) : ∃ y, j y = e * j x * e⁻¹ :=
  (h.2.2.1 _).1 (by rw [map_mul, map_mul, (h.2.2.1 _).2 ⟨x, rfl⟩, map_inv, mul_one, mul_inv_cancel])

omit [Pf B] [Pf E₁] in
theorem isTorsionFreeSubgroup_comap_and_normal (hT : OrbifoldQuotientLemma2) {j₁ : D₁ →ₜ* E₁} {γ : E₁ →ₜ* E} {m₁ : Fin n → Multiplicative ℤ_[p] →ₜ* D₁} {f₁ : ∀ w, (L w).E →ₜ* E₁} (hn : 0 < n) (h : HasEnoughLocalCurves χ j π m a L f)
    (h₁ : HasEnoughLocalCurves χ j₁ (π.comp γ) m₁ a' L f₁) (h2 : ∀ i t, γ (j₁ (m₁ i t)) = j (m i t)) (ha : ∀ i, a' i = a i ∨ a' i = 0) (δ : D₁ →* D) (hδ : ∀ x, j (δ x) = γ (j₁ x))
    (O : Subgroup D) (o2 : IsTorsionFreeSubgroup O) (o3 : (O.map j.toMonoidHom).Normal) : IsTorsionFreeSubgroup (O.comap δ) ∧ ((O.comap δ).map j₁.toMonoidHom).Normal := by
  refine ⟨fun x hx k => ?_, ⟨?_⟩⟩
  · have e := o2 _ hx (δ.isOfFinOrder k)
    obtain ⟨i, q, t, rfl⟩ := torsion_eq_conj_mark_of_isOfFinOrder hT h₁ hn x k
    rw [map_mul, map_mul, map_inv, conj_eq_one_iff, h.1.1 ((hδ _).trans (h2 i _)), h.2.2.1] at e
    rw [conj_eq_one_iff, h₁.2.2.1]
    rcases ha i with b | b
    · rwa [b]
    · obtain ⟨r, r0, hr⟩ := k.exists_pow_eq_one
      rw [conj_pow, conj_eq_one_iff, ← map_pow, ← ofAdd_nsmul, h₁.2.2.1, b, zero_dvd_iff, smul_eq_zero] at hr
      rw [hr.resolve_left r0.ne']
      exact dvd_zero _
  · rintro _ ⟨x, hx, rfl⟩ e
    obtain ⟨y, hy⟩ := Ob_exists_eq_conj h₁.1 e x
    obtain ⟨z, z1, z2⟩ := o3.conj_mem _ ⟨_, hx, rfl⟩ (γ e)
    refine ⟨y, ?_, hy⟩
    have : δ y = z := h.1.1 (by rw [hδ, hy, map_mul, map_mul, map_inv, ← hδ]; exact z2.symm)
    exact show δ y ∈ O from this ▸ z1

theorem orbifoldCurveGroupLemma_of (hX : X1) (hT : OrbifoldQuotientLemma2) : OrbifoldCurveGroupLemma := by
  intro p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O T hp
  induction T using Finset.induction_on generalizing D E a with
  | empty => exact fun h _ _ _ _ => by simpa using reflexivity_refl h
  | insert i T hi ih =>
    intro h o1 o2 o3 k
    obtain ⟨D₁, E₁, _, _, _, _, _, _, j₁, γ, m₁, f₁, h₁, h1, h2⟩ := hX p n B D E W χ j π m a L f O i hp h o1 o2 o3 (k i (by simp)).1 (k i (by simp)).2
    obtain ⟨δ, d1, d2⟩ := exists_continuous_hom_of_markedOrbifoldExtension h.1 h₁.1
    have d3 : ∀ i t, δ (m₁ i t) = m i t := fun i t => h.1.1 ((d2 _).trans (h2 i t))
    obtain ⟨b1, b2⟩ := isTorsionFreeSubgroup_comap_and_normal hT i.pos h h₁ h2 (fun b => by by_cases e : b = i <;> simp [e]) δ d2 O o2 o3
    have := ih D₁ E₁ j₁ _ m₁ _ f₁ (O.comap δ) h₁ (o1.preimage d1) b1 b2 fun b hb => ⟨fun e => (k b (by simp [hb])).1 (by rw [← d3, e, map_one]),
      fun x => ((k b (by simp [hb])).2 (δ x)).imp fun t ht => by rwa [Subgroup.mem_comap, map_mul, d3]⟩
    refine reflexivity_trans h1 h2 ?_
    convert this using 2 with b
    by_cases e : b = i <;> simp [e]

omit [Pf B] in
theorem exists_open_torsionFree_normal_commutator_mem (hT : OrbifoldQuotientLemma2) (h : HasEnoughLocalCurves χ j π m a L f) (i₀ : Fin n) (h0 : a i₀ ≠ 0) (h1 : m i₀ (ofAdd 1) ≠ 1) : ∃ (O : Subgroup D) (i : Fin n) (t : Multiplicative ℤ_[p]),
    IsOpen (O : Set D) ∧ IsTorsionFreeSubgroup O ∧ (O.map j.toMonoidHom).Normal ∧ orderOf (m i t) = p ∧ ∀ x, x * m i t * x⁻¹ * (m i t)⁻¹ ∈ O := by
  classical
  obtain ⟨w⟩ := id ‹Nonempty W›
  obtain ⟨φ, k1, -⟩ := h.2.2.2.1 w
  obtain ⟨U, hU⟩ := (hT p _ n _ D _ φ a k1 h.2.1 i₀.pos).2.2.2.2.2
  have ex : ∃ k, ∃ O : Subgroup D, (IsOpen (O : Set D) ∧ IsTorsionFreeSubgroup O ∧ (O.map j.toMonoidHom).Normal) ∧ O.index = k := by
    obtain ⟨s, s1, s2⟩ := (j.continuous_toFun.isClosedEmbedding h.1.1).isInducing.isOpen_iff.1 U.isOpen
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) s1 (by simpa using s2.ge U.one_mem)
    refine ⟨_, V.toSubgroup.comap j.toMonoidHom, ⟨V.isOpen.preimage j.continuous_toFun, fun x hx => hU x (s2.le (hV hx)), ⟨?_⟩⟩, rfl⟩
    rintro _ ⟨x, hx, rfl⟩ e
    obtain ⟨y, hy⟩ := Ob_exists_eq_conj h.1 e x
    exact ⟨y, show j y ∈ V.toSubgroup from hy ▸ V.isNormal'.conj_mem _ hx e, hy⟩
  obtain ⟨O, ⟨o1, o2, o3⟩, o4⟩ := Nat.find_spec ex
  have mem : ∀ x, j x ∈ O.map j.toMonoidHom ↔ x ∈ O := fun x => Subgroup.mem_map_iff_mem h.1.1
  have : O.Normal := ⟨fun x hx y => (mem _).1 (by rw [map_mul, map_mul, map_inv]; exact o3.conj_mem _ ((mem _).2 hx) _)⟩
  have : Finite (D ⧸ O) := Subgroup.quotient_finite_of_isOpen O o1
  have : O.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let Z : Subgroup D :=
    { carrier := {x | (x : D ⧸ O) ∈ Subgroup.center _ ∧ (x : D ⧸ O) ^ p = 1}
      one_mem' := by simp
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [QuotientGroup.mk_mul, Commute.mul_pow (Subgroup.mem_center_iff.1 hy.1 _), hx.2, hy.2, mul_one]⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [QuotientGroup.mk_inv, inv_pow, hx.2, inv_one]⟩ }
  have hZ : ∀ x, x ∈ Z ↔ (∀ y, y * x * y⁻¹ * x⁻¹ ∈ O) ∧ x ^ p ∈ O := fun x => by
    refine and_congr ?_ (by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff])
    rw [Subgroup.mem_center_iff, QuotientGroup.mk_surjective.forall]
    refine forall_congr' fun y => ?_
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_iff_eq_mul, one_mul]
  have le : O ≤ Z := fun x hx => by
    change _ ∧ _
    rw [(QuotientGroup.eq_one_iff x).2 hx]
    simp
  have zn : (Z.map j.toMonoidHom).Normal := ⟨by
    rintro _ ⟨x, hx, rfl⟩ e
    obtain ⟨y, hy⟩ := Ob_exists_eq_conj h.1 e x
    obtain ⟨c1, c2⟩ := (hZ x).1 hx
    refine ⟨y, (hZ y).2 ⟨fun z => (mem _).1 ?_, (mem _).1 ?_⟩, hy⟩
    · obtain ⟨z', hz⟩ := Ob_exists_eq_conj h.1 e⁻¹ z
      convert o3.conj_mem _ ((mem _).2 (c1 z')) e using 1
      simp only [map_mul, map_inv, hy, hz]
      group
    · rw [map_pow, hy, conj_pow, ← map_pow]
      exact o3.conj_mem _ ((mem _).2 c2) e⟩
  have lt : O < Z := by
    obtain ⟨k, hk⟩ := (L w).N.S.pro ⟨O.comap φ.toMonoidHom, o1.preimage φ.continuous_toFun⟩
    have pg : IsPGroup p (D ⧸ O) := .of_card ((O.index_comap_of_surjective k1.1).symm.trans hk)
    have : Nontrivial (D ⧸ O) := ⟨_, 1, fun e => h1 (o2 _ ((QuotientGroup.eq_one_iff _).1 e) (isOfFinOrder_iff_pow_eq_one.2
      ⟨p ^ (a i₀).valuation, pow_pos (Fact.out : p.Prime).pos _, by
        rw [← map_pow, ← ofAdd_nsmul, h.2.2.1, nsmul_one, Nat.cast_pow]
        conv_lhs => rw [PadicInt.unitCoeff_spec h0]
        exact (Units.mul_left_dvd).2 dvd_rfl⟩))⟩
    have := pg.center_nontrivial
    obtain ⟨r, r0, hr⟩ := (pg.to_subgroup (Subgroup.center _)).nontrivial_iff_card.1 this
    obtain ⟨⟨z, z1⟩, z2⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.center (D ⧸ O)) p (hr ▸ dvd_pow_self p r0.ne')
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
    rw [Subgroup.orderOf_mk] at z2
    refine lt_of_le_not_ge le fun ge => (Fact.out : p.Prime).ne_one ?_
    rw [← z2, (QuotientGroup.eq_one_iff z).2 (ge ⟨z1, z2 ▸ pow_orderOf_eq_one _⟩), orderOf_one]
  have nt : ¬ IsTorsionFreeSubgroup Z := fun tf => Nat.find_min ex (o4 ▸ Subgroup.index_strictAnti lt) ⟨Z, ⟨Subgroup.isOpen_mono le o1, tf, zn⟩, rfl⟩
  simp only [IsTorsionFreeSubgroup, not_forall] at nt
  obtain ⟨x, x1, x2, x3⟩ := nt
  obtain ⟨i, q, t, rfl⟩ := torsion_eq_conj_mark_of_isOfFinOrder hT h i₀.pos x x2
  have e := o2 _ ((hZ _).1 x1).2 (x2.pow (n := p))
  rw [conj_pow, conj_eq_one_iff] at e
  rw [conj_eq_one_iff] at x3
  refine ⟨O, i, _, o1, o2, o3, orderOf_eq_prime e x3, fun y => ?_⟩
  convert ‹O.Normal›.conj_mem _ (((hZ _).1 x1).1 (q * y * q⁻¹)) q⁻¹ using 1
  group

theorem marks_are_cusps_of_lemmas (hS : S1) (hT : OrbifoldQuotientLemma2) : MarksAreCusps := by
  intro p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f hp
  classical
  induction e : (Finset.univ.filter fun i => a i ≠ 0).card using Nat.strong_induction_on generalizing D E a with | _ N ih =>
  intro h1 h
  by_cases z : a = 0
  · exact z ▸ reflexivity_refl h
  obtain ⟨i₀, h0⟩ := Function.ne_iff.1 z
  obtain ⟨O, i, t, o1, o2, o3, o4, o5⟩ := exists_open_torsionFree_normal_commutator_mem hT h i₀ h0 (h1 i₀)
  obtain ⟨D₁, E₁, _, _, _, _, _, _, j₁, γ, m₁, f₁, h₁, k1, k2⟩ := hS p n B D E W χ j π m a L f O i t hp h o1 o2 o3 o4 o5
  have ai : a i ≠ 0 := fun b => by
    have c := pow_orderOf_eq_one (m i t)
    rw [o4, ← map_pow, ← ofAdd_toAdd t, ← ofAdd_nsmul, h.2.2.1, b, zero_dvd_iff, smul_eq_zero] at c
    rw [toAdd_eq_zero.1 (c.resolve_left (Fact.out : p.Prime).ne_zero), map_one, orderOf_one] at o4
    exact (Fact.out : p.Prime).ne_one o4.symm
  refine reflexivity_trans k1 k2 (ih _ ?_ D₁ E₁ j₁ _ m₁ _ f₁ rfl (fun b c => h1 b (h.1.1 (by rw [← k2, c]; simp))) h₁)
  rw [← e]
  refine Finset.card_lt_card ⟨fun b => by by_cases c : b = i <;> simp [c], fun c => ?_⟩
  simpa [ai] using @c i
end ProPGrothendieck.OrbifoldSurfaceGroup
