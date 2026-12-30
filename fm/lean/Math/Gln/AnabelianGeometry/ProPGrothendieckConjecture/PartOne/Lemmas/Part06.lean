import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Reduction

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {g : Ω ≃+* Ω} {n : ℕ} {x y : ℝ} {R R' : ConstantPreservingAut₃ Ω F → (Ω ≃+* Ω) → ℕ → F → Prop}
theorem cg_one : IsPowFixedConstantSize b g n 1 := ⟨1, one_ne_zero, map_one g, by simp⟩
theorem cg_mul : IsPowFixedConstantSize b g n x → IsPowFixedConstantSize b g n y → IsPowFixedConstantSize b g n (x * y) := fun ⟨c, c0, c1, c2⟩ ⟨d, d0, d1, d2⟩ => ⟨c * d, mul_ne_zero c0 d0, by rw [map_mul, c1, d1], by rw [c2, d2, map_mul, norm_mul, mul_pow]⟩
theorem cg_inv : IsPowFixedConstantSize b g n x → IsPowFixedConstantSize b g n x⁻¹ := fun ⟨c, c0, c1, c2⟩ => ⟨c⁻¹, inv_ne_zero c0, by rw [map_inv₀, c1], by rw [c2, map_inv₀, norm_inv, inv_pow]⟩
theorem cg_pow (h : IsPowFixedConstantSize b g n x) (m : ℕ) : IsPowFixedConstantSize b g n (x ^ m) := m.rec (by simpa using cg_one) fun m o => by rw [pow_succ]; exact cg_mul o h
theorem nr_mono (h : AutomorphismPredicateHolds b R) (o : ∀ s g n f, R s g n f → R' s g n f) : AutomorphismPredicateHolds b R' := h.imp fun _ h s g n f a c d e u v => o _ _ _ _ (h s g n f a c d e u v)
theorem nr_and : AutomorphismPredicateHolds b R → AutomorphismPredicateHolds b R' → AutomorphismPredicateHolds b fun s g n f => R s g n f ∧ R' s g n f := fun ⟨J, h⟩ ⟨J', h'⟩ => ⟨J ∪ J', fun s g n f a c d e u v =>
  ⟨h s g n f a c (fun z o => d z (Finset.mem_union_left _ o)) e u v, h' s g n f a c (fun z o => d z (Finset.mem_union_right _ o)) e u v⟩⟩
theorem nr_all {I : Type} (S : Finset I) {R : I → ConstantPreservingAut₃ Ω F → (Ω ≃+* Ω) → ℕ → F → Prop} (h : ∀ i, AutomorphismPredicateHolds b (R i)) : AutomorphismPredicateHolds b fun s g n f => ∀ i ∈ S, R i s g n f := by
  choose J h using h
  exact ⟨S.biUnion J, fun s g n f a c d e u v i m => h i s g n f a c (fun z o => d z (Finset.mem_biUnion.2 ⟨i, m, o⟩)) e u v⟩
theorem sz_ne {s f} {Q : HPlace Ω F} : IsSizeAtPlace b s n f Q x → x ≠ 0 := fun ⟨_, _, c, _, _, e⟩ => e ▸ norm_ne_zero_iff.2 ((map_ne_zero _).2 c)
variable (b F) in
def miG : AddSubgroup (HDiv Ω F) where
  carrier := {E | ∃ S : Finset (HPlace Ω F), AutomorphismPredicateHolds b fun s g n f => ∀ x : _ → ℝ, (∀ Q, x Q ≠ 0) → (∀ Q ∈ S, IsSizeAtPlace b s n f Q (x Q)) → IsPowFixedConstantSize b g n (E.prod fun Q m => x Q ^ m)}
  zero_mem' := ⟨∅, ∅, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => cg_one⟩
  add_mem' := fun ⟨S, h⟩ ⟨S', h'⟩ => ⟨S ∪ S', nr_mono (nr_and h h') fun _ _ _ _ o x u v => by
    rw [Finsupp.prod_add_index' (fun _ => zpow_zero _) fun Q => zpow_add₀ (u Q)]
    exact cg_mul (o.1 x u fun Q m => v Q (Finset.mem_union_left _ m)) (o.2 x u fun Q m => v Q (Finset.mem_union_right _ m))⟩
  neg_mem' := fun ⟨S, h⟩ => ⟨S, nr_mono h fun _ _ _ _ o x u v => by
    rw [Finsupp.prod_neg_index fun _ => zpow_zero _]
    simpa only [Finsupp.prod, zpow_neg, Finset.prod_inv_distrib] using cg_inv (o x u v)⟩
theorem prod_smul_single_sub_single_zpow (N : ℕ) (Q Q' : HPlace Ω F) {x : _ → ℝ} (u : ∀ Q, x Q ≠ 0) : ((N • (Finsupp.single Q 1 - Finsupp.single Q' 1) : HDiv Ω F).prod fun Q m => x Q ^ m) = (x Q / x Q') ^ N := by
  rw [smul_sub, sub_eq_add_neg, Finsupp.smul_single, Finsupp.smul_single, ← Finsupp.single_neg, Finsupp.prod_add_index' (fun _ => zpow_zero _) fun Q => zpow_add₀ (u Q), Finsupp.prod_single_index (zpow_zero _), Finsupp.prod_single_index (zpow_zero _)]
  simp [div_eq_mul_inv, mul_pow]
end
theorem secondReductionStatement_of_discs (rc : SizesExistAndReciprocity) (gd : DiscStatement₂) (gr : OrderReadAtTwoPoints) (t : FirstReductionStatement₃) : SecondReductionStatement₂ := by
  intro l _ Ω κ F _ _ _ _ b M w
  obtain ⟨Q, Q', c, c0, c1, h⟩ := gr l Ω κ F b M w
  obtain ⟨N, n0, m⟩ := t l Ω κ F b M Q' Q
  obtain ⟨r1, r2⟩ := rc l Ω κ F b M
  obtain ⟨E, e1, e2⟩ := (iSup_le fun M' => (AddSubgroup.closure_le ((miG F b).map (QuotientAddGroup.mk' (Prin Ω F)))).2 (by
    rintro _ ⟨P, P', v, a, d, e, rfl⟩
    exact ⟨_, ⟨{P, P'}, nr_mono (gd l Ω κ F b M' v P' P a e d) fun _ _ _ _ o x u v => by
      rw [← one_nsmul (_ - _), prod_smul_single_sub_single_zpow 1 P P' u, pow_one]
      exact o _ _ (v P' (by simp)) (v P (by simp))⟩, rfl⟩) : (⨆ M' : GaussModel b F, M'.SameDiscClasses) ≤ _) m
  obtain ⟨f, f0, f1⟩ := QuotientAddGroup.eq.1 (show ((E : HDiv Ω F) : Pic Ω F) = (N • (Finsupp.single Q' 1 - Finsupp.single Q 1) : HDiv Ω F) from e2)
  obtain ⟨S, k⟩ := (miG F b).add_mem e1 (show _ ∈ miG F b from ⟨_, nr_mono (r2 f _ ⟨f0, f1⟩) fun _ _ _ _ o x _ v => o x v⟩)
  rw [add_neg_cancel_left] at k
  refine ⟨c ^ N, pow_ne_zero _ c0, by rw [map_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) c1 n0, nr_mono (nr_and (nr_and h k) (nr_all (insert Q (insert Q' S)) r1)) fun s g n f ⟨⟨a, d⟩, e⟩ o q => ?_⟩
  have : ∀ P, ∃ x : ℝ, x ≠ 0 ∧ (P ∈ insert Q (insert Q' S) → IsSizeAtPlace b s n f P x) := fun P => (em _).elim (fun u => (e P u).imp fun _ v => ⟨sz_ne v.1, fun _ => v.1⟩) fun u => ⟨1, one_ne_zero, fun v => (u v).elim⟩
  choose x u v using this
  have := cg_mul (d x u fun P m => v P (by simp [m])) (cg_inv (cg_pow (a o _ _ q (v Q (by simp)) (v Q' (by simp))) N))
  rw [prod_smul_single_sub_single_zpow N Q' Q u, div_pow (x Q' / x Q), inv_div, mul_div_cancel₀ _ (pow_ne_zero _ (div_ne_zero (u _) (u _)))] at this
  rwa [map_pow, norm_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
end ProPGrothendieck.PlaceModelReduction.L
