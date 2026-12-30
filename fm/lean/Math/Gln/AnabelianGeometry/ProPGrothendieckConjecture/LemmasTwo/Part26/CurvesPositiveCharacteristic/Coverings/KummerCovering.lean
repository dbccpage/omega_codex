import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.DeckTransformations

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion Finsupp
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv)
variable {k : Type} [Field k] [IsAlgClosed k] {Y T : Fn k} (m : CurveMapWithPlaces k Y.F T.F)
def placeImage₄ (γ : T.F ≃ₐ[k] T.F) (τ : Place k T.F) : Place k T.F := placeComapOfConstantPreserving γ.symm.toRingEquiv (fun c => ⟨c, γ.symm.commutes c⟩) τ
omit [IsAlgClosed k] in
theorem map_mem_placeImage_iff (γ : T.F ≃ₐ[k] T.F) (τ : Place k T.F) (a : T.F) : γ a ∈ (placeImage₄ γ τ).1 ↔ a ∈ τ.1 := by
  show γ.symm (γ a) ∈ τ.1 ↔ _
  rw [AlgEquiv.symm_apply_apply]
omit [IsAlgClosed k] in
theorem proj_placeImage_deck {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (m.ψ a) = m.ψ a) (τ : Place k T.F) : m.π (placeImage₄ γ τ) = m.π τ :=
  Subtype.ext (SetLike.ext fun a => by
    have := map_mem_placeImage_iff γ τ (m.ψ a)
    rw [hγ a] at this
    rw [← m.ov, ← m.ov, this])
theorem deck_eq_one_of_fixes_place (pb : CurvePullbackStatement) {n : ℕ} (hn : (n : k) ≠ 0) (fu : CoveringFullnessCondition m.ψ n) {γ : T.F ≃ₐ[k] T.F} (hγ : ∀ a, γ (m.ψ a) = m.ψ a) {τ : Place k T.F} (st : ∀ a, γ a ∈ τ.1 ↔ a ∈ τ.1) : γ = 1 := by
  refine algEquiv_eq_one_of_fixes_generators γ fu.2 fun y hy => ?_
  obtain ⟨f, df, e⟩ := hy
  by_cases y0 : y = 0
  · rw [y0, map_zero]
  have n0 : n ≠ 0 := fun q => hn (by rw [q, Nat.cast_zero])
  have nz : (n : ℤ) ≠ 0 := by exact_mod_cast n0
  have f0 : f ≠ 0 := fun q => y0 (by rw [q, map_zero] at e; exact (pow_eq_zero_iff n0).1 e)
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  obtain ⟨-, -, pe, -⟩ := (pb k Y T).2 m u hu
  obtain ⟨j, hj⟩ := df (m.π τ)
  obtain ⟨b, hb⟩ : ∃ b, b = m.ψ (u (m.π τ)) ^ j := ⟨_, rfl⟩
  have b0 : b ≠ 0 := hb ▸ zpow_ne_zero _ ((map_ne_zero _).2 (hu _).1)
  have o0 : ord τ (y / b) = 0 := by
    have h1 : (n : ℤ) * ord τ y = n * (j * ord τ (m.ψ (u (m.π τ)))) := by rw [← C.ord_pow, e, (pe τ f).2, hj, mul_assoc]
    rw [C.ord_div τ y0 b0, hb, C.ord_zpow, mul_left_cancel₀ nz h1, sub_self]
  have hz : ∀ V : Place k T.F, 0 ≤ ord V (γ y / y) := fun V => by
    have h := C.ord_pow V (γ y / y) n
    rw [div_pow, ← map_pow, e, hγ, div_self ((map_ne_zero _).2 f0), C.ord_one] at h
    exact ((mul_eq_zero.1 h.symm).resolve_left nz).ge
  obtain ⟨c, hc⟩ := C.const_of_regular hz
  obtain ⟨r, hr⟩ := C.exists_value_thm τ ((C.mem_iff_ord τ _).2 o0.ge)
  rw [C.val_lt_one_iff] at hr
  have gb : γ b = b := by rw [hb, map_zpow₀, hγ]
  have hr' : γ (y / b - algebraMap k _ r) = 0 ∨ 1 ≤ ord τ (γ (y / b - algebraMap k _ r)) := hr.imp (fun h => by rw [h, map_zero]) fun h => h.trans (ord_apply_eq_of_mem_iff γ.toRingEquiv τ τ st _).ge
  have hn' : -(y / b - algebraMap k _ r) = 0 ∨ 1 ≤ ord τ (-(y / b - algebraMap k _ r)) := hr.imp (fun h => by rw [h, neg_zero]) fun h => by rw [C.ord_neg]; exact h
  have key : γ (y / b - algebraMap k _ r) + -(y / b - algebraMap k _ r) = algebraMap k _ (c - 1) * (y / b) := by
    rw [map_sub, map_div₀, gb, AlgEquiv.commutes, (div_eq_iff y0).1 hc, map_sub, map_one]
    ring
  have d := C.ord_add_ge τ hr' hn'
  rw [key] at d
  by_contra ne
  have c1 : algebraMap k T.F (c - 1) ≠ 0 := (map_ne_zero _).2 fun q => ne (by rw [(div_eq_iff y0).1 hc, sub_eq_zero.1 q, map_one, one_mul])
  rcases d with d | d
  · exact mul_ne_zero c1 (div_ne_zero y0 b0) d
  · rw [C.ord_mul τ c1 (div_ne_zero y0 b0), C.ord_const, o0] at d
    omega
theorem deg_sum_single_eq_card (s : Finset (Place k T.F)) : deg (∑ x ∈ s, single x (1 : ℤ)) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [C.deg_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, C.deg_add, C.deg_single, ih, Finset.card_insert_of_notMem hx]; push_cast; ring
theorem unramified_and_fibre_eq_orbit (pb : CurvePullbackStatement) {n : ℕ} (hn : (n : k) ≠ 0) (fu : CoveringFullnessCondition m.ψ n) (gl : IsGaloisCovering m.ψ) {u : Place k Y.F → Y.F} (hu : ∀ V, IsUnif V (u V)) (τ τ' : Place k T.F) (e : m.π τ' = m.π τ) :
    ord τ' (m.ψ (u (m.π τ'))) = 1 ∧ ∃ γ : T.F ≃ₐ[k] T.F, (∀ a, γ (m.ψ a) = m.ψ a) ∧ τ' = placeImage₄ γ τ := by
  classical
  obtain ⟨-, d0, pe, pE⟩ := (pb k Y T).2 m u hu
  obtain ⟨E', hE, dE⟩ := pE (single (m.π τ) 1)
  have : Finite {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} := Nat.finite_of_card_ne_zero (by rw [gl]; exact d0)
  let _ := Fintype.ofFinite {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a}
  have inj : Function.Injective fun γ : {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} => placeImage₄ γ.1 τ := fun γ δ h => by
    have h : placeImage₄ γ.1 τ = placeImage₄ δ.1 τ := h
    have := deck_eq_one_of_fixes_place m pb hn fu (γ := γ.1.trans δ.1.symm) (τ := τ) (fun a => by
      show δ.1.symm (γ.1 (m.ψ a)) = m.ψ a
      rw [γ.2, AlgEquiv.symm_apply_eq, δ.2]) (fun a => by
      show δ.1.symm (γ.1 a) ∈ τ.1 ↔ a ∈ τ.1
      rw [← map_mem_placeImage_iff δ.1 τ, AlgEquiv.apply_symm_apply, ← h, map_mem_placeImage_iff])
    exact Subtype.ext (AlgEquiv.ext fun a => (AlgEquiv.symm_apply_eq _).1 (DFunLike.congr_fun this a))
  obtain ⟨Orb, hO⟩ : ∃ Orb, Orb = Finset.univ.image fun γ : {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} => placeImage₄ γ.1 τ := ⟨_, rfl⟩
  have cO : (Orb.card : ℤ) = m.dg := by
    rw [hO, Finset.card_image_of_injective _ inj, Finset.card_univ, ← Nat.card_eq_fintype_card, gl]
    rfl
  have ap : ∀ x, (∑ z ∈ Orb, single z (1 : ℤ)) x = if x ∈ Orb then 1 else 0 := fun x => by
    rw [Finsupp.finsetSum_apply]
    simp [single_apply]
  have le : ∑ z ∈ Orb, single z (1 : ℤ) ≤ E' := fun x => by
    rw [ap, hE]
    split_ifs with hx
    · rw [hO] at hx
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 hx
      have := (pe (placeImage₄ γ.1 τ) 0).1
      rw [proj_placeImage_deck m γ.2] at this ⊢
      rw [single_eq_same, one_mul]
      omega
    · exact mul_nonneg (by rw [single_apply]; split_ifs <;> norm_num) (pe _ 0).1.le
  have eq := C.eq_of_le_of_deg le (by rw [dE, C.deg_single, mul_one, deg_sum_single_eq_card, cO])
  have h1 := DFunLike.congr_fun eq τ'
  have h2 := (pe τ' 0).1
  rw [ap, hE, e, single_eq_same, one_mul] at h1
  rw [e] at h2 ⊢
  split_ifs at h1 with hx
  · rw [hO] at hx
    obtain ⟨γ, -, q⟩ := Finset.mem_image.1 hx
    exact ⟨h1.symm, γ.1, γ.2, q.symm⟩
  · omega
theorem tn_finite {n : ℕ} (hn : (n : k) ≠ 0) (fu : CoveringFullnessCondition m.ψ n) [IsGalois m.ψ.fieldRange T.F] [FiniteDimensional m.ψ.fieldRange T.F] : (PicardTorsion Y n).Finite := by
  have n0 : n ≠ 0 := fun q => hn (by rw [q, Nat.cast_zero])
  have nz : (n : ℤ) ≠ 0 := by exact_mod_cast n0
  have ex : ∀ c ∈ PicardTorsion Y n, ∃ (E : Dv k Y.F) (f : Y.F) (y : T.F), c = E ∧ f ≠ 0 ∧ (∀ V, ord V f = n * E V) ∧ y ^ n = m.ψ f := fun c hc => by
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨f, f0, hf⟩ : n • E ∈ principalDivisorSubgroup k Y.F := (QuotientAddGroup.eq_zero_iff _).1 hc
    have o : ∀ V, ord V f = n * E V := fun V => by
      have := DFunLike.congr_fun hf V
      simpa [C.principalDivisor_apply₂] using this.symm
    obtain ⟨y, hy⟩ := fu.1 f fun V => ⟨E V, o V⟩
    exact ⟨E, f, y, rfl, f0, o, hy⟩
  choose! E f y h1 h2 h3 h4 using ex
  have y0 : ∀ c ∈ PicardTorsion Y n, y c ≠ 0 := fun c hc q => (map_ne_zero m.ψ).2 (h2 c hc) (by rw [← h4 c hc, q, zero_pow n0])
  have : Finite {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a} := Finite.of_equiv _ (deckMapEquiv m.ψ).symm
  refine Set.Finite.of_injOn (f := fun c (γ : {γ : T.F ≃ₐ[k] T.F // ∀ a, γ (m.ψ a) = m.ψ a}) => γ.1 (y c) / y c) (t := {χ | ∀ γ, χ γ ∈ {z : T.F | z ^ n = 1}})
    (fun c hc γ => ?_) (fun c hc c' hc' q => ?_) (Set.Finite.pi' fun _ => (Polynomial.nthRootsFinset n (1 : T.F)).finite_toSet.subset fun z hz => (Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero n0) 1).2 hz)
  · show (γ.1 (y c) / y c) ^ n = 1
    rw [div_pow, ← map_pow, h4 c hc, γ.2, div_self ((map_ne_zero _).2 (h2 c hc))]
  · obtain ⟨b, hb⟩ := mem_range_of_fixed_by_deck m.ψ (x := y c / y c') fun γ hγ => by
      have := (div_eq_div_iff (y0 c hc) (y0 c' hc')).1 (congrFun q ⟨γ, hγ⟩)
      rw [map_div₀, div_eq_div_iff ((map_ne_zero _).2 (y0 c' hc')) (y0 c' hc'), this, mul_comm]
    have bn : b ^ n * f c' = f c := m.ψ.injective (by show m.ψ (b ^ n * f c') = m.ψ (f c); rw [map_mul, map_pow, hb, div_pow, h4 c hc, h4 c' hc', div_mul_cancel₀ _ ((map_ne_zero _).2 (h2 c' hc'))])
    have b0 : b ≠ 0 := fun z => h2 c hc (by rw [← bn, z, zero_pow n0, zero_mul])
    rw [h1 c hc, h1 c' hc']
    refine QuotientAddGroup.eq.2 ⟨b⁻¹, inv_ne_zero b0, Finsupp.ext fun V => ?_⟩
    have := h3 c hc V
    rw [← bn, C.ord_mul V (pow_ne_zero _ b0) (h2 c' hc'), C.ord_pow, h3 c' hc' V, ← mul_add] at this
    have := mul_left_cancel₀ nz this
    rw [C.principalDivisor_apply₂, C.ord_inv, Finsupp.add_apply, Finsupp.neg_apply]
    omega
theorem levelCoveringStatement_of_curvePullback (pb : CurvePullbackStatement) : LevelCoveringStatement := by
  intro k _ _ Y T m n hn fu
  choose u hu using fun V : Place k Y.F => C.exists_isUnif_thm V
  obtain ⟨-, d0, pe, -⟩ := (pb k Y T).2 m u hu
  have := isGalois_fieldRange_of_coveringFullness m.ψ hn fu
  have fd : FiniteDimensional m.ψ.fieldRange T.F := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero d0)
  have gl := isGaloisCovering_of_isGalois_fieldRange m.ψ
  refine ⟨tn_finite m hn fu, gl, fun τ a => by rw [(pe τ a).2, (unramified_and_fibre_eq_orbit m pb hn fu gl hu τ τ rfl).1, mul_one], fun τ τ' e => ?_⟩
  obtain ⟨γ, hγ, q⟩ := (unramified_and_fibre_eq_orbit m pb hn fu gl hu τ τ' e.symm).2
  exact ⟨γ, hγ, fun a => by rw [q]; exact map_mem_placeImage_iff γ τ a⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
