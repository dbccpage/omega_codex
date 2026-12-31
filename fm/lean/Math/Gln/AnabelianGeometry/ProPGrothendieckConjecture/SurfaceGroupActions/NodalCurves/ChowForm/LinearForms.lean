import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.ChowForm.PolynomialFunctions

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

section
variable {C D E J : Type} [Field C] [Field D] [Field E] {h : ℕ}
theorem isHomogeneous_add_self_of_bi {r : ℕ} {F : MvPolynomial (J ⊕ J) D} (hF : IsSymmetricBihomogeneous r F) : F.IsHomogeneous (r + r) := by
  intro d hd
  have h1 := congrArg (AddMonoidHom.fst ℕ ℕ + AddMonoidHom.snd ℕ ℕ) (hF.2.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum, map_sum] at h1
  rw [Finsupp.weight_apply, Finsupp.sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  cases i <;> simp

theorem eval_smul_of_isHomogeneous₂ {m : ℕ} {F : MvPolynomial J D} (hF : F.IsHomogeneous m) (s : D) (x : J → D) :
    MvPolynomial.eval (s • x) F = s ^ m * MvPolynomial.eval x F := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hF.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_left_comm, ← Finset.prod_mul_distrib]
  simp [mul_pow]

theorem bi_map_ringHom (e : C →+* E) {r : ℕ} {F : MvPolynomial (J ⊕ J) C} (hF : IsSymmetricBihomogeneous r F) : IsSymmetricBihomogeneous r (F.map e) := by
  refine ⟨fun h0 => hF.1 (MvPolynomial.map_injective e e.injective (by rw [h0, map_zero])), fun d hd => hF.2.1 fun h0 => hd ?_, ?_⟩
  · rw [MvPolynomial.coeff_map, h0, map_zero]
  · rw [← MvPolynomial.map_rename, hF.2.2]

theorem eval_pair_map_comp₂ (e : C →+* E) (F : MvPolynomial (J ⊕ J) C) (a b : J → C) :
    e2 (F.map e) (e ∘ a) (e ∘ b) = e (e2 F a b) := by
  unfold e2
  rw [MvPolynomial.eval_map, ← Sum.comp_elim, ← MvPolynomial.eval₂_comp]

theorem pd_map_ringHom_comp [CharZero E] (e : C →+* E) {F : MvPolynomial (Ix h ⊕ Ix h) C} {α : Ix h → C} {n : ℕ}
    {y : Fin n → Ix h → C} (H : VectorTupleCondition F α y) : VectorTupleCondition (F.map e) (e ∘ α) fun j => e ∘ y j := by
  obtain ⟨c, hc⟩ := H
  refine ⟨e c, fun β => ?_⟩
  have hp := isMvPolynomialFunction_sub (isMvPolynomialFunction_r (F.map e) (e ∘ α)) (isMvPolynomialFunction_mul (isMvPolynomialFunction_c (e c)) (isMvPolynomialFunction_prod fun j => isMvPolynomialFunction_sy (e ∘ y j)))
  have := polyFun_eq_zero_of_rat_sy_ne_zero ∅ (by simp) _ hp (fun a _ => by
    rw [← comp_ratCastPoint e, eval_pair_map_comp₂, hc, map_mul, map_prod]
    simp [map_sy_eq_sy_comp]) β
  exact sub_eq_zero.1 this

theorem symplectic_smul_sub_smul_right (y u v : Ix h → D) (s t : D) : sy y (s • u - t • v) = s * sy y u - t * sy y v := by
  simp only [sy, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem symplectic_smul_sub_smul_left (y u v : Ix h → D) (s t : D) : sy (s • u - t • v) y = s * sy u y - t * sy v y := by
  simp only [sy, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

def symplecticCrossLinearForm (α β : Ix h → D) (i : Ix h) : MvPolynomial (Ix h) D :=
  sy MvPolynomial.X (MvPolynomial.C ∘ β) * MvPolynomial.C (α i) - sy MvPolynomial.X (MvPolynomial.C ∘ α) * MvPolynomial.C (β i)

theorem symplecticCrossLinearForm_hom (α β : Ix h → D) (i : Ix h) : (symplecticCrossLinearForm α β i).IsHomogeneous 1 := by
  have : ∀ γ : Ix h → D, (sy MvPolynomial.X (MvPolynomial.C ∘ γ) : MvPolynomial (Ix h) D).IsHomogeneous 1 := fun γ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      ((MvPolynomial.isHomogeneous_X D _).mul (MvPolynomial.isHomogeneous_C _ _)).sub
        ((MvPolynomial.isHomogeneous_X D _).mul (MvPolynomial.isHomogeneous_C _ _))
  exact ((this β).mul (MvPolynomial.isHomogeneous_C _ _)).sub ((this α).mul (MvPolynomial.isHomogeneous_C _ _))

theorem symplecticCrossLinearForm_ev (e : D →+* E) (F : MvPolynomial (Ix h ⊕ Ix h) D) (α β γ : Ix h → D) (Y : Ix h → E) :
    MvPolynomial.eval₂ e Y (MvPolynomial.aeval (Sum.elim (symplecticCrossLinearForm α β) (symplecticCrossLinearForm γ β)) F) =
      e2 (F.map e) (sy Y (e ∘ β) • (e ∘ α) - sy Y (e ∘ α) • (e ∘ β)) (sy Y (e ∘ β) • (e ∘ γ) - sy Y (e ∘ γ) • (e ∘ β)) := by
  unfold e2
  rw [MvPolynomial.eval_map, MvPolynomial.aeval_eq_bind₁, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁,
    MvPolynomial.coe_eval₂Hom]
  congr 1
  funext i
  cases i <;> simp [symplecticCrossLinearForm, sy]

theorem exists_eq_smul_of_form_eq_prod_key [CharZero E] (e : C →+* E) (e' : D →+* E) {Z : Set (Ix h → C)} {Z' : Set (Ix h → D)}
    {F : MvPolynomial (Ix h ⊕ Ix h) D} (hF : FormVanishesOn F Z') (hS : Sub e e' Z Z') {y : Ix h → C} (hy : y ∈ Z) (h0 : y ≠ 0)
    {a : Ix h → ℚ} (ha : sy y (ratCastPoint C a) = 0) {n : ℕ} {Y : Fin n → Ix h → E} (hY : ∀ l, Y l ≠ 0) {c : E} (hc : c ≠ 0)
    (H : ∀ β, e2 (F.map e') (ratCastPoint E a) β = c * ∏ j, sy (Y j) β) : ∃ (l : _) (u : E), e ∘ y = u • Y l := by
  obtain ⟨b, hb⟩ := exists_ratCastPoint_sy_ne_zero {e ∘ y} (by simpa using (ringHom_comp_ne_zero e h0).symm)
  have hs : sy (e ∘ y) (ratCastPoint E b) ≠ 0 := hb _ (Finset.mem_singleton_self _)
  have ha' : sy (e ∘ y) (ratCastPoint E a) = 0 := by rw [← comp_ratCastPoint e, ← map_sy_eq_sy_comp, ha, map_zero]
  set s := sy (e ∘ y) (ratCastPoint E b) with hs'
  by_contra hn
  obtain ⟨g, hg⟩ := exists_ratCastPoint_sy_ne_zero (Finset.univ.image fun l => s • Y l - sy (Y l) (ratCastPoint E b) • (e ∘ y)) (by
    rw [Finset.mem_image]
    rintro ⟨l, -, hl⟩
    rw [sub_eq_zero] at hl
    have ht : sy (Y l) (ratCastPoint E b) ≠ 0 := by
      intro ht
      rw [ht, zero_smul, smul_eq_zero] at hl
      exact hl.elim hs (hY l)
    refine hn ⟨l, (sy (Y l) (ratCastPoint E b))⁻¹ * s, ?_⟩
    rw [mul_smul, hl, smul_smul, inv_mul_cancel₀ ht, one_smul])
  have h1 := hS _ _ ((isHomogeneous_add_self_of_bi hF.1).aeval (Sum.elim (symplecticCrossLinearForm (ratCastPoint D a) (ratCastPoint D b)) (symplecticCrossLinearForm (ratCastPoint D g) (ratCastPoint D b)))
    (n := 1) (fun i => by cases i <;> exact symplecticCrossLinearForm_hom _ _ _)) (fun w hw => by
      have := symplecticCrossLinearForm_ev (RingHom.id D) F (ratCastPoint D a) (ratCastPoint D b) (ratCastPoint D g) w
      rw [MvPolynomial.map_id] at this
      refine Eq.trans this (hF.2 w hw _ _ ?_ ?_) <;> rw [symplectic_smul_sub_smul_right] <;> ring) y hy
  rw [symplecticCrossLinearForm_ev, comp_ratCastPoint, comp_ratCastPoint, comp_ratCastPoint, ha', zero_smul, sub_zero, ← hs'] at h1
  have h2 := eval_smul_of_isHomogeneous₂ (isHomogeneous_add_self_of_bi (bi_map_ringHom e' hF.1)) s
    (Sum.elim (ratCastPoint E a) ((1 : E) • ratCastPoint E g - (s⁻¹ * sy (e ∘ y) (ratCastPoint E g)) • ratCastPoint E b))
  have h3 : s • Sum.elim (ratCastPoint E a) ((1 : E) • ratCastPoint E g - (s⁻¹ * sy (e ∘ y) (ratCastPoint E g)) • ratCastPoint E b) =
      Sum.elim (s • ratCastPoint E a) (s • ratCastPoint E g - sy (e ∘ y) (ratCastPoint E g) • ratCastPoint E b) := by
    funext i
    cases i with
    | inl i => simp
    | inr i =>
      simp only [Pi.smul_apply, Sum.elim_inr, Pi.sub_apply, smul_eq_mul]
      field_simp
  rw [h3] at h2
  have h4 := (h1.symm.trans h2).symm
  have h5 := (mul_eq_zero.1 h4).resolve_left (pow_ne_zero _ hs)
  have h6 := (mul_eq_zero.1 ((H _).symm.trans h5)).resolve_left hc
  obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h6
  apply hg _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  rw [symplectic_smul_sub_smul_right] at hl
  rw [symplectic_smul_sub_smul_left, ← mul_zero s, ← hl]
  field_simp
end

theorem chowFormLinearFactors_of_multiplicityFromSet_unq : MultiplicityFromSet → FormUniquenessStatement → ChowFormLinearFactors := by
  intro hM hU C D E _ _ _ _ h e e' Z Z' F F' hF hF' hS hS'
  have : Infinite E := Infinite.of_injective _ (Nat.cast_injective (R := E))
  refine hU E (Ix h) _ _ _ (bi_map_ringHom e hF.1.1) (bi_map_ringHom e' hF'.1.1) fun a b b' => ?_
  have hp := isMvPolynomialFunction_sub (isMvPolynomialFunction_mul (isMvPolynomialFunction_l (F.map e) b) (isMvPolynomialFunction_l (F'.map e') b'))
    (isMvPolynomialFunction_mul (isMvPolynomialFunction_l (F.map e) b') (isMvPolynomialFunction_l (F'.map e') b))
  refine sub_eq_zero.1 (polyFun_eq_zero_of_ratCastPoint_mem e e' hF.2 hF'.2 _ hp ?_ a)
  rintro α ⟨y, hy, hl, hd⟩ ⟨y', hy', hl', hd'⟩
  obtain ⟨c, hc⟩ := pd_map_ringHom_comp e hd
  obtain ⟨c', hc'⟩ := pd_map_ringHom_comp e' hd'
  rw [comp_ratCastPoint] at hc hc'
  by_cases h0 : c = 0
  · simp [hc, h0]
  by_cases h0' : c' = 0
  · simp [hc', h0']
  obtain ⟨σ, u, hu⟩ := (hM E (Ix h) _ _ (lg_comp_ringHom e hl)).2 _ (lg_comp_ringHom e' hl')
    (fun j => exists_eq_smul_of_form_eq_prod_key e e' hF'.1 hS (hy j).1 (hl.1 j) (hy j).2 (lg_comp_ringHom e' hl').1 h0' hc')
    (fun j => exists_eq_smul_of_form_eq_prod_key e' e hF.1 hS' (hy' j).1 (hl'.1 j) (hy' j).2 (lg_comp_ringHom e hl).1 h0 hc)
  have hq : ∀ β, ∏ j, sy (e ∘ y j) β = (∏ j, u j) * ∏ j, sy (e' ∘ y' j) β := by
    intro β
    rw [← Equiv.prod_comp σ fun j => sy (e' ∘ y' j) β, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have := symplectic_smul_sub_smul_left β (e' ∘ y' (σ j)) 0 (u j) 0
    rw [zero_smul, sub_zero, zero_mul, sub_zero] at this
    rw [hu j, this]
  simp only [hc, hc', hq]
  ring
end ProPGrothendieck.NodalCurveReduction
