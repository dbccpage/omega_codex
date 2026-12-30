import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.SecondLemmas.Part18

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_integral_one_le_val_action_sub {p : ℕ} [Fact p.Prime] (Y : Fr p) {w : AbsoluteValue Y.T.KK ℝ} (nv : NormalizedValueCondition p w) (U O : OpenSubgroup Y.P) (le : O ≤ U) (hI : Y.TowerInertiaSet w ∩ U ⊆ O) :
    ∃ η ∈ fx (Qb p) Y.T.af O, (∀ d, w (Y.T.af d η) ≤ 1) ∧ ∀ g ∈ U, g ∉ O → 1 ≤ w (Y.T.af g η - η) := by
  classical
  let G : Y.T.KK → Prop := fun a => a ∈ fx (Qb p) Y.T.af O ∧ ∀ d, w (Y.T.af d a) ≤ 1
  have cov : (U : Set Y.P) ∩ (O : Set Y.P)ᶜ ⊆ ⋃ a : Y.T.KK, {g | G a ∧ 1 ≤ w (Y.T.af g a - a)} := fun g ⟨gU, gO⟩ => by
    by_contra hn
    obtain ⟨o, ho, q⟩ := exists_mul_mem_inertia Y nv O g fun a ha hd => not_le.1 fun c => hn (Set.mem_iUnion.2 ⟨a, ⟨ha, hd⟩, c⟩)
    have m : g * o ∈ O := hI ⟨q, mul_mem gU (le ho)⟩
    exact gO ((O.toSubgroup.mul_mem_cancel_right ho).1 m)
  have op : ∀ a : Y.T.KK, IsOpen {g | G a ∧ 1 ≤ w (Y.T.af g a - a)} := fun a => (isLocallyConstant_orbit_map₃ Y.T.lin a) {y | G a ∧ 1 ≤ w (y - a)}
  obtain ⟨J, hJ⟩ := (U.isClosed.inter O.isOpen.isClosed_compl).isCompact.elim_finite_subcover _ op cov
  have gJ : ∀ a : (J.filter G), G a.1 := fun a => (Finset.mem_filter.1 a.2).2
  let A : Set ((J.filter G) → Y.T.KK) := {t | ∃ g ∈ U, g ∉ O ∧ t = fun a => Y.T.af g a.1 - a.1}
  have fin : A.Finite := (Set.Finite.pi fun a : (J.filter G) => ((isLocallyConstant_orbit_map₃ Y.T.lin a.1).comp (· - a.1)).range_finite).subset (by
    rintro _ ⟨g, -, -, rfl⟩ a -
    exact ⟨g, rfl⟩)
  obtain ⟨c, c1, hc⟩ := exists_integral_combination_one_le_abs nv fin (by
    rintro _ ⟨g, gU, gO, rfl⟩
    obtain ⟨a, ma, ga, q⟩ := Set.mem_iUnion₂.1 (hJ ⟨gU, gO⟩)
    exact ⟨⟨a, Finset.mem_filter.2 ⟨ma, ga⟩⟩, q⟩)
  have dη : ∀ d, Y.T.af d (∑ a, c a • a.1) = ∑ a, c a • Y.T.af d a.1 := fun d => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => af_map_smul Y d _ _
  refine ⟨∑ a, c a • a.1, sum_mem fun a _ => IntermediateField.smul_mem _ (gJ a).1, fun d => ?_, fun g gU gO => ?_⟩
  · rw [dη]
    exact nonarchimedean_finset_sum_le₂ nv.1 zero_le_one fun a _ => by rw [Algebra.smul_def, map_mul, nv.2]; exact mul_le_one₀ (c1 a) (w.nonneg _) ((gJ a).2 d)
  · have : 1 ≤ w (∑ a, c a • (Y.T.af g a.1 - a.1)) := hc _ ⟨g, gU, gO, rfl⟩
    rwa [show ∑ a, c a • (Y.T.af g a.1 - a.1) = Y.T.af g (∑ a, c a • a.1) - ∑ a, c a • a.1 by
      rw [dη, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => smul_sub _ _ _] at this
theorem unramified_layer_simple_root (_ : H4) : UnramifiedLayerBySimpleRoot := by
  intro p _ Y w U O nv le hI
  classical
  obtain ⟨η, ηO, η1, hη⟩ := exists_integral_one_le_val_action_sub Y nv U O le hI
  have fO := fun z => T.B.mem_fixedField_iff_forall_action Y.T.lin O.toSubgroup z
  have fU := fun z => T.B.mem_fixedField_iff_forall_action Y.T.lin U.toSubgroup z
  have st : ∀ g ∈ U, Y.T.af g η = η → g ∈ O := fun g gU e => by
    by_contra h
    have := hη g gU h
    rw [e, sub_self, map_zero] at this
    linarith
  obtain ⟨Ω, hΩ, im'⟩ := exists_finset_orbit_subgroup Y U.toSubgroup η
  have im : ∀ d ∈ U, Ω.image (Y.T.af d) = Ω := fun d hd => im' d hd
  have ηΩ : η ∈ Ω := (hΩ η).2 ⟨1, one_mem _, by simp⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial Y.T.KK, Q = ∏ y ∈ Ω, (X - C y) := ⟨_, rfl⟩
  have cQ : ∀ i, Q.coeff i ∈ fx (Qb p) Y.T.af U := fun i => hQ ▸ coeff_prod_X_sub_C_mem_fx Y _ im i
  obtain ⟨f, hf, -, fm⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts Q).2 fun n => ⟨⟨Q.coeff n, cQ n⟩, rfl⟩ : Q ∈ lifts (algebraMap (fx (Qb p) Y.T.af U) Y.T.KK))
    (hQ ▸ monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ∏ y ∈ Ω.erase η, (η - y) := ⟨_, rfl⟩
  have dQ : (derivative Q).eval η = δ := by
    rw [hQ, ← Finset.mul_prod_erase _ _ ηΩ, derivative_mul, eval_add, eval_mul, eval_mul, hδ, eval_prod]
    simp
  have wδ : w δ = 1 := by
    rw [hδ, map_prod]
    refine Finset.prod_eq_one fun y m => ?_
    obtain ⟨ne, m⟩ := Finset.mem_erase.1 m
    obtain ⟨g, gU, rfl⟩ := (hΩ y).1 m
    refine le_antisymm ?_ ?_
    · rw [sub_eq_add_neg]
      exact (nv.1 _ _).trans (max_le (by simpa using η1 1) (by rw [w.map_neg]; exact η1 g))
    · rw [← w.map_neg, neg_sub]
      exact hη g gU fun h => ne ((fO η).1 ηO g h)
  refine ⟨η, f, fm, fun i => ?_, ?_, ?_, le_antisymm ?_ ?_⟩
  · have : ((f.coeff i : fx (Qb p) Y.T.af U) : Y.T.KK) = Q.coeff i := by rw [← hf, coeff_map]; rfl
    rw [this, hQ]
    exact val_coeff_prod_X_sub_C_le_one nv.1 (fun y m => by obtain ⟨g, -, rfl⟩ := (hΩ y).1 m; exact η1 g) i
  · rw [← eval_map_algebraMap, hf, hQ, eval_prod]
    exact Finset.prod_eq_zero ηΩ (by simp)
  · rw [← eval_map_algebraMap, ← derivative_map, hf, dQ, wδ]
  · exact adjoin_le_iff.2 (Set.insert_subset ηO fun z hz => (fO z).2 fun d hd => (fU z).1 hz d (le hd))
  · intro a ha
    have KE : ∀ z ∈ fx (Qb p) Y.T.af U, z ∈ adjoin (Qb p) (insert η (fx (Qb p) Y.T.af U : Set Y.T.KK)) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    have ηE : η ∈ adjoin (Qb p) (insert η (fx (Qb p) Y.T.af U : Set Y.T.KK)) := subset_adjoin _ _ (Or.inl rfl)
    generalize adjoin (Qb p) (insert η (fx (Qb p) Y.T.af U : Set Y.T.KK)) = E at KE ηE ⊢
    have ev : ∀ G : Polynomial Y.T.KK, (∀ i, G.coeff i ∈ fx (Qb p) Y.T.af U) → G.eval η ∈ E := fun G h => by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => mul_mem (KE _ (h i)) (pow_mem ηE i)
    have δE : δ ∈ E := dQ ▸ ev _ fun i => by rw [coeff_derivative]; exact mul_mem (cQ _) (add_mem (_root_.natCast_mem _ i) (one_mem _))
    obtain ⟨α, hα⟩ : ∃ α : Y.T.KK → Y.T.KK, ∀ g ∈ U, α (Y.T.af g η) = Y.T.af g a := by
      refine ⟨fun y => if h : ∃ g ∈ U, Y.T.af g η = y then Y.T.af h.choose a else 0, fun g gU => ?_⟩
      have h : ∃ g' ∈ U, Y.T.af g' η = Y.T.af g η := ⟨g, gU, rfl⟩
      show (if h : ∃ g' ∈ U, Y.T.af g' η = Y.T.af g η then Y.T.af h.choose a else 0) = _
      rw [dif_pos h]
      obtain ⟨u, e⟩ := h.choose_spec
      generalize h.choose = g' at u e
      have m := st (g⁻¹ * g') (mul_mem (inv_mem gU) u) (by rw [map_mul, RingAut.mul_apply, e, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
      have t := (fO a).1 ha _ m
      rw [map_mul, RingAut.mul_apply] at t
      have t' := congrArg (Y.T.af g) t
      rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one] at t'
      exact t'
    let T : Y.T.KK → Polynomial Y.T.KK := fun y => C (α y) * ∏ z ∈ Ω.erase y, (X - C z)
    have Tm : ∀ d ∈ U, ∀ y ∈ Ω, (T y).map (RingEquiv.toRingHom (Y.T.af d)) = T (Y.T.af d y) := fun d dU y m => by
      obtain ⟨g, gU, rfl⟩ := (hΩ y).1 m
      have e1 : α (Y.T.af d (Y.T.af g η)) = Y.T.af d (Y.T.af g a) := by rw [← RingAut.mul_apply, ← map_mul, hα _ (mul_mem dU gU), map_mul]; rfl
      show (C _ * _).map _ = C _ * _
      rw [Polynomial.map_mul, map_C, map_prod_X_sub_C_eq_prod_image, Finset.image_erase (Y.T.af d).injective, im d dU, hα g gU, e1]
      rfl
    have cG : ∀ i, (∑ y ∈ Ω, T y).coeff i ∈ fx (Qb p) Y.T.af U := fun i => (fU _).2 fun d dU => by
      have e2 : (∑ y ∈ Ω, T y).map (RingEquiv.toRingHom (Y.T.af d)) = ∑ y ∈ Ω, T y := by
        rw [Polynomial.map_sum, Finset.sum_congr rfl (Tm d dU)]
        conv_rhs => rw [← im d dU]
        rw [Finset.sum_image fun x _ y _ h => (Y.T.af d).injective h]
      have e3 := congrArg (fun P : Polynomial Y.T.KK => P.coeff i) e2
      simp only [coeff_map] at e3
      exact e3
    have eG : (∑ y ∈ Ω, T y).eval η = a * δ := by
      rw [eval_finsetSum, Finset.sum_eq_single η]
      · show (C _ * _).eval η = _
        have e4 : α η = a := by simpa using hα 1 (one_mem _)
        rw [eval_mul, eval_C, eval_prod, hδ, e4]
        simp
      · intro y _ ne
        show (C _ * _).eval η = _
        rw [eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨ne.symm, ηΩ⟩) (by simp), mul_zero]
      · exact fun h => absurd ηΩ h
    have δ0 : δ ≠ 0 := fun h => by rw [h, map_zero] at wδ; exact zero_ne_one wδ
    rw [show a = (∑ y ∈ Ω, T y).eval η / δ by rw [eG, mul_div_cancel_right₀ _ δ0]]
    exact div_mem (ev _ cG) δE
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
