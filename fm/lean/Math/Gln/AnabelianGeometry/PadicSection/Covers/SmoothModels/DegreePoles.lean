import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.DegreeGauss

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
open IsLocalRing Polynomial Forms
open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]

theorem isIntegral_iff_forall_mem (A : Type) [CommRing A] [Algebra A F] (f : F) :
    IsIntegral A f ↔ ∀ w : ValuationSubring F, (∀ a, algebraMap A F a ∈ w) → f ∈ w := by
  refine ⟨fun h w hw => ?_, fun h => by_contra fun hf => ?_⟩
  · obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
      (h.map_of_comp_eq ((algebraMap A F).codRestrict w hw) (.id F) rfl)
    exact (show c.1 = f from hc) ▸ c.2
  · have : IsIntegrallyClosedIn (integralClosure A F).toSubring F :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A F) F)
    obtain ⟨w, hw, hf⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A F).toSubring) hf
    exact hf (h w fun a => hw ((integralClosure A F).algebraMap_mem a))

theorem isIntegral_inv [CharP F p] {x : F} (h : IsIntegral ℤ x) : IsIntegral ℤ x⁻¹ :=
  let _ := ZMod.algebra F p
  isIntegral_trans (A := ZMod p) _ h.tower_top.inv

variable [Algebra ℚ_[p] F] {v : ValuationSubring F}

theorem valuation_eq_one {t : F} (h : IsGauss p t v) : v.valuation t = 1 := by
  simpa using h.transcendental X monic_X

theorem exists_inv {t : v} (h : IsGauss p t.1 v) :
    ∃ s : v, s.1 = t.1⁻¹ ∧ residue v s = (residue v t)⁻¹ := by
  obtain ⟨s, hs⟩ := ((v.valuation_eq_one_iff t).2 (valuation_eq_one h)).exists_right_inv
  exact ⟨s, eq_inv_of_mul_eq_one_right (congrArg Subtype.val hs),
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, hs, map_one])⟩

theorem isGauss_inv {t : F} (h : IsGauss p t v) : IsGauss p t⁻¹ v := by
  lift t to v using (v.valuation_le_one_iff t).1 (valuation_eq_one h).le
  have := charP_residueField h
  obtain ⟨s, hs, hr⟩ := exists_inv h
  refine hs ▸ ⟨h.padic, fun P hP => .trans ?_ ((v.valuation_eq_one_iff (P.eval₂ (Int.castRingHom v) s)).1
    ((residue_ne_zero_iff_isUnit _).1 fun e => not_isIntegral_residue h ?_))⟩
  · exact congrArg _ ((hom_eval₂ P _ v.subtype s).trans (by congr 1)).symm
  · rw [← inv_inv (residue v t), ← hr]
    rw [hom_eval₂] at e
    exact isIntegral_inv (p := p) ⟨P, hP, .trans (by congr 1) e⟩

theorem isGauss_or_forall_mem {t : F} (h : IsGauss p t v) {w : ValuationSubring F}
    (hw : ∀ a ∈ ℚ_[p]⟮t⟯, a ∈ v → a ∈ w) : IsGauss p t w ∨ ∀ c, algebraMap ℚ_[p] F c ∈ w := by
  have hint (c : ℚ_[p]) (hc : ‖c‖ ≤ 1) : algebraMap ℚ_[p] F c ∈ w :=
    hw _ (IntermediateField.algebraMap_mem _ c) ((h.padic c).2 hc)
  by_cases! hp : ∀ c : ℚ_[p], algebraMap ℚ_[p] F c ∈ w → ‖c‖ ≤ 1
  · refine .inl ⟨fun c => ⟨hp c, hint c⟩, fun P hP => ?_⟩
    have hm : aeval t P ∈ ℚ_[p]⟮t⟯ := by
      rw [aeval_eq_sum_range]
      exact sum_mem fun i _ => zsmul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ t) i) _
    have h1 := h.transcendental P hP
    have h0 : aeval t P ≠ 0 := fun e => by simp [e] at h1
    simp only [← ValuationSubring.valuation_le_one_iff] at hw
    exact (hw _ hm h1.le).antisymm ((w.valuation.one_le_val_iff h0).2 (hw _ (inv_mem hm) (by simp [h1])))
  · obtain ⟨a, ha, h1⟩ := hp
    refine .inr fun c => ?_
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖c‖ h1
    rw [← div_mul_cancel₀ c (pow_ne_zero n (norm_pos_iff.1 (one_pos.trans h1))), map_mul, map_pow]
    refine mul_mem (hint _ ?_) (pow_mem ha n)
    rw [norm_div, norm_pow]
    exact div_le_one_of_le₀ hn.le (by positivity)

theorem coeff_minpoly_mem (A K : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra K F] [Algebra A F] [IsScalarTower A K F] {f : F}
    (hf : IsIntegral A f) (i : ℕ) : ∃ a, algebraMap A F a = algebraMap K F ((minpoly K f).coeff i) :=
  ⟨(minpoly A f).coeff i, by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K hf, coeff_map, ← IsScalarTower.algebraMap_apply]⟩

variable {t f : v} (hv : ∀ w, IsGauss p t.1 w ↔ w = v) (ht : Transcendental ℚ_[p] t.1)
include hv ht

theorem residue_mem
    (hf : ∀ w : ValuationSubring F, (∀ c, algebraMap ℚ_[p] F c ∈ w) → t.1 ∈ w → f.1 ∈ w)
    {P : ValuationSubring (ResidueField v)} (hP : residue v t ∈ P) : residue v f ∈ P := by
  have h := (hv v).2 rfl
  have := ht.uniqueFactorizationMonoid_adjoin
  have h₁ : IsIntegral (Algebra.adjoin ℚ_[p] {t.1}) f.1 := (isIntegral_iff_forall_mem _ _).2 fun w hw =>
    hf w (fun c => hw (algebraMap _ _ c)) (hw ⟨_, Algebra.self_mem_adjoin_singleton _ _⟩)
  have h₂ : IsIntegral (v.comap (algebraMap ℚ_[p]⟮t.1⟯ F)) f.1 :=
    (isIntegral_iff_forall_mem _ _).2 fun w hw =>
      (isGauss_or_forall_mem h (w := w) fun a h h' => hw ⟨⟨a, h⟩, h'⟩).elim
        (fun h => by rw [(hv w).1 h]; exact f.2)
        fun h => hf w h (hw ⟨IntermediateField.AdjoinSimple.gen _ _, t.2⟩)
  let A := P.toSubring.comap (residue v)
  have hcoeff (i) : ∃ a : A, a.1.1 = algebraMap _ F ((minpoly ℚ_[p]⟮t.1⟯ f.1).coeff i) := by
    obtain ⟨a, ha⟩ := coeff_minpoly_mem _ ℚ_[p]⟮t.1⟯ h₁ i
    obtain ⟨b, hb⟩ := coeff_minpoly_mem _ ℚ_[p]⟮t.1⟯ h₂ i
    obtain ⟨q, hq⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ_[p] t.1).le a.2
    obtain ⟨c, u, e, hu, hres⟩ := exists_aeval_eq_mul h q
    replace e := (e.symm.trans hq).trans ha
    have hc : algebraMap ℚ_[p] F c * u ∈ v := by rw [e, ← hb]; exact b.2
    rw [← v.valuation_le_one_iff, map_mul, (v.valuation_eq_one_iff u).1
      ((residue_ne_zero_iff_isUnit u).1 hu), mul_one, v.valuation_le_one_iff] at hc
    refine ⟨⟨⟨_, hc⟩ * u, A.mul_mem ?_ (Subring.mem_comap.2 ?_)⟩, e⟩
    · rw [Subring.mem_comap, show residue v ⟨_, hc⟩ = _ from residue_algebraMap h ⟨c, (h.padic c).1 hc⟩]
      exact natCast_mem _ _
    · exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hP) hres
  obtain ⟨Q, hQ, -, hmonic⟩ := lifts_and_degree_eq_and_monic (f := v.subtype.comp A.subtype)
    ((lifts_iff_coeff_lifts _).2 fun i => by rw [coeff_map]; exact hcoeff i)
    ((minpoly.monic (h₁.tower_top (A := ℚ_[p]⟮t.1⟯))).map (algebraMap _ F))
  have hroot : Q.eval₂ A.subtype f = 0 := v.subtype_injective (by
    rw [hom_eval₂, ← eval_map, hQ, eval_map_algebraMap]; exact minpoly.aeval _ _)
  let _ : Algebra A (ResidueField v) := ((residue v).comp A.subtype).toAlgebra
  exact (isIntegral_iff_forall_mem A _).1
    ⟨Q, hmonic, (hom_eval₂ Q A.subtype (residue v) f).symm.trans (by rw [hroot, map_zero])⟩ P fun a => a.2

theorem polesLE_residue {N : ℕ} (hf : PolesLE ℚ_[p] f.1 t.1 N) :
    PolesLE (primeClosure (ResidueField v)) (residue v f) (residue v t) N := by
  rintro P -
  have ht0 : t.1 ≠ 0 := fun e => ht (e ▸ isAlgebraic_zero)
  rcases le_total (P.valuation (residue v t)) 1 with hP | hP
  · rw [max_eq_left hP, one_pow]
    rw [P.valuation_le_one_iff] at hP ⊢
    refine residue_mem hv ht (fun w hw htw => ?_) hP
    rcases eq_or_ne w ⊤ with rfl | hne
    · trivial
    rw [← w.valuation_le_one_iff] at htw ⊢
    simpa only [max_eq_left htw, one_pow] using hf w ⟨hne, hw⟩
  · obtain ⟨s, hs, hr⟩ := exists_inv ((hv v).2 rfl)
    rw [max_eq_right hP, ← div_le_one₀ (pow_pos (zero_lt_one.trans_le hP) N), ← map_pow, ← map_div₀,
      P.valuation_le_one_iff, div_eq_mul_inv, ← inv_pow, ← hr, ← map_pow, ← map_mul]
    refine residue_mem (p := p) (t := s) (fun w => ?_) (hs ▸ mt IsAlgebraic.inv_iff.1 ht)
      (fun w hw hsw => ?_) ?_
    · rw [← hv, hs]
      exact ⟨fun h => inv_inv t.1 ▸ isGauss_inv h, isGauss_inv⟩
    · rcases eq_or_ne w ⊤ with rfl | hne
      · trivial
      rw [← w.valuation_le_one_iff] at hsw ⊢
      rw [hs, ← w.valuation.one_le_val_iff ht0] at hsw
      have := hf w ⟨hne, hw⟩
      rw [max_eq_right hsw] at this
      simpa [hs, div_eq_mul_inv] using div_le_one_of_le₀ this zero_le
    · rw [hr, ← P.valuation_le_one_iff, map_inv₀]
      exact inv_le_one_of_one_le₀ hP

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model.Degree
