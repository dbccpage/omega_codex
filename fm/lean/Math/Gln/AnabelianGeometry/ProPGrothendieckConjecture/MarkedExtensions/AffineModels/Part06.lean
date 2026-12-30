import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open IntermediateField Polynomial IsLocalRing
open ProPGrothendieck.SurfaceActionWeightCriterion (LiesOverGaussPoint)
theorem eq_zero_of_eval_eq_zero_of_degree_lt {A κ : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field κ] (φ : A →+* κ) (hφ : Function.Injective φ) {P : A[X]} (hm : P.Monic) (hi : Irreducible P)
    {w : κ} (hw : P.eval₂ φ w = 0) (g : κ[X]) (hc : ∀ i, ∃ a b, g.coeff i = φ a / φ b) (hg : g.eval w = 0) (hd : g.degree < P.degree) : g = 0 := by
  let j : FractionRing A →+* κ := IsFractionRing.lift hφ
  let _ := j.toAlgebra
  have hj : ∀ a, j (algebraMap A _ a) = φ a := IsFractionRing.lift_algebraMap hφ
  obtain ⟨q, rfl⟩ := (mem_lifts (f := j) g).1 ((lifts_iff_coeff_lifts g).2 fun i => by
    obtain ⟨a, b, e⟩ := hc i
    exact ⟨algebraMap A _ a / algebraMap A _ b, by rw [map_div₀, hj, hj, e]⟩)
  by_contra h0
  have hq : q ≠ 0 := by rintro rfl; simp at h0
  have e := minpoly.eq_of_irreducible_of_monic (x := w) ((hm.irreducible_iff_irreducible_map_fraction_map (K := FractionRing A)).1 hi)
    (by rw [aeval_def, eval₂_map, ← hw]; congr 1; ext a; exact hj a) (hm.map _)
  have := minpoly.degree_le_of_ne_zero (FractionRing A) w hq (by rw [eval_map] at hg; exact hg)
  rw [← e, hm.degree_map, ← degree_map q j] at this
  exact hd.not_ge this
theorem residue_eq_zero_iff_valuation_lt_one₄ {L : Type} [Field L] (R : ValuationSubring L) (y : R) : residue R y = 0 ↔ R.valuation y < 1 := by
  rw [residue_eq_zero_iff, R.valuation_lt_one_iff]
theorem algebraMap_coeff_mem_of_aeval_mem {F L : Type} [Field F] [Field L] [Algebra F L] (R : ValuationSubring L) (w : R) (n : WithBot ℕ)
    (H : ∀ g : R[X], (∀ i, (g.coeff i).1 ∈ Set.range (algebraMap F L)) → g.degree < n → residue R (g.eval w) = 0 → g.map (residue R) = 0)
    (f : F[X]) (hd : f.degree < n) (hf : aeval w.1 f ∈ R) (i : ℕ) : algebraMap F L (f.coeff i) ∈ R := by
  by_contra hi
  have h0 : f.coeff i ≠ 0 := fun e => hi (by rw [e, map_zero]; exact R.zero_mem)
  obtain ⟨j, hj, hm⟩ := f.support.exists_max_image (fun i => R.valuation (algebraMap F L (f.coeff i))) ⟨i, mem_support_iff.2 h0⟩
  have hl : 1 < R.valuation (algebraMap F L (f.coeff j)) := (not_le.1 fun h => hi ((R.valuation_le_one_iff _).1 h)).trans_le (hm i (mem_support_iff.2 h0))
  have hp := zero_lt_one.trans hl
  rw [mem_support_iff] at hj
  obtain ⟨g, e⟩ := (mem_lifts (f := R.subtype) ((f * C (f.coeff j)⁻¹).map (algebraMap F L))).1 ((lifts_iff_coeff_lifts _).2 fun l => by
    rw [coeff_map, coeff_mul_C]
    refine ⟨⟨algebraMap F L _, (R.valuation_le_one_iff _).1 ?_⟩, rfl⟩
    rw [map_mul, map_inv₀, map_mul, map_inv₀, mul_inv_le_iff₀ hp, one_mul]
    by_cases hl : f.coeff l = 0
    · simp [hl]
    · exact hm l (mem_support_iff.2 hl))
  have ec : ∀ l, (g.coeff l).1 = algebraMap F L ((f * C (f.coeff j)⁻¹).coeff l) := fun l => by rw [← coeff_map, ← e, coeff_map]; rfl
  have := H g (fun l => ⟨_, (ec l).symm⟩) (by
    rw [← degree_map_eq_of_injective R.subtype_injective, e, degree_map, degree_mul, degree_C (inv_ne_zero hj), add_zero]; exact hd) (by
    have : (g.eval w).1 = aeval w.1 f * (algebraMap F L (f.coeff j))⁻¹ := by
      rw [← map_inv₀, ← aeval_C w.1, ← map_mul, ← eval_map_algebraMap, ← e, eval_map]
      exact (eval₂_at_apply R.subtype w).symm
    rw [residue_eq_zero_iff_valuation_lt_one₄, this, map_mul, map_inv₀, mul_inv_lt_iff₀ hp, one_mul]
    exact ((R.valuation_le_one_iff _).2 hf).trans_lt hl)
  have e1 : g.coeff j = 1 := Subtype.ext (by rw [ec, coeff_mul_C, mul_inv_cancel₀ hj, map_one]; rfl)
  have := congrArg (coeff · j) this
  simp [e1] at this
theorem exists_monic_irreducible_eval_mul_eq_zero {K L : Type} [Field K] [Field L] [Algebra K L] (x z : L) (hz : IsAlgebraic K⟮x⟯ z) :
    ∃ (h : K[X]) (P : K[X][X]), h ≠ 0 ∧ P.Monic ∧ Irreducible P ∧ P.eval₂ (aeval x : K[X] →ₐ[K] L) (aeval x h * z) = 0 := by
  let _ : Algebra K[X] L := (aeval x : K[X] →ₐ[K] L).toRingHom.toAlgebra
  obtain ⟨p, hp, e⟩ := isAlgebraic_adjoin_iff.1 hz
  obtain ⟨q, hq⟩ := (mem_lifts (f := algebraMap K[X] L) (p.map (algebraMap _ L))).1 ((lifts_iff_coeff_lifts _).2 fun i => by
    have := (p.coeff i).2
    rw [coeff_map]
    exact (Algebra.adjoin_singleton_eq_range_aeval K x).le this)
  have : IsAlgebraic K[X] z := ⟨q, by
    rintro rfl
    exact hp ((Polynomial.map_eq_zero_iff Subtype.val_injective).1 (hq.symm.trans (Polynomial.map_zero _))), by
    rw [← eval_map_algebraMap, hq, eval_map_algebraMap, e]⟩
  obtain ⟨h, h0, hi⟩ := this.exists_integral_multiple
  exact ⟨h, _, h0, minpoly.monic hi, minpoly.irreducible hi, minpoly.aeval K[X] (h • z)⟩
theorem powerBasisAtGaussPoints_of_gaussPoints (ga : ProPGrothendieck.MarkedExtensions₂.M.GaussPoints₂) (bn : ProPGrothendieck.MarkedExtensions₂.M.IrreducibilitySpreadsOut) : ProPGrothendieck.MarkedExtensions₂.M.PowerBasisAtGaussPoints := by
  classical
  intro K L _ _ _ _ x hx z hz
  obtain ⟨h, P, h0, hm, hi, hw⟩ := exists_monic_irreducible_eval_mul_eq_zero x z hz
  obtain ⟨c, hc⟩ := bn K P hm hi
  refine ⟨insert h.leadingCoeff⁻¹ (c ∪ h.coeffs), fun O R hO hR => ?_⟩
  obtain ⟨g1, g2, -⟩ := (ga K L x hx O).2 R hR
  obtain ⟨P', hm', eP, hP⟩ : ∃ P' : O[X][X], P'.Monic ∧ P'.map (mapRingHom O.subtype) = P ∧ ∀ (k : Type) [Field k] (φ : O →+* k), Irreducible (P'.map (mapRingHom φ)) :=
    hc O.toSubring fun a ha => hO (by simp [Finset.mem_coe.1 ha])
  have hh : aeval x h ∈ R := (g1 h).1.2 fun i => by
    by_cases e : h.coeff i = 0
    · rw [e]; exact O.zero_mem
    · exact hO (by simp [coeff_mem_coeffs e])
  have hv : R.valuation (aeval x h) = 1 := ((R.valuation_le_one_iff _).2 hh).eq_of_not_lt fun l => by
    have a := (g1 h).2.1 l h.natDegree
    have b := (O.valuation_le_one_iff _).2 (hO (a := h.leadingCoeff⁻¹) (by simp))
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at b
    exact a.not_ge b
  have hne : aeval x h ≠ 0 := fun e => by simp [e] at hv
  let ψ : O[X] →+* R := ((aeval x : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom O.subtype)).codRestrict R fun F =>
    (g1 _).1.2 fun i => by simp
  have hψ : ∀ F, (ψ F).1 = aeval x (F.map O.subtype) := fun _ => rfl
  have hs : ∀ f : K[X], aeval x f ∈ R → ∃ F, (ψ F).1 = aeval x f := fun f hf => by
    obtain ⟨F, rfl⟩ := (mem_lifts (f := O.subtype) f).1 ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, (g1 f).1.1 hf i⟩, rfl⟩)
    exact ⟨F, rfl⟩
  have hk : ∀ F, residue R (ψ F) = 0 ↔ F.map (residue O) = 0 := fun F => by
    rw [residue_eq_zero_iff_valuation_lt_one₄, hψ, (g1 _).2, Polynomial.ext_iff]
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff_valuation_lt_one₄]; rfl
  have sj := map_surjective (residue O) residue_surjective
  obtain ⟨φ, hφ⟩ : ∃ φ : (ResidueField O)[X] →+* ResidueField R, ∀ F, φ (F.map (residue O)) = residue R (ψ F) :=
    ⟨(mapRingHom (residue O)).liftOfSurjective sj ⟨(residue R).comp ψ, fun F hF => (hk F).2 hF⟩, fun F => RingHom.liftOfRightInverse_comp_apply _ _ _ _ F⟩
  have inj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun a ha => by
    obtain ⟨F, rfl⟩ := sj a
    exact (hk F).1 (hφ F ▸ ha)
  have hr : P'.eval₂ (R.subtype.comp ψ) (aeval x h * z) = 0 := by rw [← hw, ← eP, eval₂_map]; rfl
  have hwR : aeval x h * z ∈ R := by
    obtain ⟨y, e⟩ := (IsIntegrallyClosed.isIntegral_iff (R := R) (K := L)).1 ⟨P'.map ψ, hm'.map _, by rw [eval₂_map]; exact hr⟩
    exact e ▸ y.2
  set w : R := ⟨_, hwR⟩ with hwd
  have hr' : (P'.map (mapRingHom (residue O))).eval₂ φ (residue R w) = 0 := by
    have : P'.eval₂ ψ w = 0 := R.subtype_injective (by rw [hom_eval₂, map_zero]; exact hr)
    rw [eval₂_map, ← map_zero (residue R), ← this, hom_eval₂]
    congr 1; exact RingHom.ext hφ
  have key := algebraMap_coeff_mem_of_aeval_mem (F := K⟮x⟯) R w P.degree fun g hg hd e => eq_zero_of_eval_eq_zero_of_degree_lt φ inj (hm'.map _) (hP _ _) hr' _ (fun i => by
      obtain ⟨u, hu⟩ := hg i
      obtain ⟨a, b, ha, hb, e⟩ := g2 _ (hu ▸ u.2) (g.coeff i).2
      obtain ⟨A, hA⟩ := hs a ha
      obtain ⟨B, hB⟩ := hs b ((R.valuation_le_one_iff _).1 hb.le)
      refine ⟨A.map (residue O), B.map (residue O), ?_⟩
      rw [hφ, hφ, coeff_map, eq_div_iff (by rw [Ne, residue_eq_zero_iff_valuation_lt_one₄, hB, hb]; exact lt_irrefl _), ← map_mul]
      congr 1
      exact Subtype.ext (by rw [MulMemClass.coe_mul, hA, hB, e, div_mul_cancel₀ _ fun e => by simp [e] at hb]))
    (by rw [eval_map, eval₂_at_apply, e]) (by rw [hm'.degree_map, ← hm'.degree_map (mapRingHom O.subtype), eP]; exact degree_map_le.trans_lt hd)
  refine ⟨(R.valuation_le_one_iff _).1 (by simpa [hv] using (R.valuation_le_one_iff _).2 hwR), fun u hu huR => ?_⟩
  rw [← adjoin_simple_adjoin_simple, mem_restrictScalars, ← mem_toSubalgebra, adjoin_simple_toSubalgebra_of_isAlgebraic hz, Algebra.adjoin_singleton_eq_range_aeval] at hu
  obtain ⟨f, rfl⟩ := hu
  let θ : K[X] →+* K⟮x⟯ := (aeval (AdjoinSimple.gen K x) : K[X] →ₐ[K] K⟮x⟯)
  have hθ : ∀ F, algebraMap _ L (θ F) = aeval x F := fun F => (aeval_algebraMap_apply L (AdjoinSimple.gen K x) F).symm
  have e : aeval w.1 (f.comp (C (θ h)⁻¹ * X) %ₘ P.map θ) = aeval z f := by
    rw [aeval_modByMonic_eq_self_of_root, aeval_comp]
    · simp only [map_mul, aeval_C, aeval_X, map_inv₀, hθ, hwd, inv_mul_cancel_left₀ hne]
    · rw [aeval_def, eval₂_map, ← hw]; congr 1; exact RingHom.ext hθ
  have hd := degree_modByMonic_lt (f.comp (C (θ h)⁻¹ * X)) (hm.map θ)
  rw [hm.degree_map] at hd
  refine ⟨(f.comp (C (θ h)⁻¹ * X) %ₘ P.map θ).comp (C (θ h) * X), fun i => ?_, ?_⟩
  · rw [comp_C_mul_X_coeff]
    exact mul_mem (key _ hd (e ▸ huR) i) (pow_mem (show algebraMap _ L (θ h) ∈ R from hθ h ▸ hh) i)
  · rw [aeval_comp]
    simp only [map_mul, aeval_C, aeval_X, hθ]
    exact e.symm
end ProPGrothendieck.MarkedExtensions₂.M
