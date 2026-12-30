import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.BelyiPolynomials
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open Polynomial IntermediateField
theorem belyiMapExists_holds : BelyiMapExists := fun _ _ _ _ _ h => let ⟨f, a, b⟩ := belyi_of_isAlgebraic h; ⟨f, 1, isCoprime_one_right, .inl (by simpa using a), by simpa using b⟩
section
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] {V : ValuationSubring Ω} (h : ∀ c, algebraMap R Ω c ∈ V)
include h
theorem by_i {x : Ω} (a : IsIntegral R x) : x ∈ V := (V.valuation_le_one_iff x).1 ((Valuation.valuationSubring.integers V.valuation).isIntegral_iff_v_le_one.1 (a.map_of_comp_eq
  ((algebraMap R Ω).codRestrict _ fun y => (V.valuation_le_one_iff _).2 (h y)) (.id _) rfl))
theorem by_s {x y : Ω} (f : R[X]) (a : x ∈ V) (b : V.valuation (y - x) < 1) (c : V.valuation (aeval x f.derivative) = 1) (e : aeval y f = aeval x f) : y = x := by_contra fun n => by
  obtain ⟨k, o⟩ := (f.map ((algebraMap R Ω).codRestrict V h)).binomExpansion ⟨x, a⟩ ⟨_, (V.valuation_le_one_iff _).1 b.le⟩
  replace o : aeval (x + (y - x)) f = aeval x f + aeval x f.derivative * (y - x) + k * (y - x) ^ 2 := by
    have := congrArg V.subtype o
    simp only [map_add, map_mul, map_pow, derivative_map, eval_map, hom_eval₂] at this
    exact this
  rw [add_sub_cancel, e] at o
  rw [show aeval x f.derivative = -((y - x) * k) from mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination -o), Valuation.map_neg, map_mul] at c
  exact (mul_lt_one_of_lt_of_le b (V.valuation_le_one k)).ne c
end
theorem by_u {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {V : ValuationSubring Ω} (p : IsPlaceTrivialOnConstants K V) {x : Ω} (m : x ∈ V) {a : K[X]} (n : a ≠ 0) :
    V.valuation (aeval x a) = 1 ↔ ∀ c ∈ a.aroots Ω, V.valuation (x - c) = 1 := by
  have u : ∀ c : Ω, IsAlgebraic K c → V.valuation c ≤ 1 := fun c o => (V.valuation_le_one_iff _).2 (p.2 c o)
  rw [← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, map_mul, map_multiset_prod, leadingCoeff_map, (u _ (isAlgebraic_algebraMap _)).eq_of_not_lt fun o =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 o).elim (by simpa using n) (· (p.2 _ (isAlgebraic_algebraMap _).inv)), one_mul, Multiset.map_map]
  refine ⟨fun e c r => ?_, fun e => Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 e)⟩
  have l : ∀ c ∈ a.aroots Ω, V.valuation (x - c) ≤ 1 := fun c r => (V.valuation_le_one_iff _).2 (sub_mem m (p.2 c ⟨a, n, (mem_aroots.1 r).2⟩))
  obtain ⟨T, t⟩ := Multiset.exists_cons_of_mem r
  rw [← aroots_def, t, Multiset.map_cons, Multiset.prod_cons] at e
  exact (l c r).eq_of_not_lt fun o => (mul_lt_one_of_lt_of_le o (Multiset.prod_induction (· ≤ 1) _ (fun _ _ => mul_le_one') le_rfl (Multiset.forall_mem_map_iff.2 fun d q => l d (by simp [t, q])))).ne e
theorem by_main : BelyiTheoremForPlaces := by
  classical
  intro K Ω _ _ _ _ _ _ L C ⟨⟨B, g⟩, d, _, _, fc⟩
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  obtain ⟨⟨t, tL⟩, n⟩ := Algebra.transcendental_def.1 (trdeg_ne_zero_iff.1 (d.trans_ne one_ne_zero))
  replace n : Transcendental K t := fun a => n (isAlgebraic_iff.2 a)
  have := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem ((klT (L := L)).symm.trans d) _ (mem_adjoin_simple_self K t) n).2
  choose c hc using fun W : ValuationSubring L => show ∃ c, c ∈ W → W = ⊤ from (em (W = ⊤)).elim (fun e => ⟨0, fun _ => e⟩) fun e =>
    (not_forall.1 fun o => e (top_unique fun x _ => o x)).imp fun _ o => (absurd · o)
  choose a a0 a1 using fun y : Ω => show ∃ a : K[X], a ≠ 0 ∧ IsIntegral (Algebra.adjoin K {t}) (aeval t a * y) by
    obtain ⟨⟨u, m⟩, u0, o⟩ := (isAlgebraic_adjoin_iff.1 (Algebra.IsAlgebraic.isAlgebraic (R := K⟮t⟯) y)).exists_integral_multiple
    obtain ⟨a, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval K t).le m
    exact ⟨a, fun e => u0 (Subtype.ext (by simp [e])), o⟩
  let T := B ∪ (B.biUnion fun y => ((minpoly K⟮t⟯ y).aroots Ω).toFinset.image fun z => (z - y)⁻¹) ∪ fc.toFinset.image fun W => (c W).1
  obtain ⟨f, f1, f2⟩ := belyi_of_isAlgebraic (S := T.biUnion fun y => ((a y).aroots Ω).toFinset) fun z m => let ⟨y, _, o⟩ := Finset.mem_biUnion.1 m
    IsAlgebraic.restrictScalars ℚ ⟨_, a0 y, (mem_aroots.1 (Multiset.mem_toFinset.1 o)).2⟩
  obtain ⟨F, F1, F2⟩ : ∃ F : K[X], F.natDegree ≠ 0 ∧ ∀ z : Ω, (∃ y ∈ T, z ∈ (a y).aroots Ω) ∨ aeval z F.derivative = 0 → aeval z (F * (F - 1)) = 0 :=
    ⟨f.map (algebraMap ℚ K), by rwa [natDegree_map], by simpa only [derivative_map, map_mul, map_sub, map_one, aeval_map_algebraMap, Finset.mem_biUnion, Multiset.mem_toFinset] using f2⟩
  have F0 : F ≠ 0 := fun e => F1 (by simp [e])
  have k : ∀ V, IsPlaceTrivialOnConstants K V → V.valuation (aeval t F) = 1 → V.valuation (aeval t F - 1) = 1 → t ∈ V ∧ V.valuation (aeval t F.derivative) = 1 ∧ ∀ y ∈ T, y ∈ V := fun V p u v => by
    have r : ∀ x ∈ V, ∀ z : Algebra.adjoin K {x}, algebraMap _ Ω z ∈ V := fun x m z => (Algebra.adjoin_le (S := ⟨V.toSubsemiring, fun c => p.2 _ (isAlgebraic_algebraMap c)⟩) (by rintro _ rfl; exact m)) z.2
    have m : t ∈ V := by_i (r _ ((V.valuation_le_one_iff _).1 u.le)) (IsIntegral.of_aeval_monic_of_isIntegral_coeff (p := (F * Polynomial.C F.leadingCoeff⁻¹).map (algebraMap K Ω)) ((monic_mul_leadingCoeff_inv F0).map _)
      (by rwa [natDegree_map, natDegree_mul_leadingCoeff_inv _ F0]) (by
        rw [eval_map_algebraMap, map_mul, aeval_C]; exact (isIntegral_algebraMap (A := Ω) (x := (⟨_, Algebra.self_mem_adjoin_singleton K _⟩ : Algebra.adjoin K {aeval t F}))).mul isIntegral_algebraMap.tower_top) fun i => by
          rw [coeff_map]; exact isIntegral_algebraMap.tower_top)
    have G0 : F * (F - 1) ≠ 0 := mul_ne_zero F0 fun e => F1 (by simp [sub_eq_zero.1 e])
    have w := fun z o => (by_u p m G0).1 (by simp [u, v]) z (mem_aroots.2 ⟨G0, F2 z o⟩)
    refine ⟨m, (by_u p m (mt natDegree_eq_zero_of_derivative_eq_zero F1)).2 fun z o => w z (.inr (mem_aroots.1 o).2), fun y o => ?_⟩
    simpa [(by_u p m (a0 y)).2 fun z q => w z (.inl ⟨y, o, q⟩)] using (V.valuation_le_one_iff _).2 (by_i (r t m) (a1 y))
  refine ⟨⟨aeval t F, (adjoin_simple_le_iff.2 tL) (algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton K t))⟩, ⟨fun a => n.aeval F F1 (by simpa using F0) (isAlgebraic_iff.1 a), fun V p u v s e i => ?_⟩,
    fun V p m => ⟨fun c => p.2 _ (isAlgebraic_algebraMap c), fun uv => p.1 (top_unique fun x _ => mem_valuationSubring_of_isIntegral_base (K := L) V (fun y => (hc (V.comap (algebraMap L Ω)) ?_).ge trivial) (Algebra.IsIntegral.isIntegral x))⟩⟩
  · obtain ⟨k1, k2, k3⟩ := k V p u v
    have q : s t = t := by_s (fun c => p.2 _ (isAlgebraic_algebraMap c)) F k1 (i t k1) k2 ((aeval_algHom_apply s t F).trans e)
    refine (g.ge.trans (adjoin_le_iff.2 fun y m => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (i y (k3 y (by simp [T, Finset.mem_coe.1 m])))).resolve_right (· (k3 _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨y, m, Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 (mem_aroots.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral y), ?_⟩))⟩))))))) :
        _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id Ω)).toIntermediateField s.commutes)
    exact (aeval_algHom_apply (AlgEquiv.ofRingEquiv (R := K⟮t⟯) (f := s.toRingEquiv) fun z => (adjoin_simple_le_iff.2 q : _ ≤ (RingHom.eqLocusField s.toRingEquiv.toRingHom (.id Ω)).toIntermediateField
      s.commutes) z.2) y _).trans (by rw [minpoly.aeval, map_zero])
  have z : ∀ x : L, (V.comap (algebraMap L Ω)).valuation x = 1 → V.valuation x = 1 := fun x o => ((V.valuation_le_one_iff x).2 ((ValuationSubring.valuation_le_one_iff _ x).1 o.le)).eq_of_not_lt fun l =>
    ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 l).imp_left Subtype.ext)).ne o
  exact (k V p (z _ uv.1) (z _ uv.2)).2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (fc.mem_toFinset.2 m)))
end ProPGrothendieck.ProSigmaFreeGroups
