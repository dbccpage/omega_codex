import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.Integrality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.PoleFunctionsSurjective
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part17

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open Polynomial IntermediateField Module AbsoluteGrothendieck.ReductionOfPlaces AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.PlaceModelReduction.L.K
open AbsoluteGrothendieck.CurvePicardCorrespondences (Cv)

namespace Charts

theorem mem_of_isIntegral {F : Type} [Field F] {A : Subring F} {V : ValuationSubring F}
    (h : A ≤ V.toSubring) {a : F} (ha : IsIntegral A a) : a ∈ V := by
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V)
    (ha.map_of_comp_eq (T := V) (Subring.inclusion h) (.id F) rfl)
  exact (show c.1 = a from hc) ▸ c.2

variable {k κ : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field κ] [IsAlgClosed κ] {Y : Cv k}
  {C : Cv κ} {R : ReductionValuationRing Y C} {s : R.O}

theorem exists_orthonormal (p : ℕ) [Fact p.Prime] [CharP κ p] (hs : R.KeepsDegree s)
    (hsep : ∀ h, h ^ p ≠ R.r s) {n : ℕ} (hn : finrank k⟮s.1⟯ Y.F = n) :
    ∃ b : Fin n → R.O, ∀ a : Y.F, ∃ c : Fin n → k⟮s.1⟯, a = ∑ i, (c i).1 * (b i).1 ^ p ∧
      ∀ i, R.O.valuation (c i).1 ≤ R.O.valuation a := by
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  obtain ⟨_, hC⟩ := finrank_eq_deg_poleDivisor₂ hs.1
  obtain ⟨_, hY⟩ := finrank_eq_deg_poleDivisor₂ (on_tr R s hs.1)
  have : Algebra.EssFiniteType κ κ⟮R.r s⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.toFinite _))
  obtain ⟨u, _⟩ := exists_separating_element₂ (fg_top_iff.2 (.comp κ κ⟮R.r s⟯ C.F)) hs.1 inferInstance
  let z : Basis (Fin n) κ⟮R.r s⟯ C.F := finBasisOfFinrankEq _ _ (by have := hs.2; omega)
  choose b hb using fun i => R.onto (z i)
  have hz : LinearIndependent κ⟮R.r s⟯ fun i => R.r (b i ^ p) := by
    simpa only [map_pow, hb] using linearIndependent_basis_pow_char p (adjoin_frobenius_eq_top_of_not_pow p (d3_top (κ := κ) p (u := u)) hsep) z
  let O := R.O.comap (algebraMap k Y.F)
  let e := (algebraMap κ C.F).rangeRestrictFieldEquiv
  let r : O →+* (algebraMap κ C.F).fieldRange :=
    (R.r.comp ((algebraMap k Y.F).restrict O R.O fun _ h => h)).codRestrict _ fun c =>
      (R.cst c c.2).imp fun _ => Eq.symm
  have hle := d3_on (O := O) (r := e.symm.toRingHom.comp r) (R := R.r) (fun _ => .rfl)
    (fun c _ => congrArg Subtype.val (e.apply_symm_apply (r c)).symm) (.of_surjective _ R.onto) s.2 hs.1
    (fun i => b i ^ p) hz
  have hind : LinearIndependent k⟮s.1⟯ fun i => (b i ^ p).1 :=
    Fintype.linearIndependent_iff.2 fun c h i => by
      have := hle c i
      rw [show ∑ j, (c j).1 * (b j ^ p).1 = 0 from h, map_zero, le_zero_iff, map_eq_zero] at this
      exact Subtype.ext this
  refine ⟨b, fun a => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    ((hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge (Submodule.mem_top (x := a)))
  exact ⟨c, rfl, hle c⟩

theorem isIntegral_iff (hs : R.KeepsDegree s) {S : Set k} (hS : ∀ c, c ∈ S ↔ algebraMap k Y.F c ∈ R.O) (a : Y.F) :
    IsIntegral (Subring.closure (insert s.1 (algebraMap k Y.F '' S))) a ↔ a ∈ R.O ∧ Fn k s.1 a := by
  set A := Subring.closure (insert s.1 (algebraMap k Y.F '' S))
  have hA {V : ValuationSubring Y.F} (h : s.1 ∈ V) (hc : ∀ c ∈ S, algebraMap k Y.F c ∈ V) :
      A ≤ V.toSubring := Subring.closure_le.2 (Set.insert_subset h (Set.image_subset_iff.2 hc))
  refine ⟨fun h => ⟨mem_of_isIntegral (hA s.2 fun c => (hS c).1) h,
    fun Q hQ => mem_of_isIntegral (hA hQ fun c _ => Q.2.1 c) h⟩, fun ⟨ha, h⟩ => ?_⟩
  obtain ⟨G, hG, hc, h0⟩ := monic_integrality R (reductionCoordinates_holds R) (existsBasisWithReducedBasis_holds R) s ⟨a, ha⟩ hs h
  have hmem (i) : aeval s.1 (G.coeff i) ∈ A := by
    simp only [aeval_eq_sum_range, Algebra.smul_def]
    exact sum_mem fun j _ => mul_mem (Subring.subset_closure (.inr ⟨_, (hS _).2 (hc i j), rfl⟩))
      (pow_mem (Subring.subset_closure (.inl rfl)) j)
  obtain ⟨P, hP, -, hm⟩ := lifts_and_degree_eq_and_monic (f := algebraMap A Y.F)
    ((lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, hmem i⟩, by rw [coeff_map]; rfl⟩)
    (hG.map (aeval s.1 : k[X] →ₐ[k] Y.F).toRingHom)
  exact ⟨P, hm, by rwa [← eval_map, hP, eval_map]⟩

variable (R) in
theorem reduction_onto : Onto_Cut R := poleFunctions_reduction_surjective R (reductionCoordinates_holds R) (on_on R) (integrality_of_coordinates_of_bases R (reductionCoordinates_holds R) (existsBasisWithReducedBasis_holds R))

theorem exists_lift (hR : R.Good) (hs : R.KeepsDegree s) {z : C.F} (hz : Fn κ (R.r s) z) :
    ∃ a : R.O, Fn k s.1 a.1 ∧ R.r a = z := by
  obtain ⟨n, hn⟩ := (reduction_onto R s hR hs).2.2
  obtain ⟨m, hm⟩ := (poleDivisor₇ κ z).finite_range.bddAbove
  obtain ⟨N, hnN, hmN⟩ : ∃ N : ℕ, n ≤ N ∧ m ≤ N := ⟨n + m.toNat, by omega, by omega⟩
  obtain ⟨a, ha, e⟩ := hn N hnN z <| .inr fun V => by
    have h1 := hz V
    have h2 := pr_pd_le z V
    have h3 : poleDivisor₇ κ z V ≤ m := hm ⟨V, rfl⟩
    rw [mem_iff_ord, mem_iff_ord] at h1
    rw [Finsupp.smul_apply, poleDivisor_apply₅, nsmul_eq_mul]
    rcases le_or_gt 0 (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord V (R.r s)) with h | h
    · simpa [h] using h1 h
    · rw [max_eq_right (by omega)]
      nlinarith
  exact ⟨a, ((mem_LL_nsmul_poleDivisor_iff (ne_zero_of_transcendental₄ (on_tr R s hs.1)) N _).1 ha).1, e⟩

theorem exists_residue_point {W : ValuationSubring Y.F} (hW : ∀ a, R.r a = 0 → a.1 ∈ W) :
    ∃ P : ValuationSubring C.F, ∀ a, R.r a ∈ P ↔ a.1 ∈ W := by
  refine ⟨⟨(W.toSubring.comap R.O.subtype).map R.r, fun z => ?_⟩,
    fun a => ⟨fun ⟨b, hb, e⟩ => ?_, fun h => ⟨a, h, rfl⟩⟩⟩
  · obtain ⟨a, rfl⟩ := R.onto z
    by_cases h : a.1 ∈ W
    · exact .inl ⟨a, h, rfl⟩
    have h0 : R.r a ≠ 0 := mt (hW a) h
    exact .inr ⟨⟨_, on_inv R a h0⟩, (W.mem_or_inv_mem _).resolve_left h, reduction_inv R h0 _⟩
  · rw [← sub_add_cancel a.1 b.1]
    exact add_mem (hW (a - b) (by rw [map_sub, e, sub_self])) hb

theorem exists_fraction (hR : R.Good) (hs : R.KeepsDegree s) {W : ValuationSubring Y.F}
    (hW : ∀ a, R.r a = 0 → a.1 ∈ W) (hk : ∀ c, algebraMap k Y.F c ∈ R.O → algebraMap k Y.F c ∈ W)
    (hsW : s.1 ∈ W) {a : R.O} (ha : a.1 ∈ W) :
    ∃ b d : R.O, Fn k s.1 d.1 ∧ Fn k s.1 (b * d).1 ∧ d.1 ≠ 0 ∧ d.1 ∈ W ∧ d.1⁻¹ ∈ W ∧ R.r a = R.r b := by
  obtain ⟨P, hP⟩ := exists_residue_point hW
  have := finiteDimensional_adjoin_of_transcendental₅ hs.1
  obtain ⟨z, hz, hV⟩ := d3_den (d3_rel (Algebra.IsAlgebraic.isAlgebraic (R.r a))) hs.1 P
    (fun c => let ⟨c', h, e⟩ := R.cst' c; e ▸ (hP _).2 (hk c' h)) ((hP s).2 hsW) ((hP a).2 ha)
  obtain ⟨n, hn, en⟩ := exists_lift hR hs fun V h => (hV V.1 V.2.1 h).2
  obtain ⟨d, hd, rfl⟩ := exists_lift hR hs fun V h => (hV V.1 V.2.1 h).1
  have h0 : R.r d ≠ 0 := fun h => by simp [h] at hz
  have hi := on_inv R d h0
  refine ⟨n * ⟨_, hi⟩, d, hd, ?_, on_ne R d h0, (hP d).1 ((P.valuation_le_one_iff _).1 hz.le),
    (hP ⟨_, hi⟩).1 ?_, ?_⟩
  · rwa [← inv_mul_cancel_right₀ (on_ne R d h0) n.1] at hn
  · rw [reduction_inv R h0, ← P.valuation_le_one_iff, map_inv₀, hz, inv_one]
  · rw [map_mul, reduction_inv R h0, en]
    field_simp

theorem reduction_eq_zero_iff {Ω : Type} [Field Ω] {f : Y.F →+* Ω} {v : AbsoluteValue Ω ℝ}
    (h : ∀ a, a ∈ R.O ↔ v (f a) ≤ 1) (a : R.O) : R.r a = 0 ↔ v (f a.1) < 1 := by
  rw [on_zero, ← ValuationSubring.coe_mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, h]
  rcases eq_or_ne a.1 0 with h0 | h0
  · simp [h0]
  rw [or_iff_right h0, not_le, map_inv₀, map_inv₀, one_lt_inv₀ (v.pos ((_root_.map_ne_zero f).2 h0))]

end Charts

open Charts in
theorem chartsStep : ChartsStep := by
  intro p _ Ω κ _ _ _ _ _ L _ _ _ C R s v D _ hO hv hD hR hs hsep
  have hconst (c : PadicAlgCl p) : ‖c‖ ≤ 1 ↔ algebraMap _ L c ∈ R.O := by
    rw [← hv.algebraMap_eq c]; exact (hO (algebraMap _ L c)).symm
  have chart {u : R.O} (hu : R.KeepsDegree u) (a : L) :
      a.1 ∈ ProPGrothendieck.CurveTowers.G.ModelChart L u.1.1 ↔ a ∈ R.O ∧ Fn (PadicAlgCl p) (F := L) u.1 a :=
    (and_iff_right a.2).trans ((d3_cg (L := L) (F := Ω) _ u.1 a).trans (Charts.isIntegral_iff hu hconst a))
  have regular {y : Ω} (hy : y = s.1.1 ∨ y = s.1.1⁻¹) : ∃ u : R.O, R.KeepsDegree u ∧ u.1.1 = y := by
    obtain ⟨_, hi⟩ := (reduction_onto R s hR hs).1
    rcases hy with rfl | rfl
    exacts [⟨s, hs, rfl⟩, ⟨_, hi, rfl⟩]
  refine ⟨hv.smooth hD s.1.2 ?_, fun y hy a ha c hc => ?_, fun W hW a hL ha => ?_⟩
  · have hmap (t : L) : (PadicAlgCl p)⟮t⟯.map L.val = (PadicAlgCl p)⟮t.1⟯ := lift_adjoin_simple _ L t
    have hrank (t : L) : finrank (PadicAlgCl p)⟮t⟯ L = relfinrank (PadicAlgCl p)⟮t.1⟯ L := by
      rw [← relfinrank_top_right, ← relfinrank_map_map _ _ L.val, hmap, ← AlgHom.fieldRange_eq_map,
        fieldRange_val]
    obtain ⟨b, hb⟩ := exists_orthonormal p hs hsep (hrank s.1)
    refine ⟨fun i => (b i).1, fun i => (hO _).1 (b i).2, fun a ha => ?_⟩
    obtain ⟨c, e, hc⟩ := hb ⟨a, ha⟩
    exact ⟨fun i => ⟨(c i).1.1, (hmap s.1).le ⟨_, (c i).2, rfl⟩⟩,
      (congrArg (algebraMap L Ω) e).trans (map_sum _ _ _), fun i => d3_le (f := algebraMap L Ω) hO (hc i)⟩
  · obtain ⟨u, hu, rfl⟩ := regular hy
    refine (chart hu (c • ⟨a, ha.1⟩)).2 ⟨(hO _).2 hc, fun Q hQ => ?_⟩
    rw [Algebra.smul_def]
    exact mul_mem (Q.2.1 c) (((chart hu ⟨a, ha.1⟩).1 ha).2 Q hQ)
  · obtain ⟨y, hyW, hy⟩ : ∃ y ∈ W, y = s.1.1 ∨ y = s.1.1⁻¹ :=
      (W.mem_or_inv_mem s.1.1).elim (fun h => ⟨_, h, .inl rfl⟩) fun h => ⟨_, h, .inr rfl⟩
    obtain ⟨u, hu, rfl⟩ := regular hy
    have hker := reduction_eq_zero_iff (R := R) (f := algebraMap L Ω) hO
    let a' : R.O := ⟨⟨a, hL⟩, (hO _).2 (hW.1 a ha)⟩
    obtain ⟨b, d, hd, hb, h0, hdW, hiW, e⟩ := exists_fraction hR hu (W := W.comap (algebraMap L Ω))
      (fun a h => hW.2.1 _ ((hker a).1 h)) (fun c h => hW.2.2.1 c ((hconst c).2 h)) hyW (a := a') ha
    refine ⟨b.1.1, ⟨_, hyW, hy, d.1.1, (chart hu d.1).2 ⟨d.2, hd⟩, ?_,
      (chart hu (b * d).1).2 ⟨(b * d).2, hb⟩⟩, (hker (a' - b)).1 (by rw [map_sub, e, sub_self])⟩
    exact (W.valuation_eq_one_iff ⟨d.1.1, hdW⟩).1 (.of_mul_eq_one ⟨d.1.1⁻¹, hiW⟩
      (Subtype.ext (mul_inv_cancel₀ fun h => h0 (Subtype.ext h))))

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
