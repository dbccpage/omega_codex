import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.IntegralBasis
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.IdealGenerators
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.Defs

noncomputable section

namespace PadicSections.G.FunctionFieldLanglands

open PadicSections.B PadicSections.V PadicSections.K PadicSections.G.ReductionWithoutDefect IsLocalRing MvPolynomial

variable {E L Fb : Type} [Field E] [Field L] [Algebra E L] {O : ValuationSubring E} [Field Fb]
  [Algebra (ResidueField O) Fb] {σ : Type}

theorem residue_aeval_map_eq_aeval_reduction (G : GoodRed E O L Fb) {u : σ → L} (hu : ∀ i, u i ∈ G.A) (q : MvPolynomial σ O) :
    ∃ h : aeval u (MvPolynomial.map O.subtype q) ∈ G.A,
      G.res ⟨_, h⟩ = aeval (fun i => G.red (u i)) (MvPolynomial.map (residue O) q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [map_C, aeval_C]
    exact ⟨(G.int_iff _).2 c.2, G.res_const _ c.2⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    simp only [map_add]
    exact ⟨add_mem a b, by rw [← ha, ← hb, ← G.res.map_add]; rfl⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    simp only [map_mul, map_X, aeval_X]
    exact ⟨mul_mem a (hu i), by rw [← ha, Defs_red_mem G (hu i), ← G.res.map_mul]; rfl⟩

theorem reducedDivisor_deg_eq [IsAlgClosed E] [IsAlgClosed (ResidueField O)] {S : Set (HPlace E L)}
    (R : GoodReductionWithPlaces E O L Fb S) (n : ℕ) : ∃ D : HDiv E L, (∀ V, 0 ≤ D V) ∧ (∀ V ∈ S, (n : ℤ) ≤ D V) ∧
      (∀ V ∉ S, D V = 0) ∧ (∀ W, 0 ≤ R.Gr.redDiv2 R.h D W) ∧
      (∀ W ∈ R.redSet, (n : ℤ) ≤ R.Gr.redDiv2 R.h D W) ∧ (∀ W ∉ R.redSet, R.Gr.redDiv2 R.h D W = 0) ∧
      HDiv.deg (R.Gr.redDiv2 R.h D) = HDiv.deg D := by
  classical
  have hdeg : ∀ V : HPlace E L, V.deg = 1 := place_deg_eq_one_of_isAlgClosed₄ R.Gr.fun_F
  let ρ := fun V => R.Gr.redPt2 R.h V (hdeg V)
  have hρ : ∀ V, R.Gr.RedAt V (ρ V) := fun V => (R.h V (hdeg V)).1.choose_spec.1
  have e : R.Gr.redDiv2 R.h (∑ P ∈ R.fin.toFinset, Finsupp.single P (n : ℤ)) =
      ∑ P ∈ R.fin.toFinset, Finsupp.single (ρ P) (n : ℤ) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun P _ => by rw [redDiv2_eq _ _ hdeg, Finsupp.mapDomain_single]
  have hn : ∀ W P, 0 ≤ Finsupp.single (ρ P) (n : ℤ) W := fun W P => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  refine ⟨∑ P ∈ R.fin.toFinset, Finsupp.single P (n : ℤ), fun V => ?_, fun V hV => ?_, fun V hV => ?_,
    fun W => ?_, fun W hW => ?_, fun W hW => ?_, ?_⟩
  · simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']; split_ifs <;> omega
  · simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hV]
  · simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hV]
  · rw [e, Finsupp.finsetSum_apply]; exact Finset.sum_nonneg fun P _ => hn W P
  · obtain ⟨P, hP, hW⟩ := hW
    obtain rfl : ρ P = W := (R.h P (hdeg P)).2 _ _ (hρ P) hW
    rw [e, Finsupp.finsetSum_apply]
    have := Finset.single_le_sum (fun Q _ => hn (ρ P) Q) (R.fin.mem_toFinset.2 hP)
    rwa [Finsupp.single_eq_same] at this
  · rw [e, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun P hP => Finsupp.single_eq_of_ne fun h =>
      hW ⟨P, R.fin.mem_toFinset.1 hP, h ▸ hρ P⟩
  · rw [e]
    show degHom _ _ _ = degHom _ _ _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun P _ =>
      (FunctionFieldNonGapPole.deg_single R.Gr.isFunField_reduction _ _).trans (FunctionFieldNonGapPole.deg_single R.Gr.fun_F _ _).symm

theorem mem_adjoin_reduction_iff_regular [IsAlgClosed E] (hC : ClosedRk1G E O) {S : Set (HPlace E L)}
    (R : GoodReductionWithPlaces E O L Fb S) {u : σ → L} (hu : ∀ i, u i ∈ R.Gr.A) (huS : ∀ i, ∀ V ∉ S, u i ∈ V.1)
    (hlat : ∀ f : L, (∀ V ∉ S, f ∈ V.1) → f ∈ R.Gr.A →
      ∃ q : MvPolynomial σ O, aeval u (MvPolynomial.map O.subtype q) = f) (f : Fb) :
    f ∈ Algebra.adjoin (ResidueField O) (Set.range fun i => R.Gr.red (u i)) ↔
      ∀ W ∉ R.redSet, f ∈ W.1 := by
  have : IsAlgClosed (ResidueField O) := hC.2.2.2.1
  have hL := fun D => F0_holds.2.2.2.1 E O L Fb hC inferInstance R.Gr R.nd R.h D
    fun P _ => place_deg_eq_one_of_isAlgClosed₄ R.Gr.fun_F P
  constructor
  · intro hf W hW
    refine Algebra.adjoin_le (S := SinglePoleData.placeSubalgebra₄ W) ?_ hf
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, hn⟩ := exists_mem_riemannRochSpace_of_regular₂ R.Gr.fun_F S (huS i)
    obtain ⟨D, d1, d2, -, -, -, d6, -⟩ := reducedDivisor_deg_eq R n
    exact mem_place_of_mem_riemannRochSpace₂ R.Gr.isFunField_reduction ((hL D).1 _ (hn D d1 d2) (hu i)) (d6 W hW)
  · intro hf
    rcases S.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · obtain ⟨c, rfl⟩ := regularEverywhereConstant_holds.{0} _ Fb R.Gr.isFunField_reduction f fun W => hf W fun ⟨_, h, _⟩ => h
      exact Subalgebra.algebraMap_mem _ c
    obtain ⟨n, hn⟩ := exists_mem_riemannRochSpace_of_regular₂ R.Gr.isFunField_reduction R.redSet hf
    obtain ⟨D, d1, d2, d3, d4, d5, -, d7⟩ := reducedDivisor_deg_eq R (n + (2 * R.Gr.genus).toNat)
    have a1 := divisor_apply_le_deg_of_nonneg R.Gr.fun_F d1 P
    have a2 := d2 P hP
    have a3 := finrank_riemannRochSpace_eq R.Gr.fun_F R.Gr.genus_F D (by omega)
    have a4 := finrank_riemannRochSpace_eq R.Gr.isFunField_reduction R.Gr.isGenus_reduction (R.Gr.redDiv2 R.h D) (by omega)
    obtain ⟨y, hy, hyA, rfl⟩ := (hL D).2 (by omega) f (hn _ d4 fun W hW => by have := d5 W hW; omega)
    obtain ⟨q, rfl⟩ := hlat y (fun V hV => mem_place_of_mem_riemannRochSpace₂ R.Gr.fun_F hy (d3 V hV)) hyA
    obtain ⟨h, e⟩ := residue_aeval_map_eq_aeval_reduction R.Gr hu q
    rw [Defs_red_mem _ h, e, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩

theorem valuation_aeval_sub_eval_lt_one₃ {k F : Type} [Field k] [Field F] [Algebra k F] (W : HPlace k F) {y : σ → F}
    {z : σ → k} (h : ∀ i, W.1.valuation (y i - algebraMap k F (z i)) < 1) (p : MvPolynomial σ k) :
    W.1.valuation (aeval y p - algebraMap k F (eval z p)) < 1 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    have := Valuation.map_add_lt _ hp hq
    simp only [map_add]
    rwa [← add_sub_add_comm] at this
  | mul_X p i hp =>
    have hc : ∀ c, W.1.valuation (algebraMap k F c) ≤ 1 := fun c =>
      (W.1.valuation_le_one_iff _).2 (W.2.1 c)
    have e : aeval y (p * X i) - algebraMap k F (eval z (p * X i)) =
        (aeval y p - algebraMap k F (eval z p)) * (y i - algebraMap k F (z i)) +
        (algebraMap k F (eval z p) * (y i - algebraMap k F (z i)) +
          algebraMap k F (z i) * (aeval y p - algebraMap k F (eval z p))) := by
      simp only [map_mul, aeval_X, eval_X]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' hp.le).trans_lt (h i)
    · exact (mul_le_of_le_one_left' (hc _)).trans_lt (h i)
    · exact (mul_le_of_le_one_left' (hc _)).trans_lt hp

theorem exists_place_valuation_sub_lt_one₂ {k F : Type} [Field k] [Field F] [Algebra k F] (hF : IsFunField k F) {y : σ → F}
    {z : σ → k} (h : ∀ p : MvPolynomial σ k, aeval y p = 0 → eval z p = 0) :
    ∃ W : HPlace k F, ∀ i, W.1.valuation (y i - algebraMap k F (z i)) < 1 := by
  let φ : MvPolynomial σ k →+* F := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom
  have hI : (RingHom.ker (eval z)).map φ.rangeRestrict ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective _ φ.rangeRestrict_surjective]
    rintro ⟨p, hp, h1⟩
    have h2 : aeval y p = 1 := congrArg Subtype.val h1
    have := h (p - 1) (by rw [map_sub, h2, map_one, sub_self])
    rw [map_sub, RingHom.mem_ker.1 hp, map_one] at this
    simp at this
  obtain ⟨B, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have h3 : ∀ i, y i - algebraMap k F (z i) ∈ B.nonunits := fun i =>
    h2 ⟨φ.rangeRestrict (X i - C (z i)), Ideal.mem_map_of_mem _ (by simp [RingHom.mem_ker]),
      by show aeval y (X i - C (z i)) = _; simp⟩
  by_cases hB : B = ⊤
  · obtain ⟨x0, hx0, -⟩ := hF.2.1
    obtain ⟨P⟩ := PadicSections.G.PlaceOfTranscendental.nonempty_place_of_transcendental hx0
    refine ⟨P, fun i => ?_⟩
    rcases B.mem_nonunits_iff_or.1 (h3 i) with e | e
    · rw [e, map_zero]; exact zero_lt_one
    · exact absurd (hB ▸ ValuationSubring.mem_top _) e
  · exact ⟨⟨B, fun c => h1 ⟨C c, by simp [φ]⟩, hB⟩, fun i => B.mem_nonunits_iff.1 (h3 i)⟩

theorem valuation_eval_lt_one_iff_residue_eval_eq_zero (q : MvPolynomial σ O) (z : σ → O) :
    O.valuation (eval (fun i => (z i : E)) (MvPolynomial.map O.subtype q)) < 1 ↔
      eval (fun i => residue O (z i)) (MvPolynomial.map (residue O) q) = 0 := by
  rw [eval_coe_map_subtype, eval_map, ← O.valuation_lt_one_iff, ← residue_eq_zero_iff, eval₂_comp]
  rfl

end PadicSections.G.FunctionFieldLanglands
