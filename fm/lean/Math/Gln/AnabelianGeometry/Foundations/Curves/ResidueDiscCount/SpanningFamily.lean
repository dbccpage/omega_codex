import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.NormReductionStatement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FiniteGeneration
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.UniformizerLemmas
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem gaussModel_liesOverGaussPoint (i : Fin M.n) : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 _).2 ⟨i, rfl⟩

theorem algebraMap_integer_mem_gaussValuation (i : Fin M.n) (c : b.O) : algebraMap Ω F c.1 ∈ M.V i :=
  ((gaussModel_liesOverGaussPoint M i).1 c.1).2 c.2

theorem parameter_and_inv_mem_gaussValuation (i : Fin M.n) : M.t ∈ M.V i ∧ M.t⁻¹ ∈ M.V i := by
  have h := (gaussModel_liesOverGaussPoint M i).2 0 (b.O.zero_mem)
  rw [map_zero, sub_zero] at h
  have h1 : (M.V i).valuation M.t ≤ 1 := h.le
  have h2 : (M.V i).valuation M.t⁻¹ ≤ 1 := by rw [map_inv₀, h, inv_one]
  exact ⟨((M.V i).valuation_le_one_iff _).1 h1, ((M.V i).valuation_le_one_iff _).1 h2⟩

theorem chart_mem_gaussValuation {u : F} (hu : u = M.t ∨ u = M.t⁻¹) (i : Fin M.n) : u ∈ M.V i := by
  rcases hu with rfl | rfl
  · exact (parameter_and_inv_mem_gaussValuation M i).1
  · exact (parameter_and_inv_mem_gaussValuation M i).2

theorem gaussModel_red_eq_residue (i : Fin M.n) {x : F} (hx : x ∈ M.V i) : M.red i x = M.R i ⟨x, hx⟩ := by
  rw [GaussModel.red, dif_pos hx]

def GaussValuationEval {i : Fin M.n} {u : F} (hu : u ∈ M.V i) : Polynomial b.O →+* M.V i :=
  Polynomial.eval₂RingHom
    { toFun := fun c => ⟨algebraMap Ω F c.1, algebraMap_integer_mem_gaussValuation M i c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp } ⟨u, hu⟩

theorem coe_gaussValuationEval {i : Fin M.n} {u : F} (hu : u ∈ M.V i) (P : Polynomial b.O) :
    (GaussValuationEval M hu P).1 = P.eval₂ (ArtinSchreierPicard.up b.O) u := by
  induction P using Polynomial.induction_on with
  | C a => simp [GaussValuationEval, ArtinSchreierPicard.up]
  | add p q hp hq => rw [map_add, eval₂_add, ← hp, ← hq]; rfl
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, eval₂_mul, ← h, eval₂_X]
    simp [GaussValuationEval]

theorem eval_mem_gaussValuation_and_red_eq_aeval {i : Fin M.n} {u : F} (hu : u ∈ M.V i) (P : Polynomial b.O) :
    P.eval₂ (ArtinSchreierPicard.up b.O) u ∈ M.V i ∧ M.red i (P.eval₂ (ArtinSchreierPicard.up b.O) u) = aeval (M.red i u) (P.map b.r) := by
  rw [← coe_gaussValuationEval M hu P]
  refine ⟨(GaussValuationEval M hu P).2, ?_⟩
  rw [gaussModel_red_eq_residue M i (GaussValuationEval M hu P).2, gaussModel_red_eq_residue M i hu]
  have key : (M.R i).comp (GaussValuationEval M hu) =
      (Polynomial.aeval (M.R i ⟨u, hu⟩) : Polynomial κ →ₐ[κ] M.Fb i).toRingHom.comp (Polynomial.mapRingHom b.r) := by
    apply Polynomial.ringHom_ext
    · intro c
      have e : GaussValuationEval M hu (C c) = ⟨algebraMap Ω F c.1, algebraMap_integer_mem_gaussValuation M i c⟩ := by
        simp only [GaussValuationEval, coe_eval₂RingHom, eval₂_C]; rfl
      simp only [RingHom.comp_apply, e, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_mapRingHom,
        Polynomial.map_C, aeval_C]
      exact (M.rd i).2.2.2 c _
    · simp [GaussValuationEval]
  have := congrArg (fun f => f P) key
  simpa using this

end

section B
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem transcendental_chart {u : F} (hu : u = M.t ∨ u = M.t⁻¹) : Transcendental Ω u := by
  rcases hu with rfl | rfl
  · exact M.ff.2.1
  · intro h; exact M.ff.2.1 (by simpa using h.inv)

theorem eval_integer_eq_aeval_map (u : F) (d : Polynomial b.O) : d.eval₂ (ArtinSchreierPicard.up b.O) u = aeval u (d.map b.O.subtype) := by
  rw [aeval_def, eval₂_map]; rfl

theorem eval_ne_zero_of_map_eq_one {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {d : Polynomial b.O} (hd : d.map b.r = 1) :
    d.eval₂ (ArtinSchreierPicard.up b.O) u ≠ 0 := by
  rw [eval_integer_eq_aeval_map]
  intro h0
  have hne : d.map b.O.subtype ≠ 0 := by
    intro h1
    have : d = 0 := Polynomial.map_injective _ (fun x y h => Subtype.ext h) (by rw [h1, Polynomial.map_zero])
    rw [this, Polynomial.map_zero] at hd; exact zero_ne_one hd
  exact transcendental_chart M hu ⟨_, hne, h0⟩

theorem integralOverChart_mul_mem {u a a' : F} (ha : a ∈ IntegralOverChart b u) (ha' : a' ∈ IntegralOverChart b u) : a * a' ∈ IntegralOverChart b u :=
  IsIntegral.mul ha ha'

theorem sum_mem_gaussValuation_and_red_sum (i : Fin M.n) {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ x ∈ s, f x ∈ M.V i) :
    (∑ x ∈ s, f x) ∈ M.V i ∧ M.red i (∑ x ∈ s, f x) = ∑ x ∈ s, M.red i (f x) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using (M.V i).zero_mem, ?_⟩
    rw [Finset.sum_empty, Finset.sum_empty, gaussModel_red_eq_residue M i (M.V i).zero_mem]
    exact (M.R i).map_zero
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    obtain ⟨h2, h3⟩ := ih fun y hy => hf y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    refine ⟨add_mem h1 h2, ?_⟩
    rw [gaussModel_red_eq_residue M i (add_mem h1 h2), gaussModel_red_eq_residue M i h1, ← h3, gaussModel_red_eq_residue M i h2, ← map_add]
    rfl

theorem gaussModel_red_mul (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x * y) = M.red i x * M.red i y := by
  rw [gaussModel_red_eq_residue M i (mul_mem hx hy), gaussModel_red_eq_residue M i hx, gaussModel_red_eq_residue M i hy, ← map_mul]; rfl

end B

section C
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem polynomial_relation_eq_zero_of_red_independent {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {N : ℕ} {e : Fin N → F} (he : ∀ s, e s ∈ IntegralOverChart b u)
    (hItV : ∀ a ∈ IntegralOverChart b u, ∀ i, a ∈ M.V i)
    (hind : ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, aeval (M.red i u) (p s) * M.red i (e s) = 0) → p = 0)
    (H : Fin N → Polynomial Ω) (hH : ∑ s, aeval u (H s) * e s = 0) : H = 0 := by
  by_contra hne
  obtain ⟨s0, hs0⟩ : ∃ s, H s ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  set T : Finset Ω := Finset.univ.biUnion (fun s => (H s).support.image (H s).coeff) with hT
  have hTmem : ∀ c ∈ T, ∃ s k, (H s).coeff k = c ∧ c ≠ 0 := by
    intro c hc
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hc
    obtain ⟨s, k, hk, rfl⟩ := hc
    exact ⟨s, k, rfl, (mem_support_iff.1 hk)⟩
  have hTne : T.Nonempty := ⟨(H s0).leadingCoeff, by
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨s0, (H s0).natDegree, natDegree_mem_support_of_nonzero hs0, rfl⟩⟩
  obtain ⟨cs, hcsT, hmax⟩ := T.exists_max_image (fun c => ‖b.j c‖) hTne
  obtain ⟨s1, k1, hk1, hcs0⟩ := hTmem cs hcsT
  have hO := b.ok.2.2.1
  have hnc : 0 < ‖b.j cs‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 hcs0)
  have hcoef : ∀ s k, cs⁻¹ * (H s).coeff k ∈ b.O := by
    intro s k
    by_cases h0 : (H s).coeff k = 0
    · rw [h0, mul_zero]; exact b.O.zero_mem
    · have hmem : (H s).coeff k ∈ T := by
        simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨s, k, mem_support_iff.2 h0, rfl⟩
      apply (hO _).2
      rw [map_mul, norm_mul, map_inv₀, norm_inv]
      rw [inv_mul_le_iff₀ hnc, mul_one]
      exact hmax _ hmem
  have hlift : ∀ s, ∃ H' : Polynomial b.O, H'.map b.O.subtype = C cs⁻¹ * H s := fun s =>
    (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨cs⁻¹ * (H s).coeff k, hcoef s k⟩, by simp [coeff_C_mul]⟩
  choose H' hH' using hlift
  have hsum : ∑ s, (H' s).eval₂ (ArtinSchreierPicard.up b.O) u * e s = 0 := by
    have e1 : ∀ s, (H' s).eval₂ (ArtinSchreierPicard.up b.O) u * e s = algebraMap Ω F cs⁻¹ * (aeval u (H s) * e s) := by
      intro s; rw [eval_integer_eq_aeval_map, hH', map_mul, aeval_C, mul_assoc]
    simp_rw [e1, ← Finset.mul_sum, hH, mul_zero]
  have hred : (fun s => (H' s).map b.r) = 0 := by
    apply hind
    intro i
    have huV := chart_mem_gaussValuation M hu i
    have hmemV : ∀ s ∈ (Finset.univ : Finset (Fin N)), (H' s).eval₂ (ArtinSchreierPicard.up b.O) u * e s ∈ M.V i :=
      fun s _ => mul_mem (eval_mem_gaussValuation_and_red_eq_aeval M huV (H' s)).1 (hItV _ (he s) i)
    have h2 := (sum_mem_gaussValuation_and_red_sum M i Finset.univ _ hmemV).2
    rw [hsum, gaussModel_red_eq_residue M i (M.V i).zero_mem] at h2
    have h0 : M.R i ⟨0, (M.V i).zero_mem⟩ = 0 := (M.R i).map_zero
    rw [h0] at h2
    calc ∑ s, aeval (M.red i u) ((H' s).map b.r) * M.red i (e s)
        = ∑ s, M.red i ((H' s).eval₂ (ArtinSchreierPicard.up b.O) u * e s) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [gaussModel_red_mul M i (eval_mem_gaussValuation_and_red_eq_aeval M huV (H' s)).1 (hItV _ (he s) i), (eval_mem_gaussValuation_and_red_eq_aeval M huV (H' s)).2]
      _ = 0 := h2.symm
  have hc1 : (H' s1).coeff k1 = 1 := by
    apply Subtype.ext
    have := congrArg (fun p => p.coeff k1) (hH' s1)
    simp only [coeff_map, coeff_C_mul] at this
    rw [show ((H' s1).coeff k1 : Ω) = _ from this, hk1, inv_mul_cancel₀ hcs0]; rfl
  have := congrArg (fun p => p.coeff k1) (congrFun hred s1)
  simp only [coeff_map, hc1, map_one, Pi.zero_apply, coeff_zero] at this
  exact one_ne_zero this

end C

section D
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem exists_mul_aeval_eq_aeval_of_adjoin_simple {u : F} (x : Ω⟮u⟯) : ∃ A B : Polynomial Ω, aeval u B ≠ 0 ∧ (x : F) * aeval u B = aeval u A := by
  obtain ⟨r, q, hrq⟩ := (IntermediateField.mem_adjoin_simple_iff Ω (x : F)).1 x.2
  by_cases hq : aeval u q = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hrq, hq, div_zero, zero_mul, map_zero]
  · exact ⟨r, q, hq, by rw [hrq, div_mul_cancel₀ _ hq]⟩

theorem linearIndependent_of_red_independent {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {N : ℕ} {e : Fin N → F} (he : ∀ s, e s ∈ IntegralOverChart b u)
    (hItV : ∀ a ∈ IntegralOverChart b u, ∀ i, a ∈ M.V i)
    (hind : ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, aeval (M.red i u) (p s) * M.red i (e s) = 0) → p = 0) :
    LinearIndependent Ω⟮u⟯ e := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  choose A B hB hAB using fun s => exists_mul_aeval_eq_aeval_of_adjoin_simple (u := u) (g s)
  have hBp : aeval u (∏ s, B s) ≠ 0 := by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => hB s
  set H : Fin N → Polynomial Ω := fun s => A s * ∏ s' ∈ Finset.univ.erase s, B s' with hHdef
  have hHe : ∀ s, aeval u (H s) = (g s : F) * aeval u (∏ s, B s) := by
    intro s
    simp only [hHdef, map_mul, map_prod]
    rw [← hAB s, mul_assoc, Finset.mul_prod_erase _ (fun s' => aeval u (B s')) (Finset.mem_univ s)]
  have hsum : ∑ s, aeval u (H s) * e s = 0 := by
    simp_rw [hHe]
    have : ∑ s, (g s : F) * aeval u (∏ s, B s) * e s = aeval u (∏ s, B s) * ∑ s, g s • e s := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def]; simp only [IntermediateField.algebraMap_apply]; ring
    rw [this, hg, mul_zero]
  have hH0 := polynomial_relation_eq_zero_of_red_independent M hu he hItV hind H hsum
  intro s
  have h1 : (g s : F) * aeval u (∏ s, B s) = 0 := by rw [← hHe, congrFun hH0 s]; simp
  have h2 : (g s : F) = 0 := (mul_eq_zero.1 h1).resolve_right hBp
  exact Subtype.ext h2

end D

section E
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
  (M : GaussModel b F)

theorem eval_integer_mem_adjoin_simple (u : F) (p : Polynomial b.O) : p.eval₂ (ArtinSchreierPicard.up b.O) u ∈ Ω⟮u⟯ := by
  rw [eval_integer_eq_aeval_map]
  exact IntermediateField.algebra_adjoin_le_adjoin Ω {u} (Polynomial.aeval_mem_adjoin_singleton Ω u)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem mem_span_range_of_integral_relations (h1 : M1) {u : F} (hu : u = M.t ∨ u = M.t⁻¹) {N : ℕ} {e : Fin N → F}
    (hrep : ∀ a ∈ IntegralOverChart b u, ∃ (p : Fin N → Polynomial b.O) (d : Polynomial b.O), d.map b.r = 1 ∧
      d.eval₂ (ArtinSchreierPicard.up b.O) u * a = ∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * e s) (f : F) :
    f ∈ Submodule.span Ω⟮u⟯ (Set.range e) := by
  haveI : FiniteDimensional Ω⟮u⟯ F := FunctionFieldTranscendence.fd M.ff.1.1 M.ff.1.2.1.choose_spec.1
    M.ff.1.2.1.choose_spec.2 (transcendental_chart M hu)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin Ω {u}) F := Algebra.IsAlgebraic.trans (Algebra.adjoin Ω {u}) Ω⟮u⟯ F
  obtain ⟨y, hy0, hyint⟩ := IsAlgebraic.exists_integral_multiple (Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin Ω {u}) f)
  obtain ⟨c, hc0, hcIt⟩ := IntegralClosureFiniteness.scale h1 M hu hyint
  obtain ⟨p, d, hd, hpd⟩ := hrep _ hcIt
  have hdu := eval_ne_zero_of_map_eq_one M hu hd
  have hyF : (y : F) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have hcF : algebraMap Ω F c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hyK : (y : F) ∈ Ω⟮u⟯ := IntermediateField.algebra_adjoin_le_adjoin Ω {u} y.2
  set den : F := d.eval₂ (ArtinSchreierPicard.up b.O) u * algebraMap Ω F c * y with hden
  have hdenK : den ∈ Ω⟮u⟯ := mul_mem (mul_mem (eval_integer_mem_adjoin_simple u d) (IntermediateField.algebraMap_mem _ c)) hyK
  have hden0 : den ≠ 0 := mul_ne_zero (mul_ne_zero hdu hcF) hyF
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun s => ⟨(p s).eval₂ (ArtinSchreierPicard.up b.O) u / den, div_mem (eval_integer_mem_adjoin_simple u (p s)) hdenK⟩, ?_⟩
  have hf : f = (∑ s, (p s).eval₂ (ArtinSchreierPicard.up b.O) u * e s) / den := by
    rw [Subalgebra.smul_def, smul_eq_mul] at hpd
    rw [← hpd, eq_div_iff hden0, hden]; ring
  rw [hf, Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring

end E

end PadicSections.G.LocalCurveModels
