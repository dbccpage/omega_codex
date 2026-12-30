import Mathlib
import Gln.Functoriality.SmallRank.GroupTheory.LarsenPink.TriangularNilpotentMatrices
import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.FieldWithInvolution
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryTori.UnitaryDeterminantEisenstein
section
namespace UnitaryBaseChange
def SLApprox : Prop := ∀ (R : Type) [Field R] (O : Subring R) (P : Type) [Fintype P] (K : P → Type)
  [∀ p, NormedField (K p)] (σ : ∀ p, R →+* K p) (N : ℕ),
  (∀ (a : ∀ p, K p) (ε : ℝ), 0 < ε → ∃ α ∈ O, ∀ p, ‖σ p α - a p‖ < ε) →
  ∀ (g : ∀ p, Matrix.SpecialLinearGroup (Fin N) (K p)) (ε : ℝ), 0 < ε →
    ∃ b : Matrix.SpecialLinearGroup (Fin N) R, (∀ i j, (b : Matrix (Fin N) (Fin N) R) i j ∈ O) ∧
      ∀ p i j, ‖σ p ((b : Matrix (Fin N) (Fin N) R) i j) - (g p : Matrix (Fin N) (Fin N) (K p)) i j‖ < ε
end UnitaryBaseChange
end
section
open Matrix
noncomputable section
namespace UnitaryBaseChange.SpecialLinearElementaryGeneration

theorem sl_le {F : Type} [Field F] {N : ℕ} (H : Subgroup (SpecialLinearGroup (Fin N) F))
    (h : ∀ (i j : Fin N) (hij : i ≠ j) (c : F), SpecialLinearGroup.transvection hij c ∈ H)
    (x : SpecialLinearGroup (Fin N) F) : x ∈ H := by
  rcases N with _ | _ | n
  · rw [show x = 1 from Subtype.ext (by ext i; exact i.elim0)]; exact one_mem _
  · have : x = 1 := Subtype.ext (by
      ext i j
      have hd := x.2
      rw [det_fin_one] at hd
      have hi : i = 0 := Fin.fin_one_eq_zero i
      have hj : j = 0 := Fin.fin_one_eq_zero j
      subst hi hj
      simpa using hd)
    rw [this]; exact one_mem _
  · refine SpecialLinearGroup.diagonal_transvection_induction' (· ∈ H) x (fun i j hij c hc => ?_) h
      (fun _ _ => mul_mem)
    rw [LarsenPinkRootElements.TransvectionGeneration₂.diag_eq hij hc]
    exact mul_mem (mul_mem (mul_mem (h ..) (h ..)) (h ..)) (mul_mem (mul_mem (h ..) (h ..)) (h ..))

end UnitaryBaseChange.SpecialLinearElementaryGeneration

namespace UnitaryBaseChange
open UnitaryBaseChange.SpecialLinearElementaryGeneration

theorem slApprox : SLApprox := by
  classical
  intro R _ O P _ K _ σ N hd g ε ε0
  let φ : SpecialLinearGroup (Fin N) O →* ∀ p, SpecialLinearGroup (Fin N) (K p) :=
    MonoidHom.pi fun p => SpecialLinearGroup.map ((σ p).comp O.subtype)
  let S : Subgroup (∀ p, SpecialLinearGroup (Fin N) (K p)) := φ.range.topologicalClosure
  have hT : ∀ (i j : Fin N) (hij : i ≠ j) (a : ∀ p, K p),
      (fun p => SpecialLinearGroup.transvection hij (a p)) ∈ S := by
    intro i j hij a
    let T : (∀ p, K p) → ∀ p, SpecialLinearGroup (Fin N) (K p) :=
      fun a p => SpecialLinearGroup.transvection hij (a p)
    have cT : Continuous T := by
      refine continuous_pi fun p => Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
      change Continuous fun a : ∀ q, K q => (1 + single i j (a p) : Matrix (Fin N) (Fin N) (K p))
      refine continuous_matrix fun k l => ?_
      simp only [Matrix.add_apply, single_apply]
      split_ifs <;> fun_prop
    let D : Set (∀ p, K p) := Set.range fun α : O => fun p => σ p α
    have dD : Dense D := by
      refine Metric.dense_iff.2 fun x r r0 => ?_
      obtain ⟨α, hα, h⟩ := hd x r r0
      exact ⟨_, (dist_pi_lt_iff r0).2 fun p => by
        rw [dist_eq_norm]; exact h p, ⟨α, hα⟩, rfl⟩
    have : T a ∈ closure (T '' D) := image_closure_subset_closure_image cT
      ⟨a, dD a, rfl⟩
    refine closure_mono ?_ this
    rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
    refine ⟨SpecialLinearGroup.transvection hij α, ?_⟩
    funext p
    apply Subtype.ext
    ext k l
    simp only [φ, T, MonoidHom.pi_apply, SpecialLinearGroup.map_apply_coe, SpecialLinearGroup.transvection_coe,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, single_apply, one_apply]
    split_ifs <;> simp
  have hS : g ∈ S := by
    refine Subgroup.pi_mem_of_mulSingle_mem g fun p => ?_
    have := sl_le (S.comap (MonoidHom.mulSingle (fun p => SpecialLinearGroup (Fin N) (K p)) p)) (fun i j hij c => ?_) (g p)
    · exact this
    · have := hT i j hij (Pi.single p c)
      refine Subgroup.mem_comap.2 ?_
      convert this using 1
      funext q
      by_cases e : q = p
      · subst e; simp
      · simp [e, SpecialLinearGroup.transvection_coeff_zero]
  let U : Set (∀ p, SpecialLinearGroup (Fin N) (K p)) :=
    ⋂ p, ⋂ i, ⋂ j, {h | ‖(h p : Matrix (Fin N) (Fin N) (K p)) i j - (g p : Matrix (Fin N) (Fin N) (K p)) i j‖ < ε}
  have oU : IsOpen U := by
    refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    have c : Continuous fun h : ∀ p, SpecialLinearGroup (Fin N) (K p) =>
        (h p : Matrix (Fin N) (Fin N) (K p)) i j :=
      (continuous_apply j).comp (SpecialLinearGroup.continuous_apply _ (continuous_apply p) i)
    exact isOpen_lt (c.sub continuous_const).norm continuous_const
  have gU : g ∈ U := by
    simp [U, ε0]
  obtain ⟨_, hU, b, rfl⟩ := mem_closure_iff.1 hS U oU gU
  refine ⟨SpecialLinearGroup.map O.subtype b, fun i j => (b.1 i j).2, fun p i j => ?_⟩
  have := Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hU p) i) j
  exact this
end UnitaryBaseChange

end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
section
variable {P : Type} (K : P → Type) [∀ p, NormedField (K p)] (I : Type)
def SumIndexedFieldFamily : P ⊕ I → Type
  | .inl p => K p
  | .inr _ => ℂ
instance : ∀ q, NormedField (SumIndexedFieldFamily K I q)
  | .inl p => inferInstanceAs (NormedField (K p))
  | .inr _ => inferInstanceAs (NormedField ℂ)
variable {K I}
def sS {R : Type} [Field R] (σ : ∀ p, R →+* K p) (φ : I → R →+* ℂ) : ∀ q, R →+* SumIndexedFieldFamily K I q
  | .inl p => σ p
  | .inr i => φ i
def tS {N : ℕ} (t : ∀ p, Matrix (Fin N) (Fin N) (K p)) (ht : ∀ p, (t p).det = 1)
    (s : I → Matrix (Fin N) (Fin N) ℂ) (hs : ∀ i, (s i).det = 1) : ∀ q, SpecialLinearGroup (Fin N) (SumIndexedFieldFamily K I q)
  | .inl p => ⟨t p, ht p⟩
  | .inr i => ⟨s i, hs i⟩
end
theorem pair_mem_ball_of_entrywise_lt {P : Type} [Fintype P] (K : P → Type) [∀ p, NormedField (K p)] {I : Type} [Fintype I] {N : ℕ} {ε : ℝ}
    (hε : 0 < ε) (x t : ∀ p, Fin N → Fin N → K p) (y s : I → Fin N → Fin N → ℂ)
    (h1 : ∀ p i j, ‖x p i j - t p i j‖ < ε) (h2 : ∀ p i j, ‖y p i j - s p i j‖ < ε) :
    (x, y) ∈ Metric.ball (t, s) ε := by
  simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε]
  simp only [dist_eq_norm]
  exact ⟨h1, h2⟩
theorem sl2 {R : Type} [Field R] (O : Subring R) {P : Type} [Fintype P] (K : P → Type) [∀ p, NormedField (K p)]
    (σ : ∀ p, R →+* K p) {I : Type} [Fintype I] (φ : I → R →+* ℂ) {N : ℕ}
    (hd : ∀ (a : ∀ p, K p) (c : I → ℂ) (ε : ℝ), 0 < ε → ∃ α ∈ O, (∀ p, ‖σ p α - a p‖ < ε) ∧ ∀ i, ‖φ i α - c i‖ < ε)
    (t : ∀ p, Matrix (Fin N) (Fin N) (K p)) (ht : ∀ p, (t p).det = 1)
    (s : I → Matrix (Fin N) (Fin N) ℂ) (hs : ∀ i, (s i).det = 1)
    {U : Set ((∀ p, Matrix (Fin N) (Fin N) (K p)) × (I → Matrix (Fin N) (Fin N) ℂ))} (hU : U ∈ 𝓝 (t, s)) :
    ∃ b : Matrix (Fin N) (Fin N) R, b.det = 1 ∧ (∀ i j, b i j ∈ O) ∧
      (fun p => b.map (σ p), fun i => b.map (φ i)) ∈ U := by
  obtain ⟨ε, hε, hb⟩ := (Metric.mem_nhds_iff (α := (∀ p, Fin N → Fin N → K p) × (I → Fin N → Fin N → ℂ))
    (x := (t, s)) (s := U)).1 hU
  obtain ⟨b, h1, h2⟩ := slApprox R O (P ⊕ I) (SumIndexedFieldFamily K I) (sS σ φ) N (fun a ε hε => by
      obtain ⟨α, h0, h1, h2⟩ := hd (fun p => a (.inl p)) (fun i => a (.inr i)) ε hε
      exact ⟨α, h0, fun q => by cases q; exacts [h1 _, h2 _]⟩)
    (tS t ht s hs) ε hε
  exact ⟨b, b.2, h1, hb (pair_mem_ball_of_entrywise_lt K hε _ t _ s (fun p => h2 (.inl p)) fun i => h2 (.inr i))⟩

theorem ev_close {K : Type} [NormedField K] {N : ℕ} (Z : Matrix (Fin N) (Fin N) K) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ Y in 𝓝 Z, ∀ i j, ‖Y i j - Z i j‖ < δ :=
  eventually_all.2 fun i => eventually_all.2 fun j =>
    (((continuous_id.matrix_elem i j).sub continuous_const).norm.continuousAt (x := Z)).eventually_lt
      continuousAt_const (by simpa using h)

theorem ext_id {R K : Type} [CommRing R] [CommRing K] (σ : R →+* K) {N : ℕ} {A B : Matrix (Fin N) (Fin N) R}
    (h : ∀ X, A * X * B = X) (X : Matrix (Fin N) (Fin N) K) : A.map σ * X * B.map σ = X := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [mul_add, add_mul, hp, hq]
  | h_std_basis i j x =>
    have e : single i j x = x • (single i j (1 : R)).map σ := by
      rw [Matrix.map_single, map_one, smul_single, smul_eq_mul, mul_one]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul, h]

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
theorem irrN (hN : 0 < N) (w : Pl E) : ∃ Z : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w), Z.det = 1 ∧
    ∀ᶠ Y in 𝓝 Z, Irreducible Y.charpoly := by
  by_cases h2 : 2 ≤ N
  swap
  · exact ⟨1, det_one, Eventually.of_forall fun Y => irreducible_of_degree_eq_one (by
      rw [charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast (by omega : N = 1))⟩
  let R := w.adicCompletionIntegers E
  have : IsFractionRing R (DefiniteUnitaryGroup.Ew E w) := inferInstanceAs (IsFractionRing (w.adicCompletionIntegers E) _)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨C, hC, hA⟩ := eisCp R (DefiniteUnitaryGroup.Ew E w) N h2 ϖ hϖ
  have p0 : ((ϖ ^ 2 : R) : DefiniteUnitaryGroup.Ew E w) ≠ 0 := fun h => pow_ne_zero 2 hϖ.ne_zero (Subtype.ext h)
  refine ⟨(1 + C).map (algebraMap R _), by rw [det_map', hC, map_one],
    (ev_close _ (norm_pos_iff.2 p0)).mono fun Y hY => ?_⟩
  have : ∀ i j, ∃ r : R, Y i j - (1 + C).map (algebraMap R (DefiniteUnitaryGroup.Ew E w)) i j = ((ϖ ^ 2 * r : R) : DefiniteUnitaryGroup.Ew E w) := fun i j => by
    refine ⟨⟨(Y i j - (1 + C).map (algebraMap R (DefiniteUnitaryGroup.Ew E w)) i j) / ((ϖ ^ 2 : R) : DefiniteUnitaryGroup.Ew E w), (norm_le_one_iff_valuation_le_one₄ _).1 ?_⟩, ?_⟩
    · rw [norm_div]; exact div_le_one_of_le₀ (hY i j).le (norm_nonneg _)
    · exact (mul_div_cancel₀ _ p0).symm
  choose r hr using this
  have e : Y = (1 + (C + Matrix.of fun i j => ϖ ^ 2 * r i j)).map (algebraMap R (DefiniteUnitaryGroup.Ew E w)) := by
    ext1 i j
    rw [← add_assoc, Matrix.map_add _ (map_add _), Matrix.add_apply, ← sub_eq_iff_eq_add', hr]; rfl
  rw [e]
  refine hA _ fun i j => ?_
  simp only [Matrix.add_apply, add_sub_cancel_left, of_apply]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ.not_isUnit 2)
end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
theorem land_fin (hN : 0 < N) (hU : UnitaryLift.Unr E) (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) {h : 𝔅} (hh : star h = h)
    (hd : (ι h).det = 1) (hint : ∀ w, conjPlace E w = w → ∀ i j, w.valuation E (ι h i j) ≤ 1)
    (hirr : Irreducible (ι h).charpoly)
    (hpos : ∀ φ : E →+* ℂ, ∀ z, ((ι h).charpoly.map φ).IsRoot z → ‖z - 1‖ < 1) :
    ∃ y : 𝔅ˣ, h = star y.val * y.val := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have : Nontrivial 𝔅 := ι.symm.injective.nontrivial
  obtain ⟨M, _, _, _, _, _, j, α, hα, hs, hi⟩ := exists_starField_algHom_injective hh (minpoly_irr hN ι h hirr)
  have : NumberField M := NumberField.of_module_finite E M
  set p := (ι h).charpoly with hp
  have r0 : aeval α p = 0 := by
    apply hi
    apply ι.injective
    rw [← aeval_algHom_apply, hα, map_zero, map_zero, ← aeval_algHom_apply]
    exact Matrix.aeval_self_charpoly _
  have c0 : p.coeff 0 ^ 2 = 1 := by
    have := congrArg (· ^ 2) (det_eq_sign_charpoly_coeff (ι h))
    simp only [hd, mul_pow, one_pow] at this
    rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul] at this
    exact this.symm
  have r1 : (p.map (algebraMap E M)).eval α = 0 := by rwa [eval_map_algebraMap]
  have e0 : algebraMap E M (p.coeff 0) = -((p.map (algebraMap E M)).divX.eval α * α) := by
    have := congrArg (eval α) (divX_mul_X_add (p.map (algebraMap E M)))
    rw [r1, eval_add, eval_mul, eval_X, eval_C, coeff_map] at this
    linear_combination this
  have c1 : algebraMap E M (p.coeff 0) ^ 2 = 1 := by rw [← map_pow, c0, map_one]
  have a0 : α ≠ 0 := fun h => by rw [e0, h] at c1; simp at c1
  have sa : star α = α := hi (by rw [hs, hα, hh])
  refine (hasse2' hU sa a0 (fun χ hχ => ?_) fun w V e he hw hV => ⟨1, ?_⟩).elim fun y hy => ?_
  rotate_right
  · have y0 : y ≠ 0 := fun h => a0 (by rw [hy, h, mul_zero])
    exact ⟨Units.map j.toRingHom.toMonoidHom (Units.mk0 y y0), by
      rw [← hα, hy, map_mul, hs]; rfl⟩
  · have h1 := hpos (χ.comp (algebraMap E M)) (χ α) (by
      rw [← Polynomial.map_map, IsRoot, eval_map, eval₂_hom, r1, map_zero])
    have h2 : (χ α).im = 0 := hχ ⟨α, sa⟩
    have h3 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
    exact Complex.pos_iff.2 ⟨by linarith [h3.1], h2.symm⟩
  · have k : ∀ i, V ((p.map (algebraMap E M)).coeff i) ≤ 1 := fun i => by
      rw [coeff_map, hV]; exact pow_le_one' (valuation_charpoly_coeff_le_one _ (hint w hw) i) _
    have l := valuation_root_monic_le_one V ((charpoly_monic _).map _) k r1
    rw [star_one, mul_one, map_one]
    refine le_antisymm l (not_lt.1 fun hl => ?_)
    have m : V (algebraMap E M (p.coeff 0)) < 1 := by
      rw [e0, Valuation.map_neg, map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le hl (valuation_eval_le_one V (fun i => by rw [coeff_divX]; exact k _) l)
    have := pow_lt_one' m two_ne_zero
    rw [← map_pow, c1, map_one] at this
    exact lt_irrefl _ this
end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
section alg
variable {N : ℕ} {K K' : Type} [Field K] [Field K']
theorem ext_eq {R : Type} [CommRing R] (σ : R →+* K) {A B A' B' : Matrix (Fin N) (Fin N) K}
    (h : ∀ X : Matrix (Fin N) (Fin N) R, A * X.map σ * B = A' * X.map σ * B') (X) : A * X * B = A' * X * B' := by
  induction X using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => rw [mul_add, add_mul, hp, hq, mul_add, add_mul]
  | h_std_basis i j x =>
    have e : single i j x = x • (single i j (1 : R)).map σ := by
      rw [Matrix.map_single, map_one, smul_single, smul_eq_mul, mul_one]
    rw [e, Matrix.mul_smul, Matrix.smul_mul, h, Matrix.mul_smul, Matrix.smul_mul]
def TwistedGramProduct (G Gi H : Matrix (Fin N) (Fin N) K) (c : K' →+* K) (B' : Matrix (Fin N) (Fin N) K')
    (B : Matrix (Fin N) (Fin N) K) : Matrix (Fin N) (Fin N) K := G * (B'.map c)ᵀ * Gi * H * B
theorem twistedGramProduct_mul {G Gi X : Matrix (Fin N) (Fin N) K} (h : Gi * G = 1) (c : K →+* K) (B) :
    TwistedGramProduct G Gi (G * (X.map c)ᵀ * Gi * X) c B B = G * ((X * B).map c)ᵀ * Gi * (X * B) := by
  simp only [TwistedGramProduct, Matrix.map_mul, transpose_mul, mul_assoc]
  rw [← mul_assoc Gi G, h, one_mul]
end alg
theorem continuous_twistedGramProduct {N : ℕ} {K K' : Type} [NormedField K] [NormedField K'] (G Gi H : Matrix (Fin N) (Fin N) K)
    {c : K' →+* K} (hc : Continuous c) {T : Type} [TopologicalSpace T] {B' : T → _} {B : T → _}
    (h' : Continuous B') (h : Continuous B) : Continuous fun t => TwistedGramProduct G Gi H c (B' t) (B t) :=
  (((continuous_const.matrix_mul (h'.matrix_map hc).matrix_transpose).matrix_mul continuous_const).matrix_mul
    continuous_const).matrix_mul h
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
variable (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) {g : (Matrix (Fin N) (Fin N) E)ˣ}
  {K K' : Type} [Field K] [Field K']
variable (g) in
def Loc (σ : E →+* K) (c : K →+* K) (H : Matrix (Fin N) (Fin N) E) : Prop :=
  ∃ X : Matrix (Fin N) (Fin N) K, H.map σ = g.val.map σ * (X.map c)ᵀ * g⁻¹.val.map σ * X
theorem map_inv_mul_map_eq_one₃ (σ : E →+* K) : g⁻¹.val.map σ * g.val.map σ = 1 := by
  rw [← Matrix.map_mul, Units.inv_mul]; simp
theorem ggi (σ : E →+* K) : g.val.map σ * g⁻¹.val.map σ = 1 := mul_eq_one_comm.1 (map_inv_mul_map_eq_one₃ σ)
variable (hg : ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val)
include hg
theorem glob (σ : E →+* K) (σ' : E →+* K') (c : K' →+* K) (hc : ∀ e, c (σ' e) = σ (star e)) (a h : 𝔅) :
    (ι (star a * h * a)).map σ = TwistedGramProduct (g.val.map σ) (g⁻¹.val.map σ) ((ι h).map σ) c ((ι a).map σ') ((ι a).map σ) := by
  have e := hg (ι a)
  rw [AlgEquiv.symm_apply_apply] at e
  have e2 : ((ι a).map (starRingEnd E)).map σ = ((ι a).map σ').map c := by
    ext i j; exact (hc _).symm
  simp only [map_mul, e, Matrix.map_mul, TwistedGramProduct, transpose_map, e2]
theorem Loc.mul {σ : E →+* K} {c : K →+* K} (hc : ∀ e, c (σ e) = σ (star e)) {h : 𝔅} (H : Loc g σ c (ι h)) (a : 𝔅) :
    Loc g σ c (ι (star a * h * a)) := by
  obtain ⟨X, hX⟩ := H
  exact ⟨X * (ι a).map σ, by rw [glob ι hg σ σ c hc, hX, twistedGramProduct_mul (map_inv_mul_map_eq_one₃ σ)]⟩
theorem tgt (hN : 0 < N) {σ : E →+* K} {c : K →+* K} (hc : ∀ e, c (σ e) = σ (star e)) (cc : ∀ x, c (c x) = x)
    {H : Matrix (Fin N) (Fin N) E} (hd : H.det = 1) (hL : Loc g σ c H) :
    ∃ t : Matrix (Fin N) (Fin N) K, t.det = 1 ∧ TwistedGramProduct (g.val.map σ) (g⁻¹.val.map σ) (H.map σ) c t t = 1 := by
  obtain ⟨X, hX⟩ := hL
  have d1 : c X.det * X.det = 1 := by
    have := congrArg det hX
    have e := congrArg det (map_inv_mul_map_eq_one₃ (g := g) σ)
    rw [det_mul, det_one] at e
    rw [det_map', hd, map_one, det_mul, det_mul, det_mul, det_transpose, det_map' c] at this
    linear_combination -this - (c X.det * X.det) * e
  obtain ⟨θ, hθ⟩ := ex_theta (E := E)
  have inv : ∀ Y : Matrix (Fin N) (Fin N) E, (g.val * (g⁻¹.val.map (starRingEnd E))ᵀ) * Y *
      ((g.val.map (starRingEnd E))ᵀ * g⁻¹.val) = Y := fun Y => by
    have e := hg (ι (star (ι.symm Y)))
    rw [AlgEquiv.symm_apply_apply, star_star, AlgEquiv.apply_symm_apply, hg] at e
    have e2 : (Y.map (starRingEnd E)).map (starRingEnd E) = Y := by ext; simp
    simp only [Matrix.map_mul, transpose_mul, transpose_map, transpose_transpose, e2] at e
    simp only [mul_assoc] at e ⊢
    exact e.symm
  have mp : ∀ Y : Matrix (Fin N) (Fin N) E, (Y.map (starRingEnd E)).map σ = (Y.map σ).map c := fun Y => by
    ext i j; exact (hc _).symm
  obtain ⟨u, hu, du⟩ := unitDet K c cc ⟨σ θ, fun h => hθ (σ.injective ((hc _).symm.trans h))⟩ N
    (Units.map σ.mapMatrix.toMonoidHom g) hN (fun Y => by
      have e := ext_id σ inv Y
      have e2 : (Y.map c).map c = Y := by ext; exact cc _
      change g.val.map σ * ((g.val.map σ * (Y.map c)ᵀ * g⁻¹.val.map σ).map c)ᵀ * g⁻¹.val.map σ = Y
      simp only [Matrix.map_mul, transpose_mul, transpose_map, transpose_transpose, e2, mp, mul_assoc] at e ⊢
      exact e) X.det d1
  have x0 : IsUnit X.det := (right_ne_zero_of_mul_eq_one d1).isUnit
  refine ⟨X⁻¹ * u, by rw [det_mul, du, det_nonsing_inv_mul_det _ x0], ?_⟩
  rw [hX, twistedGramProduct_mul (map_inv_mul_map_eq_one₃ σ), mul_nonsing_inv_cancel_left _ _ x0]
  exact hu
theorem loc_fin {h : 𝔅ˣ} {x : FiniteAdelicUnits₃ E 𝔅} (hx : rat h = star x * x) (w : Pl E) (hw : conjPlace E w = w) :
    Loc g (algebraMap E (DefiniteUnitaryGroup.Ew E w)) (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) (ι h) :=
  ⟨kap ι w x.val, by rw [← kap_star ι hg w hw, ← map_mul, ← Units.coe_star, ← Units.val_mul, ← hx, rat_val, kap_rat]⟩
theorem loc_inf (hN : 0 < N) (A : Arc (E := E) 𝔅 N) {h : 𝔅} (i : A.I)
    (hy : ∃ y : GL (Fin N) ℂ, A.S i * A.ψ i h = y.valᴴ * A.S i * y.val) :
    Loc g (A.φ i) (starRingEnd ℂ) (ι h) := by
  obtain ⟨y, hy⟩ := hy
  obtain ⟨G, hG⟩ := hermitianSign_arc hN ι A i
  have SS : A.S i * A.S i = 1 := by
    rw [Arc.S, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; funext a
    rcases Int.units_eq_one_or (A.sg i a) with e | e <;> simp [e]
  have hG' : ∀ b, (ι b).map (A.φ i) = G⁻¹.val * A.ψ i b * G.val := fun b => by
    rw [hG]; simp [mul_assoc]
  have key := ext_eq (A.φ i) (A := g.val.map (A.φ i)) (B := g⁻¹.val.map (A.φ i))
    (A' := G⁻¹.val * A.S i * G⁻¹.valᴴ) (B' := G.valᴴ * A.S i * G.val) fun Y => by
      have e := hg (Y.map (starRingEnd E))ᵀ
      have e1 : (((Y.map (starRingEnd E))ᵀ).map (starRingEnd E))ᵀ = Y := by ext; simp
      have e2 : ((Y.map (starRingEnd E))ᵀ.map (A.φ i))ᴴ = Y.map (A.φ i) := by
        ext a b
        exact (congrArg star (IsCMField.complexEmbedding_complexConj E (A.φ i) (Y a b))).trans (star_star _)
      rw [e1] at e
      rw [← Matrix.map_mul, ← Matrix.map_mul, ← e, hG', A.adj, hG, AlgEquiv.apply_symm_apply]
      simp only [conjTranspose_mul, e2, mul_assoc, Arc.S]
  refine ⟨G⁻¹.val * y.val * G.val, ?_⟩
  have e3 : A.ψ i h = A.S i * (y.valᴴ * A.S i * y.val) := by rw [← hy, ← mul_assoc, SS, one_mul]
  have e4 : G⁻¹.valᴴ * G.valᴴ = 1 := by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  have e5 : ((G⁻¹.val * y.val * G.val).map (starRingEnd ℂ))ᵀ = (G⁻¹.val * y.val * G.val)ᴴ := rfl
  rw [key, hG', e3, e5]
  simp only [conjTranspose_mul, mul_assoc, Units.mul_inv_cancel_left]
  rw [← mul_assoc G⁻¹.valᴴ G.valᴴ, e4, one_mul, ← mul_assoc G⁻¹.valᴴ G.valᴴ, e4, one_mul]
end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
theorem ev {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y] {f : T → Y} (hf : Continuous f) {x : T} {Z : Y}
    (e : f x = Z) {p : Y → Prop} (h : ∀ᶠ y in 𝓝 Z, p y) : ∀ᶠ y in 𝓝 x, p (f y) := (hf.tendsto' x Z e).eventually h
theorem int_mul {M Γ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ] (V : Valuation M Γ) {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) M} (hA : ∀ i j, V (A i j) ≤ 1) (hB : ∀ i j, V (B i j) ≤ 1) (i j) :
    V ((A * B) i j) ≤ 1 := by
  rw [mul_apply]; exact V.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_one' (hA _ _) (hB _ _)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
theorem bad_fin (A : Matrix (Fin N) (Fin N) E) : {w : Pl E | ¬ ∀ i j, w.valuation E (A i j) ≤ 1}.Finite :=
  (Set.finite_iUnion fun i => Set.finite_iUnion fun j => HeightOneSpectrum.Support.finite (𝓞 E) (A i j)).subset
    fun w hw => by simpa [HeightOneSpectrum.Support] using hw
theorem int_near (w : Pl E) {A : Matrix (Fin N) (Fin N) E}
    (h : ∀ i j, ‖A.map (algebraMap E (DefiniteUnitaryGroup.Ew E w)) i j - (1 : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w)) i j‖ < 1) (i j) :
    w.valuation E (A i j) ≤ 1 := by
  have h1 := ((norm_lt_one_iff_valued_lt_one _).1 (h i j)).le
  rw [← DefiniteUnitaryGroup.v_alg, ← sub_add_cancel (algebraMap E (DefiniteUnitaryGroup.Ew E w) (A i j)) ((1 : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w)) i j)]
  refine Valuation.map_add_le _ h1 ?_
  rw [one_apply]; split_ifs <;> simp
theorem root_near (hN : 0 < N) {I : Type} (φ : I → E →+* ℂ) (hs : Function.Surjective fun i => InfinitePlace.mk (φ i))
    {A : Matrix (Fin N) (Fin N) E}
    (h : ∀ i a b, ‖A.map (φ i) a b - (1 : Matrix (Fin N) (Fin N) ℂ) a b‖ < 1 / (2 * N)) (χ : E →+* ℂ) (z : ℂ)
    (hz : (A.charpoly.map χ).IsRoot z) : ‖z - 1‖ < 1 := by
  obtain ⟨i, hi⟩ := hs (InfinitePlace.mk χ)
  have n0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have k : (N : ℝ) * (1 / (2 * N)) < 1 := by field_simp; norm_num
  rw [← charpoly_map] at hz
  refine (eig_near (fun a b => ?_) hz).trans_lt k
  rcases InfinitePlace.mk_eq_iff.1 hi with e | e
  · rw [← e]; exact (h i a b).le
  · have := (h i a b).le
    have o : conj ((1 : Matrix (Fin N) (Fin N) ℂ) a b) = (1 : Matrix (Fin N) (Fin N) ℂ) a b := by
      rw [one_apply]; split_ifs <;> simp
    rw [← Complex.norm_conj, map_sub, o] at this
    rw [← e]
    exact this
variable (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) {g : (Matrix (Fin N) (Fin N) E)ˣ}
  (hg : ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val)
include hg
theorem tgt_fin (hN : 0 < N) {H : Matrix (Fin N) (Fin N) E} (hd : H.det = 1)
    (Lf : ∀ w hw, Loc g (algebraMap E (DefiniteUnitaryGroup.Ew E w)) (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) H) {w0 : Pl E} (h0 : conjPlace E w0 ≠ w0) (w : Pl E)
    {Z : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w)} (hZ : Z.det = 1) :
    ∃ t : Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E w), t.det = 1 ∧
      (∀ hw : conjPlace E w = w, TwistedGramProduct (g.val.map (algebraMap E _)) (g⁻¹.val.map (algebraMap E _)) (H.map (algebraMap E _))
        (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) t t = 1) ∧ (w = w0 → H.map (algebraMap E _) * t = Z) ∧ (w = conjPlace E w0 → t = 1) := by
  by_cases hw : conjPlace E w = w
  · obtain ⟨t, a, b⟩ := tgt ι hg hN (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ hw) (DefiniteUnitaryGroup.localConj_localConj₂ _ hw hw) hd (Lf w hw)
    exact ⟨t, a, fun _ => b, fun e => (h0 (e ▸ hw)).elim,
      fun e => (h0 (e.symm.trans (hw.symm.trans (DefiniteUnitaryGroup.cPl_symm e.symm)))).elim⟩
  by_cases e : w = w0
  · have d : (H.map (algebraMap E (DefiniteUnitaryGroup.Ew E w))).det = 1 := by rw [det_map', hd, map_one]
    exact ⟨(H.map (algebraMap E _))⁻¹ * Z, by rw [det_mul, hZ, det_nonsing_inv, d]; simp, fun h => (hw h).elim,
      fun _ => mul_nonsing_inv_cancel_left _ _ (d ▸ isUnit_one), fun h => (h0 (h.symm.trans e)).elim⟩
  · exact ⟨1, det_one, fun h => (hw h).elim, fun h => (e h).elim, fun _ => rfl⟩
end UnitaryBaseChange.Sf
end
end
section
open scoped NumberField TensorProduct Matrix ComplexConjugate ComplexOrder Topology
open NumberField Matrix Polynomial IsDedekindDomain AutomorphyLiftingStatement UnitaryTraceComparison.LandherrPencil Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange.Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ}
variable (ι : 𝔅 ≃ₐ[E] Matrix (Fin N) (Fin N) E) {g : (Matrix (Fin N) (Fin N) E)ˣ}
  (hg : ∀ X, ι (star (ι.symm X)) = g.val * (X.map (starRingEnd E))ᵀ * g⁻¹.val)
include hg
theorem good (hN : 0 < N) (A : Arc (E := E) 𝔅 N) {h : 𝔅} (hd : (ι h).det = 1)
    (Lf : ∀ w hw, Loc g (algebraMap E (DefiniteUnitaryGroup.Ew E w)) (DefiniteUnitaryGroup.cw (UnitaryLift.cA E) hw) (ι h))
    (Li : ∀ i, Loc g (A.φ i) (starRingEnd ℂ) (ι h)) : ∃ a : 𝔅, (ι a).det = 1 ∧
    (∀ w, conjPlace E w = w → ∀ i j, w.valuation E (ι (star a * h * a) i j) ≤ 1) ∧
    Irreducible (ι (star a * h * a)).charpoly ∧
    ∀ i a' b, ‖(ι (star a * h * a)).map (A.φ i) a' b - (1 : Matrix (Fin N) (Fin N) ℂ) a' b‖ < 1 / (2 * N) := by
  classical
  obtain ⟨w0, h0⟩ := ex_split (E := E)
  have h10 : conjPlace E (conjPlace E w0) = w0 := DefiniteUnitaryGroup.cPl_symm rfl
  choose Z hZ hZ' using irrN (E := E) hN
  choose t t1 t2 t3 t4 using fun w => tgt_fin ι hg hN hd Lf h0 w (hZ w)
  have cφ : ∀ i e, starRingEnd ℂ (A.φ i e) = A.φ i (star e) := fun i e =>
    (IsCMField.complexEmbedding_complexConj E (A.φ i) e).symm
  choose s s1 s2 using fun i => tgt ι hg hN (cφ i) Complex.conj_conj hd (Li i)
  let T : Finset (Pl E) := (((bad_fin g.val).union (bad_fin g⁻¹.val)).union (bad_fin (ι h))).toFinset ∪ {w0, conjPlace E w0}
  have m0 : w0 ∈ T := by simp [T]
  have m1 : conjPlace E w0 ∈ T := by simp [T]
  obtain ⟨z, z1, z2, z3⟩ := ex_z T
  let O : Subring E := ⨅ w : {w // conjPlace E w = w ∧ w ∉ T}, (w.1.valuation E).integer
  have hO : ∀ x, x ∈ O ↔ ∀ w, conjPlace E w = w → w ∉ T → w.valuation E x ≤ 1 := fun x => by
    simp [O, Subring.mem_iInf, Valuation.mem_integer_iff]
  have c1 : ∀ p : T, Continuous fun x : (∀ p : T, Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E p.1)) ×
      (A.I → Matrix (Fin N) (Fin N) ℂ) => x.1 p := fun p => (continuous_apply p).comp continuous_fst
  have c2 : ∀ i, Continuous fun x : (∀ p : T, Matrix (Fin N) (Fin N) (DefiniteUnitaryGroup.Ew E p.1)) ×
      (A.I → Matrix (Fin N) (Fin N) ℂ) => x.2 i := fun p => (continuous_apply p).comp continuous_snd
  have E1 := eventually_all.2 fun p : T => eventually_all.2 fun hw : conjPlace E p.1 = p.1 =>
    ev (continuous_twistedGramProduct _ _ _ (DefiniteUnitaryGroup.continuous_localConj _ hw) (c1 p) (c1 p)) (x := (fun p => t p.1, s)) (t2 p.1 hw) (ev_close 1 one_pos)
  have E2 := ev (continuous_twistedGramProduct (g.val.map (algebraMap E _)) (g⁻¹.val.map (algebraMap E _)) ((ι h).map (algebraMap E _))
    (DefiniteUnitaryGroup.continuous_localConj (UnitaryLift.cA E) h10) (c1 ⟨_, m1⟩) (c1 ⟨_, m0⟩)) (x := (fun p => t p.1, s)) (Z := Z w0) (by
      simp only [TwistedGramProduct, t4 _ rfl]
      rw [Matrix.map_one _ (map_zero _) (map_one _), transpose_one, mul_one, ggi, one_mul, t3 _ rfl]) (hZ' w0)
  have E3 := eventually_all.2 fun i =>
    ev (continuous_twistedGramProduct _ _ _ Complex.continuous_conj (c2 i) (c2 i)) (x := (fun p => t p.1, s)) (s2 i)
      (ev_close 1 (δ := 1 / (2 * N)) (by have : (0 : ℝ) < N := Nat.cast_pos.2 hN; positivity))
  obtain ⟨b, b1, b2, e1, e2, e3⟩ := sl2 O (fun p : T => DefiniteUnitaryGroup.Ew E p.1) (fun p => algebraMap E _) A.φ
    (fun a c ε hε => by
      obtain ⟨α, k1, k2, k3⟩ := sa_add A.φ A.bij.1 z (fun i => z3 _) T z1 z2
        (fun w => if hw : w ∈ T then a ⟨w, hw⟩ else 0) c (half_pos hε)
      refine ⟨α, (hO α).2 k3, fun p => ?_, fun i => (k2 i).trans_lt (half_lt_self hε)⟩
      have := k1 p.1 p.2
      rw [dif_pos p.2] at this
      exact this.trans_lt (half_lt_self hε))
    (fun p => t p.1) (fun p => t1 p.1) s s1 (E1.and (E2.and E3))
  obtain ⟨a, rfl⟩ := ι.surjective b
  refine ⟨a, b1, fun w hw => ?_, ?_, fun i => ?_⟩
  · by_cases hT : w ∈ T
    · refine int_near w ?_
      rw [glob ι hg _ _ _ (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ hw)]
      exact e1 ⟨w, hT⟩ hw
    · have k : ∀ i j, w.valuation E (ι a i j) ≤ 1 := fun i j => (hO _).1 (b2 i j) w hw hT
      have e := hg (ι a)
      rw [AlgEquiv.symm_apply_apply] at e
      simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hT
      rw [map_mul, map_mul, e]
      refine int_mul _ (int_mul _ (int_mul _ (int_mul _ hT.1.1.1 fun i j => ?_) hT.1.1.2) hT.1.2) k
      exact (v_star w _).trans_le (by rw [hw]; exact k j i)
  · refine Monic.irreducible_of_irreducible_map (algebraMap E (DefiniteUnitaryGroup.Ew E w0)) _ (charpoly_monic _) ?_
    rw [← charpoly_map, glob ι hg _ _ _ (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ h10)]
    exact e2
  · rw [glob ι hg _ _ _ (cφ i)]
    exact e3 i
omit hg in
theorem unit_of_det {a : 𝔅} (h : (ι a).det ≠ 0) : IsUnit a := by
  simpa using ((isUnit_iff_isUnit_det _).2 h.isUnit).map ι.symm
omit hg in
theorem undo {h a : 𝔅} (ha : IsUnit a) (H : ∃ y : 𝔅ˣ, star a * h * a = star y.val * y.val) :
    ∃ y : 𝔅ˣ, h = star y.val * y.val := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨y, hy⟩ := H
  refine ⟨y * a⁻¹, ?_⟩
  rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star y.val), ← hy]
  simp only [mul_assoc, Units.mul_inv, mul_one]
  rw [← mul_assoc, ← star_mul, Units.mul_inv, star_one, one_mul]
end UnitaryBaseChange.Sf
namespace UnitaryBaseChange
open Sf in
theorem landM : LandherrMatrixAlgebra := by
  intro E _ _ _ 𝔅 _ _ _ _ _ N A hN hU ⟨ι⟩ h hh ⟨x, hx⟩ hy
  obtain ⟨g, hg⟩ := exists_star_eq_conj_conjTranspose hN ι
  obtain ⟨d, hd⟩ := det_norm ι hg hN hU A h hh x hx hy
  have hh' : star h.val = h.val := congrArg Units.val hh
  have d0 : d ≠ 0 := fun e => by
    have := ((isUnit_iff_isUnit_det _).1 (h.isUnit.map ι)).ne_zero
    exact this (by rw [hd, e, mul_zero])
  obtain ⟨a, ha⟩ := ι.surjective (diagonal (Function.update 1 ⟨0, hN⟩ d⁻¹))
  have da : (ι a).det = d⁻¹ := by rw [ha, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]; simp
  have dm : ∀ a h : 𝔅, (ι (star a * h * a)).det = star (ι a).det * (ι h).det * (ι a).det := fun a h => by
    rw [map_mul, map_mul, det_mul, det_mul, det_star ι hg]
  have sm : ∀ a h : 𝔅, star h = h → star (star a * h * a) = star a * h * a := fun a h e => by
    rw [star_mul, star_mul, star_star, e, mul_assoc]
  have d1 : (ι (star a * h * a)).det = 1 := by
    have : star d ≠ 0 := star_ne_zero.2 d0
    rw [dm, da, hd, star_inv₀]; field_simp
  obtain ⟨b, b1, b2, b3, b4⟩ := good ι hg hN A d1
    (fun w hw => (loc_fin ι hg hx w hw).mul ι hg (DefiniteUnitaryGroup.cw_algebraMap_eq_algebraMap_star _ hw) a)
    (fun i => (loc_inf ι hg hN A i (hy i)).mul ι hg
      (fun e => (IsCMField.complexEmbedding_complexConj E (A.φ i) e).symm) a)
  obtain ⟨y, e⟩ := undo (unit_of_det ι (da ▸ inv_ne_zero d0)) (undo (unit_of_det ι (b1 ▸ one_ne_zero))
    (land_fin hN hU ι (sm _ _ (sm _ _ hh')) (by rw [dm, b1, d1]; simp) b2 b3 (root_near hN A.φ A.bij.2 b4)))
  exact ⟨y, Units.ext e⟩
end UnitaryBaseChange
end
end
