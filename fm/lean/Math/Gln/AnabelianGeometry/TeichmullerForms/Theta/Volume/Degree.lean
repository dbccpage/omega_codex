import Gln.AnabelianGeometry.TeichmullerForms.Theta.Volume.AreaInequality

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Volume
open KaehlerDifferential Module MeasureTheory Filter Topology Asymptotics Set
open scoped Matrix.Module ENNReal NNReal

theorem ae_eval_ne_zero {n : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P ≠ 0) : ∀ᵐ w, P.eval w ≠ 0 := by
  induction n with
  | zero => exact .of_forall fun w h => hP (MvPolynomial.funext fun v => by rwa [Subsingleton.elim v w])
  | succ n ih =>
    have m := (Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0))
    have : ∀ᵐ z : (Fin n → ℂ) × ℂ ∂volume.prod volume, P.eval (Fin.cons z.2 z.1) ≠ 0 := by
      refine (Measure.ae_prod_iff_ae_ae (isOpen_ne_fun (P.continuous_eval.comp
        (by fun_prop)) continuous_const).measurableSet).2 ?_
      filter_upwards [ih (P := (MvPolynomial.finSuccEquiv ℂ n P).leadingCoeff) (by simpa)] with w hw
      simp only [Function.comp, MvPolynomial.eval_eq_eval_mv_eval']
      refine (Polynomial.finite_setOfPred_isRoot fun h => hw ?_).countable.ae_notMem volume
      rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    simpa using m.quasiMeasurePreserving.ae this

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {t : ℕ}

variable (k t) in
theorem ae_algebraicIndependent [Countable k] : ∀ᵐ w : Fin t → ℂ, AlgebraicIndependent k w := by
  have : Countable (MvPolynomial (Fin t) k) := (MvPolynomial.basisMonomials _ k).repr.injective.countable
  simp only [algebraicIndependent_iff, ae_all_iff]
  intro P
  by_cases h : P = 0
  · simp [h]
  filter_upwards [ae_eval_ne_zero ((map_ne_zero_iff _
    (MvPolynomial.map_injective _ (algebraMap k ℂ).injective)).2 h)] with w hw e
  exact (hw (by rwa [MvPolynomial.eval_map])).elim

theorem exists_extension {R : Type} [CommRing R] [IsDomain R] [Algebra k R] (φ : R →ₐ[k] K) (ρ : R →ₐ[k] ℂ)
    (hφ : Function.Injective φ) (hρ : Function.Injective ρ) (z : Fin t → R)
    (hz : IsTranscendenceBasis k (φ ∘ z)) : ∃ σ : K →ₐ[k] ℂ, ∀ f, σ (φ f) = ρ f := by
  let := φ.toRingHom.toAlgebra
  let := ρ.toRingHom.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := IsScalarTower.of_algHom ρ
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective _ _).2 hφ
  have : FaithfulSMul R ℂ := (faithfulSMul_iff_algebraMap_injective _ _).2 hρ
  have : Algebra.IsAlgebraic R K := hz.isAlgebraic_iff.2 fun i => isAlgebraic_algebraMap (z i)
  exact ⟨(IsAlgClosed.lift : K →ₐ[R] ℂ).restrictScalars k, (IsAlgClosed.lift : K →ₐ[R] ℂ).commutes⟩

theorem exists_volume_ne_zero [Countable k] {z : Fin t → K} (hz : IsTranscendenceBasis k z) (f : K) :
    ∃ m : ℕ, volume ((fun σ : K →ₐ[k] ℂ => σ ∘ z) '' {σ | ‖σ f‖₊ < m}) ≠ 0 := by
  by_contra! h
  obtain ⟨w, hw, hm⟩ := ((ae_algebraicIndependent k t).and
    (ae_all_iff.2 fun m => measure_eq_zero_iff_ae_notMem.1 (h m))).exists
  obtain ⟨σ, hσ⟩ := exists_extension (k := k) (MvPolynomial.aeval z) (MvPolynomial.aeval w) hz.1 hw .X
    (by simpa [Function.comp_def] using hz)
  obtain ⟨m, h⟩ := exists_nat_gt ‖σ f‖₊
  exact hm m ⟨σ, h, funext fun i => by simpa using hσ (.X i)⟩

theorem encard_fibre_le [Algebra.EssFiniteType k K] (E : Type) [Field E] [Algebra k E] [Algebra K E]
    [IsScalarTower k K E] [FiniteDimensional K E] {x : Fin t → K} (hx : IsTranscendenceBasis k x)
    (w : Fin t → ℂ) : {σ : E →ₐ[k] ℂ | σ ∘ algebraMap K E ∘ x = w}.encard ≤
      (finrank (IntermediateField.adjoin k (range x)) K * finrank K E : ℕ) := by
  let F := IntermediateField.adjoin k (range x)
  have := hx.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k F K
  have : FiniteDimensional F K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := FiniteDimensional.trans F K E
  obtain e | ⟨σ₀, h₀⟩ := {σ : E →ₐ[k] ℂ | σ ∘ algebraMap K E ∘ x = w}.eq_empty_or_nonempty
  · simp [e]
  let j := (IsScalarTower.toAlgHom k K E).comp F.val
  let := (σ₀.comp j).toRingHom.toAlgebra
  rw [finrank_mul_finrank]
  refine le_trans ?_ (Nat.cast_le.2 (card_algHom_le_finrank F E ℂ))
  rw [← ENat.card_eq_coe_natCard]
  refine ENat.card_le_card_of_injective (f := fun σ => ⟨σ.1.toRingHom, fun c => ?_⟩)
    fun σ ρ h => Subtype.ext (AlgHom.ext fun f => by exact AlgHom.congr_fun h f)
  refine AlgHom.congr_fun (?_ : σ.1.comp j = σ₀.comp j) c
  refine IntermediateField.adjoin_algHom_ext k ?_
  rintro _ ⟨i, rfl⟩
  exact congrFun (σ.2.trans h₀.symm) i

def boundedRing (l : Ultrafilter (K →ₐ[k] ℂ)) : ValuationSubring K where
  carrier := {f | (fun σ : K →ₐ[k] ℂ => σ f) =O[l] fun _ => (1 : ℂ)}
  mul_mem' hf hg := (IsBigO.mul hf hg).congr (by simp) (by simp)
  one_mem' := .of_bound' (by simp)
  add_mem' hf hg := (IsBigO.add hf hg).congr_left (by simp)
  zero_mem' := .of_bound' (by simp)
  neg_mem' hf := (IsBigO.neg_left hf).congr_left (by simp)
  mem_or_inv_mem' f := (l.em fun σ => ‖σ f‖ ≤ 1).imp (fun h => .of_bound' (by simpa using h))
    fun h => .of_bound' (h.mono fun σ h => by simpa using inv_le_one_of_one_le₀ (not_le.1 h).le)

def IsFirstKind (ω : Fin t → Ω[K⁄k]) : Prop :=
  ∀ O : ValuationSubring K, (∀ c, algebraMap k K c ∈ O) → ∃ (x : Fin t → K) (M : Matrix (Fin t) (Fin t) K),
    IsTranscendenceBasis k x ∧ ω = M • (D k K ∘ x) ∧ (∀ i, x i ∈ O) ∧ M.det ∈ O

theorem IsFirstKind.exists_le_finrank_mul [CharZero k] [Countable k] [Algebra.EssFiniteType k K]
    {ω : Basis (Fin t) K Ω[K⁄k]} (hω : IsFirstKind ω) {J : Type} (E : J → Type) [∀ j, Field (E j)]
    [∀ j, Algebra k (E j)] [∀ j, Algebra K (E j)] [∀ j, IsScalarTower k K (E j)]
    [∀ j, FiniteDimensional K (E j)] (φ : ∀ j, K →ₐ[k] E j) (N : J → Matrix (Fin t) (Fin t) k) (η : J → ℝ≥0)
    (hN : ∀ j, mapForm (φ j) ∘ ω = N j • (mapForm (IsScalarTower.toAlgHom k K (E j)) ∘ ω))
    (hη : ∀ j, ‖algebraMap k ℂ (N j).det‖₊ < η j) : ∃ c > 0, ∀ j, c ≤ finrank K (E j) * η j ^ 2 := by
  obtain ⟨z, -, hz, -⟩ := hω ⊤ fun _ => trivial
  obtain ⟨Z, hZ⟩ := exists_matrix_smul (w := D k K ∘ z) fun _ => ω.mem_span _
  obtain ⟨m, hm⟩ := exists_volume_ne_zero hz Z.det
  let i j := IsScalarTower.toAlgHom k K (E j)
  let B j (S : Set (K →ₐ[k] ℂ)) := (fun σ : E j →ₐ[k] ℂ => σ ∘ φ j ∘ z) ''
    ((·.comp (i j)) ⁻¹' S ∩ {σ | ‖σ (φ j Z.det)‖₊ < m})
  let l : Filter (K →ₐ[k] ℂ) := .comk
    (fun S => ∃ C : ℝ≥0, ∀ j, volume (B j S) ≤ C * (finrank K (E j) * η j ^ 2 : ℝ≥0)) ⟨0, by simp [B]⟩
    (fun S ⟨C, h⟩ T hT => ⟨C, fun j => le_trans (by simp only [B]; gcongr) (h j)⟩)
    fun S ⟨C, h⟩ T ⟨C', h'⟩ => ⟨C + C', fun j => by
      simp only [B, preimage_union, union_inter_distrib_right, image_union, ENNReal.coe_add, add_mul]
      exact (measure_union_le _ _).trans (add_le_add (h j) (h' j))⟩
  obtain ⟨C, hC⟩ : univᶜ ∈ l := mem_iff_ultrafilter.2 fun u hu => by
    obtain ⟨x, M, hx, hM, bx, bM⟩ := hω (boundedRing u) fun c =>
      (isBigO_const_one ℂ (algebraMap k ℂ c) _).congr_left (by simp)
    obtain ⟨R, hR⟩ := ((isBigO_pi (f := fun σ : K →ₐ[k] ℂ => σ ∘ x)).2 bx).prod_left bM |>.bound
    obtain ⟨r, hr⟩ := exists_nat_gt R
    let S := {σ : K →ₐ[k] ℂ | ‖σ ∘ x‖ < r ∧ ‖σ M.det‖ < r}
    have hS : S ∈ u := hR.mono fun σ h => max_lt_iff.1 (h.trans_lt (by simpa))
    refine (u.compl_notMem_iff.2 hS (hu (compl_mem_comk.2 ⟨(m * r) ^ 2 *
      finrank (IntermediateField.adjoin k (range x)) K * (volume (Metric.ball (0 : Fin t → ℂ) r)).toNNReal,
        fun j => ?_⟩))).elim
    have := Algebra.EssFiniteType.comp k K (E j)
    have hA : D k (E j) ∘ φ j ∘ z = ((φ j).mapMatrix Z * (Algebra.ofId k (E j)).mapMatrix (N j) *
        (i j).mapMatrix M) • (D k (E j) ∘ i j ∘ x) := by
      rw [← mapForm_comp_D, ← mapForm_comp_D, hZ, mapForm_matrix_smul, hN, hM, mapForm_matrix_smul,
        mul_smul, mul_smul]
      congr 1
      exact funext fun _ => Finset.sum_congr rfl fun _ _ => (algebraMap_smul (E j) _ _).symm
    refine (measure_mono (image_mono fun σ hσ => ?_)).trans ((volume_image_le hx.algebraMap_comp hA
      (encard_fibre_le (E j) hx) r (m * η j * r)).trans_eq ?_)
    · refine ⟨hσ.1.1, ?_⟩
      simp only [Matrix.det_mul, ← AlgHom.map_det, map_mul, nnnorm_mul, Algebra.ofId_apply, AlgHom.commutes]
      gcongr
      exacts [hσ.2, hη j, hσ.1.2]
    · push_cast
      rw [ENNReal.coe_toNNReal measure_ball_ne_top]
      ring
  obtain ⟨c, c0, hc⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := C) (by simp) hm
  refine ⟨c, c0, fun j => ?_⟩
  have := hc.trans_le <| (measure_mono <| by
    rintro _ ⟨ρ, hρ, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_extension (φ j) ρ (φ j).injective ρ.injective z
      ((hz.1.map' (φ j).injective).isTranscendenceBasis_of_trdeg_le_of_finite
        (hz.algebraMap_comp (A := E j)).cardinalMk_eq_trdeg.ge)
    exact ⟨σ, ⟨by simp, by simpa [hσ] using hρ⟩, funext fun _ => hσ _⟩).trans (hC j)
  rw [mul_comm, ← ENNReal.coe_mul, ← ENNReal.coe_mul, ENNReal.coe_lt_coe] at this
  exact (lt_of_mul_lt_mul_left' this).le

end MainClauses.AnabelianReciprocity.Forms.Theta.Volume
