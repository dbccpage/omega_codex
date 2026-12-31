import Gln.AnabelianGeometry.TeichmullerForms.Prym.Embeddings
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Growth
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Tensors

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Edges
open Filter Matrix Family Submodule

variable {l g n r δ d t : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {E : Type} [Finite E]

lemma exists_numberField (R : E → Summand Ω r) : ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧
    ∀ e x y, ((R e).incl * (R e).proj) x y ∈ L :=
  ⟨.adjoin ℚ (Set.range fun w : E × Fin (g + g) × Fin (g + g) => ((R w.1).incl * (R w.1).proj) w.2.1 w.2.2),
    IntermediateField.finiteDimensional_adjoin (Set.forall_mem_range.2 fun w =>
      IsIntegral.sum (s := .univ) _ fun z _ =>
        ((R w.1).isAlgebraic_incl _ z).isIntegral.mul ((R w.1).isAlgebraic_proj z _).isIntegral),
    fun e x y => IntermediateField.subset_adjoin _ _ ⟨(e, x, y), rfl⟩⟩

variable {L : IntermediateField ℚ ℂ}

lemma exists_coefficients (R : Summand Ω r) (h : ∀ x y, (R.incl * R.proj) x y ∈ L) :
    ∃ (U : Finset (Mat (g + g) ℤ)) (w : U → L), (∀ φ : U, IsHom Ω Ω φ.val) ∧
      ∀ x y, (R.incl * R.proj) x y = ∑ φ, (w φ : ℂ) * φ.val x y := by
  obtain ⟨U, hU, z, hz⟩ := (mem_span_image_iff_exists_fun ℂ).1 R.mem_span
  obtain ⟨P, hP⟩ := L.val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  refine ⟨U, fun φ => P (z φ), fun φ => hU φ.2, fun x y => ?_⟩
  have h₁ : (P ((R.incl * R.proj) x y) : ℂ) = (R.incl * R.proj) x y :=
    congrArg Subtype.val (LinearMap.congr_fun hP ⟨_, h x y⟩)
  have h₂ : (R.incl * R.proj) x y = ∑ φ : U, φ.val x y • z φ := by
    simp [← hz, Matrix.sum_apply, mul_comm]
  rw [← h₁, h₂]
  simp only [map_sum, map_zsmul]
  simp [mul_comm]

lemma exists_tensor {I : Type} (source target : Fin δ → I) (R : Fin δ → Summand Ω r)
    (h : ∀ a x y, ((R a).incl * (R a).proj) x y ∈ L) :
    ∃ (B : Type) (_ : Fintype B) (φ : B → Fin δ → Mat (g + g) ℤ) (w : B → L),
      (∀ b a, IsHom Ω Ω (φ b a)) ∧ ∀ (k : Type) [Field k] (c : ℂ ≃+* k) (f : I → Mat (g + g) k) s,
        pureTensor source target (fun a => ((R a).incl * (R a).proj).map c) f s =
          tensor source target (fun b => c (w b)) φ f s := by
  choose U w hU hw using fun a => exists_coefficients (R a) (h a)
  refine ⟨∀ a, U a, inferInstance, fun b a => (b a).val, fun b => ∏ a, w a (b a), fun b a => hU a _,
    fun k _ c f s => ?_⟩
  have (a : Fin δ) :
      ((R a).incl * (R a).proj).map c = ∑ φ, c (w a φ) • φ.val.map (Int.cast : ℤ → k) := by
    ext x y
    rw [map_apply, hw]
    simp [Matrix.sum_apply]
  simp only [pureTensor, tensor, this, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib,
    IntermediateField.coe_prod, map_prod]

variable (L) in
lemma exists_conjugations [FiniteDimensional ℚ L] : ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ ≃+* ℂ),
    ∀ θ : L →ₗ[ℚ] ℚ, ∃ z : ι → ℂ, ∀ x : L, (θ x : ℂ) = ∑ σ, z σ * c σ x := by
  have := Forms.Prym.Embeddings.countable_of_isAlgebraic ℚ L
  choose c hc using fun σ : L →ₐ[ℚ] ℂ =>
    Forms.Prym.Embeddings.exists_conj (algebraMap L ℂ) σ (RingHom.injective _) (RingHom.injective _)
  refine ⟨L →ₐ[ℚ] ℂ, inferInstance, c, fun θ => ?_⟩
  obtain ⟨y, rfl⟩ := ((Algebra.traceForm ℚ L).toDual (traceForm_nondegenerate ℚ L)).surjective θ
  exact ⟨fun σ => σ y, fun x => (trace_eq_sum_embeddings (K := ℚ) ℂ (x := y * x)).trans
    (Finset.sum_congr rfl fun σ _ => (map_mul σ y x).trans (congrArg _ (hc σ x).symm))⟩

lemma exists_growth_of_matrices (X : E → Mat g ℂ)
    (h : ∃ T : Finset ℂ, T.card ≤ t ∧ ∀ e, ∃ z : ℂ, z ≠ 0 ∧ ∀ x y, z * X e x y ∈ algebraicOver T) :
    ∃ C, ∀ (δ : ℕ) (e : Fin δ → E) (z : ℂ), ∃ B : Finset ℂ, B.card ≤ C * (δ + 1) ^ t ∧
      ∀ s : Fin δ → Fin g × Fin g, z * ∏ a, X (e a) (s a).1 (s a).2 ∈ span ℚ (B : Set ℂ) := by
  obtain ⟨T, hT, h⟩ := h
  choose y hy h using h
  obtain ⟨C, hC⟩ := exists_growth (fun w : E × Fin g × Fin g => y w.1 * X w.1 w.2.1 w.2.2) fun w => h ..
  refine ⟨C, fun δ e z => ?_⟩
  obtain ⟨B, hB, h⟩ := hC δ (z / ∏ a, y (e a))
  refine ⟨B, hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right δ.succ_pos hT)), fun s => ?_⟩
  have := h fun a => (e a, s a)
  rwa [Finset.prod_mul_distrib, ← mul_assoc,
    div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hy (e a))] at this

theorem hasRank_pureTensor {M : Monodromy l Ω n} {f : ℕ → Mat (g + g) ℂ} (hM : M.Bounds f d)
    (κ : ℂ ≃+* ℂ_[l]) (R : E → Summand Ω r) (source target : E → Fin (n + 1))
    (h : ∀ c : ℂ ≃+* ℂ, ∃ T : Finset ℂ, T.card ≤ t ∧ ∀ e, ∃ z : ℂ, z ≠ 0 ∧ ∀ x y,
      z * (f (target e) * ((R e).incl * (R e).proj).map c * (f (source e))⁻¹) x y ∈ algebraicOver T)
    (Θ : ℕ) : ∃ C, ∀ (δ : ℕ) (e : Fin δ → E), 0 < δ → HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ (t + d))
      fun s γ => pureTensor (source ∘ e) (target ∘ e)
        (fun a => ((R (e a)).incl * (R (e a)).proj).map κ) (frame γ) s := by
  classical
  obtain ⟨L, _, hL⟩ := exists_numberField R
  obtain ⟨ι, _, c, hc⟩ := exists_conjugations L
  obtain ⟨C, hC⟩ := hasRank_tensor hM Θ
  choose D hD using fun σ => exists_growth_of_matrices _ (h (c σ))
  refine ⟨Module.finrank ℚ L * (C * ∑ σ, D σ), fun δ e hδ => ?_⟩
  obtain ⟨B, _, φ, w, hφ, hw⟩ := exists_tensor (source ∘ e) (target ∘ e) (fun a => R (e a)) fun a => hL _
  have key (θ : L →ₗ[ℚ] ℚ) : HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ d * ∑ σ, D σ * (δ + 1) ^ t)
      fun s γ => tensor (source ∘ e) (target ∘ e) (fun b => (θ (w b) : ℂ_[l])) φ (frame γ) s := by
    obtain ⟨z, hz⟩ := hc θ
    choose T hT hmem using fun σ => hD σ δ e (z σ)
    refine (hC δ _ _ B _ φ (Finset.univ.biUnion T) hδ hφ fun s => ?_).mono
      (Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun σ _ => hT σ)))
    simp only [hz, tensor_sum, ← hw]
    exact sum_mem fun σ hσ => span_mono (Finset.subset_biUnion_of_mem T hσ) (hmem σ s)
  have β := Module.finBasis ℚ L
  have hβ (b) : κ (w b) = ∑ x, κ (β x) * (β.coord x (w b) : ℂ_[l]) := by
    conv_lhs => rw [← β.sum_repr (w b)]
    simp [-Module.Basis.sum_repr, Rat.smul_def, mul_comm]
  convert HasRank.sum (fun x => key (β.coord x)) fun x => κ (β x) using 1
  · rw [Fintype.card_fin, ← Finset.sum_mul]
    ring
  · ext s γ
    simp only [hw, hβ, tensor_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end MainClauses.AnabelianReciprocity.ProP.Count.Edges
