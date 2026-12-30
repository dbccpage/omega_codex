import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.LocalEmbeddings.RealProjection

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ) {n : ℕ}

theorem i1_fst (t : ℝ) (v : {w : InfinitePlace k // w.IsReal}) : (i1 τ t).1 v = (Pi.single (ww τ) t : _ → ℝ) v := rfl

theorem fac (hb : AdeleComponentProperties k) (b : Ad k) (a : ℝ) (h : grA τ b = 0) : b * i0 τ a = 0 := by
  rw [i0_eq]
  refine hb.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (hb.infiniteEmbeddingComponents _).1, map_zero]
    refine Prod.ext (funext fun v => ?_) (mul_zero _)
    change (pinf b).1 v * (i1 τ a).1 v = 0
    rcases eq_or_ne v (ww τ) with rfl | hv
    · have : (pinf b).1 (ww τ) = 0 := h
      rw [this, zero_mul]
    · rw [i1_fst, Pi.single_eq_of_ne hv, mul_zero]
  · rw [map_mul, (hb.infiniteEmbeddingComponents _).2 v, mul_zero, map_zero]

theorem infinitePart_det₂ (g : G k n) : pinf (GeneralLinearGroup.det g).val = (glInfiniteComponent g).val.det := by
  change pinf (g.val.det) = _
  rw [RingHom.map_det]; rfl

theorem finiteComponent_det (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = (gv v g).val.det := by
  change pv v (g.val.det) = _
  rw [RingHom.map_det]; rfl

theorem norm_i1 (d : ℝ) : mixedEmbedding.norm (1 + i1 τ (d - 1) : EE k) = ‖d‖ := by
  rw [mixedEmbedding.norm_apply, Finset.prod_eq_single (InfinitePlace.mk τ)]
  · have hm : (InfinitePlace.mk τ).mult = 1 := InfinitePlace.mult_isReal (ww τ)
    rw [mixedEmbedding.normAtPlace_apply_of_isReal (IsTotallyReal.isReal _), hm, pow_one]
    change ‖(1 : ℝ) + (i1 τ (d - 1)).1 (ww τ)‖ = _
    rw [i1_fst, Pi.single_eq_same]; congr 1; ring
  · intro w _ hw
    have hr : w.IsReal := IsTotallyReal.isReal _
    have hm : w.mult = 1 := InfinitePlace.mult_isReal ⟨w, hr⟩
    rw [mixedEmbedding.normAtPlace_apply_of_isReal hr, hm, pow_one]
    change ‖(1 : ℝ) + (i1 τ (d - 1)).1 ⟨w, hr⟩‖ = _
    have : (⟨w, hr⟩ : {w : InfinitePlace k // w.IsReal}) ≠ ww τ := fun e => hw (congrArg Subtype.val e)
    rw [i1_fst, Pi.single_eq_of_ne this, add_zero, norm_one]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lnd_emb_eq_log_norm_det (hc : AdelicGLComponentProperties k n) (x : GL (Fin n) ℝ) : lnd (emb (i0 τ) x : G k n) = Real.log ‖x.val.det‖ := by
  rw [emb_i0_eq]
  unfold lnd ln
  rw [infinitePart_det₂, (hc.jE _).1, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, norm_i1, finprod_eq_one_of_forall_eq_one, mul_one]
  intro v
  rw [finiteComponent_det, (hc.jE _).2 v]
  simp

theorem norm_le_ent (A : Matrix (Fin n) (Fin n) (EE k)) {c : ℝ} (c0 : 0 ≤ c)
    (h : ∀ a b, ‖A a b‖ ≤ c) : ‖A‖ ≤ n * c := by
  rw [Matrix.linfty_opNorm_def]
  have h1 : ∀ i, ∑ j, ‖A i j‖₊ ≤ ∑ _j : Fin n, c.toNNReal := fun i =>
    Finset.sum_le_sum fun j _ => by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ c0]; exact h i j
  have h2 := Finset.sup_le (s := Finset.univ) (f := fun i => ∑ j, ‖A i j‖₊) fun i _ => h1 i
  have h3 := NNReal.coe_le_coe.2 h2
  simpa [Real.coe_toNNReal _ c0] using h3

theorem norm_i1_le (t : ℝ) : ‖i1 τ t‖ ≤ ‖t‖ := by
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_, ?_⟩
  · rw [i1_fst]
    rcases eq_or_ne w (ww τ) with rfl | hv
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hv, norm_zero]; exact norm_nonneg _
  · change ‖(0 : {w : InfinitePlace k // w.IsComplex} → ℂ)‖ ≤ _
    rw [norm_zero]; exact norm_nonneg _

theorem one_ent_le (R : Type) [NormedRing R] [NormOneClass R] (a b : Fin n) : ‖(1 : Matrix (Fin n) (Fin n) R) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem ent_le (t : ℝ) (D : ℝ) (hD : 1 ≤ D) (ht : ‖t‖ ≤ D) (a b : Fin n) :
    ‖(1 : Matrix (Fin n) (Fin n) (EE k)) a b + i1 τ (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b)‖ ≤ 3 * D := by
  have h1 := one_ent_le (n := n) (EE k) a b
  have h2 := one_ent_le (n := n) ℝ a b
  have h3 := norm_i1_le τ (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b)
  have h4 := norm_sub_le t ((1 : Matrix (Fin n) (Fin n) ℝ) a b)
  have h5 := norm_add_le ((1 : Matrix (Fin n) (Fin n) (EE k)) a b) (i1 τ (t - (1 : Matrix (Fin n) (Fin n) ℝ) a b))
  linarith

theorem archimedeanSize_embedding_le (x : GL (Fin n) ℝ) (D : ℝ) (hD : 1 ≤ D) (hx : HasEntriesBoundedBy D x) : nm (emb (i1 τ) x : GL (Fin n) (EE k)) ≤ 6 * n * D := by
  have h1 : ‖(emb (i1 τ) x : GL (Fin n) (EE k)).val‖ ≤ n * (3 * D) :=
    norm_le_ent _ (by linarith) fun a b => by rw [emb_apply]; exact ent_le τ _ D hD (hx a b).1 a b
  have h2 : ‖(emb (i1 τ) x : GL (Fin n) (EE k)).inv‖ ≤ n * (3 * D) :=
    norm_le_ent _ (by linarith) fun a b => by rw [emb_inv_apply]; exact ent_le τ _ D hD (hx a b).2 a b
  unfold nm; linarith

theorem cont_i1 : Continuous (i1 τ : ℝ → EE k) := by
  have h1 : Continuous fun x : ℝ => (Pi.single (ww τ) x : {w : InfinitePlace k // w.IsReal} → ℝ) := by
    refine continuous_pi fun v => ?_
    rcases eq_or_ne v (ww τ) with rfl | hv
    · simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne hv]; exact continuous_const
  exact h1.prodMk (continuous_const (y := (0 : {w : InfinitePlace k // w.IsComplex} → ℂ)))

theorem continuous_realPlaceEmbedding : Continuous (emb (i1 τ) : GL (Fin n) ℝ → GL (Fin n) (EE k)) := by
  refine Units.continuous_iff.2 ⟨continuous_matrix fun a b => ?_, continuous_matrix fun a b => ?_⟩
  · change Continuous fun x : GL (Fin n) ℝ => (emb (i1 τ) x).val a b
    simp only [emb_apply]
    exact continuous_const.add ((cont_i1 τ).comp ((Units.continuous_val.matrix_elem a b).sub continuous_const))
  · change Continuous fun x : GL (Fin n) ℝ => (emb (i1 τ) x).inv a b
    simp only [emb_inv_apply]
    exact continuous_const.add ((cont_i1 τ).comp ((Units.continuous_coe_inv.matrix_elem a b).sub continuous_const))

theorem hm (hc : AdelicGLComponentProperties k n) (ht : AdelicHeightRules k n) : IsPolynomialHeightHom (emb (i0 τ) : GL (Fin n) ℝ →* G k n) := by
  refine ⟨?_, 1 + 6 * n, 1, fun x D hD hx => ?_⟩
  · have : (emb (i0 τ) : GL (Fin n) ℝ → G k n) = fun x => jE (emb (i1 τ) x) := funext fun x => emb_i0_eq τ x
    rw [this]
    exact hc.cont.2.1.comp (continuous_realPlaceEmbedding τ)
  · rw [emb_i0_eq, ht.jE, pow_one]
    have := archimedeanSize_embedding_le τ x D hD hx
    nlinarith

end GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
