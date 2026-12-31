import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.StableWordsEven

open Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {L : Type} [Field L] [NumberField L] {G : Type} [Fintype G]
variable {A : Arith} {dg : Degree A} {C η : ℝ}

theorem Small.nonneg (h : Small L η) : 0 ≤ η := by
  obtain ⟨ω, li, hb⟩ := h
  obtain ⟨b⟩ : Nonempty (B L) := card_pos_iff.1 card_B_pos
  have h0 : (ω b : L) ≠ 0 := li.ne_zero b
  have h1 : 0 ≤ Real.log |(Algebra.norm ℚ (ω b : L) : ℝ)| := by
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, Real.log_abs]
    exact Real.log_intCast_nonneg _
  rw [log_norm h0] at h1
  have h2 := Finset.sum_le_card_nsmul Finset.univ (fun σ : L →+* ℂ => Real.log ‖σ (ω b)‖) η fun σ _ =>
    (Real.log_le_iff_le_exp (by simpa using h0)).2 (hb b σ)
  rw [nsmul_eq_mul, Finset.card_univ, card_emb] at h2
  exact nonneg_of_mul_nonneg_right (h1.trans h2) (by exact_mod_cast card_B_pos (L := L))
theorem sq_norm_sum_le {J : Type} [Fintype J] (a z : J → ℂ) (h : ∀ j, ‖a j‖ ≤ Real.exp η) :
    ‖∑ j, z j * a j‖ ^ 2 ≤ Real.exp η ^ 2 * card J * ∑ j, ‖z j‖ ^ 2 := by
  have h1 : ‖∑ j, z j * a j‖ ≤ Real.exp η * ∑ j, ‖z j‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h j) (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
theorem exp_log_card : Real.exp (2 * (η + Real.log (card (B L)))) = card (B L) * (Real.exp η ^ 2 * card (B L)) := by
  rw [two_mul, Real.exp_add, Real.exp_add, Real.exp_log (by exact_mod_cast card_B_pos (L := L))]; ring
theorem mul_length_le_errorTerm (h : 0 ≤ η) (S : A.M.Sub (G × B L)) :
    (η + Real.log (card (B L))) * lg S ≤ er η (card (G × B L)) := by
  have d1 : (1 : ℝ) ≤ card (B L) := by exact_mod_cast card_B_pos (L := L)
  refine (mul_le_mul_of_nonneg_left (length_le_card₃ S) (add_nonneg h (Real.log_nonneg d1))).trans ?_
  rw [add_mul, er, mu, mul_comm (Real.log _)]
  rcases Nat.eq_zero_or_pos (card G) with e | e
  · simp [e]
  have : (card (B L) : ℝ) ≤ card (G × B L) := by
    rw [card_prod]; exact_mod_cast Nat.le_mul_of_pos_left _ e
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) (by linarith))

theorem ext_map_blk (S : A.M.Sub G) (m : Matrix (B L) (B L) ℚ) : (ext L S).map (blk G m) ≤ ext L S := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  refine PP.Sub.mem_pi.2 fun a => ?_
  have e : (fun g => act A.M.W (blk G m) x (g, a)) = ∑ b, m a b • fun g => x (g, b) := by
    funext g
    simp only [act_apply, blk, Fintype.sum_prod_type, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  rw [e]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (PP.Sub.mem_pi.1 hx b)

theorem field_upper (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (K : ChartLaws L) (S : A.M.Sub G)
    (hη : Small L η) (hS : A.Word S) :
    HeightForForm dg (ext L S) (EmbeddingNormSqForm L G) ≤ -(card (B L) * dg.deg S) + 2 * C * er η (card (G × B L)) := by
  have η0 := hη.nonneg
  obtain ⟨ω, li, hb⟩ := hη
  have w : A.Word (ext L S) := Arith.word_pi fun _ => hS
  set u := blk G (colM fun b => (ω b : L)) with hu
  have ui : Function.Injective u.mulVec := blk_inj fun x hx => by
    refine funext (Fintype.linearIndependent_iff.1 li x ((integralBasis L).repr.injective ?_))
    ext a
    simpa [colM, mulVec, dotProduct, mul_comm] using congrFun hx a
  have uz : u = intCastMatrix₂ ℚ (blk G (of fun a b => (RingOfIntegers.basis L).repr (ω b) a)) := by
    rw [cast_blk, hu]
    congr 1
    ext a b
    exact integralBasis_repr_apply L (ω b) a
  have um : (ext L S).map u = ext L S := ValLat.eq_of_le_of_val_le (L := A.M.Sub _) (ext_map_blk S _) (by
    have := length_eq_map_add_ker u (ext L S)
    rw [comap_bot_of_inj F ui, inf_bot_eq, length_bot₂, add_zero] at this
    exact this.le)
  have h1 := H.mono _ _ _ (η + Real.log (card (B L))) w (posDef_pull4 F (K.pos G) ui) euclideanForm_posDef fun x => by
    rw [pull_apply, embeddingForm_eq_sum_normSq, exp_log_card, mul_assoc, ← card_emb, ← nsmul_eq_mul, card_emb, ← card_emb]
    refine Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_
    rw [nsq, euclideanForm_apply, Fintype.sum_prod_type, Finset.mul_sum, card_emb]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [hu, ev_col]
    simpa using sq_norm_sum_le (fun b => σ (ω b)) (fun b => (x (g, b) : ℂ)) fun b => hb b σ
  rw [H.change u _ _ w (K.pos G) ui, um, uz, (T.int _ _ w).1] at h1
  have h2 := (H.plain _ w).2
  have h3 : dg.deg (ext L S) = card (B L) * dg.deg S := by
    rw [ext, T.deg_pi _ fun _ => hS]; simp
  have := (T.int (blk G (of fun a b => (RingOfIntegers.basis L).repr (ω b) a)) _ w).2
  have := mul_length_le_errorTerm η0 (ext L S)
  have := mul_le_mul_of_nonneg_left (mu_le_errorTerm η0 (card (G × B L))) (zero_le_one.trans H.one_le)
  have := mul_le_mul_of_nonneg_right H.one_le (errorTerm_nonneg η0 (card (G × B L)))
  linarith

theorem trace_emb (y : L) : ((Algebra.trace ℚ L y : ℚ) : ℂ) = ∑ σ : L →+* ℂ, σ y := by
  have := trace_eq_sum_embeddings ℂ (K := ℚ) (x := y)
  rw [eq_ratCast] at this
  rw [this]
  exact (Fintype.sum_equiv (RingHom.equivRatAlgHom L ℂ) _ _ fun _ => rfl).symm

theorem field_lower (T : TauLaws dg) (H : HtLaws dg C) (K : ChartLaws L) (S : A.M.Sub (G × B L))
    (hη : Small L η) (hS : A.Word S) : -(5 * C * er η (card (G × B L))) ≤ HeightForForm dg S (EmbeddingNormSqForm L G) := by
  have η0 := hη.nonneg
  obtain ⟨ω, li, hb⟩ := hη
  haveI : Nonempty (B L) := card_pos_iff.1 card_B_pos
  set m : Matrix (B L) (B L) ℚ := of fun a b => Algebra.trace ℚ L ((ω a : L) * integralBasis L b) with hm
  have ui : Function.Injective (blk G m).mulVec := blk_inj fun x hx => by
    refine funext (Fintype.linearIndependent_iff.1 (integralBasis L).linearIndependent x ?_)
    have z : Algebra.traceForm ℚ L (∑ b, x b • integralBasis L b) = 0 :=
      (basisOfLinearIndependentOfCardEqFinrank li card_B).ext fun a => by
        simpa [hm, mulVec, dotProduct, mul_comm, Finset.mul_sum] using congrFun hx a
    exact (traceForm_nondegenerate ℚ L).1 _ fun y => by rw [z]; rfl
  have uz : blk G m = intCastMatrix₂ ℚ (blk G (of fun a b => Algebra.trace ℤ (𝓞 L) (ω a * RingOfIntegers.basis L b))) := by
    rw [cast_blk]
    congr 1
    ext a b
    simp [hm, intCastMatrix₂, Algebra.coe_trace_int, integralBasis_apply]
  have h1 := H.le_Ht (blk G m) S _ hS (posDef_exp (K.pos G) (2 * (η + Real.log (card (B L))))) ui fun x => by
    change _ ≤ Real.exp _ * EmbeddingNormSqForm L G x
    rw [exp_log_card, mul_assoc, ← nsmul_eq_mul, euclideanForm_apply, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_le_card_nsmul _ _ _ fun a _ => ?_
    rw [embeddingForm_eq_sum_normSq]
    simp only [nsq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    have e : (((re (blk G m) *ᵥ x) (g, a) : ℝ) : ℂ) = ∑ σ : L →+* ℂ, ev4 σ x g * σ (ω a) := by
      rw [re_blk, blk_mulVec]
      simp only [re, map_apply, hm, of_apply, ev4, Finset.sum_mul]
      push_cast
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [trace_emb, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => by rw [map_mul]; ring
    have := sq_norm_sum_le (fun σ : L →+* ℂ => σ (ω a)) (fun σ => ev4 σ x g) (hb a)
    rwa [← e, Complex.norm_real, Real.norm_eq_abs, sq_abs, card_emb] at this
  have h2 := dg.nonpos _ (Arith.word_map (blk G m) hS)
  have h3 : 0 ≤ tauQ (blk G m) S := by rw [uz, (T.int _ _ hS).1]; exact (T.int _ _ hS).2
  rw [H.scale _ _ _ hS (K.pos G), ← two_mul] at h1
  have := mul_length_le_errorTerm η0 S
  have := mul_le_mul_of_nonneg_left (mu_le_errorTerm η0 (card (G × B L))) (zero_le_one.trans H.one_le)
  have := mul_le_mul_of_nonneg_left (mu_two_mul (card (G × B L))) (zero_le_one.trans H.one_le)
  have := mul_le_mul_of_nonneg_right H.one_le (errorTerm_nonneg η0 (card (G × B L)))
  linarith

end HeightLimitLattices
