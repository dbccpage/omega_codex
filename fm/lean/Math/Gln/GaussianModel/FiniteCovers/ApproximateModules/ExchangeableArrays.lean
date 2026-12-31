import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.Vectors
import Gln.GaussianModel.FiniteCovers.ApproximateModules.ExchangeableArrays.InvariantSubspaceLaw

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Set Equiv MeasureTheory Arrays
open scoped BigOperators RealInnerProductSpace

variable {K F : Lin} [Tensor K] [Complete K] [Tensor F] [Complete F]

section
variable {B : Spins} {U : Label K Arr} (u : IsArray B U) (j : SitedFieldEmbedding K F) {X : F.Sub Unit}
include u
omit [Complete K] [Complete F]

theorem IsArray.move_event (π : Perm ℕ) {V} (v : MeasurableSet V) : perm (B.move π) (j (U V)) = j (U (res π ⁻¹' V)) := by
  simpa [v] using congr(j ($(u.image (lifts_move B π)) V))

theorem IsArray.inv_move (π : Perm ℕ) (i : (U.image j.toEmb).Inv X) : (U.image j.toEmb).Inv (perm (B.move π) X) := by
  rw [← Label.inv_image (perm (B.move π⁻¹)), ← Label.image_perm, u.image (lifts_move B _), B.move_inv, perm_inv_perm, Label.image_map]
  exact Label.inv_le_map _ i

theorem IsArray.lintegral_common {r} {W : Label K (Arr × Vec r × Vec r)} (w : Vectors B U W) (i : (W.image j.toEmb).Inv X) (s : Sample) :
    ∫⁻ p, .ofReal (s.common p.1 0 1) ∂part i = .ofReal (𝔼 a, rk (X ⊓ j (U {h | h 0 (front (s a)) ∧ h 1 (front (s a))}))) := by
  have v (b) : MeasurableSet {h : Arr | h 0 b ∧ h 1 b} := measurableSet_setOfPred.2 (by fun_prop)
  have symm : ∀ᵐ h ∂(W.map (·.1)).law, ∀ i k, h i k = h k i :=
    w.array ▸ (ae_map_iff (by fun_prop) (measurableSet_setOfPred.2 (by fun_prop))).2 (u.symm.mono fun _ h _ _ => h ..)
  have e : ∀ᵐ p ∂part i, s.common p.1 0 1 = (∑ a, (Prod.fst ⁻¹' {h : Arr | h 0 (s a) ∧ h 1 (s a)}).indicator 1 p) / s.n := by
    filter_upwards [ae_mono (part_le i) (ae_of_ae_map measurable_fst.aemeasurable symm)] with p h
    rw [Sample.common, Fintype.expect_eq_sum_div_card, Fintype.card_fin]; congr! 2 with a
    cases x : p.1 0 (s a) <;> cases y : p.1 1 (s a) <;> simp [edge, h (s a), x, y]
  have int (a : Fin s.n) : Integrable ((Prod.fst ⁻¹' {h : Arr | h 0 (s a) ∧ h 1 (s a)}).indicator (1 : Arr × Vec r × Vec r → ℝ)) (part i) :=
    (integrable_const (1 : ℝ)).indicator (measurable_fst (v _))
  rw [lintegral_congr_ae (e.mono fun _ => congrArg ENNReal.ofReal), ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_finsetSum _ fun a _ => int a).div_const _), integral_div, integral_finsetSum _ fun a _ => int a,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  · congr! 3 with a
    rw [integral_indicator_one (measurable_fst (v _)), part_real i (measurable_fst (v _)), Label.image_apply,
      ← W.map_apply (m := measurable_fst) (v _), w.array, U.map_apply (v _)]; rfl
  · exact .of_forall fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => indicator_nonneg (by simp) _) (by simp)

end

theorem IsArray.exists_event {B : Spins} {U : Label K (ℕ → ℕ → Bool)} (u : IsArray B U) (cl : Closed K) (j : SitedFieldEmbedding K F) {E N : F.Sub Unit}
    (oE : On (B.sites {0}) E) (oN : On (B.sites {0}) N) (iE : (U.image j.toEmb).Inv E) (iN : (U.image j.toEmb).Inv N) (ne : E ≠ ⊥)
    (near : E ⊓ B.copy 1 E ≤ j (U {h | h 0 1})) (far : N ⊓ B.copy 1 E ⊓ j (U {h | h 0 2 ∧ h 1 2}) = ⊥) {γ : ℝ} (g0 : 0 < γ) :
    ∃ t : Label K Bool, t.In (On (B.sites {0})) ∧ (∀ Y : K.Sub Unit, On (B.sites {0}ᶜ)ᶜ Y → U.Inv Y → t.Inv Y) ∧
      rk (j (t {true}) ⊓ N) < γ * rk (t {true}) := by
  have pos : 0 < rk E := lt_of_le_of_ne (by simp) (.symm (by simpa))
  obtain ⟨δ, d0, small⟩ := exists_pos_mul_lt (mul_pos g0 (pow_pos pos 3)) (γ + 1)
  obtain ⟨P, ker, n, close⟩ := u.exchangeable.exists_kernel d0
  obtain ⟨r, Φ, gr⟩ := ker.exists_frames u.exchangeable u.zeroOne
  obtain ⟨W, w, dot⟩ := u.exists_vectors Φ cl
  let s := (Sample.first n).map (add_left_injective 2)
  have fst : MeasurePreserving Prod.fst W.law U.law := ⟨measurable_fst, (congrArg Label.law w.array).trans (u.exchangeable front_injective).map_eq⟩
  replace close : ∫⁻ p, ‖s.common p.1 0 1 - ⟪p.2.1, p.2.2⟫‖ₑ ∂W.law ≤ .ofReal δ := by
    refine le_of_eq_of_le ?_ (close s n.lt_succ_self)
    rw [← fst.lintegral_comp (by have := ker.measurable; fun_prop)]; refine lintegral_congr_ae ?_
    filter_upwards [dot, fst.quasiMeasurePreserving.ae gr] with p a b; rw [a, b]
  have o₁ := B.on_copy oE 1
  have wE := w.inv j (B.on_compl oE) iE
  have wN := w.inv j (B.on_compl oN) iN
  have w₁ := w.inv j (B.on_compl o₁) (u.inv_move j _ iE)
  let v := (W.image j.toEmb).map (·.2.1)
  have ov : v.In (On (B.sites {0})) := by simpa only [Label.image_map] using w.lies.emb j
  have copy : (W.image j.toEmb).map (·.2.2) = v.image (B.copy 1) := by rw [← Label.image_map, ← w.copy, Label.image_perm, Label.image_map]
  have low {X : F.Sub Unit} (i : (W.image j.toEmb).Inv X) : v.Inv X := Label.inv_le_map _ i
  have prod {X : F.Sub Unit} (o : On (B.sites {0}) X) (i : (W.image j.toEmb).Inv X) :
      ∫⁻ p, .ofReal ⟪p.2.1, p.2.2⟫ ∂part (Class.inf _ i w₁) = ∫⁻ p, .ofReal ⟪p.1, p.2⟫ ∂(part (low i)).prod (part (low wE)) := by
    rw [← map_part (Class.inf _ i w₁) ov (g := (·.2.2)) (n := by fun_prop) (by rw [copy]; exact fun V => B.on_compl (B.on_copy (ov V) 1)) o (B.on_compl o₁)
      (fun _ => part_apply (low i)) (ν := part (low wE)), lintegral_map (by fun_prop) (by fun_prop)]
    intro V m; rw [part_apply _ m, copy, Label.image_apply, ← Hom.map_inf, Emb.rk_eq]
  have m₁ : MeasurableSet {h : Arr | h 0 1} := measurableSet_setOfPred.2 (by fun_prop)
  have m₂ : MeasurableSet {h : Arr | h 0 2 ∧ h 1 2} := measurableSet_setOfPred.2 (by fun_prop)
  replace far (b) : N ⊓ B.copy 1 E ⊓ j (U {h | h 0 (b + 2) ∧ h 1 (b + 2)}) = ⊥ := by
    have := congr(perm (B.move (Equiv.swap 2 (b + 2))) $far)
    rw [Hom.map_inf, u.move_event j _ m₂, B.on_fixed (A := {0, 1}) ((On _).inf (B.on_mono oN) (B.on_mono o₁)) (by simp [swap_apply_def])] at this
    simpa [res, swap_apply_def] using this
  replace near (b i) (l : i < 2) : B.copy i E ⊓ B.copy (b + 2) E ≤ j (U {h | h i (b + 2)}) := by
    have := (perm (B.move (Equiv.swap 0 i * Equiv.swap 1 (b + 2)))).le_iff.2 near
    nth_rw 1 [← B.copy_zero E] at this
    rw [Hom.map_inf, u.move_event j _ m₁, B.move_copy oE, B.move_copy oE] at this
    interval_cases i <;> simpa [res, swap_apply_def] using this
  replace near (b) : rk (E ⊓ B.copy 1 E ⊓ j (U {h | h 0 (b + 2) ∧ h 1 (b + 2)})) ≥ rk E ^ 3 := by
    have m (i) : MeasurableSet {h : Arr | h i (b + 2)} := measurableSet_setOfPred.2 (by fun_prop)
    calc _ ≥ rk (E ⊓ B.copy 1 E ⊓ B.copy (b + 2) E) := by
          rw [ofPred_and, U.inter (m 0) (m 1), Hom.map_inf]; grw [← near b 0 two_pos, ← near b 1 one_lt_two, B.copy_zero]
          exact le_of_eq (congrArg rk (by order))
      _ = _ := by
          rw [(B.indep (A := {0, 1}) ((On _).inf (B.on_mono oE) (B.on_mono o₁)) (B.on_copy oE (b + 2))).rk_inf, (B.indep oE o₁).rk_inf]
          simp [pow_succ]
  by_contra! no
  have le : ENNReal.ofReal γ • part (low wE) ≤ part (low wN) := Measure.le_iff.2 fun V m => by
    classical
    have k : Measurable fun x => decide (x ∈ V) := measurable_to_bool (by simpa [preimage])
    have := no ((W.map (·.2.1)).map _ k) w.lies.map fun Y o i => Label.inv_le_map _ <| Label.inv_le_map _ <|
      (Label.inv_image j.toEmb).1 (w.inv j (by simpa using B.off_mono (B := Ici 2) o) (by simpa))
    rw [Label.map_apply _ (measurableSet_singleton true), show (fun x => decide (x ∈ V)) ⁻¹' {true} = V by ext; simp, ← j.toEmb.rk_eq] at this
    rw [Measure.smul_apply, part_apply _ m, part_apply _ m, smul_eq_mul, ← ENNReal.ofReal_mul g0.le, inf_comm N]
    simp only [v, ← Label.image_map, Label.image_apply]; grw [← this, inf_le_right]
  have a := lintegral_part_le (Class.inf _ wE w₁) (f := (s.common ·.1 0 1)) (g := fun p => ⟪p.2.1, p.2.2⟫) (by fun_prop)
  have b := lintegral_part_le (Class.inf _ wN w₁) (g := (s.common ·.1 0 1)) (f := fun p => ⟪p.2.1, p.2.2⟫) (by fun_prop)
  simp_rw [enorm_sub_rev _ (s.common ..)] at b
  rw [u.lintegral_common j w, Label.law_image] at a b
  simp only [show ∀ a, front (s a) = 3 * a + 2 from fun _ => rfl] at a b
  grw [prod oE wE, close, ← Finset.le_expect Finset.univ_nonempty (a := rk E ^ 3) fun _ _ => near _] at a
  grw [prod oN wN, close, ← Measure.prod_mono le le_rfl, Measure.prod_smul_left, lintegral_smul_measure,
    Finset.expect_eq_zero fun _ _ => (congrArg rk (far _)).trans (by simp), ENNReal.ofReal_zero, zero_add, smul_eq_mul] at b
  refine small.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)
  grw [add_one_mul, ENNReal.ofReal_add (by positivity) d0.le, ENNReal.ofReal_mul g0.le, ENNReal.ofReal_mul g0.le, a, mul_add, b, add_comm]

end FiniteCoverTheory.ApproximateModules
