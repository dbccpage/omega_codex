import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.GenericRegularity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.A (dw dw_generator freeAlgebraDerivation_mul freeAlgebraDerivation_one)
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {F : Type} [Field F] [CharZero F] {k : ℕ} (o : Fin k) {n : Type} [Fintype n] [DecidableEq n]
def scaleAtIndex {B : Type} [SMul F B] (t : F) (y : Fin k → B) (c : Fin k) : B := if c = o then t • y c else y c
omit [CharZero F] in
theorem scaleAtIndex_mem_of_mem {B : Type} [Ring B] [Algebra F B] {y : F → Fin k → B} (c) (h : (y · c) ∈ polynomialFunctionAlgebra₂ B) : (fun t : F => scaleAtIndex o t (y t) c) ∈ polynomialFunctionAlgebra₂ B := by
  unfold scaleAtIndex; split_ifs; exacts [smul_mem_polynomialFunctions h, h]
def innerPlusScalarSubmodule (y : Fin k → Matrix n n F) : Submodule F (Fin k → Matrix n n F) where
  carrier := {x | ∃ Z : Matrix n n F, ∀ c, ∃ s : F, x c = ⁅Z, y c⁆ + s • 1}
  zero_mem' := ⟨0, fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro a b ⟨Z, h⟩ ⟨Z', h'⟩
    refine ⟨Z + Z', fun c => ?_⟩
    obtain ⟨s, h⟩ := h c; obtain ⟨s', h'⟩ := h' c
    exact ⟨s + s', by simp only [Pi.add_apply, h, h', add_lie]; module⟩
  smul_mem' := by
    rintro a b ⟨Z, h⟩
    refine ⟨a • Z, fun c => ?_⟩
    obtain ⟨s, h⟩ := h c
    exact ⟨a * s, by simp only [Pi.smul_apply, h, smul_lie]; module⟩
theorem exists_lie_sub_scaleAtIndex_eq_zero_key [Nonempty n] (hL : LieWordsAgainstMatrix) (hH : BracketSymbolsAreGradients) (hX : ExactnessIsOpenCondition) (i : ℕ) (y : Fin k → Matrix n n F) (hξ : ¬ ∃ s, y o = scalar n s)
    (hs : ∀ A : Matrix n n F, A.trace = 0 → A ∈ LieSubalgebra.lieSpan F _ (insert 1 (Set.range fun a : {c // c ≠ o} => -y a))) : ∃ d : F[X], d ≠ 0 ∧ ∀ τ ≠ 0, d.eval τ ≠ 0 → ∀ ζ : Fin k → Matrix n n F,
    (∀ v w, i < v.length → i < w.length → tupleTraceForm (fun c => ⁅ζ c, scaleAtIndex o τ y c⁆) (FreeAlgebra.lift F (scaleAtIndex o τ y) ∘ sz1 o (v * w)) = 0) → ∃ Z, ∀ c, ⁅ζ c - Z, scaleAtIndex o τ y c⁆ = 0 := by
  have z0 : ∀ {B : Type} [Ring B] [Algebra F B] (y : Fin k → B), FreeAlgebra.lift F (scaleAtIndex o (0 : F) y) (.ι F o) = 0 := fun y => by simp [scaleAtIndex]
  have pl : ∀ {B : Type} [Ring B] [Algebra F B] (y : Fin k → B) a, (fun t : F => FreeAlgebra.lift F (scaleAtIndex o t y) a) ∈ polynomialFunctionAlgebra₂ B := fun y => lift_mem_polynomialFunctionAlgebra fun c => scaleAtIndex_mem_of_mem o c (const_mem_polynomialFunctions _)
  choose g gp hg using fun v c => exists_eq_smul_of_polynomialFunction_zero (scaleAtIndex_mem_of_mem o (y := fun t => FreeAlgebra.lift F (scaleAtIndex o t y) ∘ sz1 o v) c (pl y _)) (by
    by_cases e : c = o
    · simp [scaleAtIndex, e]
    · rw [scaleAtIndex, if_neg e]; exact map_word_eq_zero_of_ne o _ (z0 y) v c e)
  have e1 : ∀ v τ x, τ * tupleTraceForm x (g v · τ) = tupleTraceForm (scaleAtIndex o τ x) (FreeAlgebra.lift F (scaleAtIndex o τ y) ∘ sz1 o v) := fun v τ x => by
    rw [tupleTraceForm_apply, tupleTraceForm_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.mul_smul, ← hg]
    generalize _ ∘ _ = u
    unfold scaleAtIndex; split_ifs <;> simp
  have e2 : ∀ τ (ζ : Fin k → Matrix n n F), (scaleAtIndex o (τ : F) fun c => ⁅ζ c, y c⁆) = fun c => ⁅ζ c, scaleAtIndex o τ y c⁆ := fun τ ζ => by
    funext c; unfold scaleAtIndex; split_ifs <;> simp
  have gq : ∀ v x, ∃ q : F[X], ∀ τ, q.eval τ = tupleTraceForm x (g v · τ) := fun v x => by
    obtain ⟨q, h⟩ := exists_polynomial_eval_eq_linear (sum_mem fun c (_ : c ∈ Finset.univ) => mul_mem (const_mem_polynomialFunctions (x c)) (gp v c)) (traceLinearMap n F F)
    exact ⟨q, by simpa [tupleTraceForm_apply] using h⟩
  refine Exists.imp (fun d ⟨hd, H⟩ => ?_) <| generic_common_zero_mem_submodule hX (innerPlusScalarSubmodule y) (fun τ (t : {v : FreeMagma {c // c ≠ o} // i < v.length} × {v : FreeMagma {c // c ≠ o} // i < v.length}) => tupleTraceForm.flip (g (t.1.1 * t.2.1) · τ))
    (fun t => gq _) (fun τ h t x ⟨Z, hx⟩ => by
      choose s hx using hx
      have : scaleAtIndex o τ x = (fun c => ⁅Z, scaleAtIndex o τ y c⁆) + fun c => scaleAtIndex o τ s c • 1 := by
        funext c; simp only [Pi.add_apply, scaleAtIndex, hx]; split_ifs <;> simp [smul_smul]
      refine (mul_eq_zero.1 ((e1 (t.1.1 * t.2.1) τ x).trans ?_)).resolve_left h
      rw [this, map_add, LinearMap.add_apply, tupleTraceForm_lie_eq_zero (u := _ ∘ _) _ (hH F n k o _ 0 (t.1.1 * t.2.1) t.1.1).1, zero_add, tupleTraceForm_apply]
      refine Finset.sum_eq_zero fun c _ => ?_
      have := trace_word_mul_eq_zero o t.1.1 t.2.1 c (traceLinearMap n F F ∘ₗ (FreeAlgebra.lift F (scaleAtIndex o τ y)).toLinearMap) fun a b => by simpa using trace_mul_comm _ _
      simpa using .inr this) ?_
  · refine ⟨hd, fun τ h h' ζ hζ => ?_⟩
    obtain ⟨Z, hZ⟩ := H τ h' (fun c => ⁅ζ c, y c⁆) fun t => by
      have := hζ _ _ t.1.2 t.2.2
      rw [← e2, ← e1] at this
      exact (mul_eq_zero.1 this).resolve_left h
    refine ⟨Z, fun c => ?_⟩
    obtain ⟨s, hZ⟩ := hZ c
    have := congrArg trace hZ
    simp [Ring.lie_def, trace_mul_comm (y c)] at this
    rw [← congrFun (e2 τ fun c => ζ c - Z) c]
    simp [scaleAtIndex, sub_lie, hZ, this]
  intro x hx
  let u (t : F) := FreeAlgebra.lift F (scaleAtIndex o t (du y x))
  obtain ⟨Z, ⟨s, h1⟩, h2⟩ := hL F n _ (fun a : {c // c ≠ o} => -y a) (fun a => -x a) (y o) (x o) i (fun v => -u 0 (sz1 o v o))
    (fun a => by ext <;> simp [u, sz1, scaleAtIndex, a.2, a.2.symm, du] <;> rfl) (fun v w => by rw [map_word_mul_eq_neg_lie o _ (z0 _) (map_word_eq_zero_of_ne o _ (z0 _) v) (map_word_eq_zero_of_ne o _ (z0 _) w)]; simp [u]) hξ hs fun v w hv hw => by
      have : ∀ c, ∃ r ∈ polynomialFunctionAlgebra₂ (F := F) _, (∀ t, scaleAtIndex o t (du y x) c * ⁅u t (sz1 o v c), u t (sz1 o w c)⁆ = t • r t) ∧ r 0 = if c = o then du y x o * -u 0 (sz1 o (v * w) o) else 0 := fun c => by
        by_cases e : c = o
        · refine ⟨_, mul_mem (const_mem_polynomialFunctions (du y x o)) (sub_mem (mul_mem (pl (du y x) (sz1 o v o)) (pl (du y x) (sz1 o w o))) (mul_mem (pl (du y x) (sz1 o w o)) (pl (du y x) (sz1 o v o)))), fun t => ?_, ?_⟩
          · rw [scaleAtIndex, if_pos e, e, smul_mul_assoc]; rfl
          · rw [if_pos e, map_word_mul_eq_neg_lie o _ (z0 _) (map_word_eq_zero_of_ne o _ (z0 _) v) (map_word_eq_zero_of_ne o _ (z0 _) w), neg_neg]; rfl
        · obtain ⟨r, rp, hr⟩ := exists_eq_smul_of_polynomialFunction_zero (pl (du y x) (sz1 o v c)) (map_word_eq_zero_of_ne o _ (z0 _) v c e)
          refine ⟨_, mul_mem (const_mem_polynomialFunctions (du y x c)) (sub_mem (mul_mem rp (pl (du y x) (sz1 o w c))) (mul_mem (pl (du y x) (sz1 o w c)) rp)), fun t => ?_, ?_⟩
          · rw [scaleAtIndex, if_neg e, hr, smul_lie, mul_smul_comm]; rfl
          · simp [e, map_word_eq_zero_of_ne o _ (z0 _) w c e]
      choose r rp hr r0 using this
      obtain ⟨q, hq⟩ := exists_polynomial_eval_eq_linear (sum_mem fun c (_ : c ∈ Finset.univ) => rp c) (TrivSqZeroExt.sndHom F F ∘ₗ traceLinearMap n F _)
      obtain ⟨q', hq'⟩ := gq (v * w) x
      have : q + q' = 0 := polynomial_eq_zero_of_eval_eq_zero_off_zero fun t h => by
        have e : du (scaleAtIndex o t y) (scaleAtIndex o t x) = scaleAtIndex o t (du y x) := by
          funext c; unfold scaleAtIndex du; split_ifs with e <;> simp only [e, if_true, if_false]; rfl
        have := (hH F n k o (scaleAtIndex o t y) (scaleAtIndex o t x) v w).2
        rw [e, Finset.sum_congr rfl fun c _ => congrArg trace (hr c t)] at this
        refine (mul_eq_zero.1 ?_).resolve_left h
        rw [eval_add, mul_add, hq', e1, hq, add_eq_zero_iff_eq_neg]
        refine .trans ?_ this
        simp [Finset.mul_sum, TrivSqZeroExt.snd_sum]
      have := congrArg (eval 0) this
      rw [eval_add, hq, hq', show tupleTraceForm x _ = 0 from hx (⟨v, hv⟩, ⟨w, hw⟩), Finset.sum_apply, Finset.sum_congr rfl fun c _ => r0 c, Finset.sum_ite_eq', if_pos (Finset.mem_univ _), add_zero] at this
      rw [trace_mul_comm]
      exact this.trans eval_zero
  refine ⟨Z, fun c => ?_⟩
  by_cases e : c = o
  · exact ⟨s, by rw [e, h1, smul_one_eq_diagonal]; rfl⟩
  · obtain ⟨s, h⟩ := h2 ⟨c, e⟩
    exact ⟨-s, by rw [neg_eq_iff_eq_neg.1 h, neg_smul, smul_one_eq_diagonal]; simp [add_comm]⟩
end
theorem goodMovePointExists_of_padicSimpsonCocycles (hL : LieWordsAgainstMatrix) (hH : BracketSymbolsAreGradients) (hX : ExactnessIsOpenCondition) (hC : RegularMatrixCommutant) (hP : ExistsTwoMatrixGenerators) : GoodMovePointExists := by
  intro p _ n _ _ _ k i o hk
  obtain ⟨D0, J0, hD, hs⟩ := hP ℂ_[p] n
  set D := D0.map (Int.castRingHom ℂ_[p])
  set J := J0.map (Int.castRingHom ℂ_[p])
  obtain ⟨a, b, hab⟩ := (Fintype.one_lt_card_iff (α := {c // c ≠ o})).1 (by simp; omega)
  have hm : ∀ t : ℂ_[p], t ≠ 0 → HasIndependentPowers (t • D) := fun t h => by simpa using ((hC _ _ D).1 hD).2.1 0 t h
  obtain ⟨d1, n1, h1⟩ := Ry_add_smul_generic hC hD J
  obtain ⟨d2, n2, h2⟩ := Ry_add_smul_generic hC (hm (k - 1) (sub_ne_zero.2 (by norm_cast; omega))) J
  obtain ⟨ε, e0, he⟩ := exists_natCast_ne_zero_eval_ne_zero (mul_ne_zero n1 n2)
  rw [eval_mul, mul_ne_zero_iff] at he
  obtain ⟨d3, n3, h3⟩ := Ry_add_smul_generic hC (h2 _ he.2) D
  let y : Fin k → _ := fun c => D + if c = a then (ε : ℂ_[p]) • J else 0
  have yo : y o = D := by simp [y, a.2.symm]
  have hs' : ∀ A : Matrix n n ℂ_[p], A.trace = 0 → ∀ S : LieSubalgebra ℂ_[p] (Matrix n n ℂ_[p]), y a ∈ S → y b ∈ S → A ∈ S := fun A h S ha hb => by
    simp only [y, if_true, if_neg (Subtype.coe_ne_coe.2 hab.symm), add_zero] at ha hb
    refine LieSubalgebra.lieSpan_le.2 (Set.pair_subset hb ?_) (hs A h)
    simpa [smul_smul, e0] using S.smul_mem (ε : ℂ_[p])⁻¹ (sub_mem ha hb)
  obtain ⟨d, hd, H⟩ := exists_lie_sub_scaleAtIndex_eq_zero_key o hL hH hX i y (by
    rintro ⟨s, h⟩
    have := Fintype.one_lt_card (α := n)
    refine hD.notMem_span_image (s := {⟨0, by omega⟩}) (x := ⟨1, this⟩) (by simp) ?_
    rw [Set.image_singleton, Submodule.mem_span_singleton]
    exact ⟨s, by simp [← yo, h, smul_one_eq_diagonal]⟩) fun A h => hs' A h _ (neg_mem_iff.1 (LieSubalgebra.subset_lieSpan (.inr ⟨a, rfl⟩))) (neg_mem_iff.1 (LieSubalgebra.subset_lieSpan (.inr ⟨b, rfl⟩)))
  obtain ⟨τ, t0, ht⟩ := exists_natCast_ne_zero_eval_ne_zero (mul_ne_zero n3 hd)
  rw [eval_mul, mul_ne_zero_iff] at ht
  replace H := H τ t0 ht.2
  refine ⟨scaleAtIndex o (τ : ℂ_[p]) y, ⟨fun Z h => ?_, ?_, fun ζ hζ => ⟨fun h => H ζ fun v w hv hw => ?_, mem_of_tupleTraceForm_orthogonal_orthogonal _ _ fun η h => ?_⟩⟩, fun c l m => ?_⟩
  · have : ∀ a : {c // c ≠ o}, ⁅Z, y a⁆ = 0 := fun a => by simpa [scaleAtIndex, a.2, Ring.lie_def, sub_eq_zero] using h a
    obtain ⟨s, h⟩ := (mem_range_scalar_iff_commute_single (M := Z)).2 fun l m h => (sub_eq_zero.1 (hs' (single l m 1) (by simp [h])
      ⟨LinearMap.ker (LieAlgebra.ad ℂ_[p] _ Z), fun {x y} (hx : ⁅Z, x⁆ = 0) (hy : ⁅Z, y⁆ = 0) => show ⁅Z, _⁆ = 0 by rw [leibniz_lie, hx, hy]; simp⟩ (this a) (this b))).symm
    exact ⟨s, h.symm⟩
  · rintro _ (rfl | ⟨c, rfl⟩)
    · have : ∀ c, scaleAtIndex o (τ : ℂ_[p]) y c = y c + if c = o then ((τ : ℂ_[p]) - 1) • D else 0 := fun c => by
        unfold scaleAtIndex; split_ifs with e <;> simp [e, yo, sub_smul]
      refine (congrArg HasIndependentPowers ?_).mpr (h3 _ ht.1)
      simp [this, y, Finset.sum_add_distrib, -nsmul_eq_mul]
      module
    · unfold scaleAtIndex; split_ifs with e
      · rw [e, yo]; exact hm _ t0
      · unfold y; split_ifs; exacts [h1 _ he.1, by rwa [add_zero]]
  · exact neg_eq_zero.1 ((hH _ n k o _ _ v w).2.symm.trans (h v w hv hw _ rfl))
  · generalize scaleAtIndex o (τ : ℂ_[p]) y = Y at *
    obtain ⟨z, rfl⟩ := mem_of_tupleTraceForm_orthogonal_orthogonal (LinearMap.range (.pi fun c => -LieAlgebra.ad ℂ_[p] _ (Y c) ∘ₗ .proj c : (Fin k → _) →ₗ[ℂ_[p]] _)) η fun w hw =>
      h w (Submodule.subset_span (.inl ⟨0, fun c => by
        rw [sub_zero]
        refine congrFun (tupleTraceForm_nondegenerate (u := fun c => ⁅w c, Y c⁆) fun x => ?_) c
        rw [← neg_eq_zero, ← tupleTraceForm_lie_eq_neg]
        exact hw _ ⟨x, funext fun c => lie_skew _ _⟩⟩))
    have e : (LinearMap.pi fun c => -LieAlgebra.ad ℂ_[p] _ (Y c) ∘ₗ .proj c : (Fin k → _) →ₗ[ℂ_[p]] _) z = fun c => ⁅z c, Y c⁆ := funext fun c => lie_skew _ _
    rw [e] at h ⊢
    obtain ⟨Z, hZ⟩ := H z fun v w hv _ => (tupleTraceForm_comm _ _).trans (h _ (Submodule.subset_span (.inr ⟨v * w, hv.trans_le (Nat.le_add_right _ _), rfl⟩)))
    simp only [sub_lie, sub_eq_zero] at hZ
    simp only [hZ, tupleTraceForm_lie_eq_zero Z hζ]
  · refine (congrArg _ ?_).trans_le (IsUltrametricDist.norm_intCast_le_one ℂ_[p] ((if c = o then τ else 1) * (D0 l m + if c = a then ε * J0 l m else 0)))
    unfold scaleAtIndex y; split_ifs <;> simp [D, J, mul_add]
end ProPGrothendieck.SurfaceGroupOuterActions.K
