import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Families.LeadingTermDual
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Analyticity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Steps.Part06

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.B (dualNumberMapAlgHom fst_dualNumberMapAlgHom snd_dualNumberMapAlgHom matrixOfDualParts_one_zero exists_linear_trace_snd_lift map_freeAlgebra_lift_matrix momentMapDerivative det_ne_zero_of_scaled_of_map_det_ne_zero le_finrank_ker_momentMapDerivative commutant_scalar_of_constantCoeff constantCoeffAlgHom powerSeriesVariable gc_pick gc_cm gc_minor_of)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n]
section
variable (M : OnePunctureFrame X) [Nonempty n] {i : ℕ} {Y : X.I → Matrix n n ℂ_[p]} (h : M.IsGoodMomentZeroPoint i Y)
include h
theorem leadingTerm_trace_det_ne_zero : ∃ (ξ : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → X.I → Matrix n n ℂ_[p]) (m m' : _ → ℕ) (δ δ' : _ → X.I → GeneratorFreeAlgebra₂ X), (∀ j, IsHomogeneousLeadingTerm₂ (m j) (δ j) ∧ IsHomogeneousLeadingTerm₂ (m' j) (δ' j)) ∧
    (of fun k j => (mu (FreeAlgebra.lift ℚ_[p] (du Y (ξ j)) ∘ δ k ∘ M.e) (FreeAlgebra.lift ℚ_[p] (du Y (ξ j)) ∘ δ' k ∘ M.e)).trace.snd).det ≠ 0 := by
  choose F hF using exists_linear_trace_snd_lift (K := ℚ_[p]) (g := M.C.g) Y
  let Φ : (X.I → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] {x : (ℕ × (X.I → GeneratorFreeAlgebra₂ X)) × ℕ × (X.I → GeneratorFreeAlgebra₂ X) // IsHomogeneousLeadingTerm₂ x.1.1 x.1.2 ∧ IsHomogeneousLeadingTerm₂ x.2.1 x.2.2} → ℂ_[p] := .pi fun x => F (x.1.1.2 ∘ M.e) (x.1.2.2 ∘ M.e)
  let f : Matrix n n ℂ_[p] →ₗ[ℂ_[p]] X.I → Matrix n n ℂ_[p] := .pi fun k => .mulRight _ (Y k) - .mulLeft _ (Y k)
  have a := Φ.finrank_range_add_finrank_ker
  have b := Submodule.finrank_mono (show LinearMap.ker Φ ≤ LinearMap.range f by
    intro ξ e
    obtain ⟨Z, z⟩ := (h.2.2 ξ).1 fun m m' δ δ' u v => (hF _ _ _).trans (congrFun e ⟨((m, δ), m', δ'), u, v⟩)
    exact ⟨Z, funext fun k => (z k).symm⟩)
  rw [Module.finrank_eq_of_rank_eq (gc_cm f fun Z => ⟨fun e => h.2.1 Z fun k => sub_eq_zero.1 (congrFun e k), by
    rintro ⟨s, rfl⟩; funext k; exact sub_eq_zero.2 (scalar_commute s (fun _ => .all _ _) _).eq⟩)] at b
  have c : Module.finrank ℂ_[p] (X.I → Matrix n n ℂ_[p]) = 2 * M.C.g * Fintype.card n ^ 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_matrix, ← Fintype.card_congr M.e]; ring
  have d : 0 < Fintype.card n ^ 2 := Nat.pow_pos Fintype.card_pos
  have e : (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1 * Fintype.card n ^ 2 = 2 * M.C.g * Fintype.card n ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by have := M.C.sf.1; omega)]
  obtain ⟨v, v1, v2⟩ := gc_pick (A := ℂ_[p]) (N := (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) (S := SetLike.coe (LinearMap.range Φ)) (by
    rw [Submodule.span_eq, ← Module.finrank_eq_rank]; exact Nat.cast_le.2 (by omega))
  choose ξ v1 using v1
  obtain ⟨s, t⟩ := gc_minor_of v2
  exact ⟨ξ, _, _, _, _, fun j => (s j).2, by simp only [hF, ← v1] at t ⊢; exact t⟩
theorem exists_det_ne_zero_single_or_lift : ∃ (v : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → M.C.I → Matrix n n ℂ_[p]) (s : _ → M.C.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k, v j = Pi.single k 1) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm₂ m δ ∧ v j = FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e := by
  let S : Set (M.C.I → Matrix n n ℂ_[p]) := {v | (∃ k, v = Pi.single k 1) ∨ ∃ m > i, ∃ δ, IsHomogeneousLeadingTerm₂ m δ ∧ v = FreeAlgebra.lift ℚ_[p] Y ∘ δ ∘ M.e}
  have b := Submodule.finrank_mono (show LinearMap.ker (momentMapDerivative (Y ∘ M.e)) ≤ Submodule.span ℂ_[p] S from fun ξ e => by
    obtain ⟨ξ, rfl⟩ : ∃ η : X.I → _, ξ = η ∘ M.e := ⟨ξ ∘ M.e.symm, by funext k; simp⟩
    refine (Submodule.span_le (p := (Submodule.span ℂ_[p] S).comap (LinearMap.funLeft _ _ M.e))).2 ?_ ((h.2.2 ξ).2 e)
    rintro ζ (z | ⟨m, a, δ, b, rfl⟩)
    · choose s z using z
      change ζ ∘ M.e ∈ Submodule.span ℂ_[p] S
      rw [← Finset.univ_sum_single (ζ ∘ M.e)]
      refine sum_mem fun k _ => ?_
      rw [Function.comp_apply, z, scalar_apply, ← smul_one_eq_diagonal, Pi.single_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl ⟨k, rfl⟩))
    · exact Submodule.subset_span (.inr ⟨m, a, δ, b, rfl⟩))
  have c := le_finrank_ker_momentMapDerivative (Y ∘ M.e)
  have e : (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1 * Fintype.card n ^ 2 = 2 * M.C.g * Fintype.card n ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel (by have := M.C.sf.1; omega)]
  obtain ⟨v, v1, v2⟩ := gc_pick (A := ℂ_[p]) (N := (2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) (S := S) (by rw [← Module.finrank_eq_rank]; exact Nat.cast_le.2 (le_trans (by omega) b))
  let Φ : (M.C.I → Matrix n n ℂ_[p]) →ₗ[ℂ_[p]] M.C.I × n × n → ℂ_[p] := ⟨⟨fun u x => u x.1 x.2.1 x.2.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨s, t⟩ := gc_minor_of (v2.map' Φ (LinearMap.ker_eq_bot.2 fun a b e => funext fun k => Matrix.ext fun l m => congrFun e (k, l, m)))
  exact ⟨v, s, t, v1⟩
end
section
variable {α : X.Q →* Matrix n n (PS p Unit)} (f : IsIntegralFamily₂ α) {y : X.Q → Matrix n n (PS p Unit)} (hy : ∀ q, α q = 1 + powerSeriesVariable p • y q)
include f hy
theorem leadingTerm_dF_eq_trace_snd (M : OnePunctureFrame X) (hc : CornerMatrixIdentities) {D E : X.Q → Matrix n n (PS p Unit)} (hD : IsFamilyDerivation α D) (e : D = powerSeriesVariable p • E) {w w' : WordCombination X} {m m' δ δ'} (h : HasOrderWithLeadingTerm w m δ) (d : IsHomogeneousLeadingTerm₂ m δ) (h' : HasOrderWithLeadingTerm w' m' δ') (d' : IsHomogeneousLeadingTerm₂ m' δ') :
    ∃ u, M.dF α w w' D = powerSeriesVariable p ^ (m + 1) * powerSeriesVariable p ^ (m' + 1) * (1 * u) ∧ constantCoeffAlgHom p u = (mu (FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ ∘ M.e)
      (FreeAlgebra.lift ℚ_[p] (du (fun k => (y (X.z k)).map (constantCoeffAlgHom p)) fun k => (E (X.z k)).map (constantCoeffAlgHom p)) ∘ δ' ∘ M.e)).trace.snd := by
  obtain ⟨U, u1, u2⟩ := leadingTerm_dual_eq_lift f hy hD e h d
  obtain ⟨V, v1, v2⟩ := leadingTerm_dual_eq_lift f hy hD e h' d'
  have un := fun i => ((hc _ n M.C.g).2 (α ∘ M.z) 0 0 fun i => (Group.isUnit _).map α).2.2.2.2.1 i (D ∘ M.z)
  have k := fun x z => (hc _ n M.C.g).2 _ x z un
  refine ⟨(ck (du (α ∘ M.z) (D ∘ M.z)) (U ∘ M.e) (V ∘ M.e)).snd, ?_, ?_⟩
  · rw [OnePunctureFrame.dF, show du (cw (ev w) α ∘ M.z) (cw (ev w) D ∘ M.z) = (TrivSqZeroExt.inl (powerSeriesVariable p ^ (m + 1)) : DualNumber (PS p Unit)) • (U ∘ M.e) from funext fun i => congrFun u1 (M.e i),
      show du (cw (ev w') α ∘ M.z) (cw (ev w') D ∘ M.z) = (TrivSqZeroExt.inl (powerSeriesVariable p ^ (m' + 1)) : DualNumber (PS p Unit)) • (V ∘ M.e) from funext fun i => congrFun v1 (M.e i), (k _ 0).1.map_smul, (k 0 (V ∘ M.e)).2.1.map_smul]
    simp only [smul_eq_mul, TrivSqZeroExt.inl_mul_eq_smul, TrivSqZeroExt.snd_smul]; ring
  · rw [← Function.comp_assoc _ δ, ← Function.comp_assoc _ δ', ← u2, ← v2, ← (hc _ n M.C.g).1, ← snd_dualNumberMapAlgHom]
    refine congrArg TrivSqZeroExt.snd (((k (U ∘ M.e) (V ∘ M.e)).2.2.1 _ (dualNumberMapAlgHom (constantCoeffAlgHom p)).toRingHom).symm.trans ?_)
    congr 1
    funext i
    have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
    rw [Pi.one_apply, ← matrixOfDualParts_one_zero]
    refine Matrix.ext fun k l => TrivSqZeroExt.ext ((fst_dualNumberMapAlgHom _ _).trans ?_) ((snd_dualNumberMapAlgHom _ _).trans ?_)
    · change constantCoeffAlgHom p (α (M.z i) k l) = (1 : Matrix n n ℂ_[p]) k l
      simp [hy, t0, one_apply, apply_ite (constantCoeffAlgHom p)]
    · change constantCoeffAlgHom p (D (M.z i) k l) = 0
      simp [e, t0]
omit hy in
theorem exists_derivation_prescribed_leading_values [Nonempty n] (ξ : X.I → Matrix n n ℂ_[p]) : ∃ E, IsFamilyDerivation α (powerSeriesVariable p • E) ∧ (fun k => (E (X.z k)).map (constantCoeffAlgHom p)) = ξ := by
  obtain ⟨E, ⟨b, c⟩, -⟩ := ((unipotentFunctions_RP_of_AN an_holds₄).2 p X Unit n α f).2.2.2.2.1 fun k => (ξ k).map PowerSeries.C
  refine ⟨E, ⟨fun k l I => ?_, fun u v => by simp only [Pi.smul_apply, b.2, smul_add, smul_mul_assoc, mul_smul_comm]⟩,
    funext fun k => Matrix.ext fun l m => (congrArg (fun x : X.I → Matrix n n (PS p Unit) => constantCoeffAlgHom p (x k l m)) c).trans (PowerSeries.constantCoeff_C _)⟩
  obtain ⟨_, _, _, c⟩ := (evM X Unit n (evS X)).smul_mem (powerSeriesVariable p) ((integralFamily_mem_evM (unipotentFunctions_RP_of_AN an_holds₄) f).2 E b) k l I
  exact c.1
end
theorem oneParameterFamilyStatement_of_goodIffTwoMinors (hc : CornerMatrixIdentities) (gm : GoodIffTwoMinors) : OneParameterFamilyStatement := by
  intro p _ X M n _ _ _ α i f h0 cg
  choose y0 hy0 using fun q k l => (PowerSeries.X_dvd_iff (φ := (α q - 1) k l)).2 (h0 q k l)
  obtain ⟨y, hy⟩ : ∃ y : X.Q → Matrix n n (PS p Unit), ∀ q, α q = 1 + powerSeriesVariable p • y q := ⟨fun q => of (y0 q), fun q => sub_eq_iff_eq_add'.1 (Matrix.ext (hy0 q))⟩
  have t0 : constantCoeffAlgHom p (powerSeriesVariable p) = 0 := PowerSeries.constantCoeff_X
  have t1 : powerSeriesVariable p ≠ 0 := PowerSeries.X_ne_zero
  rw [show (fun k => of fun l m => α (X.z k) l m (.single () 1)) = fun k => (y (X.z k)).map (constantCoeffAlgHom p) from funext fun k => Matrix.ext fun l m => by
    change PowerSeries.coeff 1 (α (X.z k) l m) = PowerSeries.constantCoeff (y (X.z k) l m)
    by_cases a : l = m <;> simp [hy, one_apply, a, PowerSeries.coeff_one, PowerSeries.coeff_succ_X_mul]] at cg
  refine (gm p X Unit n α f M i).2 ⟨fun Z z => commutant_scalar_of_constantCoeff (Y := fun k => y (X.z k)) cg.2.1 Z fun k => smul_right_injective _ t1 ?_, ?_, ?_⟩
  · simpa [hy, mul_add, add_mul] using z (X.z k)
  · obtain ⟨ξ, m, m', δ, δ', a, b⟩ := leadingTerm_trace_det_ne_zero M cg
    choose E e1 e2 using fun j => exists_derivation_prescribed_leading_values f (ξ j)
    choose w hw using fun j => (a j).1.1
    choose w' hw' using fun j => (a j).2.1
    choose U u using fun k j => leadingTerm_dF_eq_trace_snd f hy M hc (e1 j) rfl (hw k) (a k).1 (hw' k) (a k).2
    simp only [e2] at u
    exact ⟨_, w, w', fun j => ⟨e1 j, False.elim⟩, det_ne_zero_of_scaled_of_map_det_ne_zero (constantCoeffAlgHom p).toRingHom (U := of U) (fun k => mul_ne_zero (pow_ne_zero _ t1) (pow_ne_zero _ t1)) (fun _ => one_ne_zero) u b⟩
  · obtain ⟨v, s, a, b⟩ := exists_det_ne_zero_single_or_lift M cg
    have : ∀ j, ∃ (x U : M.C.I → Matrix n n (PS p Unit)) (c : ℕ), (∀ m k l, x m k l = 1 * (powerSeriesVariable p ^ c * U m k l) ∧ constantCoeffAlgHom p (U m k l) = v j m k l) ∧
        ((∃ k, x = Pi.single k (α (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ x = cw (ev w) α ∘ M.z) := fun j => by
      obtain ⟨k, c⟩ | ⟨m, c, δ, ⟨⟨w, d⟩, d'⟩, e⟩ := b j
      · refine ⟨_, Pi.single k (α (M.z k)), 0, fun m r t => ⟨by simp, ?_⟩, .inl ⟨k, rfl⟩⟩
        by_cases e : m = k <;> simp [c, e, hy, t0, one_apply, apply_ite (constantCoeffAlgHom p)]
      · obtain ⟨U, u⟩ := exists_X_pow_mul_leading_constantCoeff α (fun q => ⟨_, hy q⟩) (fun i => hy _) d d' .id (fun _ _ => rfl) (D := α) (fun _ _ _ => rfl) fun k l I => (f k l I).1
        refine ⟨_, U ∘ M.e, m + 1, fun r k l => ⟨(u _ k l).1.trans (one_mul _).symm, (u _ k l).2.trans ?_⟩, .inr ⟨w, Sy_zero_of_lt_degree d d' c, rfl⟩⟩
        rw [e, Function.comp_apply, ← map_freeAlgebra_lift_matrix]; rfl
    choose x U c u1 u2 using this
    exact ⟨x, s, det_ne_zero_of_scaled_of_map_det_ne_zero (constantCoeffAlgHom p).toRingHom (U := of fun k j => U j (s k).1 (s k).2.1 (s k).2.2) (fun _ => one_ne_zero) (fun j => pow_ne_zero (c j) t1) (fun k j => u1 j _ _ _) a, u2⟩
theorem leadingTerm_of_CK_DX_GM_SK1 : CornerMatrixIdentities → ExistsDerivationAtLoop → GoodIffTwoMinors → LeadingTermCalculusVariant → OneParameterFamilyStatement := fun hc _ gm _ => oneParameterFamilyStatement_of_goodIffTwoMinors hc gm
end ProPGrothendieck.SurfaceGroupOuterActions.K
