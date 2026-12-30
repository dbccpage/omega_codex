import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CyclotomicWeights.Statements.ComplexBases
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.FunctionMatrices

noncomputable section
namespace ProPGrothendieck.SO.S
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance] wbR wbU wbA
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {D : Subgroup Z.E} {χ : Z.E →* ℤ_[p]ˣ}
theorem laL_character_of_sw (sw : IsCyclotomicWeightSubgroup D χ) (s : Z.E) : laL p (zC p (χ s)) (lm p (zC p (χ s))) := by
  obtain ⟨l, l', c, c', o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have t := tendsto_aut_pow_apply (fun N o _ => Y.pro ⟨N, o⟩) Y.sf (sw.2.2.2.2.2.1 s).1
  have u := fun y => ((continuous_toAdd.comp c).tendsto y).comp (t y)
  have u' := fun y => ((continuous_toAdd.comp c').tendsto y).comp (t y)
  have : Tendsto (fun k : ℕ => (χ s).1 ^ p ^ k) atTop (𝓝 (om p Y.a Y.b l l')) := (tendsto_finsetSum _ fun j _ => ((u _).mul (u' _)).sub ((u _).mul (u' _))).congr fun k => by
    have := (sw.2.2.2.2.2.1 (s ^ p ^ k)).2.2 l l' c c'
    rw [o, mul_one, map_pow, map_pow, Units.val_pow_eq_pow_val] at this
    exact this
  obtain ⟨A, e⟩ := exists_log_of_tendsto_pow_one (M := ℚ_[p]) (u := (χ s).1) (((continuous_subtype_val.tendsto _).comp (o ▸ this)).congr fun k => PadicInt.coe_pow ..)
  have := isLog_map_of_map_pow (Algebra.linearMap ℚ_[p] ℂ_[p]) (continuous_algebraMap _ _) (map_pow (algebraMap ℚ_[p] ℂ_[p]) _) e
  exact (log_eq_of_isLog this).symm ▸ this
section
variable {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {R : Z.E →* M} {L : Z.E → M} (h : ∀ e, laL p (R e⁻¹) (L e))
include h
theorem left_mul_right_eq_conj (g e) : L e * R g = R g * L (g⁻¹ * e * g) := by
  have := laL_conj₂ (R.toHomUnits g) (h (g⁻¹ * e * g))
  rw [show R.toHomUnits g * R (g⁻¹ * e * g)⁻¹ * (R.toHomUnits g)⁻¹.1 = R e⁻¹ from (Units.mul_inv_eq_iff_eq_mul _).2 (by simp [← map_mul, mul_assoc])] at this
  exact (Units.eq_mul_inv_iff_mul_eq _).1 (tendsto_nhds_unique (h e) this)
theorem exists_left_mul_right_of_normal (nD : D.Normal) (g) (k : D) : ∃ k' : D, L k * R g = R g * L k' :=
  ⟨⟨_, by simpa using nD.conj_mem k k.2 g⁻¹⟩, left_mul_right_eq_conj h g k⟩
end
theorem vu_map_of_sw_so_mo (sw : IsCyclotomicWeightSubgroup D χ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (D.map Z.κ)) (vu : CommutatorFlagStatement) : IsVirtuallyUnipotentOnLayers (D.map Z.κ) := by
  rintro _ ⟨k, m', rfl⟩ U c
  obtain ⟨P, -, g⟩ := (vu p Y Z D χ sw so mo).2.2 U c
  exact ((g 1).2.2.1 _ ⟨k, m', rfl⟩).imp fun t a => ⟨a.1, ((g 1).2.2.2.1 _ a.2).2⟩
variable {n : ℕ} {F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p]} {O : Subgroup Y.Q} {R : Z.E →* Matrix (Fin n) (Fin n) ℂ_[p]} {L : Z.E → Matrix (Fin n) (Fin n) ℂ_[p]}
theorem span_image_le_map_snd_inf_comap_fst (cr : IsOpenCharacteristicSubgroup O) (h : ∀ e, laL p (R e⁻¹) (L e)) (d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs F) (vD : IsVirtuallyUnipotentOnLayers (D.map Z.κ)) :
    Submodule.span ℂ_[p] (L '' ↑D) ≤ ((functionMatrixPairs F).toSubmodule ⊓ (uu O (D.map Z.κ)).comap (.fst _ _ _)).map (.snd _ _ _) := Submodule.span_le.2 (by
    rintro _ ⟨k, m', rfl⟩
    obtain ⟨t, t0, _, r, g, -⟩ := vD _ ⟨k, m', rfl⟩ O cr
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ_[p]).2 t0), Nat.cast_smul_eq_nsmul]
    refine (mem_of_sum_smul_pow_sub_one_mem (isLog_pow (h k) t) _ (fun i => (-1) ^ i / (i + 1)) (by simp) r fun t' =>
      ⟨∑ i ∈ Finset.range (r + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • (((pb (Z.κ k), R k⁻¹) ^ t) ^ t' - 1) ^ (i + 1), ⟨(functionMatrixPairs F).sum_mem fun i _ => (functionMatrixPairs F).smul_mem (pow_mem (sub_mem (pow_mem (pow_mem (d k) t) t') (one_mem _)) _) _,
        Submodule.subset_span ⟨(Z.κ k ^ t) ^ t', pow_mem (pow_mem (Subgroup.mem_map_of_mem _ m') t) t', r + 1, fun l o => ?_, by simp [pb_pow₃]⟩⟩, by simp⟩)
    obtain ⟨y, a⟩ := exists_pow_sub_algebraMap_pow_eq_mul (pb (Z.κ k ^ t)) (1 : ℂ_[p]) t' r
    rw [one_pow, map_one] at a
    rw [pow_succ', pb_pow₃, a, End.mul_apply, End.mul_apply, g l o]
    simp)
theorem exists_weight_zero_one_two_mul_lm (i : Function.Injective F) (w : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l) (sw : IsCyclotomicWeightSubgroup D χ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (D.map Z.κ)) (cr : IsOpenCharacteristicSubgroup O) (h : ∀ e, laL p (R e⁻¹) (L e)) (d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs F)
    (vu : CommutatorFlagStatement) (bw : UnipotentSubgroupWeights) {s} (f : ¬ IsOfFinOrder (χ s)) {N} (u : N ∈ Submodule.span ℂ_[p] (L '' ↑D)) (e : N * L s - L s * N - lm p (zC p (χ s)) • N = 0)
    {v γ β} {j : ℕ} (a : matrixToEndAlgHom _ n ((R s⁻¹ - algebraMap _ _ γ) ^ j) v = 0) (b : laL p γ β) (c : matrixToEndAlgHom _ n N v ≠ 0) : ∃ a ∈ ({0, 1, 2} : Set ℤ), β = a * lm p (zC p (χ s)) := by
  have nD := sw.2.1
  have vD := vu_map_of_sw_so_mo sw so mo vu
  obtain ⟨⟨N', N⟩, ⟨g1, g2⟩, rfl⟩ := span_image_le_map_snd_inf_comap_fst cr h d vD u
  replace g1 : (N', N) ∈ functionMatrixPairs F := g1
  simp only [LinearMap.snd_apply] at e c
  have q := laL_character_of_sw sw s
  obtain ⟨t, e⟩ := exists_mul_pow_eq_smul_of_commutator_log (h s) q e
  have t0 := pow_ne_zero t (Fact.out : p.Prime).ne_zero
  generalize p ^ t = t at e t0
  have z : zC p (χ (s ^ t)) = zC p (χ s) ^ t := by simp
  have ds : (pb (Z.κ (s ^ t)), R s⁻¹ ^ t) ∈ functionMatrixPairs F := by simpa only [← inv_pow, map_pow R] using d (s ^ t)
  obtain ⟨y, k⟩ := exists_pow_sub_algebraMap_pow_eq_mul (R s⁻¹) γ t j
  have nz : N' (F v) ≠ 0 := fun o => c (i ((g1 v).symm.trans (o.trans F.map_zero.symm)))
  have nm : Z.κ (s ^ t) ∈ Subgroup.normalizer ((D.map Z.κ : Subgroup _) : Set _) := Subgroup.le_normalizer_map _ ⟨_, by simp [Subgroup.normalizer_eq_top], rfl⟩
  have eo : EqOnHomology O (N' * pb (Z.κ (s ^ t))) (zC p (χ s) ^ t • (pb (Z.κ (s ^ t)) * N')) := (eo_iff_snd_eq_of_mem_functionMatrixPairs i w (mul_mem g1 ds) ((functionMatrixPairs F).smul_mem (mul_mem ds g1) _)).2 e
  have ge : ((pb (Z.κ (s ^ t)) - γ ^ t • 1) ^ j) (F v) = 0 := by
    have := pow_mem (sub_mem ds ((functionMatrixPairs F).algebraMap_mem (γ ^ t))) j v
    rw [Prod.pow_snd, Prod.snd_sub, Prod.pow_fst, Prod.fst_sub, Prod.algebraMap_apply, k, map_mul, End.mul_apply, a, map_zero, map_zero, Algebra.algebraMap_eq_smul_one] at this
    exact this
  have := (bw p Y _ (D.map Z.κ) _ _ mo mo.1 le_rfl vD (sw.2.2.2.2.2.1 (s ^ t)).2 (fun o => f (IsOfFinOrder.of_pow (by simpa using o) t0))
    nm ((vu p Y Z D χ sw so mo).2.1 (s ^ t)) O cr N' g2 _ eo fun o => nz (o _ ((w _).2 ⟨v, rfl⟩))).2 ⟨1, one_ne_zero, by simp⟩ (F v) (γ ^ t) j ((w _).2 ⟨v, rfl⟩) ge nz
  have g : ∀ a : ℕ, HasRationalWeight (χ (s ^ t)) (γ ^ t) a → β = (a : ℤ) * lm p (zC p (χ s)) := fun a o => by
    have := isLog_pow q t
    rw [← z] at this
    have := log_eq_natCast_mul_log_of_weight (isLog_pow b t) this a o
    simpa [mul_left_comm (a : ℂ_[p]), t0] using this
  exact this.elim (fun o => ⟨_, .inl rfl, g 0 o⟩) fun o => o.elim (fun o => ⟨_, .inr (.inl rfl), g 1 o⟩) fun o => ⟨_, .inr (.inr rfl), g 2 o⟩
theorem bracket_mem_span_image_of_normal (nD : D.Normal) (h : ∀ e, laL p (R e⁻¹) (L e)) (s) : ∀ X ∈ Submodule.span ℂ_[p] (L '' ↑D), X * L s - L s * X ∈ Submodule.span ℂ_[p] (L '' ↑D) :=
  fun _ => commutator_mem_of_laL (h s) (h s⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one]) ((Commute.refl s⁻¹).inv_left.map R) _ fun _ a =>
    (Submodule.span_le (p := Submodule.comap (LinearMap.mulRight _ (R s⁻¹) ∘ₗ LinearMap.mulLeft _ (R s⁻¹⁻¹)) (Submodule.span ℂ_[p] (L '' ↑D)))).2 (by
      rintro _ ⟨e, b, rfl⟩
      exact Submodule.subset_span ⟨_, (by simpa using nD.conj_mem e b s : s⁻¹⁻¹ * e * s⁻¹ ∈ D), show L (s⁻¹⁻¹ * e * s⁻¹) = R s⁻¹⁻¹ * L e * R s⁻¹ by rw [mul_assoc (R _), left_mul_right_eq_conj h, ← mul_assoc (R _), ← map_mul, inv_mul_cancel, map_one, one_mul]⟩) a
theorem wbP_sub_pow_apply_eq_iterate (dL : ∀ e x, F (matrixToEndAlgHom _ n (L e) x) = lg (Z.κ e) (F x)) (s) (β : ℂ_[p]) (x) (t : ℕ) : F (matrixToEndAlgHom _ n ((L s - algebraMap _ _ β) ^ t) x) = (fun f => lg (Z.κ s) f - β • f)^[t] (F x) := by
  induction t with
  | zero => rw [pow_zero, map_one]; rfl
  | succ t a => rw [Function.iterate_succ_apply', ← a, ← dL s, pow_succ', map_mul, End.mul_apply, map_sub, LinearMap.sub_apply, map_sub, AlgHom.commutes, algebraMap_end_apply, map_smul]
theorem twisted_bracket_mem_wbJ_two (i : Function.Injective F) (w : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l) (sw : IsCyclotomicWeightSubgroup D χ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (D.map Z.κ)) (cr : IsOpenCharacteristicSubgroup O) (dL : ∀ e x, F (matrixToEndAlgHom _ n (L e) x) = lg (Z.κ e) (F x)) (vu : CommutatorFlagStatement) (wa : FirstWeightCondition) :
    (∃ r, ∀ j ≥ r, ∀ x, x ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : D => L k) j) ∧ ∀ s, ∀ k : D, L k * L s - L s * L k - lm p (zC p (χ s)) • L k ∈ longWordSpan₂ ℂ_[p] (fun k : D => L k) 2 := by
  set π := matrixToEndAlgHom ℂ_[p] n
  have iπ : ∀ X, (∀ x, F (π X x) = 0) → X = 0 := fun X a => toLinAlgEquiv'.injective (LinearMap.ext fun x => (i ((a x).trans F.map_zero.symm)).trans (by simp))
  let κ : D → (Z.κ '' (D : Set Z.E) : Set (MulAut Y.Q)) := fun k => ⟨Z.κ k, k, k.2, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, Function.RightInverse σ κ := Function.Surjective.hasRightInverse (by rintro ⟨_, k, o, rfl⟩; exact ⟨⟨k, o⟩, rfl⟩)
  have dW : ∀ (u : List D) x, F (π (u.map fun k : D => L k).prod x) = (u.map κ).foldr (lg ·.1) (F x) := fun u x => by
    induction u with
    | nil => simp
    | cons k u a => rw [List.map_cons, List.prod_cons, map_mul, End.mul_apply, dL, a]; rfl
  obtain ⟨r, ju⟩ := (vu p Y Z D χ sw so mo).1 O cr
  refine ⟨⟨r, fun j a x => mem_longWordKernel_iff.2 fun u b => ?_⟩, fun s' k => ?_⟩
  · rw [← List.take_append_drop r u, List.map_append, List.prod_append, iπ _ fun x => (dW _ x).trans (ju _ (by simp; omega) _ ((w _).2 ⟨x, rfl⟩)), zero_mul, map_zero]
    rfl
  obtain ⟨b, b1, b2⟩ := wa p Y Z D χ sw so mo s' O cr _ (κ k).2
  rw [sub_eq_zero.1 (iπ (L k * L s' - L s' * L k - lm p (zC p (χ s')) • L k - b.sum fun u a => a • ((u.map σ).map fun k : D => L k).prod) fun x => by
    simp only [Finsupp.sum, map_sub, map_sum, map_smul, map_mul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, End.mul_apply, dW, dL, List.map_map (g := κ), hσ.comp_eq_id, List.map_id]
    exact sub_eq_zero.2 (sub_eq_of_eq_add' (b2 _ ((w _).2 ⟨x, rfl⟩))))]
  exact Submodule.sum_mem _ fun u a => Submodule.smul_mem _ _ (longWordSpan_anti (by simpa using b1 u a) (prod_mem_longWordSpan_length _))
theorem weights_subset_zero_one_two (i : Function.Injective F) (w : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l) (sw : IsCyclotomicWeightSubgroup D χ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (D.map Z.κ)) (cr : IsOpenCharacteristicSubgroup O) (h : ∀ e, laL p (R e⁻¹) (L e)) (d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs F)
    (dL : ∀ e x, F (matrixToEndAlgHom _ n (L e) x) = lg (Z.κ e) (F x)) (vu : CommutatorFlagStatement) (bw : UnipotentSubgroupWeights) (wa : FirstWeightCondition) {s} (f : ¬ IsOfFinOrder (χ s)) : OnlyWeightsMoveOn (Z.κ '' D) (Z.κ s) (lm p (zC p (χ s))) {0, 1, 2} O := by
  rintro _ ⟨k₀, o₀, rfl⟩ β l ho ⟨t, gw⟩ nz
  classical
  have nD := sw.2.1
  obtain ⟨⟨r, wr⟩, w1⟩ := twisted_bracket_mem_wbJ_two i w sw so mo cr dL vu wa
  set π := matrixToEndAlgHom ℂ_[p] n
  have iπ : ∀ X, (∀ x, F (π X x) = 0) → X = 0 := fun X a => toLinAlgEquiv'.injective (LinearMap.ext fun x => (i ((a x).trans F.map_zero.symm)).trans (by simp))
  let W := longWordKernel π fun k : D => L k
  obtain ⟨x, rfl⟩ := (w l).1 ho
  have ex : ∃ j, x ∈ W (j + 1) := ⟨r, wr _ (by omega) x⟩
  obtain ⟨j, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => nz (by rw [← dL, apply_eq_zero_of_mem_longWordSpan (generator_mem_longWordSpan_one (L := fun k : D => L k) ⟨k₀, o₀⟩) (a ▸ Nat.find_spec ex :), map_zero])
  have x1 : x ∈ W (j + 1 + 1) := (e ▸ Nat.find_spec ex :)
  obtain ⟨k, x2⟩ : ∃ k : D, π (L k) x ∉ W j := not_forall.1 fun a => Nat.find_min ex (e ▸ j.lt_succ_self) (mem_longWordKernel_iff.2 fun u b => by
    obtain ⟨u, k, rfl⟩ := (List.eq_nil_or_concat' u).resolve_left (by rintro rfl; simp at b)
    rw [List.map_append, List.prod_append, map_mul, End.mul_apply]
    exact mem_longWordKernel_iff.1 (by simpa using a k) u (by simpa using b))
  have sR : ∀ g j, R g ∈ wbS π (W j) := fun g j => mem_wbS_longWordKernel (exists_left_mul_right_of_normal h nD g)
  let W' := ⨅ e ∈ D, (W j).comap (π (L e))
  have w' : ∀ v, v ∈ W' ↔ ∀ e ∈ D, π (L e) v ∈ W j := fun v => by simp only [W', Submodule.mem_iInf]; rfl
  have g0 : π ((L s - algebraMap _ _ β) ^ t) x = 0 := i (((wbP_sub_pow_apply_eq_iterate dL s β x t).trans gw).trans F.map_zero.symm)
  obtain ⟨v, v1, v2, γ, t', v3, v4⟩ := exists_generalized_eigenvalue_of_log_weight π (h s) (sR _ _) (W' := W') (fun v a => (w' _).2 fun e b => by
      rw [← End.mul_apply, ← map_mul, left_mul_right_eq_conj h, map_mul]
      exact sR _ _ _ ((w' _).1 a _ (by simpa using nD.conj_mem e b s))) x1 (fun a => x2 ((w' _).1 a k k.2)) (β := β) (t := t) (by rw [g0]; exact W'.zero_mem)
  obtain ⟨e, v2⟩ := not_forall.1 (mt (w' v).2 v2)
  obtain ⟨e1, v2⟩ := not_forall.1 v2
  have q := laL_character_of_sw sw s
  obtain ⟨N, n1, n2, n3⟩ := exists_bracket_eigen_mod_longWordSpan (L := fun k : D => L k) (T := L s) (w1 s) (fun a => not_log_zero_of_not_isOfFinOrder f (by rwa [a] at q)) (Submodule.span ℂ_[p] (L '' ↑D))
    (bracket_mem_span_image_of_normal nD h s) (k := ⟨e, e1⟩) (Submodule.subset_span ⟨e, e1, rfl⟩) r
  exact exists_weight_zero_one_two_mul_lm i w sw so mo cr h d vu bw f n1 (iπ _ fun x => by rw [apply_eq_zero_of_mem_longWordSpan n3 (wr _ (by omega) x), map_zero]) v3 v4 fun z => v2 (mem_longWordKernel_iff.2 fun u b => by
    have := apply_eq_zero_of_mem_longWordSpan (mul_mem_longWordSpan (longWordSpan_anti b (prod_mem_longWordSpan_length u)) n2) v1
    rwa [map_mul, End.mul_apply, map_sub, LinearMap.sub_apply, z, zero_sub, map_neg, neg_eq_zero] at this)
theorem weightsInZeroOneTwo_of (vu : CommutatorFlagStatement) (bw : UnipotentSubgroupWeights) (wa : FirstWeightCondition) : WeightsInZeroOneTwo := by
  rintro p _ Y Z D χ sw so mo s f O cr
  obtain ⟨n, ρ, φ, rp, li, w, d⟩ := k_ho (Z := Z) cr
  have sm : ∀ e, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e => (sw.2.2.2.2.2.1 e).1
  choose! A hA lA _ using fun e (o : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹)) => k_lm rp.1 rp.2.1 o
  replace hA : ∀ e, laL p (ρ e⁻¹) (A e) := fun e => hA e (sm _)
  let B : Matrix (Fin n) (Fin n) ℚ_[p] →ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) ℂ_[p] := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix
  let R := B.toRingHom.toMonoidHom.comp ρ
  have h : ∀ e, laL p (R e⁻¹) (bc (A e)) := fun e => isLog_map_of_map_pow B.toLinearMap B.toLinearMap.continuous_of_finiteDimensional (map_pow B _) (hA e)
  have i : Function.Injective (lgF (C := ℂ_[p]) φ) := (injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_scalarCombination_eq_zero φ li
  have dL : ∀ e x, lgF φ (matrixToEndAlgHom _ n (bc (A e)) x) = lg (Z.κ e) (lgF φ x) := fun e x => lA e (sm _) ▸ (d e x).2 (sm _)
  replace d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs (lgF φ) := fun e x => (d e x).1.symm
  exact weights_subset_zero_one_two i w sw so mo cr h d dL vu bw wa f
end ProPGrothendieck.SO.S
