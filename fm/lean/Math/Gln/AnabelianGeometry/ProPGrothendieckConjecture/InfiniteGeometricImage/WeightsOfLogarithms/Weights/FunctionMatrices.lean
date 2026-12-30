import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.InertiaGradedParts

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
attribute [local instance] wbR wbU wbA
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E}
theorem pb_pow₃ (k : MulAut Y.Q) (t : ℕ) : pb (k ^ t) = pb k ^ t := by
  induction t with
  | zero => rfl
  | succ t i => rw [pow_succ' (pb k), ← i, pow_succ]; rfl
theorem laL_unique {a b c : ℂ_[p]} (h : laL p a b) (h' : laL p a c) : b = c := tendsto_nhds_unique h h'
theorem log_eq_natCast_mul_log_of_weight {q : ℤ_[p]ˣ} {γ β e : ℂ_[p]} (h : laL p γ β) (h' : laL p (zC p q) e) (a : ℕ) (w : HasRationalWeight q γ a) : β = a * e := by
  obtain ⟨n, n0, w⟩ := w
  rw [Rat.den_natCast, Rat.num_natCast, ← Nat.cast_mul, zpow_natCast, mul_one] at w
  have := isLog_pow h' (n * a)
  rw [← w] at this
  have := laL_unique (isLog_pow h n) this
  simpa [mul_assoc, n0] using this
theorem not_log_zero_of_not_isOfFinOrder {q : ℤ_[p]ˣ} (f : ¬ IsOfFinOrder q) (a : laL p (zC p q) 0) : False := by
  obtain ⟨i, b⟩ := exists_pow_prime_pow_eq_of_isLog a log_one_eq_zero
  have : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  exact f (isOfFinOrder_iff_pow_eq_one.2 ⟨_, pow_pos (Fact.out : p.Prime).pos i, Units.ext (this (by simpa using b))⟩)
theorem inv_conj_mem_inf_ker {I : Subgroup Z.E} {s e} (o : s ∈ I) (a : e ∈ I ⊓ Z.pr.ker) : s⁻¹⁻¹ * e * s⁻¹ ∈ I ⊓ Z.pr.ker := ⟨I.mul_mem (I.mul_mem (inv_mem (inv_mem o)) a.1) (inv_mem o), by simp [show Z.pr e = 1 from a.2]⟩
section
variable {n : ℕ} (F : (Fin n → ℂ_[p]) →ₗ[ℂ_[p]] Y.Q → ℂ_[p])
def functionMatrixPairs : Subalgebra ℂ_[p] (End ℂ_[p] (Y.Q → ℂ_[p]) × Matrix (Fin n) (Fin n) ℂ_[p]) where
  carrier := {z | ∀ x, z.1 (F x) = F (matrixToEndAlgHom _ n z.2 x)}
  mul_mem' a b x := by rw [Prod.fst_mul, Prod.snd_mul, map_mul, End.mul_apply, b, a]; rfl
  add_mem' a b x := by rw [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, b, a, ← map_add]; rfl
  algebraMap_mem' c x := (F.map_smul c x).symm.trans (congrArg F (LinearMap.congr_fun ((matrixToEndAlgHom _ n).commutes c) x).symm)
variable {F} {O : Subgroup Y.Q} (i : Function.Injective F) (w : ∀ l, IsZeroExtendedHom O l ↔ ∃ x, F x = l)
include i w
theorem eo_iff_snd_eq_of_mem_functionMatrixPairs {a b} (h : a ∈ functionMatrixPairs F) (h' : b ∈ functionMatrixPairs F) : EqOnHomology O a.1 b.1 ↔ a.2 = b.2 :=
  ⟨fun e => toLinAlgEquiv'.injective (LinearMap.ext fun x => i ((h x).symm.trans ((e _ ((w _).2 ⟨x, rfl⟩)).trans (h' x)))), fun e l o => by obtain ⟨x, rfl⟩ := (w l).1 o; rw [h, h', e]⟩
variable (h2 : ∀ e, Z.H2 e) (sw : IsInertiaFamily 𝓦 Θ) (so : IsVirtuallySolubleOnLayers Z.κ.range) (mo : IsInfiniteNodeFree (Z.pr.ker.map Z.κ)) (cr : IsOpenCharacteristicSubgroup O) {R : Z.E →* Matrix (Fin n) (Fin n) ℂ_[p]} {L : Z.E → Matrix (Fin n) (Fin n) ℂ_[p]} (h : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (R e⁻¹) (L e))
  (d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs F) {I} (m : I ∈ 𝓦)
include h2 sw so mo cr h d m
omit i w mo cr h d in
theorem vu_map_inf_ker (vu : InertiaLongWordsVanish) : IsVirtuallyUnipotentOnLayers ((I ⊓ Z.pr.ker).map Z.κ) := by
  rintro _ ⟨k, m', rfl⟩ U c
  obtain ⟨P, -, g⟩ := (vu p Y Z 𝓦 Θ h2 sw so).2 U c
  exact ((g 1).2.2.1 _ ⟨I, m, k, m'.1, m'.2, rfl⟩).imp fun t a => ⟨a.1, ((g 1).2.2.2.1 _ a.2).2⟩
omit i w h2 sw so mo in
theorem span_image_le_map_snd_functionMatrixPairs (vD : IsVirtuallyUnipotentOnLayers ((I ⊓ Z.pr.ker).map Z.κ)) : Submodule.span ℂ_[p] (L '' ↑(I ⊓ Z.pr.ker)) ≤ ((functionMatrixPairs F).toSubmodule ⊓ (uu O ((I ⊓ Z.pr.ker).map Z.κ)).comap (.fst _ _ _)).map (.snd _ _ _) := Submodule.span_le.2 (by
    rintro _ ⟨k, m', rfl⟩
    obtain ⟨t, t0, _, r, g, -⟩ := vD _ ⟨k, m', rfl⟩ O cr
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ_[p]).2 t0), Nat.cast_smul_eq_nsmul]
    refine (mem_of_sum_smul_pow_sub_one_mem (isLog_pow (h I m k m'.1) t) _ (fun i => (-1) ^ i / (i + 1)) (by simp) r fun t' =>
      ⟨∑ i ∈ Finset.range (r + 1), ((-1) ^ i / (i + 1) : ℂ_[p]) • (((pb (Z.κ k), R k⁻¹) ^ t) ^ t' - 1) ^ (i + 1), ⟨(functionMatrixPairs F).sum_mem fun i _ => (functionMatrixPairs F).smul_mem (pow_mem (sub_mem (pow_mem (pow_mem (d k) t) t') (one_mem _)) _) _,
        Submodule.subset_span ⟨(Z.κ k ^ t) ^ t', pow_mem (pow_mem (Subgroup.mem_map_of_mem _ m') t) t', r + 1, fun l o => ?_, by simp [pb_pow₃]⟩⟩, by simp⟩)
    obtain ⟨y, a⟩ := exists_pow_sub_algebraMap_pow_eq_mul (pb (Z.κ k ^ t)) (1 : ℂ_[p]) t' r
    rw [one_pow, map_one] at a
    rw [pow_succ', pb_pow₃, a, End.mul_apply, End.mul_apply, g l o]
    simp)
theorem exists_weight_mem_zero_one_two (vu : InertiaLongWordsVanish) (fl : InertiaFlagsKept) (bw : UnipotentSubgroupWeights) {s} (o : s ∈ I) (f : ¬ IsOfFinOrder (ch s)) {N} (u : N ∈ Submodule.span ℂ_[p] (L '' ↑(I ⊓ Z.pr.ker))) (e : N * L s - L s * N - lm p (zC p (ch s)) • N = 0)
    {v γ β} {j : ℕ} (a : matrixToEndAlgHom _ n ((R s⁻¹ - algebraMap _ _ γ) ^ j) v = 0) (b : laL p γ β) (c : matrixToEndAlgHom _ n N v ≠ 0) : ∃ a ∈ ({0, 1, 2} : Set ℤ), β = a * lm p (zC p (ch s)) := by
  have ju := (vu p Y Z 𝓦 Θ h2 sw so).1
  obtain ⟨i1, i2, -, i3, -⟩ := sw.2.2.1 I m
  let D := (I ⊓ Z.pr.ker).map Z.κ
  have vD := vu_map_inf_ker h2 sw so m vu
  obtain ⟨⟨N', N⟩, ⟨g1, g2⟩, rfl⟩ := span_image_le_map_snd_functionMatrixPairs cr h d m vD u
  replace g1 : (N', N) ∈ functionMatrixPairs F := g1
  simp only [LinearMap.snd_apply] at e c
  have q := laL_zC_ch h2 (i3 s o).1
  obtain ⟨t, e⟩ := exists_mul_pow_eq_smul_of_commutator_log (h I m s o) q e
  have t0 := pow_ne_zero t (Fact.out : p.Prime).ne_zero
  generalize p ^ t = t at e t0
  have z : zC p (ch (s ^ t)) = zC p (ch s) ^ t := by simp [ch]
  have ds : (pb (Z.κ (s ^ t)), R s⁻¹ ^ t) ∈ functionMatrixPairs F := by simpa only [← inv_pow, map_pow R] using d (s ^ t)
  have : CompactSpace ↥(I ⊓ Z.pr.ker) := isCompact_iff_compactSpace.1 (i1.inter (isClosed_singleton.preimage Z.con.2.2)).isCompact
  obtain ⟨y, k⟩ := exists_pow_sub_algebraMap_pow_eq_mul (R s⁻¹) γ t j
  have nz : N' (F v) ≠ 0 := fun o => c (i ((g1 v).symm.trans (o.trans F.map_zero.symm)))
  have cp : IsCompactOverInner D := ⟨by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨i2 ⟨x, rfl⟩, (Z.inn 1 x).2⟩, k_j Z x⟩, ↥(I ⊓ Z.pr.ker), _, _, inferInstance, inferInstance, Z.κ.comp (Subgroup.subtype _),
    (k_con Z).comp (continuous_subtype_val.prodMap continuous_id), by rw [MonoidHom.range_comp, Subgroup.range_subtype]⟩
  have nm : Z.κ (s ^ t) ∈ Subgroup.normalizer (D : Set _) := Subgroup.le_normalizer_map _ ⟨_, Subgroup.inf_normalizer_le_normalizer_inf ⟨Subgroup.le_normalizer (pow_mem o t), by simp [Subgroup.normalizer_eq_top]⟩, rfl⟩
  have eo : EqOnHomology O (N' * pb (Z.κ (s ^ t))) (zC p (ch s) ^ t • (pb (Z.κ (s ^ t)) * N')) := (eo_iff_snd_eq_of_mem_functionMatrixPairs i w (mul_mem g1 ds) ((functionMatrixPairs F).smul_mem (mul_mem ds g1) _)).2 e
  have ge : ((pb (Z.κ (s ^ t)) - γ ^ t • 1) ^ j) (F v) = 0 := by
    have := pow_mem (sub_mem ds ((functionMatrixPairs F).algebraMap_mem (γ ^ t))) j v
    rw [Prod.pow_snd, Prod.snd_sub, Prod.pow_fst, Prod.fst_sub, Prod.algebraMap_apply, k, map_mul, End.mul_apply, a, map_zero, map_zero, Algebra.algebraMap_eq_smul_one] at this
    exact this
  have := (bw p Y _ D _ _ mo cp (Subgroup.map_mono inf_le_right) vD (hm_kappa_ch_of_h2 (h2 (s ^ t))) (fun o => f (IsOfFinOrder.of_pow (by simpa [ch] using o) t0))
    nm (fl p Y Z 𝓦 Θ h2 sw ju I m _ (pow_mem o t)) O cr N' g2 _ eo fun o => nz (o _ ((w _).2 ⟨v, rfl⟩))).2 ⟨1, one_ne_zero, by simp [z]⟩ (F v) (γ ^ t) j ((w _).2 ⟨v, rfl⟩) ge nz
  have g : ∀ a : ℕ, HasRationalWeight (ch (s ^ t)) (γ ^ t) a → β = (a : ℤ) * lm p (zC p (ch s)) := fun a o => by
    have := isLog_pow q t
    rw [← z] at this
    have := log_eq_natCast_mul_log_of_weight (isLog_pow b t) this a o
    simpa [mul_left_comm (a : ℂ_[p]), t0] using this
  exact this.elim (fun o => ⟨_, .inl rfl, g 0 o⟩) fun o => o.elim (fun o => ⟨_, .inr (.inl rfl), g 1 o⟩) fun o => ⟨_, .inr (.inr rfl), g 2 o⟩
omit i w h2 so mo cr d in
theorem commutator_mem_span_log_geometric_inertia {s} (o : s ∈ I) : ∀ X ∈ Submodule.span ℂ_[p] (L '' ↑(I ⊓ Z.pr.ker)), X * L s - L s * X ∈ Submodule.span ℂ_[p] (L '' ↑(I ⊓ Z.pr.ker)) :=
  fun _ => commutator_mem_of_laL (h _ m _ o) (h _ m _ (inv_mem o)) (by rw [← map_mul, inv_mul_cancel, map_one]) ((Commute.refl s⁻¹).inv_left.map R) _ fun _ a =>
    (Submodule.span_le (p := Submodule.comap (LinearMap.mulRight _ (R s⁻¹) ∘ₗ LinearMap.mulLeft _ (R s⁻¹⁻¹)) (Submodule.span ℂ_[p] (L '' ↑(I ⊓ Z.pr.ker))))).2 (by
      rintro _ ⟨e, b, rfl⟩
      exact Submodule.subset_span ⟨_, inv_conj_mem_inf_ker o b, show L (s⁻¹⁻¹ * e * s⁻¹) = R s⁻¹⁻¹ * L e * R s⁻¹ by rw [mul_assoc (R _), log_mul_rep_eq_rep_mul_log_conj sw h _ m b.1, ← mul_assoc (R _), ← map_mul, inv_mul_cancel, map_one, one_mul]⟩) a
variable (dL : ∀ I ∈ 𝓦, ∀ e ∈ I, ∀ x, F (matrixToEndAlgHom _ n (L e) x) = lg (Z.κ e) (F x))
include dL
omit i w h2 sw so mo cr h d in
theorem apply_sub_algebraMap_pow_eq_iterate_lg {s} (o : s ∈ I) (β : ℂ_[p]) (x) (t : ℕ) : F (matrixToEndAlgHom _ n ((L s - algebraMap _ _ β) ^ t) x) = (fun f => lg (Z.κ s) f - β • f)^[t] (F x) := by
  induction t with
  | zero => rw [pow_zero, map_one]; rfl
  | succ t a => rw [Function.iterate_succ_apply', ← a, ← dL I m s o, pow_succ', map_mul, End.mul_apply, map_sub, LinearMap.sub_apply, map_sub, AlgHom.commutes, algebraMap_end_apply, map_smul]
omit h d m in
theorem bracket_sub_smul_mem_longWordSpan_two (vu : InertiaLongWordsVanish) (wa : InertiaLogWeight) : (∃ r, ∀ j ≥ r, ∀ x, x ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => L k) j) ∧ ∀ I ∈ 𝓦, ∀ s ∈ I, ∀ k : kernelElementInFamily 𝓦, L k * L s - L s * L k - lm p (zC p (ch s)) • L k ∈ longWordSpan₂ ℂ_[p] (fun k : kernelElementInFamily 𝓦 => L k) 2 := by
  set π := matrixToEndAlgHom ℂ_[p] n
  have iπ : ∀ X, (∀ x, F (π X x) = 0) → X = 0 := fun X a => toLinAlgEquiv'.injective (LinearMap.ext fun x => (i ((a x).trans F.map_zero.symm)).trans (by simp))
  let κ : kernelElementInFamily 𝓦 → GeometricInertiaUnion 𝓦 := fun k => ⟨Z.κ k, k.2.2.imp fun I a => ⟨a.1, k, a.2, k.2.1, rfl⟩⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, Function.RightInverse σ κ := Function.Surjective.hasRightInverse (by rintro ⟨_, I, m, k, o, a, rfl⟩; exact ⟨⟨k, a, I, m, o⟩, rfl⟩)
  have dW : ∀ (u : List (kernelElementInFamily 𝓦)) x, F (π (u.map fun k : kernelElementInFamily 𝓦 => L k).prod x) = (u.map κ).foldr (lg ·.1) (F x) := fun u x => by
    induction u with
    | nil => simp
    | cons k u a => obtain ⟨I, m, o⟩ := k.2.2; rw [List.map_cons, List.prod_cons, map_mul, End.mul_apply, dL I m _ o, a]; rfl
  obtain ⟨r, ju⟩ := (vu p Y Z 𝓦 Θ h2 sw so).1 O cr
  refine ⟨⟨r, fun j a x => mem_longWordKernel_iff.2 fun u b => ?_⟩, fun I' m' s' s1 k => ?_⟩
  · rw [← List.take_append_drop r u, List.map_append, List.prod_append, iπ _ fun x => (dW _ x).trans (ju _ (by simp; omega) _ ((w _).2 ⟨x, rfl⟩)), zero_mul, map_zero]
    rfl
  obtain ⟨b, b1, b2⟩ := wa p Y Z 𝓦 Θ h2 sw so mo I' m' s' s1 O cr _ (κ k).2
  obtain ⟨I, m, o⟩ := k.2.2
  rw [sub_eq_zero.1 (iπ (L k * L s' - L s' * L k - lm p (zC p (ch s')) • L k - b.sum fun u a => a • ((u.map σ).map fun k : kernelElementInFamily 𝓦 => L k).prod) fun x => by
    simp only [Finsupp.sum, map_sub, map_sum, map_smul, map_mul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, End.mul_apply, dW, dL I m _ o, dL _ m' _ s1, List.map_map (g := κ), hσ.comp_eq_id, List.map_id]
    exact sub_eq_zero.2 (sub_eq_of_eq_add' (b2 _ ((w _).2 ⟨x, rfl⟩))))]
  exact Submodule.sum_mem _ fun u a => Submodule.smul_mem _ _ (longWordSpan_anti (by simpa using b1 u a) (prod_mem_longWordSpan_length _))
theorem onlyWeightsMoveOn_zero_one_two (vu : InertiaLongWordsVanish) (fl : InertiaFlagsKept) (bw : UnipotentSubgroupWeights) (wa : InertiaLogWeight) {s} (o : s ∈ I) (f : ¬ IsOfFinOrder (ch s)) (gr : ∀ i, ∀ I' ∈ 𝓦, ∃ s' ∈ I', ∃ t ≠ 0, Z.pr s' = Z.pr s ^ (t : ℕ) ∧
    ∀ v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => L k) (i + 1), matrixToEndAlgHom _ n (L s' - t • L s) v ∈ longWordKernel (matrixToEndAlgHom _ n) (fun k : kernelElementInFamily 𝓦 => L k) i) : OnlyWeightsMoveOn (GeometricInertiaUnion 𝓦) (Z.κ s) (lm p (zC p (ch s))) {0, 1, 2} O := by
  rintro _ ⟨I₀, m₀, k₀, o₀, p₀, rfl⟩ β l ho ⟨t, gw⟩ nz
  classical
  have sm : ∀ I ∈ 𝓦, ∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun I m e o => ((sw.2.2.1 I m).2.2.2.1 e o).1
  obtain ⟨⟨r, wr⟩, w1⟩ := bracket_sub_smul_mem_longWordSpan_two i w h2 sw so mo cr dL vu wa
  set π := matrixToEndAlgHom ℂ_[p] n
  have iπ : ∀ X, (∀ x, F (π X x) = 0) → X = 0 := fun X a => toLinAlgEquiv'.injective (LinearMap.ext fun x => (i ((a x).trans F.map_zero.symm)).trans (by simp))
  let W := longWordKernel π fun k : kernelElementInFamily 𝓦 => L k
  obtain ⟨x, rfl⟩ := (w l).1 ho
  have ex : ∃ j, x ∈ W (j + 1) := ⟨r, wr _ (by omega) x⟩
  obtain ⟨j, e⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find ex) fun a => nz (by rw [← dL I₀ m₀ _ o₀, apply_eq_zero_of_mem_longWordSpan (generator_mem_longWordSpan_one (L := fun k : kernelElementInFamily 𝓦 => L k) ⟨k₀, p₀, I₀, m₀, o₀⟩) (a ▸ Nat.find_spec ex :), map_zero])
  have x1 : x ∈ W (j + 1 + 1) := (e ▸ Nat.find_spec ex :)
  obtain ⟨k, x2⟩ : ∃ k : kernelElementInFamily 𝓦, π (L k) x ∉ W j := not_forall.1 fun a => Nat.find_min ex (e ▸ j.lt_succ_self) (mem_longWordKernel_iff.2 fun u b => by
    obtain ⟨u, k, rfl⟩ := (List.eq_nil_or_concat' u).resolve_left (by rintro rfl; simp at b)
    rw [List.map_append, List.prod_append, map_mul, End.mul_apply]
    exact mem_longWordKernel_iff.1 (by simpa using a k) u (by simpa using b))
  obtain ⟨I', m', o'⟩ := k.2.2
  obtain ⟨s', s1, c, c0, s2, gr⟩ := gr (j + 1) I' m'
  have sR : ∀ g j, R g ∈ wbS π (W j) := fun g j => mem_wbS_longWordKernel (exists_log_mul_rep_eq_rep_mul_log sw h g)
  have sL : ∀ I ∈ 𝓦, ∀ e ∈ I, ∀ j, L e ∈ wbS π (W j) := fun I m e o j => mem_subalgebra_of_laL (h I m e o) _ (sR _ j)
  let W' := ⨅ e ∈ I' ⊓ Z.pr.ker, (W j).comap (π (L e))
  have w' : ∀ v, v ∈ W' ↔ ∀ e ∈ I' ⊓ Z.pr.ker, π (L e) v ∈ W j := fun v => by simp only [W', Submodule.mem_iInf]; rfl
  have g0 : π ((L s - algebraMap _ _ β) ^ t) x = 0 := i (((apply_sub_algebraMap_pow_eq_iterate_lg m dL o β x t).trans gw).trans F.map_zero.symm)
  obtain ⟨v, v1, v2, γ, t', v3, v4⟩ := exists_generalized_eigenvalue_of_log_weight π (h _ m' _ s1) (sR _ _) (W' := W') (fun v a => (w' _).2 fun e b => by
      rw [← End.mul_apply, ← map_mul, log_mul_rep_eq_rep_mul_log_conj sw h _ m' b.1, map_mul]
      exact sR _ _ _ ((w' _).1 a _ (inv_conj_mem_inf_ker s1 b))) x1 (fun a => x2 ((w' _).1 a k ⟨o', k.2.1⟩)) (β := c • β) (t := t) ((w' _).2 fun e b => apply_mem_longWordKernel_of_succ (L := fun k : kernelElementInFamily 𝓦 => L k) (by
      have := pow_sub_pow_apply_mem_of_sub_apply_mem (sub_mem (sL _ m' _ s1 _) (Subalgebra.algebraMap_mem _ (c • β))) (nsmul_mem (sub_mem (sL _ m _ o _) (Subalgebra.algebraMap_mem _ β)) c) (by rwa [smul_sub, map_nsmul, sub_sub_sub_cancel_right]) x1 t
      rwa [smul_pow, map_sub, map_nsmul π, LinearMap.sub_apply, LinearMap.smul_apply, g0, smul_zero, sub_zero] at this) ⟨e, b.2, I', m', b.1⟩)
  obtain ⟨e, v2⟩ := not_forall.1 (mt (w' v).2 v2)
  obtain ⟨e1, v2⟩ := not_forall.1 v2
  have c1 : ch s' = ch s ^ c := by simp [ch, s2]
  have f' : ¬ IsOfFinOrder (ch s') := fun a => f (IsOfFinOrder.of_pow (c1 ▸ a) c0)
  have q := laL_zC_ch h2 (sm _ m' _ s1)
  obtain ⟨N, n1, n2, n3⟩ := exists_bracket_eigen_mod_longWordSpan (L := fun k : kernelElementInFamily 𝓦 => L k) (T := L s') (w1 _ m' _ s1) (fun a => not_log_zero_of_not_isOfFinOrder f' (by rwa [a] at q)) (Submodule.span ℂ_[p] (L '' ↑(I' ⊓ Z.pr.ker)))
    (commutator_mem_span_log_geometric_inertia sw h m' s1) (k := ⟨e, e1.2, I', m', e1.1⟩) (Submodule.subset_span ⟨e, e1, rfl⟩) r
  obtain ⟨a, a1, a2⟩ := exists_weight_mem_zero_one_two i w h2 sw so mo cr h d m' vu fl bw s1 f' n1 (iπ _ fun x => by rw [apply_eq_zero_of_mem_longWordSpan n3 (wr _ (by omega) x), map_zero]) v3 v4 fun z => v2 (mem_longWordKernel_iff.2 fun u b => by
    have := apply_eq_zero_of_mem_longWordSpan (mul_mem_longWordSpan (longWordSpan_anti b (prod_mem_longWordSpan_length u)) n2) v1
    rwa [map_mul, End.mul_apply, map_sub, LinearMap.sub_apply, z, zero_sub, map_neg, neg_eq_zero] at this)
  refine ⟨a, a1, ?_⟩
  rw [laL_unique q (by simpa [c1] using isLog_pow (laL_zC_ch h2 (sm _ m _ o)) c)] at a2
  simpa [mul_left_comm (a : ℂ_[p]), c0] using a2
end
theorem inertiaWeightsZeroOneTwo_of_inertiaLogWeight (vu : InertiaLongWordsVanish) (fl : InertiaFlagsKept) (bw : UnipotentSubgroupWeights) (wa : InertiaLogWeight) : InertiaWeightsZeroOneTwo := by
  rintro p _ Y Z 𝓦 Θ h2 sw so mo I m s o f O cr
  obtain ⟨n, ρ, φ, rp, li, w, d⟩ := k_ho (Z := Z) cr
  have sm : ∀ I ∈ 𝓦, ∀ e ∈ I, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun I m e o => ((sw.2.2.1 I m).2.2.2.1 e o).1
  choose! A hA lA _ using fun e (o : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e⁻¹)) => k_lm rp.1 rp.2.1 o
  replace hA : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (ρ e⁻¹) (A e) := fun I m e o => hA e (sm I m _ (inv_mem o))
  let B : Matrix (Fin n) (Fin n) ℚ_[p] →ₐ[ℚ_[p]] Matrix (Fin n) (Fin n) ℂ_[p] := (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix
  let R := B.toRingHom.toMonoidHom.comp ρ
  have h : ∀ I ∈ 𝓦, ∀ e ∈ I, laL p (R e⁻¹) (bc (A e)) := fun I m e o => isLog_map_of_map_pow B.toLinearMap B.toLinearMap.continuous_of_finiteDimensional (map_pow B _) (hA I m e o)
  have i : Function.Injective (lgF (C := ℂ_[p]) φ) := (injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_scalarCombination_eq_zero φ li
  have dL : ∀ I ∈ 𝓦, ∀ e ∈ I, ∀ x, lgF φ (matrixToEndAlgHom _ n (bc (A e)) x) = lg (Z.κ e) (lgF φ x) := fun I m e o x => lA e (sm I m _ (inv_mem o)) ▸ (d e x).2 (sm I m _ (inv_mem o))
  replace d : ∀ e, (pb (Z.κ e), R e⁻¹) ∈ functionMatrixPairs (lgF φ) := fun e x => (d e x).1.symm
  have gr := fun i I' (m' : I' ∈ 𝓦) => (inertia_logs_agree_on_graded_parts sw rp hA i m m' o).imp fun s' a => a.imp_right fun a => a.imp fun t a => a.imp_right fun a => a.imp_right fun a =>
    (show bc (A s' - t • A s) = bc (A s') - t • bc (A s) from (map_sub B _ _).trans (congrArg _ (map_nsmul B _ _))) ▸ mem_longWordKernel_bc a
  exact onlyWeightsMoveOn_zero_one_two i w h2 sw so mo cr h d m dL vu fl bw wa o f gr
end ProPGrothendieck.SO.F
