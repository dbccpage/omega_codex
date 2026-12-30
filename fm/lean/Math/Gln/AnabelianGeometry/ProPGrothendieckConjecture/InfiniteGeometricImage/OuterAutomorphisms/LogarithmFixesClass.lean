import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.PolynomialDegree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.SO.H
open Filter Topology Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (Fr)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem exists_one_add_sq_mul_pow_prime_pow_sub_one_eq {R : Type} [Ring R] (p : ℕ) (a : R) (k : ℕ) : ∃ c, (1 + p ^ 2 * a) ^ p ^ k - 1 = p ^ k * ((p ^ 2 * a) * (1 + p * c)) := by
  have cm : ∀ x : R, x * p = p * x := fun x => (Nat.cast_comm p x).symm
  have u : ∀ n : ℕ, ∃ d, (1 + p ^ 2 * a) ^ n = 1 + p * (p * d) := fun n => ⟨a * ∑ i ∈ Finset.range n, (1 + p ^ 2 * a) ^ i, by
    rw [← mul_assoc, ← mul_assoc, ← sq, ← sub_eq_iff_eq_add', ← mul_geom_sum, add_sub_cancel_left]⟩
  choose d hd using u
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c, h⟩ := ih
    refine ⟨c + (1 + p * c) * ∑ i ∈ Finset.range p, d (p ^ k * i), ?_⟩
    rw [pow_succ p k, pow_mul, ← mul_geom_sum, h]
    simp only [← pow_mul]
    simp only [hd, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_one, ← Finset.mul_sum]
    generalize ∑ i ∈ Finset.range p, d (p ^ k * i) = D
    have e : (1 + p * c) * (1 + p * D) = 1 + p * (c + (1 + p * c) * D) := by rw [mul_add (p : R) c, mul_add _ 1, mul_one, add_assoc, ← mul_assoc, cm, mul_assoc]
    rw [show (p : R) + p * (p * D) = (1 + p * D) * p by rw [cm, mul_add, mul_one], ← e, ← mul_assoc _ _ (p : R), cm, pow_succ' (p : R) k]
    simp only [mul_assoc]
section
variable {Q A : Type} [Group Q] [TopologicalSpace Q] [CommRing A] [TopologicalSpace A] {O W : Subgroup Q} {f : Q → A}
theorem additiveForm_map_pow_of_mem (h : IsZeroExtendedHom O f) {y} (m : y ∈ O) (r : ℕ) : f (y ^ r) = r * f y := by
  induction r with
  | zero => simpa using h.2.2 1 O.one_mem 1 O.one_mem
  | succ r i => rw [pow_succ, h.2.2 _ (pow_mem m r) _ m, i]; push_cast; ring
theorem additiveForm_ringHom_comp (h : IsZeroExtendedHom O f) {B : Type} [CommRing B] [TopologicalSpace B] (φ : A →+* B) (c : Continuous φ) : IsZeroExtendedHom O (φ ∘ f) :=
  ⟨c.comp h.1, fun y m => (congrArg φ (h.2.1 y m)).trans (map_zero φ), fun y m z n => (congrArg φ (h.2.2 y m z n)).trans (map_add φ _ _)⟩
theorem h3_k (h : IsZeroExtendedHom O f) {k : MulAut Q} (c : Continuous k) (m : ∀ y, k y ∈ O ↔ y ∈ O) : IsZeroExtendedHom O (f ∘ k) :=
  ⟨h.1.comp c, fun y n => h.2.1 _ (mt (m y).1 n), fun x a y b => by simp [h.2.2 _ ((m x).2 a) _ ((m y).2 b)]⟩
theorem h3_cut [IsTopologicalGroup Q] (h : IsZeroExtendedHom O f) (o : IsOpen (W : Set Q)) (l : W ≤ O) : ∃ g : Q → A, IsZeroExtendedHom W g ∧ ∀ y ∈ W, g y = f y :=
  (exists_extension_of_additive_on_open o (fun y : W => f y) (h.1.comp continuous_subtype_val) fun s t => h.2.2 _ (l s.2) _ (l t.2)).imp fun _ a => ⟨a.1, fun y m => a.2 ⟨y, m⟩⟩
end
variable {p : ℕ} [hp : Fact p.Prime]
theorem form_apply_eq_of_log_tendsto_zero {Q : Type} [Group Q] [TopologicalSpace Q] {W : Subgroup Q} {k : MulAut Q} (c : Continuous k) (m : ∀ y, k y ∈ W ↔ y ∈ W) (h : ∀ f : Q → ℤ_[p], IsZeroExtendedHom W f → ∀ y, (p : ℤ_[p]) ^ 2 ∣ f (k y) - f y) {z}
    (l : ∀ f : Q → ℂ_[p], IsZeroExtendedHom W f → Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (f ((k ^ p ^ n) z) - f z)) atTop (𝓝 0)) (f : Q → ℤ_[p]) (hf : IsZeroExtendedHom W f) : f (k z) = f z := by
  let L : Submodule ℤ_[p] (Q → ℤ_[p]) :=
    { carrier := {f | IsZeroExtendedHom W f}
      add_mem' := fun a b => ⟨a.1.add b.1, fun y o => by simp [a.2.1 y o, b.2.1 y o], fun x o y o' => by simp only [Pi.add_apply, a.2.2 x o y o', b.2.2 x o y o']; ring⟩
      zero_mem' := ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ => by simp⟩
      smul_mem' := fun t _ a => ⟨continuous_const.mul a.1, fun y o => by simp [a.2.1 y o], fun x o y o' => by simp [a.2.2 x o y o', mul_add]⟩ }
  let T : Module.End ℤ_[p] L := (LinearMap.funLeft _ _ k).restrict fun _ a => h3_k a c m
  have tp : ∀ (n : ℕ) (g : L) y, ((T ^ n) g).1 y = g.1 ((k ^ n) y) := fun n => by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n i => exact fun g y => by rw [pow_succ, pow_succ']; exact i (T g) y
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have ap : ∀ (n : ℕ) (g : L) y, (((p : Module.End ℤ_[p] L) ^ n) g).1 y = p ^ n * g.1 y := fun n g y => by rw [← Nat.cast_pow, Module.End.natCast_apply]; simp
  have inj : Function.Injective ((p : Module.End ℤ_[p] L) ^ 2 :) := fun g g' e => Subtype.ext (funext fun y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by rw [← ap, ← ap, e]))
  have rg : ∀ g, (T - 1) g ∈ LinearMap.range ((p : Module.End ℤ_[p] L) ^ 2 :) := fun g => by
    choose u hu using h g.1 g.2
    have s := ((T - 1) g).2
    have e : ((T - 1) g).1 = ((p : ℤ_[p]) ^ 2 * ·) ∘ u := funext hu
    rw [e] at s
    exact ⟨⟨u, ((continuous_const_mul _).isClosedEmbedding (mul_right_injective₀ (pow_ne_zero 2 p0))).isInducing.continuous_iff.2 s.1, fun y o => (mul_eq_zero.1 (s.2.1 y o)).resolve_left (pow_ne_zero 2 p0),
      fun x o y o' => mul_left_cancel₀ (pow_ne_zero 2 p0) ((s.2.2 x o y o').trans (mul_add _ _ _).symm)⟩, Subtype.ext (funext fun y => (ap 2 _ y).trans (hu y).symm)⟩
  obtain ⟨a, ha⟩ : ∃ a, T - 1 = (p : Module.End ℤ_[p] L) ^ 2 * a := ⟨(LinearEquiv.ofInjective _ inj).symm.toLinearMap ∘ₗ (T - 1).codRestrict _ rg, LinearMap.ext fun g => (LinearEquiv.ofInjective_symm_apply (h := inj) _ (⟨_, rg g⟩ : LinearMap.range _)).symm⟩
  choose b hb using exists_one_add_sq_mul_pow_prime_pow_sub_one_eq p a
  rw [← ha, add_sub_cancel] at hb
  have nz : ∀ x : ℤ_[p], ‖zC p x‖ = ‖x‖ := fun x => norm_algebraMap' ℂ_[p] (x : ℚ_[p])
  have key : ∀ (r : ℕ) (g : L), (p : ℤ_[p]) ^ r ∣ ((T - 1) g).1 z := fun r => by
    induction r with
    | zero => simp
    | succ r i =>
      intro g
      obtain ⟨n, o⟩ := ((l _ (additiveForm_ringHom_comp g.2 (zC p) ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val))).norm.eventually_le_const
        (show ‖(0 : ℂ_[p])‖ < (p : ℝ) ^ (-(r + 1 : ℕ) : ℤ) by rw [norm_zero]; exact zpow_pos (Nat.cast_pos.2 hp.1.pos) _)).exists
      have e : g.1 ((k ^ p ^ n) z) - g.1 z = p ^ n * (((T - 1) g).1 z + p * ((T - 1) (b n g)).1 z) := by
        have := congrArg (fun S : Module.End ℤ_[p] L => (S g).1 z) (hb n)
        simp only [Module.End.mul_apply (_ ^ n)] at this
        rw [ap] at this
        rw [← tp]
        simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply, Module.End.one_apply, Module.End.natCast_apply, map_add, map_nsmul, Submodule.coe_add, Submodule.coe_sub, AddSubmonoidClass.coe_nsmul,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at this ⊢
        linear_combination this
      rw [Function.comp, Function.comp, ← map_sub, e, map_mul, map_pow, map_natCast, inv_mul_cancel_left₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)), nz, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton] at o
      exact (dvd_add_left (by rw [pow_succ']; exact mul_dvd_mul_left _ (i _))).1 o
  refine sub_eq_zero.1 (by_contra fun n => ?_)
  exact (Nat.lt_succ_self _).not_ge ((PadicInt.mem_span_pow_iff_le_valuation _ n _).1 (Ideal.mem_span_singleton.2 (key _ ⟨f, hf⟩)))
theorem h3_holds : H3 := by
  intro p hp X G _ go
  simp only [OrbitsOfAllRanks, not_forall, not_exists, not_and] at go
  obtain ⟨d, d1, j, go⟩ := go
  obtain ⟨j, O, k, cr, dk, ⟨u, f, hf, dt⟩, go⟩ : ∃ j O k, IsOpenCharacteristicSubgroup O ∧ d ^ p ^ k ∈ O ∧ HasOrbitOfRank G O (d ^ p ^ k) j ∧ ∀ O k, IsOpenCharacteristicSubgroup O → d ^ p ^ k ∈ O → ¬ HasOrbitOfRank G O (d ^ p ^ k) (j + 1) := by
    induction j with
    | zero => exact (go ⊤ 0 ⟨isOpen_univ, fun _ _ _ _ => trivial⟩ trivial ⟨Fin.elim0, Fin.elim0, (·.elim0), by simp⟩).elim
    | succ j i =>
      by_cases h : ∃ O k, IsOpenCharacteristicSubgroup O ∧ d ^ p ^ k ∈ O ∧ HasOrbitOfRank G O (d ^ p ^ k) j
      · obtain ⟨O, k, a, b, c⟩ := h
        exact ⟨j, O, k, a, b, c, go⟩
      · exact i fun O k a b c => h ⟨O, k, a, b, c⟩
  have kc : ∀ e, Continuous (X.κ e) := fun e => X.con.2.2.comp (.prodMk_right e)
  have kp : ∀ {V : Subgroup X.Q}, IsOpenCharacteristicSubgroup V → ∀ e y, X.κ e y ∈ V ↔ y ∈ V := fun c e y => ⟨fun m => by simpa using c.2 _ (kc e⁻¹) _ m, c.2 _ (kc e) y⟩
  have cv : ∀ {V : Subgroup X.Q}, IsOpenCharacteristicSubgroup V → ∀ {g : X.F}, IsZeroExtendedHom V g → ∀ e y, Tendsto (fun n : ℕ => ((p : ℂ_[p]) ^ n)⁻¹ * (g ((X.κ e ^ p ^ n) y) - g y)) atTop (𝓝 (SurfaceGroupOuterActions.ActionLogarithm e g y)) := fun {V} c g h e y =>
    (outerLog_eq_log_and_log_exists e).1 ▸ ((outerLog_eq_log_and_log_exists e).2 g ⟨h.1, V, 2, c, (matrixLog_ho h).2⟩).2 y
  refine ⟨O, d, cr, d1, fun O' n c' dn => ?_⟩
  have cw := cr_inf₂ cr c'
  generalize hW : O ⊓ O' = W at cw
  have w1 : W ≤ O := hW ▸ inf_le_left
  have w2 : W ≤ O' := hW ▸ inf_le_right
  have : W.Normal := ⟨fun u hu g => cw.2 (MulAut.conj g) (show Continuous fun v => g * v * g⁻¹ by fun_prop) u hu⟩
  obtain ⟨s, hs⟩ := X.pro W cw.1 this
  have zw : d ^ p ^ (k + s) ∈ W := by rw [pow_add, pow_mul, ← hs]; exact W.pow_index_mem _
  obtain ⟨_, hc⟩ := abelianTowerOverLayer_holds p X W cw
  obtain ⟨N, n1, n2, -⟩ := hc 2
  obtain ⟨V, v1, v2, v3⟩ := mem_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X.E)) (P := fun e q => (X.κ e q)⁻¹ * q ∈ N)
    fun q _ => ((X.con.2.2.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem (n2.1.mem_nhds N.one_mem))
  obtain ⟨S, hS⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one v2 v3
  refine ⟨S.toSubgroup.map X.κ ⊓ HomologyTrivialStabilizer p (G.map X.κ) O, inf_le_right, fun z => ?_, ?_⟩
  · rw [Subgroup.inf_relIndex_right] at z
    have := Subgroup.relIndex_eq_zero_of_le_right (L := (⊤ : Subgroup X.E).map X.κ) (inf_le_left.trans (Subgroup.map_mono le_top)) z
    rw [← Subgroup.relIndex_comap, Subgroup.relIndex_top_right] at this
    have _ := S.toSubgroup.quotient_finite_of_isOpen S.isOpen
    exact S.toSubgroup.index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (this ▸ Subgroup.index_dvd_of_le (Subgroup.le_comap_map _ _)))
  rintro _ ⟨⟨σ, m1, rfl⟩, m2⟩
  obtain ⟨⟨e, eG, he⟩, -, nn⟩ := mem_nn_iff.1 m2
  have fx := form_apply_eq_of_log_tendsto_zero (kc σ) (kp cw σ) (z := d ^ p ^ (k + s)) (fun g h y => by
    by_cases o : y ∈ W
    · have x := v1 (hS m1) y trivial
      have := ((n1 _).1 x).2 _ (additiveForm_ringHom_comp h (PadicInt.toZModPow 2) (MeasureValuedCocycles.isLocallyConstant_toZModPow₉ 2).continuous)
      have t := h.2.2 _ ((kp cw σ y).2 o) _ ((n1 _).1 x).1
      rw [mul_inv_cancel_left] at t
      rw [t, sub_add_cancel_left, dvd_neg, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
      exact this
    · rw [h.2.1 _ o, h.2.1 _ (mt (kp cw σ y).1 o), sub_self]
      exact dvd_zero _) fun g h => by
    rw [← he] at nn ⊢
    convert cv cw h e _
    by_contra o
    choose f' a b using fun i => h3_cut (hf i) cw.1 w1
    have r : ∀ (x : X.E) i, SurfaceGroupOuterActions.ActionLogarithm x (f' i) (d ^ p ^ (k + s)) = p ^ s * SurfaceGroupOuterActions.ActionLogarithm x (f i) (d ^ p ^ k) := fun x i => tendsto_nhds_unique (cv cw (a i) x _) (((cv cr (hf i) x _).const_mul _).congr fun n => by
      rw [← map_pow X.κ, b i _ zw, b i _ ((kp cw _ _).2 zw), pow_add, pow_mul, map_pow (X.κ _) (d ^ p ^ k), additiveForm_map_pow_of_mem (hf i) dk, additiveForm_map_pow_of_mem (hf i) ((kp cr _ _).2 dk)]
      push_cast
      ring)
    have r0 : ∀ i, SurfaceGroupOuterActions.ActionLogarithm e (f i) (d ^ p ^ k) = 0 := fun i => tendsto_nhds_unique (cv cr (hf i) e _) (tendsto_const_nhds.congr fun n => by
      have : ∀ n : ℕ, f i ∘ ⇑(X.κ e ^ n) = f i := fun n => n.rec rfl fun n t => by rw [pow_succ', MulAut.coe_mul, ← Function.comp_assoc, nn _ (hf i), t]
      rw [show f i ((X.κ e ^ p ^ n) _) = _ from congrFun (this _) _, sub_self, mul_zero])
    refine go W (k + s) cw zw ⟨Fin.cons ⟨e, eG⟩ u, Fin.cons g f', Fin.cases h a, ?_⟩
    rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp [r, r0], add_zero]
    refine mul_ne_zero (by simpa using Ne.symm o) ?_
    rw [show submatrix _ _ _ = (p : ℂ_[p]) ^ s • of fun i l => SurfaceGroupOuterActions.ActionLogarithm (u i).1 (f l) (d ^ p ^ k) from Matrix.ext fun i l => by simp [r], det_smul]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero))) dt
  have t : ∀ l : X.Q → ℤ_[p], IsZeroExtendedHom O' l → l (X.κ σ (d ^ n)) = l (d ^ n) := fun l h => by
    obtain ⟨g, a, b⟩ := h3_cut h cw.1 w2
    have := fx g a
    rw [b _ zw, b _ ((kp cw _ _).2 zw)] at this
    refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (pow_ne_zero (k + s) hp.1.ne_zero)) ?_
    rw [← additiveForm_map_pow_of_mem h dn, ← additiveForm_map_pow_of_mem h ((kp c' _ _).2 dn), ← map_pow, pow_right_comm, map_pow, additiveForm_map_pow_of_mem h (w2 zw), additiveForm_map_pow_of_mem h ((kp c' _ _).2 (w2 zw)), this]
  exact ⟨kp c' σ, fun l m a b => by rw [t l a, t m b]⟩
end ProPGrothendieck.SO.H
