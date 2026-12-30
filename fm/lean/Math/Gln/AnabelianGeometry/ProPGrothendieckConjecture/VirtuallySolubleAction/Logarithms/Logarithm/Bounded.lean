import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Digits
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.AnalyticCharacterSums

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR Filter
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.A (iteratedDifference_append iteratedDifference_addMonoidHom_comp iteratedDifference_comp_of_equivariant exists_length_iteratedDifference_mem_addSubgroup padicComplex_p_ne_zero_and_norm_lt_one)
open ProPGrothendieck.HyperbolicCurves (lg hasAugmentationPowerBound isTrivialOnFrattiniQuotient precomposeEnd)
open scoped MvPowerSeries.WithPiTopology
variable {p : ℕ} [hp : Fact p.Prime] {I : Type}
theorem mem_closed_subring_of_X_mem (S : Subring (MvPowerSeries I ℤ_[p])) (c : IsClosed (S : Set (MvPowerSeries I ℤ_[p]))) (h : ∀ i, X i ∈ S) (f) : f ∈ S := by
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f c fun g => ?_
  induction g using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    exact PadicInt.denseRange_intCast.induction_on r (c.preimage WithPiTopology.continuous_C) fun n => by simp
  | add a b u v => rw [MvPolynomial.coe_add]; exact add_mem u v
  | mul_X a i u => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact mul_mem u (h i)
theorem exists_basis_decomposition_one_add_X_pow [Fintype I] [DecidableEq I] (m : ℕ) : ∃ (σ : MvPowerSeries I ℤ_[p] →+* MvPowerSeries I ℤ_[p]) (Φ : MvPowerSeries I ℤ_[p] →+ (I → Fin (p ^ m)) → MvPowerSeries I ℤ_[p]), Continuous σ ∧ Continuous Φ ∧
    (∀ i, σ (1 + X i) = (1 + X i) ^ p ^ m) ∧ (∀ f, f = ∑ b, (∏ i, (1 + X i) ^ (b i : ℕ)) * σ (Φ f b)) ∧ ∀ (A : Ideal _), ∀ f ∈ A.map σ, ∀ b, Φ f b ∈ A := by
  have : CompactSpace (MvPowerSeries I ℤ_[p]) := inferInstanceAs (CompactSpace (_ → ℤ_[p]))
  have q0 := pow_pos hp.1.pos m
  obtain ⟨σ, c, e⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : I => (1 + X i) ^ p ^ m - 1) (by simp)
  replace e : ∀ i, σ (1 + X i) = (1 + X i) ^ p ^ m := by simp [e]
  let Ψ : ((I → Fin (p ^ m)) → MvPowerSeries I ℤ_[p]) →+ MvPowerSeries I ℤ_[p] := .mk' (fun g => ∑ b, (∏ i, (1 + X i) ^ (b i : ℕ)) * σ (g b)) fun g g' => by simp [mul_add, Finset.sum_add_distrib]
  have cΨ : Continuous Ψ := continuous_finsetSum _ fun b _ => continuous_const.mul (c.comp (continuous_apply b))
  have su : Function.Surjective Ψ := fun f => by
    refine closure_minimal (t := Ψ.range) (fun g hg => (AddSubgroup.closure_le _).2 (fun g hg => ?_) (Subring.mem_closure_iff.1 hg)) (isCompact_range cΨ).isClosed
      (mem_closed_subring_of_X_mem (Subring.closure (Set.range fun i => 1 + X i)).topologicalClosure isClosed_closure (fun i => subset_closure ?_) f)
    · obtain ⟨k, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hg
      refine ⟨Pi.single (fun i => ⟨k i % p ^ m, Nat.mod_lt _ q0⟩) (∏ i, (1 + X i) ^ (k i / p ^ m)), (Finset.sum_eq_single (fun i => ⟨k i % p ^ m, Nat.mod_lt _ q0⟩) (fun b _ n => by simp [n]) (by simp)).trans ?_⟩
      simp only [Pi.single_eq_same, map_prod, map_pow, e, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [show X i = (1 + X i - 1 : MvPowerSeries I ℤ_[p]) by ring]
      exact sub_mem (Subring.subset_closure ⟨i, rfl⟩) (one_mem _)
  have inj : Function.Injective Ψ := (injective_iff_map_eq_zero Ψ).2 fun g hg => funext fun a => MvPowerSeries.ext fun d => by
    have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂
    refine iso.injective ((Eq.trans (by simp) (seriesVanishingAtTorsionPoints_holds p I Unit (fun _ => g a) 1 (fun ev ce ⟨n, hn⟩ => ?_) d)).trans (by simp))
    have : NeZero ((p ^ m : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 q0.ne'⟩
    obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ m)
    choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (1 + ev (X i)) q0
    have u0 : ∀ i, u i ≠ 0 := fun i o => by simpa [← hu, o, hp.1.ne_zero] using hn i
    have := HyperbolicCurves.norm_coeff_le_of_fourier_sum_le (M := 0) q0 hω (fun b => (∏ i, u i ^ (b i : ℕ)) * ev (g b)) (fun j => by
      have w : ∀ i, (ω ^ (j i : ℕ) * u i) ^ p ^ m = 1 + ev (X i) := fun i => by rw [mul_pow, pow_right_comm, hω.pow_eq_one, one_pow, one_mul, hu]
      obtain ⟨ev', c', e'⟩ := exists_continuous_eval_X_eq (zC p) iso.continuous (fun z => (SenTheoryCharts.norm_zC₂ z).trans_le z.norm_le_one) (fun i => ω ^ (j i : ℕ) * u i - 1) fun i => PadicSimpsonCocycles.rw_root (m + n) (by simp [pow_add, pow_mul, w, hn])
      have k : ev'.comp σ = ev := continuous_eval_mvPowerSeries_ext (c'.comp c) ce fun i => add_left_cancel (a := 1) (by simpa [e', w] using congrArg ev' (e i))
      have := congrArg ev' hg
      simp only [Ψ, AddMonoidHom.mk'_apply, map_sum, map_mul, map_prod, map_pow, map_add, map_one, e', add_sub_cancel, map_zero, mul_pow, Finset.prod_mul_distrib, mul_assoc] at this
      rw [← k]; exact (norm_eq_zero.2 this).le) a
    have := norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this (pow_pos (norm_pos_iff.2 (NeZero.ne _)) _) |> fun o => o)
    simpa [Finset.prod_eq_zero_iff, u0] using this
  let E := AddEquiv.ofBijective Ψ ⟨inj, su⟩
  refine ⟨σ, E.symm, c, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := E.toEquiv) cΨ, e, fun f => (E.apply_symm_apply f).symm, fun A f hf => ?_⟩
  suffices ∀ r b, E.symm (r * f) b ∈ A by simpa using this 1
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a, ha, rfl⟩ := hf
    intro r b
    obtain ⟨g, rfl⟩ := su r
    rw [show Ψ g * σ a = E (fun b => g b * a) from show _ = Ψ _ by simp [Ψ, Finset.sum_mul, mul_assoc], E.symm_apply_apply]
    exact A.mul_mem_left _ ha
  | zero => simp
  | add f g _ _ u v => exact fun r b => by rw [mul_add, map_add]; exact add_mem (u r b) (v r b)
  | smul s f _ u => exact fun r b => by rw [smul_eq_mul, ← mul_assoc]; exact u _ b
variable {Q : Type} [Group Q]
theorem iteratedDifference_mem_ideal_pow {R : Type} [CommRing R] (N : Subgroup Q) [N.Normal] {n : ℕ} (h : N.index = p ^ n) (A : Ideal R) (pA : (p : R) ∈ A) (V : Submodule R (Q → R)) (t : ∀ x, ∀ w ∈ V, (fun y => w (x * y)) ∈ V)
    (s : ∀ u ∈ N, ∀ w ∈ V, (fun y => w (u * y)) - w ∈ A • V) : ∃ m, ∀ r, ∀ w ∈ V, ∀ l : List Q, r * (m + 1) ≤ l.length → ∀ y, IteratedDifference₂ l w y ∈ A ^ r := by
  obtain ⟨m, k⟩ := exists_length_iteratedDifference_mem_addSubgroup N h
  have g : ∀ (T : Module.End R (Q → R)) (B : Ideal R) (W : Submodule R (Q → R)), (∀ w ∈ V, T w ∈ W) → ∀ w ∈ B • V, T w ∈ B • W := fun T B W o w hw =>
    Submodule.smul_induction_on hw (fun r a v b => map_smul T r v ▸ Submodule.smul_mem_smul a (o v b)) fun _ _ a b => map_add T _ _ ▸ add_mem a b
  have t' : ∀ (B : Ideal R) x, ∀ w ∈ B • V, (fun y => w (x * y)) ∈ B • V := fun B x => g (LinearMap.funLeft R R (x * ·)) B V (t x)
  have dl : ∀ (B : Ideal R) (l : List Q), ∀ w ∈ B • V, IteratedDifference₂ l w ∈ B • V := fun B l w o => by
    induction l with
    | nil => exact o
    | cons x l i => exact sub_mem (t' B x _ i) i
  suffices ∀ r, ∀ w ∈ V, ∀ l : List Q, r * (m + 1) ≤ l.length → IteratedDifference₂ l w ∈ A ^ r • V from
    ⟨m, fun r w o l u y => Submodule.smul_induction_on (p := fun w => w y ∈ A ^ r) (this r w o l u) (fun _ a _ _ => Ideal.mul_mem_right _ _ a) fun _ _ => add_mem⟩
  intro r w o
  induction r with
  | zero => exact fun l _ => dl _ l w (by simpa using o)
  | succ r i =>
    intro l u
    rw [add_mul] at u
    rw [← l.take_append_drop m, iteratedDifference_append]
    have j := i (l.drop m) (by simp; omega)
    generalize IteratedDifference₂ (l.drop m) w = f at j
    have := k (Q → R) (A ^ (r + 1) • V).toAddSubgroup (fun x y => f (x * y)) (fun x => by
      rw [pow_succ', mul_smul, ← Nat.cast_smul_eq_nsmul R]; exact Submodule.smul_mem_smul pA (t' _ x _ j)) (fun u a x => by
      have := t' _ x _ (mul_smul (A ^ r) A V ▸ g (LinearMap.funLeft R R (u * ·) - 1) _ _ (s u a) f j)
      rw [pow_succ, Submodule.mem_toAddSubgroup]; convert this using 1
      funext y; simp [mul_assoc]) (l.take m) (by simp; omega) 1
    rw [Submodule.mem_toAddSubgroup] at this
    convert this using 1
    funext y
    refine Eq.trans ?_ (iteratedDifference_addMonoidHom_comp (Pi.evalAddMonoidHom (fun _ => R) y) _ _ 1)
    simpa using (iteratedDifference_comp_of_equivariant id (· * y) (fun _ _ => mul_assoc _ _ _) f (l.take m) 1).symm
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
theorem logarithm_tendsto_and_norm_le (hQ : ProP p Q) {g} {a b : Fin g → Q} (sf : IsProPSurfaceGroup p a b) {κ : MulAut Q} (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ κ) (m : ℕ) : ∃ C : ℝ, ∀ (M : ℝ) (f : Q → ℂ_[p]), Continuous f →
    (∀ r (l : List Q), r * (m + 1) ≤ l.length → ∀ y, ‖IteratedDifference₂ l f y‖ ≤ ‖(p : ℂ_[p])‖ ^ r * M) → ∀ y, ‖lg κ f y‖ ≤ C * M ∧ Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * (f ((κ ^ p ^ k) y) - f y)) atTop (nhds (lg κ f y)) := by
  have ⟨p0, p1⟩ := padicComplex_p_ne_zero_and_norm_lt_one (p := p)
  set r := ‖(p : ℂ_[p])‖
  have r0 : 0 < r := norm_pos_iff.2 p0
  have d := Real.rpow_inv_natCast_pow r0.le m.succ_ne_zero
  set δ := r ^ ((m.succ : ℕ) : ℝ)⁻¹
  have d0 : 0 ≤ δ := by positivity
  have d1 : δ < 1 := lt_of_pow_lt_pow_left₀ m.succ zero_le_one (by rwa [d, one_pow])
  obtain ⟨C, C', H⟩ := HyperbolicCurves.p1_log (G := Q) d1 (d.ge.trans (pow_le_of_le_one d0 d1.le m.succ_ne_zero))
  obtain ⟨l, lc, -, -, -, lk⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p Q g a b hQ sf
  have iso : Isometry (zC p) := AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂
  have ps : isTrivialOnFrattiniQuotient p κ.toMonoidHom := ⟨s.1, fun D d1 d2 d3 q => lk D d1 d2 _ (.inr ⟨d3, fun i => by
    obtain ⟨v, -, k⟩ := s.2.2 q trivial
    have := k (fun u => zC p (l i u).toAdd) ⟨continuousOn_const, (iso.continuous.comp (continuous_toAdd.comp (lc i).1)).continuousOn, rfl, fun u _ v _ => ⟨(mul_one _).symm, by simp⟩⟩
    refine ⟨(l i v).toAdd, iso.injective ?_⟩
    rw [map_div, toAdd_div, map_sub, map_mul, map_natCast]
    exact sub_eq_of_eq_add' this⟩)⟩
  have pw : ∀ (f : Q → ℂ_[p]) n u, (precomposeEnd κ.toMonoidHom ^ n) f u = f ((κ ^ n) u) := fun f n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n i => exact fun u => by rw [pow_succ', pow_succ]; exact i (κ u)
  refine ⟨C / r, fun M f c t y => ?_⟩
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (t 0 [] (by simp) 1)
  obtain ⟨u, v⟩ := (H _ ps).2 (M / r) f (fun k y => ((p : ℂ_[p]) ^ k)⁻¹ * (f ((κ ^ p ^ k) y) - f y)) ⟨c, fun l y => (t _ l (Nat.div_mul_le_self _ _) y).trans (by
    rw [div_mul_eq_mul_div, le_div_iff₀ r0, mul_right_comm, ← pow_succ, mul_comm, ← d, ← pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d0 d1.le (Nat.lt_mul_div_succ _ (Nat.succ_pos _)).le) M0)⟩ fun k => funext fun v => by rw [← pw f]; rfl
  exact ⟨(u.2 [] y).trans_eq (by simp only [List.length_nil]; ring), tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (v · y)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le p1).const_mul (C' * (M / r))))⟩
end ProPGrothendieck.VirtuallySolubleAction
