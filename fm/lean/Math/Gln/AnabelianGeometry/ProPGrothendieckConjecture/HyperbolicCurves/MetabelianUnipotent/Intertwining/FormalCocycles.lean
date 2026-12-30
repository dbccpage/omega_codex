import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.NormalizedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.ThreePoints

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise Kronecker
variable {p : ℕ} [Fact p.Prime]
section
variable {Q : Type} [TopologicalSpace Q]
theorem continuous_coeff_of_continuous_series_value {R : ℝ} (R0 : 0 < R) (n : ℕ) : ∀ (f : Q → ℂ_[p]⟦X⟧) (M : ℝ), (∀ a, Bd R M (f a)) → (∀ z, z ≠ 0 → ‖z‖ < R → Continuous fun a => sv (f a) z) → Continuous fun a => coeff n (f a) := by
  have k : ∀ (f : ℂ_[p]⟦X⟧) M, Bd R M f → Bd R (M / R) (mk fun k => coeff (k + 1) f) ∧ ∀ z, ‖z‖ < R → sv f z = coeff 0 f + z * sv (mk fun k => coeff (k + 1) f) z := fun f M b =>
    ⟨fun k => by rw [coeff_mk, le_div_iff₀ R0, mul_assoc, ← pow_succ]; exact b _, fun z o => by
      rw [sv, (mp_summable b o).tsum_eq_zero_add, sv, ← tsum_mul_left]
      simp only [coeff_mk, pow_zero, mul_one]
      exact congrArg _ (tsum_congr fun k => by ring)⟩
  have c0 : ∀ (f : Q → ℂ_[p]⟦X⟧) (M : ℝ), (∀ a, Bd R M (f a)) → (∀ z, z ≠ 0 → ‖z‖ < R → Continuous fun a => sv (f a) z) → Continuous fun a => coeff 0 (f a) := fun f M b c =>
    continuous_of_uniform_approx_of_continuous fun u hu => by
      obtain ⟨ε, e0, e⟩ := Metric.mem_uniformity_dist.1 hu
      obtain ⟨z, z0, z1⟩ := NormedField.exists_norm_lt ℂ_[p] (lt_min R0 (div_pos e0 (show 0 < |M / R| + 1 by positivity)))
      rw [lt_min_iff, lt_div_iff₀ (by positivity)] at z1
      refine ⟨_, c z (norm_pos_iff.1 z0) z1.1, fun a => e ?_⟩
      rw [(k _ _ (b a)).2 z z1.1, dist_self_add_right, norm_mul]
      exact (mul_le_mul_of_nonneg_left ((mp_le (k _ _ (b a)).1 z1.1.le).trans ((le_abs_self _).trans (lt_add_one _).le)) z0.le).trans_lt z1.2
  induction n with
  | zero => exact c0
  | succ n i =>
    intro f M b c
    simpa using i _ _ (fun a => (k _ _ (b a)).1) fun z z0 o => (((c z z0 o).sub (c0 f M b c)).div_const z).congr fun a => by
      rw [Pi.sub_apply, (k _ _ (b a)).2 z o, add_sub_cancel_left, mul_div_cancel_left₀ _ z0]
variable [Group Q] (l : Q → ℂ_[p]) {h r : ℕ} (x : Ix h → Q) (i : Ix h) (e : Fin r → Ix h)
def formalCocycleModule : Submodule ℂ_[p]⟦X⟧ (Q → ℂ_[p]⟦X⟧) where
  carrier := {c | IsFormalCocycle l c}
  zero_mem' := ⟨fun _ => continuous_const, by simp⟩
  add_mem' := fun a b => ⟨fun k => ((a.1 k).add (b.1 k)).congr fun _ => (map_add _ _ _).symm, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  smul_mem' := fun f c a => ⟨fun k => by
    simp only [Pi.smul_apply, smul_eq_mul, coeff_mul]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (a.1 _), fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
def formalClassCoordinates : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧ where
  toFun c j := symplecticIndexSign (e j) * ((ex (l (x i)) - 1) * c (x (e j).swap) - c (x i) * (ex (l (x (e j).swap)) - 1))
  map_add' a b := by funext j; simp only [Pi.add_apply]; ring
  map_smul' a b := by funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
omit [TopologicalSpace Q] [Group Q] in
theorem formalClassCoordinates_exp_sub_one : formalClassCoordinates l x i e (ex ∘ l - 1) = 0 := by funext j; simp [formalClassCoordinates, mul_comm]
variable {l x}
theorem map_mul_of_trivial_cocycle (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (a b : Q) : l (a * b) = l a + l b := by simpa using (hl.2.2.2 a trivial b trivial).2
theorem exp_sub_one_mem_formalCocycleModule (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : ex ∘ l - 1 ∈ formalCocycleModule l := ⟨fun k => by
  simp only [Pi.sub_apply, Function.comp_apply, map_sub, ex, coeff_rescale]
  exact (((continuousOn_univ.1 hl.2.1).pow k).mul continuous_const).sub continuous_const, fun a b => by simp only [Pi.sub_apply, Function.comp_apply, Pi.one_apply, map_mul_of_trivial_cocycle hl, expSeries_add₂]; ring⟩
theorem cocycle_lowest_coeff_of_mem_formalCocycleModule {c} (o : c ∈ formalCocycleModule l) (n : ℕ) (z : ∀ m < n, ∀ a, coeff m (c a) = 0) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 fun a => coeff n (c a) := ⟨continuousOn_const, (o.1 n).continuousOn, rfl, fun a _ b _ => ⟨(one_mul _).symm, by
  beta_reduce
  rw [o.2, map_add, coeff_mul, Finset.sum_eq_single (0, n) (fun j m q => by
    rw [z _ (by_contra fun w => q (by rw [Finset.HasAntidiagonal.mem_antidiagonal] at m; ext <;> simp only <;> omega)), mul_zero]) (by simp)]
  simp [ex, coeff_rescale, -coeff_zero_eq_constantCoeff]⟩⟩
theorem formalCocycle_eq_zero_of_generators (U : cocyclesDeterminedByValues₂ p ⊤ x) {c} (o : c ∈ formalCocycleModule l) (z : ∀ j, c (x j) = 0) : c = 0 := by
  have : ∀ n a, coeff n (c a) = 0 := fun n => n.strong_induction_on fun n i a => U.ex (cocycle_lowest_coeff_of_mem_formalCocycleModule o n i) (dp_z0 (cocycle_lowest_coeff_of_mem_formalCocycleModule o n i)) (fun j => by simp [z]) trivial
  exact funext fun a => PowerSeries.ext fun n => this n a
end
variable {Y : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h}
theorem symplectic_relation_formalCocycle_eq_zero (hs : Y.IsSurfaceSystemOf ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) {c} (o : c ∈ formalCocycleModule l) : sy (ex ∘ l ∘ x - 1) (c ∘ x) = 0 := by
  obtain ⟨-, z, hx, hz⟩ := hs
  let F : (⊤ : Subgroup Y.Q) →* kzG ℂ_[p]⟦X⟧ := .mk' (fun a => ⟨⟨ex (l a), ex (-l a), (mul_comm _ _).trans (expSeries_neg_mul _), expSeries_neg_mul _⟩, c a⟩) fun a b =>
    kzG.ext (Units.ext ((congrArg ex (map_mul_of_trivial_cocycle hl _ _)).trans (expSeries_add₂ _ _))) (o.2 _ _)
  refine (rel_c_eq_sy (F ∘ z) _ _ (fun i => by simp [F, hx]) (fun i => by simp [F, hx])).symm.trans ?_
  have := map_surface_relator₃ F (z ∘ .inl) (z ∘ .inr)
  rw [hz.2.1, map_one] at this
  exact congrArg kzG.c this.symm
theorem smul_formalCocycle_eq_sum_formalClassCoordinates (hs : Y.IsSurfaceSystemOf ⊤ x) (U : cocyclesDeterminedByValues₂ p ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (en : EnumeratesComplementOfPair₂ i e) {F : Ix h → Y.Q → ℂ_[p]⟦X⟧} (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1)) {c} (o : c ∈ formalCocycleModule l) :
    (ex (l (x i)) - 1) • ((ex (l (x i)) - 1) • c - c (x i) • (ex ∘ l - 1)) = ∑ k, formalClassCoordinates l x i e c k • F (e k) := by
  have o' := sub_mem ((formalCocycleModule l).smul_mem (ex (l (x i)) - 1) o) ((formalCocycleModule l).smul_mem (c (x i)) (exp_sub_one_mem_formalCocycleModule hl))
  refine sub_eq_zero.1 (formalCocycle_eq_zero_of_generators U (sub_mem ((formalCocycleModule l).smul_mem _ o') (sum_mem fun k _ => (formalCocycleModule l).smul_mem _ (hF _).1)) fun j => sub_eq_zero.2 ((mul_eq_sum_koszulVector_of_symplectic_eq_zero i j (symplectic_relation_formalCocycle_eq_zero hs hl o')).trans ?_))
  rw [Finset.sum_apply]
  refine (Fintype.sum_of_injective e en.1 _ _ (fun k a => ?_) fun k => ?_).symm
  · rw [en.2, not_and_or, not_not, not_not] at a
    rcases a with rfl | rfl
    · simp [kv]
    · simp [mul_comm]
  · rw [← (hF _).2]; rfl
theorem seriesRing_mono {L L' : Set ℂ_[p]} (o : L ⊆ L') : ExponentialSumRing L ≤ ExponentialSumRing L' := Subring.closure_mono fun _ a R => by
  obtain ⟨s, b, f, M, c⟩ := a R
  exact ⟨s, fun k => ⟨b k, o (b k).2⟩, f, M, c⟩
theorem exists_kronecker_adjugate_minor_det_ne_zero {K I : Type} [Field K] (f : I → Matrix (Fin r) (Fin r) K) {S : Set I} (b : HasMaximalConjugationSpan (f '' S)) : ∃ (N : ℕ) (γ : Fin N → I) (c : Fin N → (Fin r × Fin r) × Fin r × Fin r), (r ^ 2 - 1) ^ 2 + 1 ≤ N ∧ (∀ k, γ k ∈ S) ∧
    (Matrix.of fun k i => (f (γ k) ⊗ₖ (f (γ k)).adjugateᵀ) (c i).1 (c i).2).det ≠ 0 := by
  rw [HasMaximalConjugationSpan, Set.image_image] at b
  obtain ⟨g, f1, -, f3⟩ := Submodule.exists_fun_fin_finrank_span_eq K ((fun a => f a ⊗ₖ (f a).adjugateᵀ) '' S)
  choose n n1 n2 using f1
  let q := (Fintype.equivFin ((Fin r × Fin r) × Fin r × Fin r)).symm
  obtain ⟨ι, o⟩ := k2_rows (.of fun a k => g k (q a).1 (q a).2) fun w o => funext (Fintype.linearIndependent_iff.1 f3 w (Matrix.ext fun a b => by
    simpa [Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm] using congrFun o (q.symm (a, b))))
  refine ⟨_, n, q ∘ ι, b, n1, ?_⟩
  simp only [n2]
  rw [← Matrix.det_transpose] at o
  exact o
theorem coeff_zero_exp_sub_one_and_ne_zero (x0 : l (x i) ≠ 0) : coeff 0 (ex (l (x i)) - 1) = 0 ∧ ex (l (x i)) - 1 ≠ 0 :=
  ⟨by simp [ex, coeff_rescale, -coeff_zero_eq_constantCoeff], fun o => x0 (expSeries_injective ((sub_eq_zero.1 o).trans expSeries_zero₃.symm))⟩
end ProPGrothendieck.HyperbolicCurves
