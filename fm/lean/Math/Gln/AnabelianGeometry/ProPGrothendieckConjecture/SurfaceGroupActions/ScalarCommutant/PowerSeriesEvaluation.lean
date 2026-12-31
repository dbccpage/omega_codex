import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.Evaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.IntegralSeries
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.SeriesCocycles.BoundedTraces

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (ConvergesOnOpenPolydisc₄ openPolydiscSubalgebra polydiscEvalAlgHom polydiscEval₂ monomialValue₂ hasSum_polydiscEval gw_of_norm_coeff_le_one eq_zero_of_polydiscEval_eq_zero_near gw_add₂ gw_mul₂ gw_C polydiscEval_add polydiscEval_mul polydiscEval_C norm_monomialValue_le)
variable {p : ℕ} [Fact p.Prime]
theorem norm_rootOfUnity_sub_one_lt_one (η : rootsOfUnity p ℂ_[p]) : ‖(η.1 : ℂ_[p]) - 1‖ < 1 := PadicSimpsonCocycles.kf_root (m := 1) (by rw [pow_one]; exact (mem_rootsOfUnity' _ _).1 η.2)
theorem norm_mul_sub_one_lt_one₆ {a b : ℂ_[p]} (h : ‖a - 1‖ < 1) (k : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  rw [show a * b - 1 = (a - 1) * (b - 1) + ((a - 1) + (b - 1)) by ring]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h k)))
  rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h k.le
def tlE (f : PS p Unit) (u : ℂ_[p]) : ℂ_[p] := polydiscEval₂ f fun _ => u - 1
theorem series_eq_of_eval_eq_on_disc {f g : PS p Unit} (a : ConvergesOnOpenPolydisc₄ f) (b : ConvergesOnOpenPolydisc₄ g) (h : ∀ u, ‖u - 1‖ < 1 → tlE f u = tlE g u) : f = g := by
  have c : ConvergesOnOpenPolydisc₄ (f - g) := (openPolydiscSubalgebra p Unit).sub_mem a b
  refine sub_eq_zero.1 (eq_zero_of_polydiscEval_eq_zero_near c (t := 0) (by simp) zero_lt_one fun s hs => ?_)
  have := h (s () + 1) (by simpa using (hs ()).2)
  simp only [tlE, add_sub_cancel_right] at this
  have e := polydiscEval_add c b fun i => (hs i).2
  rw [sub_add_cancel, show polydiscEval₂ f s = polydiscEval₂ g s from this] at e
  exact right_eq_add.1 e
def isRootOfUnityGermFamily (f : rootsOfUnity p ℂ_[p] → PS p Unit) : Prop := (∀ ζ, ConvergesOnOpenPolydisc₄ (f ζ)) ∧ ∀ η ζ u, ‖u - 1‖ < 1 → tlE (f (η * ζ)) u = tlE (f ζ) (η.1 * u)
variable (p) in
def rootOfUnityGermSubalgebra : Subalgebra ℂ_[p] (PS p Unit) where
  carrier := {f | ∃ g, isRootOfUnityGermFamily g ∧ g 1 = f}
  mul_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f * g, ⟨fun ζ => gw_mul₂ (a.1 ζ) (b.1 ζ), fun η ζ u h => (polydiscEval_mul (a.1 _) (b.1 _) fun _ => h).trans
      ((congrArg₂ _ (a.2 η ζ u h) (b.2 η ζ u h)).trans (polydiscEval_mul (a.1 _) (b.1 _) fun _ => norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) h).symm)⟩, rfl⟩
  add_mem' := by
    rintro _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩
    exact ⟨f + g, ⟨fun ζ => gw_add₂ (a.1 ζ) (b.1 ζ), fun η ζ u h => (polydiscEval_add (a.1 _) (b.1 _) fun _ => h).trans
      ((congrArg₂ _ (a.2 η ζ u h) (b.2 η ζ u h)).trans (polydiscEval_add (a.1 _) (b.1 _) fun _ => norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) h).symm)⟩, rfl⟩
  algebraMap_mem' c := ⟨fun _ => MvPowerSeries.C c, ⟨fun _ => gw_C c, fun _ _ _ _ => (polydiscEval_C _ _).trans (polydiscEval_C _ _).symm⟩, rfl⟩
theorem isRootOfUnityGermFamily.sh {f} (h : isRootOfUnityGermFamily (p := p) f) (ε) : isRootOfUnityGermFamily fun ζ => f (ε * ζ) := ⟨fun _ => h.1 _, fun η ζ u k => by simp only [mul_left_comm ε]; exact h.2 _ _ u k⟩
theorem isRootOfUnityGermFamily.C (c : ℂ_[p]) : isRootOfUnityGermFamily fun _ => MvPowerSeries.C c := ⟨fun _ => gw_C c, fun _ _ _ _ => (polydiscEval_C _ _).trans (polydiscEval_C _ _).symm⟩
theorem eval_smul_on_disc {f : PS p Unit} (h : ConvergesOnOpenPolydisc₄ f) (c : ℂ_[p]) {u} (k : ‖u - 1‖ < 1) : tlE (c • f) u = c * tlE f u := by
  rw [MvPowerSeries.smul_eq_C_mul, tlE, polydiscEval_mul (gw_C c) h fun _ => k, polydiscEval_C, tlE]
theorem isRootOfUnityGermFamily.sm {f} (h : isRootOfUnityGermFamily (p := p) f) (c : ℂ_[p]) : isRootOfUnityGermFamily fun ζ => c • f ζ :=
  ⟨fun ζ => (openPolydiscSubalgebra p Unit).smul_mem (h.1 ζ) c, fun η ζ u k => by rw [eval_smul_on_disc (h.1 _) c k, eval_smul_on_disc (h.1 _) c (norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k), h.2 η ζ u k]⟩
theorem isRootOfUnityGermFamily_smul_one_add_X : isRootOfUnityGermFamily fun ζ : rootsOfUnity p ℂ_[p] => (ζ.1 : ℂ_[p]) • (1 + MvPowerSeries.X ()) := by
  classical
  have g : ConvergesOnOpenPolydisc₄ (MvPowerSeries.X () : PS p Unit) := gw_of_norm_coeff_le_one (SurfaceGroupOuterActions.M.s3_X ())
  have g1 : ConvergesOnOpenPolydisc₄ (1 + MvPowerSeries.X () : PS p Unit) := gw_add₂ (openPolydiscSubalgebra p Unit).one_mem g
  have e : ∀ u : ℂ_[p], ‖u - 1‖ < 1 → tlE (1 + MvPowerSeries.X ()) u = u := fun u k => by
    rw [tlE, polydiscEval_add (openPolydiscSubalgebra p Unit).one_mem g fun _ => k, B.polydiscEval_one, polydiscEval₂, tsum_eq_single (.single () 1) fun I hI => by
      rw [show (MvPowerSeries.X () : PS p Unit) I = 0 from (MvPowerSeries.coeff_X I ()).trans (if_neg hI), zero_mul],
      show (MvPowerSeries.X () : PS p Unit) _ = 1 from (MvPowerSeries.coeff_X _ ()).trans (if_pos rfl)]
    simp [monomialValue₂]
  refine ⟨fun ζ => (openPolydiscSubalgebra p Unit).smul_mem g1 _, fun η ζ u k => ?_⟩
  rw [eval_smul_on_disc g1 _ k, eval_smul_on_disc g1 _ (norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k), e u k, e _ (norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k)]
  simp only [Subgroup.coe_mul, Units.val_mul]; ring
theorem exists_action_rootOfUnityGermSubalgebra : ∃ τ : rootsOfUnity p ℂ_[p] →* (rootOfUnityGermSubalgebra p ≃ₐ[ℂ_[p]] rootOfUnityGermSubalgebra p), ∀ f, isRootOfUnityGermFamily f → ∀ ζ, ∃ h : f ζ ∈ rootOfUnityGermSubalgebra p, ∀ η, (τ η ⟨_, h⟩).1 = f (η * ζ) := by
  have m : ∀ {f}, isRootOfUnityGermFamily f → ∀ ζ, f ζ ∈ rootOfUnityGermSubalgebra p := fun h ζ => ⟨_, h.sh ζ, by rw [mul_one]⟩
  choose g g1 g2 using fun f : rootOfUnityGermSubalgebra p => f.2
  have w : ∀ f : rootOfUnityGermSubalgebra p, ConvergesOnOpenPolydisc₄ f.1 := fun f => g2 f ▸ (g1 f).1 1
  have x : ∀ a b : rootOfUnityGermSubalgebra p, (∀ u, ‖u - 1‖ < 1 → tlE a.1 u = tlE b.1 u) → a = b := fun a b h => Subtype.ext (series_eq_of_eval_eq_on_disc (w a) (w b) h)
  obtain ⟨S, s⟩ : ∃ S : rootsOfUnity p ℂ_[p] → rootOfUnityGermSubalgebra p → rootOfUnityGermSubalgebra p, ∀ η f u, ‖u - 1‖ < 1 → tlE (S η f).1 u = tlE f.1 (η.1 * u) :=
    ⟨fun η f => ⟨_, m (g1 f) (η * 1)⟩, fun η f u k => g2 f ▸ (g1 f).2 η 1 u k⟩
  have s1 : ∀ f, S 1 f = f := fun f => x _ _ fun u k => by simp [s _ _ u k]
  have s2 : ∀ η ζ f, S η (S ζ f) = S (η * ζ) f := fun η ζ f => x _ _ fun u k => by
    rw [s _ _ u k, s _ _ u k, s _ _ _ (norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k), Subgroup.coe_mul, Units.val_mul, mul_left_comm, mul_assoc]
  let T (η) : rootOfUnityGermSubalgebra p ≃ₐ[ℂ_[p]] rootOfUnityGermSubalgebra p :=
    { toFun := S η
      invFun := S η⁻¹
      left_inv f := by rw [s2, inv_mul_cancel, s1]
      right_inv f := by rw [s2, mul_inv_cancel, s1]
      map_mul' a b := x _ _ fun u k => (s _ _ u k).trans ((polydiscEval_mul (w a) (w b) fun _ => norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k).trans
        ((congrArg₂ _ (s _ _ u k) (s _ _ u k)).symm.trans (polydiscEval_mul (w _) (w _) fun _ => k).symm))
      map_add' a b := x _ _ fun u k => (s _ _ u k).trans ((polydiscEval_add (w a) (w b) fun _ => norm_mul_sub_one_lt_one₆ (norm_rootOfUnity_sub_one_lt_one η) k).trans
        ((congrArg₂ _ (s _ _ u k) (s _ _ u k)).symm.trans (polydiscEval_add (w _) (w _) fun _ => k).symm))
      commutes' c := x _ _ fun u k => (s _ _ u k).trans ((polydiscEval_C _ _).trans (polydiscEval_C _ _).symm) }
  exact ⟨.mk' T fun η ζ => AlgEquiv.ext fun f => (s2 η ζ f).symm, fun f h ζ => ⟨m h ζ, fun η => series_eq_of_eval_eq_on_disc (w _) (h.1 _) fun u k => (s η _ u k).trans (h.2 η ζ u k).symm⟩⟩
variable {X : Fr p} {ι : Type} {δ : ℝ} {u : ι → ℝ} {f : ι → X.F}
theorem norm_le_of_hasAugmentationDecay {M ε} {f : X.F} (a : HasAugmentationDecay M ε f) (q) : ‖f q‖ ≤ M := by simpa [IteratedDifference₂] using a.2 [] q
theorem hasAugmentationDecay_tsum (h : ∀ k, HasAugmentationDecay (u k) δ (f k)) (s : Summable u) : HasAugmentationDecay (∑' k, u k) δ fun q => ∑' k, f k q := by
  have d : ∀ (l : List X.Q) y, HasSum (fun k => IteratedDifference₂ l (f k) y) (IteratedDifference₂ l (fun q => ∑' k, f k q) y) := fun l => l.rec (fun y => (s.of_norm_bounded fun k => norm_le_of_hasAugmentationDecay (h k) y).hasSum) fun _ _ i y => (i _).sub (i y)
  exact ⟨continuous_tsum (fun k => (h k).1) s fun k => norm_le_of_hasAugmentationDecay (h k), fun l y => (d l y).norm_le_of_bounded (s.hasSum.mul_right _) fun k => (h k).2 l y⟩
theorem hasSum_operator_tsum₂ {T : X.F → X.F} (o : EvOp T) (d : δ < 1) (h : ∀ k, HasAugmentationDecay (u k) δ (f k)) (s : Summable u) (q) : HasSum (fun k => T (f k) q) (T (fun q => ∑' k, f k q) q) := by
  obtain ⟨ε, -, C, g⟩ := o.bd δ d
  obtain ⟨L, e⟩ := o.lin
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) (by simpa using (tendsto_tsum_compl_atTop_zero u).const_mul C))
  have t := hasAugmentationDecay_tsum (fun k : {x // x ∉ N} => h k) (s.subtype _)
  rw [e _ ⟨_, δ, d, hasAugmentationDecay_tsum h s⟩, show (fun q => ∑' k, f k q) = ∑ k ∈ N, f k + fun q => ∑' k : {x // x ∉ N}, f k q from funext fun q => by
    rw [Pi.add_apply, Finset.sum_apply, (s.of_norm_bounded fun k => norm_le_of_hasAugmentationDecay (h k) q).sum_add_tsum_subtype_compl], map_add, map_sum, Pi.add_apply, Finset.sum_apply, ← e _ ⟨_, δ, d, t⟩]
  simp only [fun k => e _ ⟨_, δ, d, h k⟩]
  rw [sub_add_cancel_left, norm_neg]
  exact norm_le_of_hasAugmentationDecay (g _ _ t) q
theorem eval_coeffwise_operator_eq_operator_eval {T : X.F → X.F} (o : EvOp T) {F : X.Q → PS p Unit} (h : ∀ r < (1 : ℝ), 0 < r → ∃ M, ∃ δ < 1, ∀ I : Unit →₀ ℕ, HasAugmentationDecay (M * r⁻¹ ^ I.degree) δ fun q => F q I) (y) :
    ConvergesOnOpenPolydisc₄ (SurfaceGroupOuterActions.M.cf T F y) ∧ ∀ u, ‖u - 1‖ < 1 → tlE (SurfaceGroupOuterActions.M.cf T F y) u = T (fun q => tlE (F q) u) y := by
  refine ⟨fun r a b => ?_, fun v k => ?_⟩
  · obtain ⟨M, δ, c, d⟩ := h r a b
    obtain ⟨ε, -, C, g⟩ := o.bd δ c
    exact ⟨C * M, fun I => mul_assoc C M _ ▸ norm_le_of_hasAugmentationDecay (g _ _ (d I)) y⟩
  obtain ⟨r, r0, r1⟩ := exists_between k
  have r2 := (norm_nonneg _).trans_lt r0
  obtain ⟨M, δ, d, a⟩ := h r r1 r2
  have s : Summable fun I : Unit →₀ ℕ => ‖monomialValue₂ (fun _ => v - 1) I‖ * (M * r⁻¹ ^ I.degree) :=
    (((summable_geometric_of_lt_one (by positivity) ((div_lt_one r2).2 r0)).mul_left M).comp_injective (i := fun I : Unit →₀ ℕ => I ()) fun _ _ e => Finsupp.ext fun _ => e).congr fun I => by
      simp [monomialValue₂, Finsupp.degree_eq_sum, div_eq_mul_inv, mul_pow]; ring
  have := (hasSum_operator_tsum₂ o d (fun I => hasAugmentationDecay_smul (monomialValue₂ (fun _ => v - 1) I) (a I)) s y).tsum_eq
  simp only [fun c I => o.smul c _ ⟨_, δ, d, a I⟩, Pi.smul_apply, smul_eq_mul, mul_comm (monomialValue₂ _ _)] at this
  exact this
end ProPGrothendieck.SurfaceGroupOuterActions.K
