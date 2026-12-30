import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory LocalCorrespondence LocalCorrespondence.LF
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCorrespondence
namespace ZetaIntegralConvergence
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.MirabolicRankinSelberg SymplecticTransfer.E2 SymplecticTransfer.LB AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
variable {x : LF} {m n j : ℕ}
theorem uni_mem {u : x.G m} (h : u ∈ UpperUnipotentSubgroup x m) : UniT u := by
  induction h using Subgroup.closure_induction with
  | mem u hu =>
    intro a b hab
    rcases hab.lt_or_eq with l | rfl
    · rw [hu.1 l, Matrix.one_apply_ne l.ne']
    · rw [hu.2, Matrix.one_apply_eq]
  | one => exact UniT.one
  | mul _ _ _ _ h h' => exact h.mul h'
  | inv _ _ h => exact h.inv
theorem abs_zero (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) (f : ℂ → x.G m → ℂ) (h : ∀ s g, f s g = 0) : IntegrableForLargeRe μ f :=
  ⟨0, fun s _ => ⟨fun _ => 0, continuous_const, integrable_zero _ _ _, fun g => (h s g).symm⟩⟩
theorem abs_of (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)) (f : ℂ → x.G m → ℂ)
    (h0 : ∃ c : NNReal, c ≠ 0 ∧ μ = c • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m))
    (h : ∃ c : ℝ, ∀ s : ℂ, c < s.re → Continuous (f s) ∧ (∀ u, UniT u → ∀ g, f s (u * g) = f s g) ∧
      Integrable (f s) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v)) : IntegrableForLargeRe μ f := by
  have _ : BorelSpace (x.G m ⧸ UpperUnipotentSubgroup x m) := ⟨rfl⟩
  have _ : BorelSpace (x.G m) := ⟨rfl⟩
  obtain ⟨c, c0, rfl⟩ := h0
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun s hs => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hb s hs
  have key : ∀ a b : x.G m, QuotientGroup.leftRel (UpperUnipotentSubgroup x m) a b → f s a⁻¹ = f s b⁻¹ := fun a b e => by
    have e' : a⁻¹ * b ∈ UpperUnipotentSubgroup x m := QuotientGroup.leftRel_apply.1 e
    have := h2 _ (uni_mem ((UpperUnipotentSubgroup x m).inv_mem e')) a⁻¹
    rw [← this]; congr 1; group
  let F : x.G m ⧸ UpperUnipotentSubgroup x m → ℂ := Quotient.lift (fun y : x.G m => f s y⁻¹) key
  have Fc : Continuous F := (h1.comp continuous_inv).quotient_lift key
  have Fg : ∀ g : x.G m, F ↑g⁻¹ = f s g := fun g => by
    show f s (g⁻¹)⁻¹ = _
    rw [inv_inv]
  have mq : Measurable fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m) :=
    ((QuotientGroup.continuous_mk).comp continuous_inv).measurable
  refine ⟨F, Fc, ?_, Fg⟩
  rw [show (c • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)) =
    (c : ENNReal) • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m) from rfl]
  refine Integrable.smul_measure ?_ ENNReal.coe_ne_top
  rw [integrable_map_measure Fc.aestronglyMeasurable mq.aemeasurable]
  exact h3.congr (.of_forall fun g => (Fg g).symm)
theorem ev_val (W : x.G n → ℂ) (g : x.G n) : ev W g.val = W g := by
  have d : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [ev, dif_pos d]; congr 1; exact Units.ext rfl
theorem ev_zero (M) : ev (0 : x.G n → ℂ) M = 0 := by
  unfold ev; split_ifs <;> rfl
theorem blk_val (hm : m ≤ n) (g : x.G m) (u : Fin j × Fin m → x.K) :
    LocalCorrespondence.blk n g u = (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm g * lw hm (of fun a b => u (a, b))).val := Matrix.ext fun a b => by
  rw [embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply]
  simp only [LocalCorrespondence.blk, of_apply, one_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp
section rep
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {ψ : AddChar x.K Circle}
theorem ev_blk {ρ : Representation ℂ (GG n x.v) V} {Λ : V →ₗ[ℂ] ℂ} (hm : m ≤ n) (y : V) (g : x.G m)
    (u : Fin j × Fin m → x.K) : ev (Wf ρ Λ y) (LocalCorrespondence.blk n g u) = Wf ρ Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm g * lw hm (of fun a b => u (a, b))) := by
  rw [blk_val hm]; exact ev_val _ _
theorem inner_int {ρ : Representation ℂ (GG n x.v) V} {Λ : V →ₗ[ℂ] ℂ} (D : Ms x) (S : WhittakerFunctionalData ρ ψ Λ) (hj : m + j < n)
    (y : V) (h : x.G m) :
    Integrable (fun u : Fin j × Fin m → x.K => ev (Wf ρ Λ y) (LocalCorrespondence.blk n h u)) (Measure.pi fun _ => D.dx) := by
  have _ : BorelSpace x.K := ⟨rfl⟩
  have _ := D.haar
  have hm : m ≤ n := by omega
  obtain ⟨R, hR⟩ := (x_supp S hm hj j y).exists
  replace hR := fun g x => hR g x fun a e => absurd a.2 (by omega)
  simp only [ev_blk hm]
  have c : Continuous fun u : Fin j × Fin m → x.K => Wf ρ Λ y (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm h * lw hm (of fun a b => u (a, b))) :=
    (S.cont y).comp (continuous_const.mul ((continuous_lowerUnipotent₃ hm).comp (SelfDualMeasureBoxes.curryE (x := x) j m).continuous))
  refine c.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
    ((isCompact_matrixNormBall R).image (SelfDualMeasureBoxes.curryE (x := x) j m).symm.continuous) fun u hu => ?_)
  exact ⟨_, hR h _ hu, rfl⟩
theorem abs_lt {ρ : Representation ℂ (GG n x.v) V} {Λ : V →ₗ[ℂ] ℂ} {ρ' : Representation ℂ (GG m x.v) V'}
    {Λ' : V' →ₗ[ℂ] ℂ} (h2 : JPm) (D : Ms x) (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (hj : m + j < n) (y : V) (y' : V')
    (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m))
    (h0 : ∃ c : NNReal, c ≠ 0 ∧ μ = c • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)) :
    IntegrableForLargeRe μ fun s h => (∫ u : Fin j × Fin m → x.K, ev (Wf ρ Λ y) (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx) *
      Wf ρ' Λ' y' h * (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2) := by
  have hm : m ≤ n := by omega
  have hlt : m < n := by omega
  obtain ⟨z, hz⟩ := (lowerUnipotentIntegral_eq_whittakerFunction S hm hj y).1
  have e : ∀ h : x.G m, (∫ u : Fin j × Fin m → x.K, ev (Wf ρ Λ y) (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx) =
      (selfDualVolume₂ D.ψ ^ (j * m) : ℝ) * Wf ρ Λ z (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hm h) := fun h => by
    rw [(h2 x D).1 j m, ← hz]
    simp only [ev_blk hm]
    rfl
  have cv := convergent_f0 S S' hlt (z, y')
  obtain ⟨b, hb⟩ := ev_lR.1 (cv.int (((n : ℂ) - m) / 2))
  refine abs_of μ _ h0 ⟨b, fun s hs => ?_⟩
  have e2 : (fun h : x.G m => (∫ u : Fin j × Fin m → x.K, ev (Wf ρ Λ y) (LocalCorrespondence.blk n h u) ∂Measure.pi fun _ => D.dx) *
      Wf ρ' Λ' y' h * (‖h.val.det‖ : ℂ) ^ (s - ((n : ℂ) - m) / 2)) = fun h =>
      (selfDualVolume₂ D.ψ ^ (j * m) : ℝ) * (f0 ρ Λ ρ' Λ' hm (z, y') h * nd (s - ((n : ℂ) - m) / 2) h) := funext fun h => by
    rw [e, f0, nd]; ring
  rw [e2]
  refine ⟨continuous_const.mul (cv.1.mul (continuous_normDetPow _)), fun u hu g => ?_, (hb s hs).const_mul _⟩
  refine (congrFun e2 (u * g)).trans (Eq.trans ?_ (congrFun e2 g).symm)
  show ((selfDualVolume₂ D.ψ ^ (j * m) : ℝ) : ℂ) * (f0 ρ Λ ρ' Λ' hm (z, y') (u * g) * nd (s - ((n : ℂ) - m) / 2) (u * g)) =
    ((selfDualVolume₂ D.ψ ^ (j * m) : ℝ) : ℂ) * (f0 ρ Λ ρ' Λ' hm (z, y') g * nd (s - ((n : ℂ) - m) / 2) g)
  rw [cv.2.1 u hu g, normDetPow_mul, show nd (s - ((n : ℂ) - m) / 2) u = 1 by simp [nd, hu.det], one_mul]
theorem abs_eq {k : ℕ} {ρ : Representation ℂ (GG (k + 1) x.v) V} {Λ : V →ₗ[ℂ] ℂ}
    {ρ' : Representation ℂ (GG (k + 1) x.v) V'} {Λ' : V' →ₗ[ℂ] ℂ} (S : WhittakerFunctionalData ρ ψ Λ) (S' : WhittakerFunctionalData ρ' ψ⁻¹ Λ') (y : V) (y' : V')
    (φ : (Fin (k + 1) → x.K) → ℂ) (hl : IsLocallyConstant φ) (hs : HasCompactSupport φ)
    (μ : Measure (x.G (k + 1) ⧸ UpperUnipotentSubgroup x (k + 1)))
    (h0 : ∃ c : NNReal, c ≠ 0 ∧ μ = c • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN (k + 1) x.v).map
      fun g : x.G (k + 1) => ((g⁻¹ : x.G (k + 1)) : x.G (k + 1) ⧸ UpperUnipotentSubgroup x (k + 1))) :
    IntegrableForLargeRe μ fun s g => Wf ρ Λ y g * Wf ρ' Λ' y' g * φ (g.val (Fin.last k)) * (‖g.val.det‖ : ℂ) ^ s := by
  have cv := convergent_fE S S' (y, y', ⟨φ, hl, hs⟩)
  obtain ⟨b, hb⟩ := ev_lR.1 (cv.int 0)
  refine abs_of μ _ h0 ⟨b, fun s hs' => ?_⟩
  have e2 : (fun g : x.G (k + 1) => Wf ρ Λ y g * Wf ρ' Λ' y' g * φ (g.val (Fin.last k)) * (‖g.val.det‖ : ℂ) ^ s) =
      fun g => fE ρ Λ ρ' Λ' (y, y', ⟨φ, hl, hs⟩) g * nd (s - 0) g := funext fun g => by
    rw [fE, nd, sub_zero]
    congr 2
    exact congrArg φ (funext fun b => (LocalHarmonicAnalysis.MirabolicRankinSelberg.lastBasisVector_vecMul₂ g.val b).symm)
  rw [e2]
  refine ⟨cv.1.mul (continuous_normDetPow _), fun u hu g => ?_, hb s hs'⟩
  refine (congrFun e2 (u * g)).trans (Eq.trans ?_ (congrFun e2 g).symm)
  show fE ρ Λ ρ' Λ' (y, y', ⟨φ, hl, hs⟩) (u * g) * nd (s - 0) (u * g) = fE ρ Λ ρ' Λ' (y, y', ⟨φ, hl, hs⟩) g * nd (s - 0) g
  rw [cv.2.1 u hu g, normDetPow_mul, show nd (s - 0) u = 1 by simp [nd, hu.det], one_mul]
theorem exists_whittakerFunctional_of_mem (I : GenericInducedData) (σ : Irr x n) {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (hc : Continuous ψ) (h1 : ψ ≠ 1) (z : W ≠ 0) :
    ∃ (Λ : σ.V →ₗ[ℂ] ℂ) (_ : WhittakerFunctionalData σ.rp.π ψ Λ) (y : σ.V), W = Wf σ.rp.π Λ y := by
  rw [I.wh] at hW
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic hc h1 (I.good x n σ) ⟨W, hW, z⟩
  obtain ⟨y, e⟩ := S.wh.1 hW
  exact ⟨Λ, S, y, e⟩
end rep
end ZetaIntegralConvergence
open ZetaIntegralConvergence in
theorem converge (I : GenericInducedData) (h2 : JPm) (h0 : ∀ (x : LF) (m : ℕ) (μ : Measure (x.G m ⧸ UpperUnipotentSubgroup x m)), IsInvariantRadonMeasure μ →
    ∃ c : NNReal, c ≠ 0 ∧ μ = c • (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN m x.v).map fun g : x.G m => ((g⁻¹ : x.G m) : x.G m ⧸ UpperUnipotentSubgroup x m)) : Converge := by
  intro x D ψ hc h1
  have hc' : Continuous ⇑(ψ⁻¹) := LocalHarmonicAnalysis.MirabolicRankinSelberg.cont_inv hc
  have h1' : ψ⁻¹ ≠ 1 := inv_ne_one.2 h1
  refine ⟨fun n m j σ τ μ hμ hj W hW W' hW' => ?_, fun n σ τ μ hμ W hW W' hW' φ hl hs => ?_⟩
  · by_cases z : W = 0
    · subst z
      refine ⟨fun h => ?_, abs_zero _ _ fun s g => by simp [ev_zero]⟩
      simp only [ev_zero]
      exact integrable_zero _ _ _
    obtain ⟨Λ, S, y, rfl⟩ := exists_whittakerFunctional_of_mem I σ hW hc h1 z
    refine ⟨inner_int D S hj y, ?_⟩
    by_cases z' : W' = 0
    · subst z'
      exact abs_zero _ _ fun s g => by simp
    obtain ⟨Λ', S', y', rfl⟩ := exists_whittakerFunctional_of_mem I τ hW' hc' h1' z'
    exact abs_lt h2 D S S' hj y y' μ (h0 x m μ hμ)
  · by_cases z : W = 0
    · subst z
      exact abs_zero _ _ fun s g => by simp
    by_cases z' : W' = 0
    · subst z'
      exact abs_zero _ _ fun s g => by simp
    obtain ⟨Λ, S, y, rfl⟩ := exists_whittakerFunctional_of_mem I σ hW hc h1 z
    obtain ⟨Λ', S', y', rfl⟩ := exists_whittakerFunctional_of_mem I τ hW' hc' h1' z'
    exact abs_eq S S' y y' φ hl hs μ (h0 x _ μ hμ)
end LocalCorrespondence
end
