import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.ChangeOfVariables
import Gln.AbelianVarieties.MumfordTate.TateForms.Algebra.Polynomials.HomogeneousPowerSeries

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
abbrev SS (s n : ℕ) := MvPowerSeries (Fin s) (PS n ℂ)
section
variable {s n : ℕ} {x : Fin s → ℂ} {H H' : (Fin n → ℂ) × (Fin s → ℂ) → ℂ}
def sl : MvPowerSeries (Fin n ⊕ Fin s) ℂ →ₐ[ℂ] SS s n := MumfordTateTateForms.LU.sl_ex.choose
def lf (x : Fin s → ℂ) (p : Fin n ⊕ Fin s → ℂ) : (Fin n → ℂ) × (Fin s → ℂ) := (p ∘ .inl, x + 𝔱⁻¹ • p ∘ .inr)
def bi (x : Fin s → ℂ) (H : (Fin n → ℂ) × (Fin s → ℂ) → ℂ) : SS s n := sl (tc fun p => H (lf x p))
theorem auxLinearForm_zero : lf (n := n) x 0 = (0, x) := Prod.ext rfl (by ext; simp [lf])
theorem analyticAt_recentre (p) : AnalyticAt ℂ (lf (n := n) x) p := .prod (.pi fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Sum.inl i)).analyticAt p)
  (.pi fun i => analyticAt_const.add (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Sum.inr i)).analyticAt p)))
theorem analyticAt_comp_recentre (h : AnalyticAt ℂ H (0, x)) : AnalyticAt ℂ (fun p => H (lf x p)) 0 := .comp (g := H) (auxLinearForm_zero (x := x) ▸ h) (analyticAt_recentre 0)
theorem bi_congr (h : H =ᶠ[𝓝 (0, x)] H') : bi x H = bi x H' :=
  congrArg sl (MumfordTateTateForms.taylorSeries_congr₂ (Tendsto.eventually (auxLinearForm_zero (x := x) ▸ (analyticAt_recentre 0).continuousAt.tendsto) h))
theorem bi_mul (h : AnalyticAt ℂ H (0, x)) (h' : AnalyticAt ℂ H' (0, x)) : bi x (fun p => H p * H' p) = bi x H * bi x H' := by
  rw [bi, MumfordTateTateForms.taylorSeries_mul₄ (analyticAt_comp_recentre h) (analyticAt_comp_recentre h'), map_mul]; rfl
theorem bi_sub (h : AnalyticAt ℂ H (0, x)) (h' : AnalyticAt ℂ H' (0, x)) : bi x (fun p => H p - H' p) = bi x H - bi x H' := by
  rw [bi, MumfordTateTateForms.taylorSeries_sub (analyticAt_comp_recentre h) (analyticAt_comp_recentre h'), map_sub]; rfl
theorem bi_sum {J : Type} (t : Finset J) {H : J → _} (h : ∀ i ∈ t, AnalyticAt ℂ (H i) ((0 : Fin n → ℂ), x)) :
    bi x (fun p => ∑ i ∈ t, H i p) = ∑ i ∈ t, bi x (H i) := by
  simp only [bi, ← map_sum]
  exact congrArg _ (MvPowerSeries.ext fun d => by simpa using MumfordTateTateForms.taylorCoeff_sum t 1 _ (fun i m => analyticAt_comp_recentre (h i m)) d)
theorem bi_coeff (h : AnalyticAt ℂ H (0, x)) (d) : coeff d (bi x H) = tc fun ξ => coeff d (tc fun y => H (ξ, x + 𝔱⁻¹ • y)) :=
  MvPowerSeries.ext fun β => (MumfordTateTateForms.LU.sl_ex.choose_spec _ d β).trans (MumfordTateTateForms.taylorCoeff_sumElim (analyticAt_comp_recentre h) β d).symm
theorem bi_fst {f : (Fin n → ℂ) → ℂ} (h : AnalyticAt ℂ f 0) : bi x (fun p => f p.1) = .C (tc f) := MvPowerSeries.ext fun d => by
  rw [bi_coeff (H := fun p => f p.1) (h.comp (f := Prod.fst) analyticAt_fst)]
  simp only [MumfordTateTateForms.taylorSeries_const₂, MvPowerSeries.coeff_C]
  split_ifs; exacts [rfl, (MumfordTateTateForms.taylorSeries_const₂ 0).trans (map_zero _)]
theorem bi_const (r : ℂ) : bi (n := n) x (fun _ => r) = .C (.C r) := (bi_fst (f := fun _ => r) analyticAt_const).trans (by rw [MumfordTateTateForms.taylorSeries_const₂])
theorem bi_le {r M : ℝ} (r0 : 0 < r) (h : ∀ p ∈ closedBall (0, x) r, AnalyticAt ℂ H p ∧ ‖H p‖ ≤ M) (d β) :
    ‖coeff β (coeff d (bi x H))‖ ≤ M / r ^ (β.degree + d.degree) := by
  have m : ∀ p, ‖p‖ ≤ r → lf (n := n) x p ∈ closedBall (0, x) r := fun p a => by
    have b := fun i => (norm_le_pi_norm p i).trans a
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_zero_right, lf, dist_self_add_left, norm_smul]
    refine ⟨(pi_norm_le_iff_of_nonneg r0.le).2 fun i => b _, (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((pi_norm_le_iff_of_nonneg r0.le).2 fun i => b _)⟩
    rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
    simpa [abs_of_pos Real.pi_pos] using by linarith [Real.pi_gt_three]
  rw [bi, sl, MumfordTateTateForms.LU.sl_ex.choose_spec]
  refine (MumfordTateTateForms.norm_taylorCoeff_le₃ r0 (fun p a => (h _ (m p (by simpa using a))).1.comp (analyticAt_recentre p)) (fun p a => (h _ (m p a)).2) _).trans_eq ?_
  simp [Finsupp.degree_eq_sum]
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
abbrev FlatFrameBlockIndex (c : Cx A Φ K l k δ Ax) (j : ℕ) := Fin (g + g) → c.Zn j
def px {j : ℕ} (x : c.FlatFrameBlockIndex j) : Fl g := rc (pt (l ^ c.ν j) (8 • x))
def BlockFunction {j : ℕ} (x : c.FlatFrameBlockIndex j) : Fn n := Φ.Y (l ^ c.ν j) (fun i => (x i).val) Φ.o
abbrev FrameJetIndex (v : Win c.F) (o : BoxSides c.b (Fin n)) := (FrameProductIndex v).mul (c.Gx.mul o.ix)
variable (v : Win c.F) (m : SignedMove) (o : BoxSides c.b (Fin n)) (j : ℕ)
structure Flt where
  β : (c.Gx.ι j × c.FlatFrameBlockIndex j → SS (g + g) n) →+* Matrix ((FrameJetIndex v o).ι j) ((FrameJetIndex v o).ι j) ℂ
  cst : ∀ F, β (fun _ => .C F) = (1 : Matrix ((FrameProductIndex v).ι j) _ ℂ) ⊗ₖ ((1 : Matrix (c.Gx.ι j) _ ℂ) ⊗ₖ jm (o.e j) F)
  chr : ∀ lam : ℕ → Fin (g + g) → ℤ, β (fun b => bi (px b.2) fun p => Complex.exp (𝔱 * (zc (lam j) ⬝ᵥ p.2))) =
    both v ℂ (shE m fun j => Φ.E⁻¹ *ᵥ lam j) j ⊗ₖ (1 : Matrix ((c.Gx.mul o.ix).ι j) _ ℂ)
  rk : ∀ B : Finset (c.FlatFrameBlockIndex j), (β fun b => if b.2 ∈ B then 1 else 0).rank * card (c.FlatFrameBlockIndex j) ≤ B.card * card ((FrameJetIndex v o).ι j)
  ent : ∀ G (M : ℝ), 0 ≤ M → (∀ b (d : _ →₀ ℕ) (i : _ →₀ ℕ), d.degree ≤ c.wt (Rc.pw v 1) j → (∀ s, i s < o.e j s) → ‖coeff i (coeff d (G b))‖ ≤ M) →
    ∀ y x, ‖β G y x‖ ≤ M * Real.exp (c.wt (Rc.pw v 1) j * c.τ j ^ 2)
variable {v m o j}
def Flt.Hat (F : Flt v m o j) (z : Φ.T) (Ψ : c.cov.CoverModuleFamily (c.Gx.mul o.ix)) (D : ℕ → ℕ) : Prop := ∃ ε : c.Gx.ι j × c.FlatFrameBlockIndex j → ℂ, (∀ b, ‖ε b‖ = 1) ∧
  ∀ a : ℕ → Fin c.gens.κ → ℕ, (∀ s, a j s ≤ D j) → ∃ G, rd v z o j * (onM Ψ (moveMonomialMatrix v m (c.τ * D) a) j).map (algebraMap K ℂ) = F.β G * rd v z o j ∧
    ∀ b, Φ.Ψ Φ.o (px b.2) z 0 ≠ 0 → G b = bi (px b.2) fun p =>
      card (c.FlatFrameBlockIndex j) * (ε b * BlockFunction b.2 (Φ.sec z p.1)) ^ (c.τ j * D j) * ∏ s, c.gens.fn s p.2 (Φ.sec z p.1) ^ a j s
variable (c) in
def Flats : Prop := ∀ v, c.WindowInRange v → ∀ m : SignedMove, m.IsAdmissibleMove δ → ∀ z ∈ c.Z, ∀ o w Ψ (D : ℕ → ℕ), IsJet z o w Ψ → Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·) →
  ∀ᶠ j in c.UU, ∃ F : Flt v m o j, F.Hat z Ψ D
end Cx

end TranscendenceDegreeOne.E
