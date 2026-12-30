import Gln.GaussianModel.AllRanks.Chain.Framed
import Mathlib.Algebra.Module.ZLattice.Summable

noncomputable section

namespace Grand

open MeasureTheory Filter Topology 𝔸 Real
open Matrix hiding vec

variable {n j : ℕ} {N : Window} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[ext] structure BlurredBall (n j : ℕ) extends BallForms n j where
  gf : Matrix (Fin n) (Fin j) Zhat
  primitive : ∃ h : Matrix (Fin j) (Fin n) Zhat, h * gf = 1

theorem Chain.integral_mulVec_mem (A : Matrix (Fin n) (Fin j) Zhat) {y : Fin j → 𝔸f} {d : ℚ} (h : y ∈ lattice (Fin j) d) :
    A.map Zhat.subtype *ᵥ y ∈ lattice (Fin n) d :=
  mem_lattice.2 fun i => one_mul d ▸ dotProduct_mem (mem_lattice_one.2 fun k => (A i k).2) h

namespace BlurredBall

variable (b : BlurredBall n j)

def fin : (Fin j → ℚ) →ₗ[ℚ] Fin n → 𝔸f := (b.gf.map Zhat.subtype).mulVecLin.restrictScalars ℚ ∘ₗ ratToFinite

theorem fin_apply (t) : b.fin t = b.gf.map Zhat.subtype *ᵥ ratToFinite t := rfl

theorem exists_retraction : ∃ h : Matrix (Fin j) (Fin n) Zhat, ∀ t, h.map Zhat.subtype *ᵥ b.fin t = ratToFinite t :=
  b.primitive.imp fun h e t => by rw [fin_apply, mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]

theorem injective_fin : Function.Injective b.fin := fun s t e => have ⟨_, h⟩ := b.exists_retraction; ratToFinite_injective (by rw [← h, e, h])

theorem fin_mem_lattice {t : Fin j → ℚ} {d : ℚ} : b.fin t ∈ lattice (Fin n) d ↔ ∃ m : Fin j → ℤ, t = fun i => d * m i := by
  obtain ⟨h, e⟩ := b.exists_retraction
  have : b.fin t ∈ lattice (Fin n) d ↔ ratToFinite t ∈ lattice _ d := ⟨fun m => e t ▸ Chain.integral_mulVec_mem h m, Chain.integral_mulVec_mem _⟩
  rw [this, ratToFinite_mem_lattice, Classical.skolem]; simp only [funext_iff, eq_comm]

def measure : Measure (Fin n → 𝔸) := .sum fun t : Fin j → ℚ =>
  ENNReal.ofReal (exp (-π * b.quad fun i => t i)) • (BallForms.gauss b.q').map fun v => vec (b.pos (fun i => t i) + v) (b.fin t)

theorem summable_int_weight (j : ℕ) : Summable fun m : Fin j → ℤ => ((1 + ‖fun i => (m i : ℝ)‖) ^ (j + 1))⁻¹ := by
  let L := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin j)))
  let f (m : Fin j → ℤ) : L := ⟨fun i => m i, ((Pi.basisFun ℝ (Fin j)).mem_span_iff_repr_mem ℤ _).2 fun i => ⟨m i, by simp⟩⟩
  have i : f.Injective := fun a b e => by simpa [f, funext_iff] using e
  refine ((ZLattice.summable_norm_pow_inv L (j + 1) (by simp [L, ZLattice.rank ℝ])).comp_injective i).of_norm_bounded_eventually ?_
  filter_upwards [i.tendsto_cofinite.eventually (eventually_cofinite_ne 0)] with m z
  have := norm_pos_iff.2 z
  rw [norm_of_nonneg (by positivity), Function.comp_apply, inv_pow]; gcongr; exact le_add_of_nonneg_left zero_le_one

theorem exists_summable_bound (φ : Test (Fin n) E) {β : ℝ} (h : 0 < β) : ∃ (k : ℕ) (D : (Fin j → ℚ) → ℝ), Summable D ∧ (∀ t, 0 ≤ D t) ∧
    ∀ t w, exp (-β * b.quad fun i => (t i : ℚ)) * ‖φ (vec (b.pos (fun i => t i) + w) (b.fin t))‖ ≤ D t * (1 + ‖w‖) ^ k := by
  classical
  obtain ⟨C, c, H⟩ := b.exists_weight_le h (j + 1)
  have s := φ.seminorm_nonneg (2 * (j + 1))
  have l := φ.level_pos
  refine ⟨2 * (j + 1), fun t => C * φ.seminorm (2 * (j + 1)) *
    if b.fin t ∈ lattice _ (φ.level : ℚ)⁻¹ then ((1 + ‖fun i => (t i : ℝ)‖) ^ (j + 1))⁻¹ else 0, .mul_left _ ?_, fun t => by positivity, fun t w => ?_⟩
  · have i : Function.Injective fun (m : Fin j → ℤ) i => (φ.level : ℚ)⁻¹ * m i := fun a b e => by simpa [funext_iff, l.ne'] using e
    refine (i.summable_iff fun t m => ite_eq_right fun a => m ((b.fin_mem_lattice.1 a).imp fun _ => Eq.symm)).1 <|
      ((summable_int_weight j).mul_left ((φ.level : ℝ) ^ (j + 1))).of_nonneg_of_le (fun _ => by dsimp; positivity) fun m => ?_
    rw [Function.comp_apply, ite_eq_left (b.fin_mem_lattice.2 ⟨m, rfl⟩), ← inv_pow, ← inv_pow, ← mul_pow,
      show (fun i => (((φ.level : ℚ)⁻¹ * m i : ℚ) : ℝ)) = (φ.level : ℝ)⁻¹ • fun i => (m i : ℝ) by ext; simp, norm_smul, norm_inv, Real.norm_natCast]
    gcongr; field_simp; gcongr; exact_mod_cast l
  dsimp only; split_ifs with m
  · have A := φ.le_seminorm (2 * (j + 1)) (vec (b.pos (fun i => t i) + w) (b.fin t))
    grw [← A, (le_div_iff₀ (by positivity)).2 (H _ w)]
    rw [real_vec, mul_pow]; apply le_of_eq; ring
  · rw [not_not.1 (mt (φ.hasLevel.support (x := vec (b.pos (fun i => t i) + w) (b.fin t))) m)]; simp

theorem integral_atom {f : (Fin n → 𝔸) → ℝ} (h : Continuous f) (t : Fin j → ℚ) :
    ∫ x, f x ∂ENNReal.ofReal (exp (-π * b.quad fun i => t i)) • (BallForms.gauss b.q').map (fun v => vec (b.pos (fun i => t i) + v) (b.fin t)) =
      b.m (fun i => t i) fun u => f (vec u (b.fin t)) := by
  rw [integral_smul_measure, integral_map (Continuous.aemeasurable (by fun_prop)) h.aestronglyMeasurable, ENNReal.toReal_ofReal (exp_pos _).le]; rfl

theorem integrable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Test (Fin n) E) : Integrable φ b.measure := by
  obtain ⟨k, D, s, -, h⟩ := b.exists_summable_bound φ pi_pos
  refine integrable_sum_measure (fun t => .smul_measure (.of_bound φ.continuous.aestronglyMeasurable _ (.of_forall (φ.norm_le_seminorm 0))) (by simp)) <|
    (s.mul_right (∫ v, (1 + ‖v‖) ^ k ∂BallForms.gauss b.q')).of_nonneg_of_le (fun _ => by positivity) fun t => ?_
  rw [b.integral_atom φ.continuous.norm, BallForms.m, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono_of_nonneg (.of_forall fun _ => by dsimp; positivity) ((BallForms.integrable_moment _ k).const_mul _) (.of_forall (h t))

theorem hasSum_integral (φ : Test (Fin n) ℝ) :
    HasSum (fun t : Fin j → ℚ => b.m (fun i => t i) fun u => φ (vec u (b.fin t))) (∫ x, φ x ∂b.measure) :=
  (hasSum_integral_measure (b.integrable φ)).congr_fun fun t => (b.integral_atom φ.continuous t).symm

theorem lintegral_measure {f : (Fin n → 𝔸) → ENNReal} (h : Measurable f) : ∫⁻ x, f x ∂b.measure =
    ∑' t : Fin j → ℚ, .ofReal (exp (-π * b.quad fun i => t i)) * ∫⁻ v, f (vec (b.pos (fun i => t i) + v) (b.fin t)) ∂BallForms.gauss b.q' := by
  rw [measure, lintegral_sum_measure]
  exact tsum_congr fun t => by rw [lintegral_smul_measure, lintegral_map h (Continuous.measurable (by fun_prop))]; rfl

def flow (a : ℝ) : BlurredBall n j := ⟨b.toBallForms.flow a, b.gf, b.primitive⟩

theorem map_smul_measure {d : ℚ} (h : d ≠ 0) : b.measure.map (d • ·) = (b.flow (log d)).measure := by
  refine Measure.ext_of_lintegral _ fun f m => ?_
  have c : Measurable fun x : Fin n → 𝔸 => d • x := (continuous_const_smul d).measurable
  have z : (d : ℝ) ≠ 0 := mod_cast h
  have e : exp (2 * log d) = (d : ℝ) ^ 2 := by rw [two_mul, exp_add, exp_log_eq_abs z, abs_mul_abs_self, sq]
  rw [lintegral_map m c, b.lintegral_measure (f := fun x => f (d • x)) (m.comp c), lintegral_measure _ m]
  refine (tsum_congr fun t => ?_).trans ((MulAction.toPerm (Units.mk0 d h)).tsum_eq _)
  have r : (fun i => ((d • t) i : ℝ)) = (d : ℝ) • fun i => (t i : ℝ) := by ext; simp
  simp only [MulAction.toPerm_apply, Units.smul_mk0, r]
  congr 1
  · congr 3; simp only [BallForms.quad, flow, BallForms.flow, neg_mul, exp_neg, e, smul_mulVec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp
  · rw [show (b.flow (log d)).q' = exp (2 * log d) • b.q' from rfl, e, ← BallForms.map_smul_gauss b.q'_nonneg,
      lintegral_map (by exact m.comp (Continuous.measurable (by fun_prop))) (by fun_prop)]
    refine lintegral_congr fun v => ?_
    rw [map_smul, map_smul, ← smul_add, Rat.cast_smul_eq_qsmul, vec_smul]; rfl

def frame (N : Window) : FramedBall n N j := ⟨b.toBallForms, ⊥, b.gf.map N.residue⟩

def ratCoord (N : Window) : (b.frame N).Atom →+ Fin j → ℚ := .mk' (fun a i => (N.den : ℚ)⁻¹ * a.1 i) fun _ _ => by ext; simp [mul_add]

theorem injective_ratCoord (N : Window) : Function.Injective (b.ratCoord N) := fun x y e =>
  Prod.ext (funext fun i => by simpa [ratCoord, NeZero.ne N.den] using congrFun e i) (Subsingleton.elim (α := (⊥ : AddSubgroup _)) _ _)

theorem exists_ratCoord {t} : (∃ a, b.ratCoord N a = t) ↔ b.fin t ∈ lattice (Fin n) (N.den : ℚ)⁻¹ :=
  ⟨fun ⟨a, e⟩ => b.fin_mem_lattice.2 ⟨a.1, e.symm⟩, fun h => have ⟨m, e⟩ := b.fin_mem_lattice.1 h; ⟨(m, 0), e.symm⟩⟩

theorem cast_ratCoord (a) : (fun i => (b.ratCoord N a i : ℝ)) = (b.frame N).coord a := by ext; simp [ratCoord, div_eq_inv_mul]

theorem inCell_ratCoord (a) : N.InCell (b.fin (b.ratCoord N a)) ((b.frame N).addr a).2 := by
  convert N.inCell_residue (b.gf *ᵥ fun i => a.1 i) using 1
  · ext i; simp [fin_apply, ratCoord, mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_left_comm]
  · rw [FramedBall.addr_snd, AddSubgroup.mem_bot.1 a.2.2]; ext i; simp [frame, mulVec, dotProduct]

theorem mass_frame {φ : Test (Fin n) ℝ} (h : N.Fits φ) : (b.frame N).ball.mass φ = ∫ x, φ x ∂b.measure := by
  rw [← (b.hasSum_integral φ).tsum_eq, AtomicBall.mass_ball, ← (b.injective_ratCoord N).tsum_eq]
  · exact tsum_congr fun a => by simp only [cast_ratCoord, h.eq (b.inCell_ratCoord a)]; rfl
  · refine fun t z => b.exists_ratCoord.2 (by_contra fun m => z ?_)
    simp [BallForms.m, fun u => not_not.1 (mt (h.support (x := vec u (b.fin t))) m)]

def act (h : GL (Fin n) ℝ) (k : GL (Fin n) Zhat) : BlurredBall n j :=
  ⟨b.toBallForms.act h, k.1 * b.gf, b.primitive.elim fun A e => ⟨A * k⁻¹.1, by rw [Matrix.mul_assoc, ← Matrix.mul_assoc k⁻¹.1, k.inv_mul, Matrix.one_mul, e]⟩⟩

end BlurredBall

end Grand
