import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.LevelAndConductorCount
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def cv (a : LieAlgebraBasisIndex k r) (g : RamanujanSelberg.G k r) (t : ℝ) : RamanujanSelberg.G k r :=
  g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit

def Dif (N : ℕ) (f : RamanujanSelberg.G k r → ℂ) : Prop := ∀ l : List (LieAlgebraBasisIndex k r), l.length < N → ∀ (a : LieAlgebraBasisIndex k r) g,
  DifferentiableAt ℝ (fun t : ℝ => der l f (cv a g t)) 0

theorem der_cons (a : LieAlgebraBasisIndex k r) (l : List (LieAlgebraBasisIndex k r)) (f : RamanujanSelberg.G k r → ℂ) :
    der (a :: l) f = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l f) := rfl

theorem lie_eq (a : LieAlgebraBasisIndex k r) (F : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X F g = deriv (fun t : ℝ => F (cv a g t)) 0 := rfl

theorem der_nil (f : RamanujanSelberg.G k r → ℂ) : der [] f = f := rfl

theorem differentiable_of_sobolev (Z : Fix k r) {N : ℕ} {B : ℝ} {f : RamanujanSelberg.G k r → ℂ} (h : Z.Sob N B f) : Dif N f :=
  fun l hl a g => (h l hl.le).2.2 hl a g

def ev (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) : ℂ :=
  (O.map fun p => p.1 * der p.2 f g).sum

theorem ev_nil (f : RamanujanSelberg.G k r → ℂ) : ev [] f = fun _ => 0 := by
  funext g; simp [ev]

theorem ev_cons (p : ℂ × List (LieAlgebraBasisIndex k r)) (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (p :: O) f g = p.1 * der p.2 f g + ev O f g := by
  simp [ev]

theorem hasDeriv_ev {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : Dif N f) (O : List (ℂ × List (LieAlgebraBasisIndex k r)))
    (hO : ∀ p ∈ O, p.2.length < N) (a : LieAlgebraBasisIndex k r) (g : RamanujanSelberg.G k r) :
    HasDerivAt (fun t : ℝ => ev O f (cv a g t)) (ev (O.map fun p => (p.1, a :: p.2)) f g) 0 := by
  induction O with
  | nil => simp only [ev_nil, List.map_nil]; exact hasDerivAt_const _ _
  | cons p O ih =>
    have h1 := (hf p.2 (hO p (by simp)) a g).hasDerivAt.const_mul p.1
    have h2 := ih (fun q hq => hO q (by simp [hq]))
    have e : (fun t : ℝ => ev (p :: O) f (cv a g t)) =
        fun t => p.1 * der p.2 f (cv a g t) + ev O f (cv a g t) := by
      funext t; exact ev_cons _ _ _ _
    rw [e, List.map_cons, ev_cons]
    exact h1.add h2

theorem der_ev {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : Dif N f) : ∀ (l : List (LieAlgebraBasisIndex k r)) (O : List (ℂ × List (LieAlgebraBasisIndex k r))),
    (∀ p ∈ O, l.length + p.2.length ≤ N) → der l (ev O f) = ev (O.map fun p => (p.1, l ++ p.2)) f
  | [], O, _ => by
      rw [der_nil]; funext g; simp [ev]
  | a :: l, O, hO => by
      rw [der_cons, der_ev hf l O (fun p hp => by have := hO p hp; simp at this; omega)]
      funext g
      rw [lie_eq]
      have h := hasDeriv_ev hf (O.map fun p => (p.1, l ++ p.2)) (by
        intro q hq
        simp only [List.mem_map] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        have := hO p hp; simp at this ⊢; omega) a g
      rw [h.deriv]
      simp [ev, List.map_map, Function.comp_def]

theorem cont_ev (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (h : ∀ p ∈ O, Continuous (der p.2 f)) :
    Continuous (ev O f) := by
  induction O with
  | nil => rw [ev_nil]; exact continuous_const
  | cons p O ih =>
    have e : ev (p :: O) f = fun g => p.1 * der p.2 f g + ev O f g := by funext g; exact ev_cons _ _ _ _
    rw [e]
    exact (continuous_const.mul (h p (by simp))).add (ih fun q hq => h q (by simp [hq]))

theorem norm_ev (Z : Fix k r) (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ p ∈ O, Continuous (der p.2 f) ∧ eLpNorm (der p.2 f) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal B) :
    eLpNorm (ev O f) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal ((O.map fun p => ‖p.1‖).sum * B) := by
  induction O with
  | nil => rw [ev_nil]; simp
  | cons p O ih =>
    have hp := h p (by simp)
    have ih' := ih fun q hq => h q (by simp [hq])
    have e : ev (p :: O) f = p.1 • der p.2 f + ev O f := by funext g; simp [ev_cons]
    rw [e]
    have m1 : AEStronglyMeasurable (p.1 • der p.2 f) (Z.μ.restrict Z.D) :=
      (continuous_const.smul hp.1).aestronglyMeasurable
    have m2 : AEStronglyMeasurable (ev O f) (Z.μ.restrict Z.D) :=
      (cont_ev O f fun q hq => (h q (by simp [hq])).1).aestronglyMeasurable
    refine (CompatibilityTheory.MeasureTheory.eLpNorm_add_le m1 m2 (by norm_num)).trans ?_
    rw [eLpNorm_const_smul]
    have s0 : 0 ≤ (O.map fun p => ‖p.1‖).sum :=
      List.sum_nonneg (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)
    calc ‖p.1‖ₑ * eLpNorm (der p.2 f) 2 (Z.μ.restrict Z.D) + eLpNorm (ev O f) 2 (Z.μ.restrict Z.D)
        ≤ ENNReal.ofReal ‖p.1‖ * ENNReal.ofReal B + ENNReal.ofReal ((O.map fun p => ‖p.1‖).sum * B) := by
          rw [ofReal_norm]; gcongr; exact hp.2
      _ = ENNReal.ofReal (((p :: O).map fun p => ‖p.1‖).sum * B) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) hB)
            (mul_nonneg s0 hB)]
          congr 1; simp [add_mul]

theorem sobolev_eval_words (Z : Fix k r) {j d : ℕ} {B : ℝ} {f : RamanujanSelberg.G k r → ℂ} (hB : 0 ≤ B) (hf : Z.Sob (j + d) B f)
    (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (hO : ∀ p ∈ O, p.2.length ≤ d) :
    Z.Sob j ((O.map fun p => ‖p.1‖).sum * B) (ev O f) := by
  have hd := differentiable_of_sobolev Z hf
  intro l hl
  have hl' : ∀ p ∈ O, l.length + p.2.length ≤ j + d := fun p hp => by have := hO p hp; omega
  rw [der_ev hd l O hl']
  have hsub : ∀ q ∈ O.map (fun p => (p.1, l ++ p.2)), Continuous (der q.2 f) ∧
      eLpNorm (der q.2 f) 2 (Z.μ.restrict Z.D) ≤ ENNReal.ofReal B := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have := hf (l ++ p.2) (by simp; exact hl' p hp)
    exact ⟨this.1, this.2.1⟩
  refine ⟨cont_ev _ f fun q hq => (hsub q hq).1, ?_, ?_⟩
  · have := norm_ev Z _ f B hB hsub
    simpa [List.map_map, Function.comp_def] using this
  · intro hlt a g
    have := hasDeriv_ev hd (O.map fun p => (p.1, l ++ p.2)) (by
      intro q hq
      simp only [List.mem_map] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      have := hO p hp; simp; omega) a g
    exact this.differentiableAt

theorem sobolev_mono (Z : Fix k r) {j j' : ℕ} {B B' : ℝ} {f : RamanujanSelberg.G k r → ℂ} (hj : j ≤ j') (hB : B ≤ B')
    (h : Z.Sob j' B f) : Z.Sob j B' f := by
  intro l hl
  have := h l (hl.trans hj)
  exact ⟨this.1, this.2.1.trans (ENNReal.ofReal_le_ofReal hB), fun hlt => this.2.2 (lt_of_lt_of_le hlt hj)⟩

end ArtinGaloisProofs.ArchCapelliSobolev
