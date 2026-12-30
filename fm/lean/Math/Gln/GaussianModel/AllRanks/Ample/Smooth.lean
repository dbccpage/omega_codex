import Gln.GaussianModel.AllRanks.Ample.QuadraticallyDifferentiable
namespace Grand.Ample.Inner
open Limit Set
variable {ι X : Type} {n : ℕ}

abbrev Profile (n : ℕ) := EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ

structure Alg.Args {R ε : ι → ℝ} {T : ι → Set X} (A : Alg R ε T) (u : ι → X → EuclideanSpace ℝ (Fin n)) (b : ι → X → ℝ)
    (q : ι → X → Matrix (Fin n) (Fin n) ℝ) : Prop where
  addr (k) : A.Mem fun i x => u i x k
  quad : A.Mem b
  blur (k l) : A.Mem fun i x => q i x k l
  nonneg (i) : ∀ x ∈ T i, 0 ≤ b i x
  psd (i) : ∀ x ∈ T i, (q i x).PosSemidef

def Smooth (R : ι → ℝ) (f : ι → Profile n) : Prop :=
  ∀ ⦃X : Type⦄ ⦃ε⦄ ⦃T : ι → Set X⦄ ⦃A : Alg R ε T⦄ ⦃u b q⦄, A.Args u b q → A.Mem fun i x => f i (u i x) (b i x) (q i x)

abbrev SmoothAddr (R : ι → ℝ) (ω : ι → EuclideanSpace ℝ (Fin n) → ℝ) := Smooth R fun i u _ _ => ω i u

variable {R ε B ρ : ι → ℝ} {T : ι → Set X} {A : Alg R ε T} {f : ι → Profile n} {ω : ι → EuclideanSpace ℝ (Fin n) → ℝ}
  {u : ι → X → EuclideanSpace ℝ (Fin n)} {b : ι → X → ℝ} {q : ι → X → Matrix (Fin n) (Fin n) ℝ}

theorem Alg.Args.norm_sq (h : A.Args u b q) : A.Mem fun i x => ‖u i x‖ ^ 2 :=
  (Alg.Mem.finsum fun k => (h.addr k).sq).congr (by simp [EuclideanSpace.norm_sq_eq])

theorem Smooth.addr (h : SmoothAddr R ω) (hu : ∀ k, A.Mem fun i x => u i x k) : A.Mem fun i x => ω i (u i x) :=
  h (q := 0) ⟨hu, A.zero, fun _ _ => A.zero, fun _ _ _ => le_rfl, fun _ _ _ => .zero⟩

noncomputable def disc (ρ : ℝ) (u : EuclideanSpace ℝ (Fin n)) : ℝ := hat (‖u‖ ^ 2 / ρ ^ 2)

theorem disc_eq_one {ρ} {u : EuclideanSpace ℝ (Fin n)} (h : ‖u‖ ≤ ρ) : disc ρ u = 1 :=
  hat_eq_one (by positivity) (div_le_one_of_le₀ (by gcongr) (by positivity))

theorem le_of_disc {ρ} {u : EuclideanSpace ℝ (Fin n)} (p : 1 ≤ ρ) (h : disc ρ u ≠ 0) : ‖u‖ ≤ 2 * ρ :=
  le_of_not_gt fun l => h (hat_eq_zero ((le_div_iff₀ (by positivity)).2 (by nlinarith)))

theorem smooth_disc (h : ∀ i, 1 ≤ ρ i) : SmoothAddr (n := n) R fun i => disc (ρ i) :=
  fun _ _ _ _ _ _ _ a => (a.norm_sq.div fun i => one_le_pow₀ (h i)).hat

theorem Smooth.lipschitz_addr (h : SmoothAddr R ω) (hρ : Bounded R ρ) :
    AuxOrderCondition R fun i M => ∀ u, ‖u‖ ≤ ρ i → |ω i u| ≤ M ∧ ∀ v, ‖v‖ ≤ ρ i → |ω i v - ω i u| ≤ M * ‖v - u‖ := by
  have := h.addr (A := .lipschitz (ε := fun _ => 0) R (fun i => {u : EuclideanSpace ℝ (Fin n) | ‖u‖ ≤ ρ i}) (by simp) (by simp) fun u v t => ‖v - u‖ ≤ t)
    (u := fun _ u => u) fun k => ⟨.of_bounded hρ fun i M _ l u m => (PiLp.norm_apply_le u k).trans (le_trans m l),
      .of_forall fun i M _ u _ v _ t _ d => (PiLp.norm_apply_le (v - u) k).trans (by nlinarith)⟩
  exact (this.1.and this.2).mono fun i M _ h u m => ⟨h.1 u m, fun v m' => by simpa using h.2 u m v m' _ (norm_nonneg _) le_rfl⟩

def OnSquare (M : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ {a b a' b'}, a ∈ Icc 0 1 → b ∈ Icc 0 1 → a' ∈ Icc 0 1 → b' ∈ Icc 0 1 → |g a b - g a' b'| ≤ M * (|a - a'| + |b - b'|)

theorem OnSquare.measurable {M g} (h : OnSquare M g) {a b : ℝ → ℝ} (ha : Measurable a) (hb : Measurable b) (a1 : ∀ t, a t ∈ Icc 0 1)
    (b1 : ∀ t, b t ∈ Icc 0 1) : Measurable fun t => g (a t) (b t) := by
  have : Continuous fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => g p.1 p.2 := continuous_iff_continuousAt.2 fun p =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun q => h q.1.2 q.2.2 p.1.2 p.2.2) (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
  exact this.measurable.comp (f := fun t => (⟨a t, a1 t⟩, ⟨b t, b1 t⟩)) (ha.subtype_mk.prodMk hb.subtype_mk)

theorem Smooth.onSquare (h : Smooth R f) (hu : AuxOrderCondition R fun i M => ∀ x, ‖u i x‖ ≤ M) (hB : Bounded R B) (B0 : ∀ i, 0 ≤ B i)
    (hq : ∀ k l, AuxOrderCondition R fun i M => ∀ x, |q i x k l| ≤ M) (q0 : ∀ i x, (q i x).PosSemidef) :
    AuxOrderCondition R fun i M => ∀ x, OnSquare M fun a b => f i (u i x) (B i * a) (b • q i x) := by
  let A := Alg.lipschitz (ε := fun _ => 0) R (fun _ => {p : X × ℝ × ℝ | p.2.1 ∈ Icc 0 1 ∧ p.2.2 ∈ Icc 0 1}) (by simp) (by simp)
    fun p p' t => p.1 = p'.1 ∧ |p'.2.1 - p.2.1| ≤ t ∧ |p'.2.2 - p.2.2| ≤ t
  have c {g : ι → X → ℝ} (h : AuxOrderCondition R fun i M => ∀ x, |g i x| ≤ M) : A.Mem fun i p => g i p.1 :=
    ⟨h.mono fun _ _ _ h _ _ => h _, .of_forall fun i M _ _ _ _ _ _ _ d => by simp [d.1]; positivity⟩
  have a : A.Mem fun _ p => p.2.1 := ⟨.of_forall fun _ _ l _ m => (abs_of_nonneg m.1.1).trans_le (m.1.2.trans l),
    .of_forall fun i M _ _ _ _ _ _ _ d => d.2.1.trans (by nlinarith)⟩
  have b : A.Mem fun _ p => p.2.2 := ⟨.of_forall fun _ _ l _ m => (abs_of_nonneg m.2.1).trans_le (m.2.2.trans l),
    .of_forall fun i M _ _ _ _ _ _ _ d => d.2.2.trans (by nlinarith)⟩
  have := h (A := A) (u := fun i p => u i p.1) (q := fun i p => p.2.2 • q i p.1)
    ⟨fun k => c (hu.mono fun i _ _ h x => (PiLp.norm_apply_le _ k).trans (h x)), a.smul hB, fun k l => b.mul (c (hq k l)),
      fun i _ m => mul_nonneg (B0 i) m.1.1, fun i _ m => (q0 i _).smul m.2.1⟩
  exact this.2.mono fun i M _ h x a b a' b' ha hb ha' hb' => by
    simpa using h (x, a', b') ⟨ha', hb'⟩ (x, a, b) ⟨ha, hb⟩ (|a - a'| + |b - b'|) (by positivity) (by simp)
end Grand.Ample.Inner
