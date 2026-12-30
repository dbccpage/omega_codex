import Mathlib
section
noncomputable section
namespace UniformisedCohomology
namespace ChainGluing
theorem chain_n (Hf : ℝ → ℝ → ℝ → ℝ → Prop)
    (mono : ∀ a b p q a' b' p' q', a ≤ a' → b' ≤ b → p ≤ p' → q' ≤ q → Hf a b p q → Hf a' b' p' q')
    (glue : ∀ a b b' c p q p' q', a < b' → b' < b → b < c → p < p' → p' < q' → q' < q →
      Hf a b p q → Hf b' c p q → Hf a c p' q')
    {A B w p q : ℝ} (hw : 0 < w) (loc : ∀ x, A ≤ x → x ≤ B → Hf x (x + w) p q) (hAB : A ≤ B) :
    ∀ n : ℕ, ∀ E, E ≤ A + w + n * (w / 2) → E ≤ B + w → ∀ p' q', p < p' → p' < q' → q' < q → Hf A E p' q' := by
  intro n
  induction n with
  | zero =>
    intro E hE _ p' q' h1 _ h3
    simp only [Nat.cast_zero, zero_mul, add_zero] at hE
    exact mono _ _ _ _ _ _ _ _ le_rfl hE h1.le h3.le (loc A le_rfl hAB)
  | succ n ih =>
    intro E hE hEB p' q' h1 h2 h3
    by_cases hE' : E ≤ A + w + n * (w / 2)
    · exact ih E hE' hEB p' q' h1 h2 h3
    rw [not_le] at hE'
    push_cast at hE
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hL := ih (A + w + n * (w / 2)) le_rfl (by linarith) ((p + p') / 2) ((q' + q) / 2)
      (by linarith) (by linarith) (by linarith)
    have hR := mono _ _ _ _ _ _ ((p + p') / 2) ((q' + q) / 2) le_rfl le_rfl (by linarith) (by linarith)
      (loc (E - w) (by nlinarith) (by linarith))
    have := glue _ _ _ _ _ _ p' q' (by nlinarith) (by linarith) (by linarith) (by linarith) h2 (by linarith) hL hR
    simpa using this
theorem chain (Hf : ℝ → ℝ → ℝ → ℝ → Prop)
    (mono : ∀ a b p q a' b' p' q', a ≤ a' → b' ≤ b → p ≤ p' → q' ≤ q → Hf a b p q → Hf a' b' p' q')
    (glue : ∀ a b b' c p q p' q', a < b' → b' < b → b < c → p < p' → p' < q' → q' < q →
      Hf a b p q → Hf b' c p q → Hf a c p' q')
    {A B w p q : ℝ} (hw : 0 < w) (loc : ∀ x, A ≤ x → x ≤ B → Hf x (x + w) p q) (hAB : A ≤ B) :
    ∀ E, E ≤ B + w → ∀ p' q', p < p' → p' < q' → q' < q → Hf A E p' q' := by
  intro E hE
  obtain ⟨n, hn⟩ := exists_nat_ge ((E - A) / (w / 2))
  refine chain_n Hf mono glue hw loc hAB n E ?_ hE
  have h2 : 0 < w / 2 := by linarith
  rw [div_le_iff₀ h2] at hn
  linarith
end ChainGluing
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
def Rect (a b p q : ℝ) : Set ℂ := {z | a < z.re ∧ z.re < b ∧ p < z.im ∧ z.im < q}
def ClosedRectangle (a b p q : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ p ≤ z.im ∧ z.im ≤ q}
def ClosedLeftHalfStrip (b p q : ℝ) : Set ℂ := {z | z.re ≤ b ∧ p ≤ z.im ∧ z.im ≤ q}
def ClosedRightHalfStrip (a p q : ℝ) : Set ℂ := {z | a ≤ z.re ∧ p ≤ z.im ∧ z.im ≤ q}
def ClosedAnnulus (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}
def ContinuousHolomorphicOn (K : Set ℂ) (φ : ℂ → ℂ) : Prop := ContinuousOn φ K ∧ DifferentiableOn ℂ φ (interior K)
def IsBoundedAdditiveSplitting (K K₁ K₂ : Set ℂ) (P Q : (ℂ → ℂ) → ℂ → ℂ) (C : ℝ) : Prop :=
  (∀ φ, ContinuousHolomorphicOn K φ → (∃ B, ∀ z ∈ K, ‖φ z‖ ≤ B) → ContinuousHolomorphicOn K₁ (P φ) ∧ ContinuousHolomorphicOn K₂ (Q φ) ∧ (∀ z ∈ K, φ z = P φ z + Q φ z) ∧
    ∀ B, (∀ z ∈ K, ‖φ z‖ ≤ B) → (∀ z ∈ K₁, ‖P φ z‖ ≤ C * B) ∧ ∀ z ∈ K₂, ‖Q φ z‖ ≤ C * B) ∧
  ∀ φ ψ, ContinuousHolomorphicOn K φ → ContinuousHolomorphicOn K ψ → (∃ B, ∀ z ∈ K, ‖φ z‖ ≤ B) → (∃ B, ∀ z ∈ K, ‖ψ z‖ ≤ B) →
    (∀ z ∈ K₁, P (φ - ψ) z = P φ z - P ψ z) ∧ ∀ z ∈ K₂, Q (φ - ψ) z = Q φ z - Q ψ z
def CartanLemmaNearIdentity (N : ℕ) (K K₁ K₂ : Set ℂ) : Prop := ∃ ε > 0, ∀ h : ℂ → Matrix (Fin N) (Fin N) ℂ,
  (∀ i j, ContinuousHolomorphicOn K (fun z => h z i j)) → (∀ z ∈ K, ∀ i j, ‖h z i j‖ ≤ ε) →
  ∃ f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, ContinuousHolomorphicOn K₁ (fun z => f₁ z i j)) ∧ (∀ z ∈ K₁, (f₁ z).det ≠ 0) ∧
    (∃ B, ∀ z ∈ K₁, ∀ i j, ‖f₁ z i j‖ ≤ B) ∧ (∀ i j, ContinuousHolomorphicOn K₂ (fun z => f₂ z i j)) ∧ (∀ z ∈ K₂, (f₂ z).det ≠ 0) ∧
    (∃ B, ∀ z ∈ K₂, ∀ i j, ‖f₂ z i j‖ ≤ B) ∧ ∀ z ∈ K, f₁ z = (1 + h z) * f₂ z
def CartanOfBoundedSplittingNeumann : Prop := ∀ (N : ℕ) (K K₁ K₂ : Set ℂ) (P Q : (ℂ → ℂ) → ℂ → ℂ) (C : ℝ),
  K ⊆ K₁ ∩ K₂ → IsBoundedAdditiveSplitting K K₁ K₂ P Q C → CartanLemmaNearIdentity N K K₁ K₂
def StSplR : Prop := ∀ c0 c1 y0 y1 : ℝ, c0 < c1 → y0 < y1 →
  ∃ (P Q : (ℂ → ℂ) → ℂ → ℂ) (C : ℝ), IsBoundedAdditiveSplitting (ClosedRectangle c0 c1 y0 y1) (ClosedLeftHalfStrip c1 y0 y1) (ClosedRightHalfStrip c0 y0 y1) P Q C
def StSplA : Prop := ∀ r R : ℝ, 0 < r → r < R →
  ∃ (P Q : (ℂ → ℂ) → ℂ → ℂ) (C : ℝ), IsBoundedAdditiveSplitting (ClosedAnnulus r R) {z | r ≤ ‖z‖} (Metric.closedBall 0 R) P Q C
def CartanLemmaRectangle : Prop := ∀ (N : ℕ) (c0 c1 y0 y1 : ℝ), c0 < c1 → y0 < y1 →
  CartanLemmaNearIdentity N (ClosedRectangle c0 c1 y0 y1) (ClosedLeftHalfStrip c1 y0 y1) (ClosedRightHalfStrip c0 y0 y1)
def CartanLemmaAnnulus : Prop := ∀ (N : ℕ) (r R : ℝ), 0 < r → r < R → CartanLemmaNearIdentity N (ClosedAnnulus r R) {z | r ≤ ‖z‖} (Metric.closedBall 0 R)
def SimplePoleRationalMatrix {N m : ℕ} (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k, (w k - z)⁻¹ • A k
def StRatR : Prop := ∀ (N : ℕ) (V : Set ℂ) (τ : ℂ → Matrix (Fin N) (Fin N) ℂ) (c0 c1 y0 y1 : ℝ), IsOpen V →
  ClosedRectangle c0 c1 y0 y1 ⊆ V → (∀ i j, DifferentiableOn ℂ (fun z => τ z i j) V) → ∀ ε > 0,
  ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ), (∀ k, w k ∉ ClosedRectangle c0 c1 y0 y1) ∧
    ∀ z ∈ ClosedRectangle c0 c1 y0 y1, ∀ i j, ‖τ z i j - SimplePoleRationalMatrix w A z i j‖ ≤ ε
def StRatA : Prop := ∀ (N : ℕ) (V : Set ℂ) (τ : ℂ → Matrix (Fin N) (Fin N) ℂ) (r R : ℝ), 0 < r → r < R → IsOpen V →
  ClosedAnnulus r R ⊆ V → (∀ i j, DifferentiableOn ℂ (fun z => τ z i j) V) → ∀ ε > 0,
  ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ), (∀ k, w k ∉ ClosedAnnulus r R) ∧
    ∀ z ∈ ClosedAnnulus r R, ∀ i j, ‖τ z i j - SimplePoleRationalMatrix w A z i j‖ ≤ ε
section coc
variable {N : ℕ} {ι : Type}
structure IsMatrixCocycle (U : ι → Set ℂ) (R : Finset ℂ) (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  op : ∀ a, IsOpen (U a)
  cov : ∀ c, ∃ a, c ∈ U a
  mer : ∀ a b i j, MeromorphicOn (fun c => g a b c i j) (U a ∩ U b)
  an : ∀ a b i j, AnalyticOn ℂ (fun c => g a b c i j) ((U a ∩ U b) \ (R : Set ℂ))
  matrixCocycle : ∀ a b e c, c ∈ (U a ∩ U b ∩ U e) \ (R : Set ℂ) → g a b c * g b e c = g a e c
  one : ∀ a c, c ∈ U a \ (R : Set ℂ) → g a a c = 1
structure IsFrm (U : ι → Set ℂ) (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (S : Set ℂ)
    (F : ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (P : Set ℂ) : Prop where
  fin : P.Finite
  mer : ∀ a i j, MeromorphicOn (fun c => F a c i j) (U a ∩ S)
  an : ∀ a i j, AnalyticOn ℂ (fun c => F a c i j) ((U a ∩ S) \ P)
  det : ∀ a c, c ∈ (U a ∩ S) \ P → (F a c).det ≠ 0
  rel : ∀ a b c, c ∈ (U a ∩ U b ∩ S) \ P → F a c = g a b c * F b c
def HasFrm (U : ι → Set ℂ) (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (S : Set ℂ) : Prop :=
  ∃ F P, IsFrm U g S F P
end coc
def StGlueR : Prop := ∀ (N : ℕ) (ι : Type) [Finite ι] (U : ι → Set ℂ) (R : Finset ℂ)
  (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ), IsMatrixCocycle U R g → ∀ a b b' c p q p' q' : ℝ, a < b' → b' < b → b < c →
  p < p' → p' < q' → q' < q → HasFrm U g (Rect a b p q) → HasFrm U g (Rect b' c p q) → HasFrm U g (Rect a c p' q')
def StGlueV : Prop := ∀ (N : ℕ) (ι : Type) [Finite ι] (U : ι → Set ℂ) (R : Finset ℂ)
  (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ), IsMatrixCocycle U R g → ∀ a b b' c p q p' q' : ℝ, a < b' → b' < b → b < c →
  p < p' → p' < q' → q' < q → HasFrm U g (Rect p q a b) → HasFrm U g (Rect p q b' c) → HasFrm U g (Rect p' q' a c)
def FrameOverEverySquare : Prop := ∀ (N : ℕ) (ι : Type) [Finite ι] (U : ι → Set ℂ) (R : Finset ℂ)
  (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ), IsMatrixCocycle U R g → ∀ M : ℝ, 0 < M → HasFrm U g (Rect (-M) M (-M) M)
def StInf : Prop := ∀ (N : ℕ) (ι : Type) [Finite ι] (U : ι → Set ℂ) (a₀ : ι) (ρ : ℝ) (R : Finset ℂ)
  (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < N → IsMatrixCocycle U R g → U a₀ = {c | ρ < ‖c‖} →
  (∀ M : ℝ, 0 < M → HasFrm U g (Rect (-M) M (-M) M)) →
  ∃ (f : ι → ℂ → Fin N → ℂ) (R' : Finset ℂ), (∀ a i, MeromorphicOn (fun c => f a c i) (U a)) ∧
    (∀ a i, AnalyticOn ℂ (fun c => f a c i) (U a \ (R' : Set ℂ))) ∧
    (∀ a b c, c ∈ (U a ∩ U b) \ (R' : Set ℂ) → f a c = Matrix.mulVec (g a b c) (f b c)) ∧
    (∃ (k : ℕ) (C ρ' : ℝ), ∀ c, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k) ∧ ∃ a c, c ∈ U a \ (R' : Set ℂ) ∧ f a c ≠ 0
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace LocalFrameMonotone
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
theorem frm_mono {S S' : Set ℂ} {F : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {P : Set ℂ}
    (h : IsFrm U g S F P) (hS : S' ⊆ S) : IsFrm U g S' F P := by
  have e : ∀ a, U a ∩ S' ⊆ U a ∩ S := fun a => Set.inter_subset_inter_right _ hS
  refine ⟨h.fin, fun a i j => (h.mer a i j).mono_set (e a), fun a i j => (h.an a i j).mono (Set.sdiff_subset_sdiff_left (e a)),
    fun a c hc => h.det a c ⟨e a hc.1, hc.2⟩, fun a b c hc => h.rel a b c ⟨⟨hc.1.1, hS hc.1.2⟩, hc.2⟩⟩
theorem has_mono {S S' : Set ℂ} (h : HasFrm U g S) (hS : S' ⊆ S) : HasFrm U g S' := by
  obtain ⟨F, P, hF⟩ := h
  exact ⟨F, P, frm_mono hF hS⟩
theorem loc_frm {R : Finset ℂ} (hc : IsMatrixCocycle U R g) {S : Set ℂ} {e : ι} (hS : S ⊆ U e) :
    IsFrm U g S (fun b => g b e) (R : Set ℂ) := by
  have s : ∀ b, U b ∩ S ⊆ U b ∩ U e := fun b => Set.inter_subset_inter_right _ hS
  refine ⟨R.finite_toSet, fun b i j => (hc.mer b e i j).mono_set (s b),
    fun b i j => (hc.an b e i j).mono (Set.sdiff_subset_sdiff_left (s b)), fun b c h => ?_, fun a b c h => ?_⟩
  · have h1 := hc.matrixCocycle b e b c ⟨⟨⟨h.1.1, hS h.1.2⟩, h.1.1⟩, h.2⟩
    rw [hc.one b c ⟨h.1.1, h.2⟩] at h1
    intro h0
    have := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  · exact (hc.matrixCocycle a b e c ⟨⟨h.1.1, hS h.1.2⟩, h.2⟩).symm
theorem loc_has {R : Finset ℂ} (hc : IsMatrixCocycle U R g) {S : Set ℂ} {e : ι} (hS : S ⊆ U e) : HasFrm U g S :=
  ⟨_, _, loc_frm hc hS⟩
end LocalFrameMonotone
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleCauchyFormula
open Complex Set MeasureTheory Filter Topology
open scoped Real Interval

def Bd (a b p q : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + p * I)) - (∫ x : ℝ in a..b, f (x + q * I)) +
    I * (∫ y : ℝ in p..q, f (b + y * I)) - I * ∫ y : ℝ in p..q, f (a + y * I)

def Sides (a b p q : ℝ) : Set ℂ :=
  {ζ | ζ ∈ ClosedRectangle a b p q ∧ (ζ.re = a ∨ ζ.re = b ∨ ζ.im = p ∨ ζ.im = q)}

theorem line_int {a b : ℝ} {m c A B : ℂ} {g : ℝ → ℂ} (hg : ∀ t : ℝ, g t = m * ((t : ℂ) * m + c)⁻¹)
    (hA : (a : ℂ) * m + c = A) (hB : (b : ℂ) * m + c = B)
    (hc : ∀ t : ℝ, (t : ℂ) * m + c ∈ slitPlane) : ∫ t in a..b, g t = log B - log A := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => log ((t : ℂ) * m + c)) (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * m + c) m t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const m).add_const c
    have := h1.clog_real (hc t)
    rw [hg t, ← div_eq_mul_inv]
    exact this
  have hcont : Continuous g := by
    have : g = fun t : ℝ => m * ((t : ℂ) * m + c)⁻¹ := funext hg
    rw [this]
    exact continuous_const.mul ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * m + c).inv₀
      fun t => slitPlane_ne_zero (hc t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _), hA, hB]

theorem log_sub_neg {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hu]
  push_cast
  ring

theorem winding {a b p q : ℝ} {z : ℂ} (h1 : a < z.re) (h2 : z.re < b) (h3 : p < z.im) (h4 : z.im < q) :
    Bd a b p q (fun ζ => (ζ - z)⁻¹) = 2 * π * I := by
  have e1 : (∫ x : ℝ in a..b, ((x : ℂ) + p * I - z)⁻¹) = log (b + p * I - z) - log (a + p * I - z) :=
    line_int (m := 1) (c := p * I - z) (fun t => by rw [one_mul]; congr 1; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
  have e2 : (∫ x : ℝ in a..b, ((x : ℂ) + q * I - z)⁻¹) = log (b + q * I - z) - log (a + q * I - z) :=
    line_int (m := 1) (c := q * I - z) (fun t => by rw [one_mul]; congr 1; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
  have e3 : (∫ y : ℝ in p..q, I * ((b : ℂ) + y * I - z)⁻¹) = log (b + q * I - z) - log (b + p * I - z) :=
    line_int (m := I) (c := b - z) (fun t => by congr 2; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
  have e4 : (∫ y : ℝ in p..q, I * ((a : ℂ) + y * I - z)⁻¹) = log (-(a + q * I - z)) - log (-(a + p * I - z)) :=
    line_int (m := -I) (c := z - a)
      (fun t => by rw [show (t : ℂ) * (-I) + (z - a) = -((a : ℂ) + t * I - z) by ring, inv_neg]; ring)
      (by ring) (by ring) (fun t => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
  have hu : 0 < ((a : ℂ) + q * I - z).im := by simp; linarith
  have hv : 0 < (-((a : ℂ) + p * I - z)).im := by simp; linarith
  have l1 := log_sub_neg hu
  have l2 := log_sub_neg hv
  rw [neg_neg] at l2
  simp only [Bd]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, e1, e2, e3, e4]
  linear_combination l1 + l2

theorem side_int {a b p q : ℝ} {f : ℂ → ℂ} (hab : a ≤ b) (hpq : p ≤ q) (hf : ContinuousOn f (Sides a b p q)) :
    IntervalIntegrable (fun x : ℝ => f (x + p * I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => f (x + q * I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume p q ∧
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume p q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    first | rw [uIcc_of_le hab] at ht | rw [uIcc_of_le hpq] at ht
  · exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩

theorem bd_sub_mul {a b p q : ℝ} {F W : ℂ → ℂ} (c : ℂ) (hab : a ≤ b) (hpq : p ≤ q)
    (hF : ContinuousOn F (Sides a b p q)) (hW : ContinuousOn W (Sides a b p q)) :
    Bd a b p q (fun ζ => F ζ - c * W ζ) = Bd a b p q F - c * Bd a b p q W := by
  obtain ⟨f1, f2, f3, f4⟩ := side_int hab hpq hF
  obtain ⟨w1, w2, w3, w4⟩ := side_int hab hpq hW
  simp only [Bd]
  rw [intervalIntegral.integral_sub f1 (w1.const_mul c), intervalIntegral.integral_sub f2 (w2.const_mul c),
    intervalIntegral.integral_sub f3 (w3.const_mul c), intervalIntegral.integral_sub f4 (w4.const_mul c)]
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem bd_congr {a b p q : ℝ} {F G : ℂ → ℂ} (hab : a ≤ b) (hpq : p ≤ q) (h : ∀ ζ ∈ Sides a b p q, F ζ = G ζ) :
    Bd a b p q F = Bd a b p q G := by
  simp only [Bd]
  congr 1
  · congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun t ht => h _ ?_
        rw [uIcc_of_le hab] at ht
        exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
      · refine intervalIntegral.integral_congr fun t ht => h _ ?_
        rw [uIcc_of_le hab] at ht
        exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => h _ ?_
      rw [uIcc_of_le hpq] at ht
      exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  · congr 1
    refine intervalIntegral.integral_congr fun t ht => h _ ?_
    rw [uIcc_of_le hpq] at ht
    exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩

theorem rect_eq (a b p q : ℝ) : Rect a b p q = Ioo a b ×ℂ Ioo p q := by
  ext z; simp [Rect, mem_reProdIm, and_assoc]

theorem closedRectangle_eq_reProdIm (a b p q : ℝ) : ClosedRectangle a b p q = Icc a b ×ℂ Icc p q := by
  ext z; simp [ClosedRectangle, mem_reProdIm, and_assoc]

theorem isOpen_rect (a b p q : ℝ) : IsOpen (Rect a b p q) := by
  rw [rect_eq]; exact isOpen_Ioo.reProdIm isOpen_Ioo

theorem cauchy {a b p q : ℝ} (hab : a < b) (hpq : p < q) {f : ℂ → ℂ} (hc : ContinuousOn f (ClosedRectangle a b p q))
    (hd : DifferentiableOn ℂ f (Rect a b p q)) {z : ℂ} (hz : z ∈ Rect a b p q) :
    Bd a b p q (fun ζ => f ζ * (ζ - z)⁻¹) = 2 * π * I * f z := by
  have hsub : Rect a b p q ⊆ ClosedRectangle a b p q := fun w hw => ⟨hw.1.le, hw.2.1.le, hw.2.2.1.le, hw.2.2.2.le⟩
  have hK : ClosedRectangle a b p q ∈ 𝓝 z := mem_of_superset ((isOpen_rect a b p q).mem_nhds hz) hsub
  have hfz : DifferentiableAt ℂ f z := hd.differentiableAt ((isOpen_rect a b p q).mem_nhds hz)
  have hc' : ContinuousOn (dslope f z) (ClosedRectangle a b p q) := (continuousOn_dslope hK).2 ⟨hc, hfz⟩
  have e1 : [[((a : ℂ) + p * I).re, ((b : ℂ) + q * I).re]] ×ℂ [[((a : ℂ) + p * I).im, ((b : ℂ) + q * I).im]] =
      ClosedRectangle a b p q := by simp [closedRectangle_eq_reProdIm, uIcc_of_le hab.le, uIcc_of_le hpq.le]
  have e2 : Ioo (min ((a : ℂ) + p * I).re ((b : ℂ) + q * I).re) (max ((a : ℂ) + p * I).re ((b : ℂ) + q * I).re) ×ℂ
      Ioo (min ((a : ℂ) + p * I).im ((b : ℂ) + q * I).im) (max ((a : ℂ) + p * I).im ((b : ℂ) + q * I).im) =
      Rect a b p q := by
    simp [rect_eq, min_eq_left hab.le, max_eq_right hab.le, min_eq_left hpq.le, max_eq_right hpq.le]
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable (dslope f z)
    ((a : ℂ) + p * I) ((b : ℂ) + q * I) {z} (countable_singleton z) (e1 ▸ hc') (by
      rw [e2]
      intro x hx
      exact (differentiableAt_dslope_of_ne hx.2).2 (hd.differentiableAt ((isOpen_rect a b p q).mem_nhds hx.1)))
  have h0' : Bd a b p q (dslope f z) = 0 := by
    simpa [Bd] using h0
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have hne : ∀ ζ ∈ Sides a b p q, ζ ≠ z := by
    rintro ζ ⟨-, h | h | h | h⟩ rfl <;> linarith
  have hS : Sides a b p q ⊆ ClosedRectangle a b p q := fun ζ hζ => hζ.1
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Sides a b p q) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)
  have hF : ContinuousOn (fun ζ => f ζ * (ζ - z)⁻¹) (Sides a b p q) := (hc.mono hS).mul hW
  have e : Bd a b p q (dslope f z) =
      Bd a b p q (fun ζ => f ζ * (ζ - z)⁻¹ - f z * (ζ - z)⁻¹) := by
    refine bd_congr hab.le hpq.le fun ζ hζ => ?_
    rw [dslope_of_ne _ (hne ζ hζ), slope_def_field, div_eq_mul_inv]
    ring
  rw [e, bd_sub_mul (W := fun ζ => (ζ - z)⁻¹) (f z) hab.le hpq.le hF hW, winding h1 h2 h3 h4] at h0'
  linear_combination h0'

end RectangleCauchyFormula
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RationalApproxIntegral
open Set MeasureTheory

def Appr (K : Set ℂ) (h : ℂ → ℂ) : Prop :=
  ∀ ε > 0, ∃ (ι : Type) (_ : Fintype ι) (w c : ι → ℂ), (∀ k, w k ∉ K) ∧
    ∀ z ∈ K, ‖h z - ∑ k, (w k - z)⁻¹ * c k‖ ≤ ε

theorem Appr.congr {K : Set ℂ} {h h' : ℂ → ℂ} (a : Appr K h) (e : ∀ z ∈ K, h' z = h z) : Appr K h' := by
  intro ε hε
  obtain ⟨ι, i, w, c, m, b⟩ := a ε hε
  exact ⟨ι, i, w, c, m, fun z hz => by rw [e z hz]; exact b z hz⟩

theorem Appr.add {K : Set ℂ} {h₁ h₂ : ℂ → ℂ} (a₁ : Appr K h₁) (a₂ : Appr K h₂) :
    Appr K (fun z => h₁ z + h₂ z) := by
  intro ε hε
  obtain ⟨ι₁, i₁, w₁, c₁, m₁, e₁⟩ := a₁ (ε / 2) (by positivity)
  obtain ⟨ι₂, i₂, w₂, c₂, m₂, e₂⟩ := a₂ (ε / 2) (by positivity)
  refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim w₁ w₂, Sum.elim c₁ c₂, ?_, ?_⟩
  · rintro (k | k)
    exacts [m₁ k, m₂ k]
  · intro z hz
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e : h₁ z + h₂ z - (∑ k, (w₁ k - z)⁻¹ * c₁ k + ∑ k, (w₂ k - z)⁻¹ * c₂ k) =
        (h₁ z - ∑ k, (w₁ k - z)⁻¹ * c₁ k) + (h₂ z - ∑ k, (w₂ k - z)⁻¹ * c₂ k) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [e₁ z hz, e₂ z hz]

theorem Appr.const_mul {K : Set ℂ} {h : ℂ → ℂ} (a : ℂ) (b : Appr K h) : Appr K (fun z => a * h z) := by
  intro ε hε
  have hp : 0 < ‖a‖ + 1 := by positivity
  obtain ⟨ι, i, w, c, m, e⟩ := b (ε / (‖a‖ + 1)) (by positivity)
  refine ⟨ι, i, w, fun k => a * c k, m, fun z hz => ?_⟩
  have t : a * h z - ∑ k, (w k - z)⁻¹ * (a * c k) = a * (h z - ∑ k, (w k - z)⁻¹ * c k) := by
    rw [mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [t, norm_mul]
  calc ‖a‖ * ‖h z - ∑ k, (w k - z)⁻¹ * c k‖ ≤ (‖a‖ + 1) * (ε / (‖a‖ + 1)) := by
        gcongr
        · linarith
        · exact e z hz
    _ = ε := by field_simp

theorem Appr.sub {K : Set ℂ} {h₁ h₂ : ℂ → ℂ} (a₁ : Appr K h₁) (a₂ : Appr K h₂) :
    Appr K (fun z => h₁ z - h₂ z) :=
  (a₁.add (a₂.const_mul (-1))).congr fun z _ => by ring

theorem appr_integral {K : Set ℂ} (hK : IsCompact K) {u v : ℝ} (huv : u ≤ v) {φ γ : ℝ → ℂ}
    (hφ : ContinuousOn φ (Icc u v)) (hγ : ContinuousOn γ (Icc u v)) (hoff : ∀ t ∈ Icc u v, γ t ∉ K) :
    Appr K (fun z => ∫ t in u..v, φ t * (γ t - z)⁻¹) := by
  intro ε hε
  set F : ℝ × ℂ → ℂ := fun p => φ p.1 * (γ p.1 - p.2)⁻¹ with hF
  have hne : ∀ p ∈ Icc u v ×ˢ K, γ p.1 - p.2 ≠ 0 := fun p hp e =>
    hoff p.1 hp.1 (by rw [sub_eq_zero.1 e]; exact hp.2)
  have hc : ContinuousOn F (Icc u v ×ˢ K) := by
    have h1 : ContinuousOn (fun p : ℝ × ℂ => φ p.1) (Icc u v ×ˢ K) :=
      hφ.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × ℂ => γ p.1) (Icc u v ×ˢ K) :=
      hγ.comp continuousOn_fst fun p hp => hp.1
    exact h1.mul ((h2.sub continuousOn_snd).inv₀ hne)
  have huc := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hc
  have hD : 0 < v - u + 1 := by linarith
  set δ := ε / (v - u + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨d, hd, hdd⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ0
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((v - u) / d)
  set n := n0 + 1 with hn
  have hnpos : (0 : ℝ) < n := by positivity
  set s := (v - u) / n with hs
  have hs0 : 0 ≤ s := div_nonneg (by linarith) hnpos.le
  have hsd : s < d := by
    rw [hs, div_lt_iff₀ hnpos]
    rw [div_lt_iff₀ hd] at hn0
    have : (n0 : ℝ) ≤ n := by simp [hn]
    nlinarith
  have hns : n * s = v - u := by rw [hs]; field_simp
  set a : ℕ → ℝ := fun k => u + k * s with ha
  have hak : ∀ k : ℕ, k ≤ n → a k ∈ Icc u v := fun k hk => by
    have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
    constructor
    · have : 0 ≤ (k : ℝ) * s := by positivity
      simp only [ha]; linarith
    · have : (k : ℝ) * s ≤ n * s := by gcongr
      simp only [ha]; linarith
  refine ⟨Fin n, inferInstance, fun k => γ (a k), fun k => s * φ (a k),
    fun k => hoff _ (hak _ k.2.le), fun z hz => ?_⟩
  set G : ℝ → ℂ := fun t => φ t * (γ t - z)⁻¹ with hG
  have hGc : ContinuousOn G (Icc u v) := by
    have : ContinuousOn (fun t : ℝ => F (t, z)) (Icc u v) :=
      hc.comp (by fun_prop) fun t ht => ⟨ht, hz⟩
    exact this
  have hsub : ∀ k : ℕ, k < n → uIcc (a k) (a (k + 1)) ⊆ Icc u v := fun k hk =>
    uIcc_subset_Icc (hak k hk.le) (hak (k + 1) hk)
  have hint : ∀ k < n, IntervalIntegrable G volume (a k) (a (k + 1)) := fun k hk =>
    (hGc.mono (hsub k hk)).intervalIntegrable
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  have ha0 : a 0 = u := by simp [ha]
  have han : a n = v := by simp only [ha]; rw [hns]; ring
  rw [ha0, han] at hsum
  have exists_opens_agree_mem : ∀ k ∈ Finset.range n, ‖(∫ t in a k..a (k + 1), G t) - (a (k + 1) - a k : ℝ) * G (a k)‖ ≤ δ * s := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have hsa : a (k + 1) - a k = s := by simp only [ha]; push_cast; ring
    have hle : a k ≤ a (k + 1) := by linarith
    have e1 : (∫ t in a k..a (k + 1), G t) - (a (k + 1) - a k : ℝ) * G (a k) =
        ∫ t in a k..a (k + 1), (G t - G (a k)) := by
      rw [intervalIntegral.integral_sub (hint k hk') (by simp), intervalIntegral.integral_const]
      simp
    rw [e1]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (f := fun t => G t - G (a k)) (C := δ) ?_
    · rwa [hsa, abs_of_nonneg hs0] at this
    · intro t ht
      rw [uIoc_of_le hle] at ht
      have htI : t ∈ Icc u v := hsub k hk' (by rw [uIcc_of_le hle]; exact ⟨ht.1.le, ht.2⟩)
      have hdist : dist (t, z) (a k, z) < d := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_of_pos (by linarith [ht.1])]
        linarith [ht.2, ht.1]
      have := hdd (t, z) ⟨htI, hz⟩ (a k, z) ⟨hak k hk'.le, hz⟩ hdist
      rw [dist_eq_norm] at this
      exact this.le
  have hfin : (∑ k : Fin n, ((γ (a k) - z)⁻¹ * (s * φ (a k)))) =
      ∑ k ∈ Finset.range n, (a (k + 1) - a k : ℝ) * G (a k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => (a (k + 1) - a k : ℝ) * G (a k)) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsa : a (k + 1) - a k = s := by simp only [ha]; push_cast; ring
    rw [hsa]
    simp only [hG]
    ring
  show ‖(∫ t in u..v, G t) - ∑ k : Fin n, ((γ (a k) - z)⁻¹ * (s * φ (a k)))‖ ≤ ε
  rw [hfin, ← hsum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ exists_opens_agree_mem).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) * (δ * s) = δ * (v - u) := by rw [← hns]; ring
  rw [this, hδ, div_mul_eq_mul_div, div_le_iff₀ hD]
  nlinarith

end RationalApproxIntegral
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleRationalApprox
open Complex Set MeasureTheory
open scoped Real

def BdRect (a b p q : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + p * I)) - (∫ x : ℝ in a..b, f (x + q * I)) +
    I * (∫ y : ℝ in p..q, f (b + y * I)) - I * ∫ y : ℝ in p..q, f (a + y * I)

def Sides (a b p q : ℝ) : Set ℂ :=
  {ζ | ζ ∈ ClosedRectangle a b p q ∧ (ζ.re = a ∨ ζ.re = b ∨ ζ.im = p ∨ ζ.im = q)}

theorem line_int {a b : ℝ} {m c A B : ℂ} {g : ℝ → ℂ} (hg : ∀ t : ℝ, g t = m * ((t : ℂ) * m + c)⁻¹)
    (hA : (a : ℂ) * m + c = A) (hB : (b : ℂ) * m + c = B)
    (hc : ∀ t : ℝ, (t : ℂ) * m + c ∈ slitPlane) : ∫ t in a..b, g t = log B - log A := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => log ((t : ℂ) * m + c)) (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * m + c) m t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).mul_const m).add_const c
    have := h1.clog_real (hc t)
    rw [hg t, ← div_eq_mul_inv]
    exact this
  have hcont : Continuous g := by
    have : g = fun t : ℝ => m * ((t : ℂ) * m + c)⁻¹ := funext hg
    rw [this]
    exact continuous_const.mul ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) * m + c).inv₀
      fun t => slitPlane_ne_zero (hc t))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _), hA, hB]

theorem log_sub_neg {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  simp only [Complex.log, norm_neg, arg_neg_eq_arg_sub_pi_of_im_pos hu]
  push_cast
  ring

theorem winding {a b p q : ℝ} {z : ℂ} (h1 : a < z.re) (h2 : z.re < b) (h3 : p < z.im) (h4 : z.im < q) :
    BdRect a b p q (fun ζ => (ζ - z)⁻¹) = 2 * π * I := by
  have e1 : (∫ x : ℝ in a..b, ((x : ℂ) + p * I - z)⁻¹) = log (b + p * I - z) - log (a + p * I - z) :=
    line_int (m := 1) (c := p * I - z) (fun t => by rw [one_mul]; congr 1; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
  have e2 : (∫ x : ℝ in a..b, ((x : ℂ) + q * I - z)⁻¹) = log (b + q * I - z) - log (a + q * I - z) :=
    line_int (m := 1) (c := q * I - z) (fun t => by rw [one_mul]; congr 1; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inr (by simp; linarith)))
  have e3 : (∫ y : ℝ in p..q, I * ((b : ℂ) + y * I - z)⁻¹) = log (b + q * I - z) - log (b + p * I - z) :=
    line_int (m := I) (c := b - z) (fun t => by congr 2; ring) (by ring) (by ring)
      (fun t => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
  have e4 : (∫ y : ℝ in p..q, I * ((a : ℂ) + y * I - z)⁻¹) = log (-(a + q * I - z)) - log (-(a + p * I - z)) :=
    line_int (m := -I) (c := z - a)
      (fun t => by rw [show (t : ℂ) * (-I) + (z - a) = -((a : ℂ) + t * I - z) by ring, inv_neg]; ring)
      (by ring) (by ring) (fun t => mem_slitPlane_iff.2 (Or.inl (by simp; linarith)))
  have hu : 0 < ((a : ℂ) + q * I - z).im := by simp; linarith
  have hv : 0 < (-((a : ℂ) + p * I - z)).im := by simp; linarith
  have l1 := log_sub_neg hu
  have l2 := log_sub_neg hv
  rw [neg_neg] at l2
  simp only [BdRect]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, e1, e2, e3, e4]
  linear_combination l1 + l2

theorem side_int {a b p q : ℝ} {f : ℂ → ℂ} (hab : a ≤ b) (hpq : p ≤ q) (hf : ContinuousOn f (Sides a b p q)) :
    IntervalIntegrable (fun x : ℝ => f (x + p * I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => f (x + q * I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume p q ∧
    IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume p q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine ContinuousOn.intervalIntegrable ?_ <;>
    refine hf.comp (by fun_prop) fun t ht => ?_ <;>
    first | rw [uIcc_of_le hab] at ht | rw [uIcc_of_le hpq] at ht
  · exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  · exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩

theorem bd_sub_mul {a b p q : ℝ} {F W : ℂ → ℂ} (c : ℂ) (hab : a ≤ b) (hpq : p ≤ q)
    (hF : ContinuousOn F (Sides a b p q)) (hW : ContinuousOn W (Sides a b p q)) :
    BdRect a b p q (fun ζ => F ζ - c * W ζ) = BdRect a b p q F - c * BdRect a b p q W := by
  obtain ⟨f1, f2, f3, f4⟩ := side_int hab hpq hF
  obtain ⟨w1, w2, w3, w4⟩ := side_int hab hpq hW
  simp only [BdRect]
  rw [intervalIntegral.integral_sub f1 (w1.const_mul c), intervalIntegral.integral_sub f2 (w2.const_mul c),
    intervalIntegral.integral_sub f3 (w3.const_mul c), intervalIntegral.integral_sub f4 (w4.const_mul c)]
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem bd_congr {a b p q : ℝ} {F G : ℂ → ℂ} (hab : a ≤ b) (hpq : p ≤ q) (h : ∀ ζ ∈ Sides a b p q, F ζ = G ζ) :
    BdRect a b p q F = BdRect a b p q G := by
  simp only [BdRect]
  congr 1
  · congr 1
    · congr 1
      · refine intervalIntegral.integral_congr fun t ht => h _ ?_
        rw [uIcc_of_le hab] at ht
        exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
      · refine intervalIntegral.integral_congr fun t ht => h _ ?_
        rw [uIcc_of_le hab] at ht
        exact ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
    · congr 1
      refine intervalIntegral.integral_congr fun t ht => h _ ?_
      rw [uIcc_of_le hpq] at ht
      exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  · congr 1
    refine intervalIntegral.integral_congr fun t ht => h _ ?_
    rw [uIcc_of_le hpq] at ht
    exact ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩

theorem cauchy_rect {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) {a b p q : ℝ}
    (hab : a ≤ b) (hpq : p ≤ q) (hR : ClosedRectangle a b p q ⊆ V) {z : ℂ}
    (h1 : a < z.re) (h2 : z.re < b) (h3 : p < z.im) (h4 : z.im < q) :
    BdRect a b p q (fun ζ => f ζ * (ζ - z)⁻¹) = 2 * π * I * f z := by
  have hzV : z ∈ V := hR ⟨h1.le, h2.le, h3.le, h4.le⟩
  have hg : DifferentiableOn ℂ (dslope f z) V := (Complex.differentiableOn_dslope (hV.mem_nhds hzV)).2 hf
  have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (dslope f z)
    ((a : ℂ) + p * I) ((b : ℂ) + q * I) (hg.mono fun ζ hζ => by
      rw [mem_reProdIm] at hζ
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
        add_im, mul_im, zero_add, uIcc_of_le hab, uIcc_of_le hpq] at hζ
      exact hR ⟨hζ.1.1, hζ.1.2, hζ.2.1, hζ.2.2⟩)
  have h0' : BdRect a b p q (dslope f z) = 0 := by
    simpa [BdRect] using h0
  have hne : ∀ ζ ∈ Sides a b p q, ζ ≠ z := by
    rintro ζ ⟨-, h | h | h | h⟩ rfl <;> linarith
  have hS : Sides a b p q ⊆ V := fun ζ hζ => hR hζ.1
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Sides a b p q) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)
  have hF : ContinuousOn (fun ζ => f ζ * (ζ - z)⁻¹) (Sides a b p q) := (hf.continuousOn.mono hS).mul hW
  have e : BdRect a b p q (dslope f z) =
      BdRect a b p q (fun ζ => f ζ * (ζ - z)⁻¹ - f z * (ζ - z)⁻¹) := by
    refine bd_congr hab hpq fun ζ hζ => ?_
    rw [dslope_of_ne _ (hne ζ hζ), slope_def_field, div_eq_mul_inv]
    ring
  rw [e, bd_sub_mul (W := fun ζ => (ζ - z)⁻¹) (f z) hab hpq hF hW, winding h1 h2 h3 h4] at h0'
  linear_combination h0'

theorem appr_rect {K : Set ℂ} (hK : IsCompact K) {a b p q : ℝ} (hab : a ≤ b) (hpq : p ≤ q) {f : ℂ → ℂ}
    (hf : ContinuousOn f (Sides a b p q)) (hoff : ∀ ζ ∈ Sides a b p q, ζ ∉ K) :
    RationalApproxIntegral.Appr K (fun z => BdRect a b p q (fun ζ => f ζ * (ζ - z)⁻¹)) := by
  have m1 : ∀ t ∈ Icc a b, ((t : ℂ) + p * I) ∈ Sides a b p q := fun t ht =>
    ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  have m2 : ∀ t ∈ Icc a b, ((t : ℂ) + q * I) ∈ Sides a b p q := fun t ht =>
    ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
  have m3 : ∀ t ∈ Icc p q, ((b : ℂ) + t * I) ∈ Sides a b p q := fun t ht =>
    ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  have m4 : ∀ t ∈ Icc p q, ((a : ℂ) + t * I) ∈ Sides a b p q := fun t ht =>
    ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
  have i1 := RationalApproxIntegral.appr_integral hK hab (φ := fun t : ℝ => f (t + p * I)) (γ := fun t : ℝ => t + p * I)
    (hf.comp (by fun_prop) m1) (by fun_prop) fun t ht => hoff _ (m1 t ht)
  have i2 := RationalApproxIntegral.appr_integral hK hab (φ := fun t : ℝ => f (t + q * I)) (γ := fun t : ℝ => t + q * I)
    (hf.comp (by fun_prop) m2) (by fun_prop) fun t ht => hoff _ (m2 t ht)
  have i3 := RationalApproxIntegral.appr_integral hK hpq (φ := fun t : ℝ => f (b + t * I)) (γ := fun t : ℝ => b + t * I)
    (hf.comp (by fun_prop) m3) (by fun_prop) fun t ht => hoff _ (m3 t ht)
  have i4 := RationalApproxIntegral.appr_integral hK hpq (φ := fun t : ℝ => f (a + t * I)) (γ := fun t : ℝ => a + t * I)
    (hf.comp (by fun_prop) m4) (by fun_prop) fun t ht => hoff _ (m4 t ht)
  exact ((i1.sub i2).add (i3.const_mul I)).sub (i4.const_mul I)

end RectangleRationalApprox
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace AnnulusRationalApprox
open Complex Set MeasureTheory Metric
open scoped Real

theorem cauchy_ann {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hA : ClosedAnnulus r R ⊆ V) {z : ℂ} (h1 : r < ‖z‖) (h2 : ‖z‖ < R) :
    (∮ ζ in C(0, R), f ζ * (ζ - z)⁻¹) - (∮ ζ in C(0, r), f ζ * (ζ - z)⁻¹) = 2 * π * I * f z := by
  have hR0 : 0 ≤ R := hr.le.trans hrR
  have hzV : z ∈ V := hA ⟨h1.le, h2.le⟩
  have hg : DifferentiableOn ℂ (dslope f z) V := (Complex.differentiableOn_dslope (hV.mem_nhds hzV)).2 hf
  have hsub : closedBall (0 : ℂ) R \ ball 0 r ⊆ V := fun ζ hζ => hA
    ⟨by simpa using hζ.2, by simpa using hζ.1⟩
  have hann := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hr hrR
    (f := dslope f z) (s := ∅) countable_empty (hg.continuousOn.mono hsub) (fun ζ hζ => by
      refine hg.differentiableAt (hV.mem_nhds (hsub ⟨ball_subset_closedBall hζ.1.1, fun h => hζ.1.2 ?_⟩))
      exact ball_subset_closedBall h)
  have key : ∀ ρ : ℝ, 0 ≤ ρ → ρ ≠ ‖z‖ → sphere (0 : ℂ) ρ ⊆ V →
      (∮ ζ in C(0, ρ), dslope f z ζ) =
        (∮ ζ in C(0, ρ), f ζ * (ζ - z)⁻¹) - f z * ∮ ζ in C(0, ρ), (ζ - z)⁻¹ := by
    intro ρ hρ hne hS
    have hnz : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ≠ z := fun ζ hζ e => hne (by
      rw [← e]; simpa using hζ.symm)
    have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere (0 : ℂ) ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hnz ζ hζ)
    have hF : ContinuousOn (fun ζ => f ζ * (ζ - z)⁻¹) (sphere (0 : ℂ) ρ) :=
      (hf.continuousOn.mono hS).mul hW
    have hcF : CircleIntegrable (fun ζ => f ζ * (ζ - z)⁻¹) 0 ρ := hF.circleIntegrable hρ
    have hcW : CircleIntegrable (fun ζ => f z * (ζ - z)⁻¹) 0 ρ :=
      (continuousOn_const.mul hW).circleIntegrable hρ
    rw [← circleIntegral.integral_const_mul, ← circleIntegral.integral_sub hcF hcW]
    refine circleIntegral.integral_congr hρ fun ζ hζ => ?_
    rw [dslope_of_ne _ (hnz ζ hζ), slope_def_field, div_eq_mul_inv]
    ring
  have sR : sphere (0 : ℂ) R ⊆ V := fun ζ hζ => hA ⟨by
    rw [mem_sphere_zero_iff_norm.1 hζ]; exact hrR, by rw [mem_sphere_zero_iff_norm.1 hζ]⟩
  have sr : sphere (0 : ℂ) r ⊆ V := fun ζ hζ => hA ⟨by
    rw [mem_sphere_zero_iff_norm.1 hζ], by rw [mem_sphere_zero_iff_norm.1 hζ]; exact hrR⟩
  rw [key R hR0 h2.ne' sR, key r hr.le h1.ne sr] at hann
  have wR : (∮ ζ in C(0, R), (ζ - z)⁻¹) = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using h2)
  have wr : (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
    have hne : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ - z ≠ 0 := fun ζ hζ e => by
      rw [sub_eq_zero.1 e, mem_closedBall_zero_iff] at hζ
      linarith
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne) fun ζ hζ => ?_
    have := hne ζ (ball_subset_closedBall hζ.1)
    exact ((differentiableAt_id.sub (differentiableAt_const z)).inv this)
  rw [wR, wr] at hann
  linear_combination hann

theorem appr_circle {K : Set ℂ} (hK : IsCompact K) {ρ : ℝ} {f : ℂ → ℂ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (sphere 0 ρ)) (hoff : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ ∉ K) :
    RationalApproxIntegral.Appr K (fun z => ∮ ζ in C(0, ρ), f ζ * (ζ - z)⁻¹) := by
  have hm : ∀ t : ℝ, circleMap 0 ρ t ∈ sphere (0 : ℂ) ρ := fun t => circleMap_mem_sphere _ hρ t
  have hc : Continuous (circleMap 0 ρ) := continuous_circleMap 0 ρ
  have hi := RationalApproxIntegral.appr_integral hK (u := 0) (v := 2 * π) (by positivity)
    (φ := fun t => deriv (circleMap 0 ρ) t * f (circleMap 0 ρ t)) (γ := circleMap 0 ρ)
    (by
      have e : (fun t => deriv (circleMap 0 ρ) t * f (circleMap 0 ρ t)) =
          fun t => (circleMap 0 ρ t * I) * f (circleMap 0 ρ t) := by
        funext t
        rw [deriv_circleMap]
      rw [e]
      exact (hc.mul continuous_const).continuousOn.mul
        (hf.comp hc.continuousOn fun t _ => hm t))
    hc.continuousOn fun t _ => hoff _ (hm t)
  refine hi.congr fun z _ => ?_
  simp only [circleIntegral, smul_eq_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  ring

end AnnulusRationalApprox
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace MatrixRationalApprox
open Complex Set Metric RationalApproxIntegral RectangleRationalApprox AnnulusRationalApprox
open scoped Real

theorem isCompact_closedRectangle (a b p q : ℝ) : IsCompact (ClosedRectangle a b p q) := by
  have e : ClosedRectangle a b p q = Icc a b ×ℂ Icc p q := by
    ext z
    simp only [ClosedRectangle, mem_reProdIm, Set.mem_ofPred_eq, mem_Icc]
    tauto
  rw [e]
  exact isCompact_Icc.reProdIm isCompact_Icc

theorem isCompact_closedAnnulus (r R : ℝ) : IsCompact (ClosedAnnulus r R) := by
  refine (isCompact_closedBall (0 : ℂ) R).of_isClosed_subset ?_ fun z hz => by simpa using hz.2
  have e : ClosedAnnulus r R = {z : ℂ | r ≤ ‖z‖} ∩ {z : ℂ | ‖z‖ ≤ R} := rfl
  rw [e]
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

theorem clamp_dist {c d e t : ℝ} (h : c ≤ d) (h1 : c - e ≤ t) (h2 : t ≤ d + e) (he : 0 ≤ e) :
    |t - max c (min d t)| ≤ e ∧ c ≤ max c (min d t) ∧ max c (min d t) ≤ d := by
  refine ⟨?_, le_max_left _ _, max_le h (min_le_left _ _)⟩
  rw [abs_le]
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

theorem scalar_rect {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) {c0 c1 y0 y1 : ℝ}
    (hK : ClosedRectangle c0 c1 y0 y1 ⊆ V) : Appr (ClosedRectangle c0 c1 y0 y1) f := by
  by_cases hne : c0 ≤ c1 ∧ y0 ≤ y1
  · obtain ⟨h01, hy⟩ := hne
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedRectangle c0 c1 y0 y1).exists_cthickening_subset_open hV hK
    set d := δ / 2 with hd
    have hd0 : 0 < d := by positivity
    have hab : c0 - d ≤ c1 + d := by linarith
    have hpq : y0 - d ≤ y1 + d := by linarith
    have hR : ClosedRectangle (c0 - d) (c1 + d) (y0 - d) (y1 + d) ⊆ V := by
      rintro ζ ⟨a1, a2, a3, a4⟩
      obtain ⟨b1, b2, b3⟩ := clamp_dist h01 a1 a2 hd0.le
      obtain ⟨e1, e2, e3⟩ := clamp_dist hy a3 a4 hd0.le
      refine hsub (mem_cthickening_of_dist_le ζ
        (((max c0 (min c1 ζ.re) : ℝ) : ℂ) + ((max y0 (min y1 ζ.im) : ℝ) : ℂ) * I) δ _ ?_ ?_)
      · exact ⟨by simp, by simpa using b3, by simp, by simpa using e3⟩
      · rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, sub_im, add_im, mul_im, zero_add]
        linarith
    have hS : Sides (c0 - d) (c1 + d) (y0 - d) (y1 + d) ⊆ V := fun ζ hζ => hR hζ.1
    have hoff : ∀ ζ ∈ Sides (c0 - d) (c1 + d) (y0 - d) (y1 + d), ζ ∉ ClosedRectangle c0 c1 y0 y1 := by
      rintro ζ ⟨-, h | h | h | h⟩ ⟨a1, a2, a3, a4⟩ <;> linarith
    have ha := appr_rect (isCompact_closedRectangle c0 c1 y0 y1) hab hpq (hf.continuousOn.mono hS) hoff
    refine (ha.const_mul (2 * π * I)⁻¹).congr fun z hz => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hz
    rw [cauchy_rect hV hf hab hpq hR (by linarith) (by linarith) (by linarith) (by linarith),
      ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]
  · intro ε _
    refine ⟨Empty, inferInstance, fun e => e.elim, fun e => e.elim, fun e => e.elim, fun z hz => ?_⟩
    obtain ⟨a1, a2, a3, a4⟩ := hz
    exact (hne ⟨a1.trans a2, a3.trans a4⟩).elim

theorem scalar_ann {V : Set ℂ} (hV : IsOpen V) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hK : ClosedAnnulus r R ⊆ V) : Appr (ClosedAnnulus r R) f := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedAnnulus r R).exists_cthickening_subset_open hV hK
  set d := min δ (r / 2) with hd
  have hd0 : 0 < d := lt_min hδ (by positivity)
  have hdδ : d ≤ δ := min_le_left _ _
  have hdr : d ≤ r / 2 := min_le_right _ _
  have hr' : 0 < r - d := by linarith
  have hle : r - d ≤ R + d := by linarith
  have hA : ClosedAnnulus (r - d) (R + d) ⊆ V := by
    rintro ζ ⟨a1, a2⟩
    have hn : 0 < ‖ζ‖ := by linarith
    obtain ⟨b1, b2, b3⟩ := clamp_dist hrR.le a1 a2 hd0.le
    set s := max r (min R ‖ζ‖) with hs
    have hs0 : 0 < s := by linarith
    refine hsub (mem_cthickening_of_dist_le ζ (((s / ‖ζ‖ : ℝ) : ℂ) * ζ) δ _ ?_ ?_)
    · have e : ‖((s / ‖ζ‖ : ℝ) : ℂ) * ζ‖ = s := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        field_simp
      exact ⟨by rw [e]; exact b2, by rw [e]; exact b3⟩
    · have e : ζ - ((s / ‖ζ‖ : ℝ) : ℂ) * ζ = (((1 - s / ‖ζ‖ : ℝ)) : ℂ) * ζ := by
        push_cast
        ring
      rw [dist_eq_norm, e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have e2 : |1 - s / ‖ζ‖| * ‖ζ‖ = |‖ζ‖ - s| := by
        rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
        congr 1
        field_simp
      rw [e2]
      linarith
  have so : ∀ ζ ∈ sphere (0 : ℂ) (R + d), ζ ∉ ClosedAnnulus r R := fun ζ hζ h => by
    have := mem_sphere_zero_iff_norm.1 hζ
    linarith [h.2]
  have si : ∀ ζ ∈ sphere (0 : ℂ) (r - d), ζ ∉ ClosedAnnulus r R := fun ζ hζ h => by
    have := mem_sphere_zero_iff_norm.1 hζ
    linarith [h.1]
  have sV : ∀ ρ, r - d ≤ ρ → ρ ≤ R + d → sphere (0 : ℂ) ρ ⊆ V := fun ρ h1 h2 ζ hζ => hA ⟨by
    rw [mem_sphere_zero_iff_norm.1 hζ]; exact h1, by rw [mem_sphere_zero_iff_norm.1 hζ]; exact h2⟩
  have ao := appr_circle (isCompact_closedAnnulus r R) (by linarith : 0 ≤ R + d)
    (hf.continuousOn.mono (sV _ hle le_rfl)) so
  have ai := appr_circle (isCompact_closedAnnulus r R) hr'.le (hf.continuousOn.mono (sV _ le_rfl hle)) si
  refine ((ao.sub ai).const_mul (2 * π * I)⁻¹).congr fun z hz => ?_
  rw [cauchy_ann hV hf hr' hle hA (by linarith [hz.1]) (by linarith [hz.2]),
    ← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_mul]

theorem matrix_of_entries {N : ℕ} {K : Set ℂ} {τ : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ i j, Appr K (fun z => τ z i j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ), (∀ k, w k ∉ K) ∧
      ∀ z ∈ K, ∀ i j, ‖τ z i j - SimplePoleRationalMatrix w A z i j‖ ≤ ε := by
  choose ι fι w c hw hb using fun i j => h i j ε hε
  let T := Σ p : Fin N × Fin N, ι p.1 p.2
  let W : T → ℂ := fun x => w x.1.1 x.1.2 x.2
  let B : T → Matrix (Fin N) (Fin N) ℂ := fun x => Matrix.single x.1.1 x.1.2 (c x.1.1 x.1.2 x.2)
  let e := Fintype.equivFin T
  refine ⟨Fintype.card T, W ∘ e.symm, B ∘ e.symm, fun k => hw _ _ _, fun z hz i j => ?_⟩
  have hs : SimplePoleRationalMatrix (W ∘ e.symm) (B ∘ e.symm) z i j = ∑ k, (w i j k - z)⁻¹ * c i j k := by
    simp only [SimplePoleRationalMatrix, Matrix.sum_apply, Matrix.smul_apply, Function.comp, smul_eq_mul]
    rw [Equiv.sum_comp e.symm (fun x => (W x - z)⁻¹ * B x i j), Fintype.sum_sigma,
      Fintype.sum_eq_single (i, j)]
    · simp [B, W]
    · rintro ⟨i', j'⟩ hp
      refine Finset.sum_eq_zero fun k _ => ?_
      have : B ⟨(i', j'), k⟩ i j = 0 := by
        simp only [B]
        rw [Matrix.single_apply_of_ne]
        rintro ⟨rfl, rfl⟩
        exact hp rfl
      rw [this, mul_zero]
  rw [hs]
  exact hb i j z hz

end MatrixRationalApprox

theorem stRatR : StRatR := fun _ _ _ _ _ _ _ hV hK hτ _ hε =>
  MatrixRationalApprox.matrix_of_entries (fun i j => MatrixRationalApprox.scalar_rect hV (hτ i j) hK) hε

theorem stRatA : StRatA := fun _ _ _ _ _ hr hrR hV hK hτ _ hε =>
  MatrixRationalApprox.matrix_of_entries (fun i j => MatrixRationalApprox.scalar_ann hV (hτ i j) hr hrR hK) hε

end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace HolomorphicOnClosed
open Filter Topology

theorem continuousHolomorphicOn_mono {S T : Set ℂ} (hST : S ⊆ T) {f : ℂ → ℂ} (h : ContinuousHolomorphicOn T f) : ContinuousHolomorphicOn S f :=
  ⟨h.1.mono hST, h.2.mono (interior_mono hST)⟩

theorem continuousHolomorphicOn_const (S : Set ℂ) (c : ℂ) : ContinuousHolomorphicOn S (fun _ => c) :=
  ⟨continuousOn_const, differentiableOn_const c⟩

theorem continuousHolomorphicOn_sub {S : Set ℂ} {f g : ℂ → ℂ} (hf : ContinuousHolomorphicOn S f) (hg : ContinuousHolomorphicOn S g) : ContinuousHolomorphicOn S (f - g) :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem continuousHolomorphicOn_const_sub {S : Set ℂ} {f : ℂ → ℂ} (c : ℂ) (hf : ContinuousHolomorphicOn S f) : ContinuousHolomorphicOn S (fun z => c - f z) :=
  ⟨continuousOn_const.sub hf.1, (differentiableOn_const c).sub hf.2⟩

theorem continuousHolomorphicOn_const_add {S : Set ℂ} {f : ℂ → ℂ} (c : ℂ) (hf : ContinuousHolomorphicOn S f) : ContinuousHolomorphicOn S (fun z => c + f z) :=
  ⟨continuousOn_const.add hf.1, (differentiableOn_const c).add hf.2⟩

theorem continuousHolomorphicOn_matrix_mul {N : ℕ} {S : Set ℂ} {a b : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (ha : ∀ i j, ContinuousHolomorphicOn S (fun z => a z i j)) (hb : ∀ i j, ContinuousHolomorphicOn S (fun z => b z i j)) (i j : Fin N) :
    ContinuousHolomorphicOn S (fun z => (a z * b z) i j) := by
  simp only [Matrix.mul_apply]
  constructor
  · exact continuousOn_finsetSum _ fun l _ => (ha i l).1.mul (hb l j).1
  · exact DifferentiableOn.fun_sum fun l _ => (ha i l).2.mul (hb l j).2

theorem norm_matMul_le {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ} {a b : ℝ} (ha : ∀ i j, ‖A i j‖ ≤ a)
    (hb : ∀ i j, ‖B i j‖ ≤ b) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (i j : Fin N) :
    ‖(A * B) i j‖ ≤ (N + 1 : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ l, A i l * B l j‖ ≤ ∑ l, ‖A i l * B l j‖ := norm_sum_le _ _
    _ ≤ ∑ _l : Fin N, a * b := by
        refine Finset.sum_le_sum fun l _ => ?_
        rw [norm_mul]
        exact mul_le_mul (ha _ _) (hb _ _) (norm_nonneg _) ha0
    _ = (N : ℝ) * (a * b) := by simp
    _ ≤ (N + 1 : ℝ) * (a * b) := by
        have : 0 ≤ a * b := mul_nonneg ha0 hb0
        nlinarith

theorem exists_continuousHolomorphicOn_limit {S : Set ℂ} {u : ℕ → ℂ → ℂ} (hu : ∀ k, ContinuousHolomorphicOn S (u k))
    (hd : ∀ k, ∀ z ∈ S, ‖u (k + 1) z - u k z‖ ≤ (1 / 2 : ℝ) ^ k) :
    ∃ v, ContinuousHolomorphicOn S v ∧ ∀ z ∈ S, Tendsto (fun k => u k z) atTop (𝓝 (v z)) := by
  have hr : (1 / 2 : ℝ) < 1 := by norm_num
  have hd' : ∀ z ∈ S, ∀ k, dist (u k z) (u (k + 1) z) ≤ 1 * (1 / 2 : ℝ) ^ k := fun z hz k => by
    rw [dist_comm, dist_eq_norm, one_mul]; exact hd k z hz
  have hex : ∀ z, ∃ a, z ∈ S → Tendsto (fun k => u k z) atTop (𝓝 a) := fun z => by
    by_cases hz : z ∈ S
    · obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr (hd' z hz))
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => absurd h hz⟩
  choose v hv using hex
  have hU : TendstoUniformlyOn u v atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0 : Tendsto (fun n : ℕ => 1 * (1 / 2 : ℝ) ^ n / (1 - 1 / 2)) atTop (𝓝 (1 * 0 / (1 - 1 / 2))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hr).const_mul 1).div_const _
    have h1 : (1 * 0 / (1 - 1 / 2) : ℝ) < ε := by simpa using hε
    filter_upwards [h0.eventually (gt_mem_nhds h1)] with n hn z hz
    rw [dist_comm]
    exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto _ _ hr (hd' z hz) (hv z hz) n) hn
  refine ⟨v, ⟨hU.continuousOn (Frequently.of_forall fun k => (hu k).1), ?_⟩, hv⟩
  exact ((hU.mono interior_subset).tendstoLocallyUniformlyOn).differentiableOn
    (Eventually.of_forall fun k => (hu k).2) isOpen_interior

theorem det_ne_zero_near {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : ∀ i j, ‖A i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ))) : A.det ≠ 0 := by
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hs : (N : ℝ) * (1 / (4 * (N + 1 : ℝ))) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have hq : 1 / (4 * (N + 1 : ℝ)) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le (by norm_num); nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  apply det_ne_zero_of_sum_row_lt_diag
  intro k
  have hdiag : 3 / 4 ≤ ‖A k k‖ := by
    have h1 := hA k k
    rw [Matrix.one_apply_eq] at h1
    have h2 : ‖(1 : ℂ)‖ ≤ ‖A k k‖ + ‖A k k - 1‖ := by
      have := norm_sub_le (A k k) (A k k - 1)
      simpa using this
    rw [norm_one] at h2
    linarith
  have hoff : ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ 1 / 4 := by
    calc ∑ j ∈ Finset.univ.erase k, ‖A k j‖ ≤ ∑ _j ∈ Finset.univ.erase k, 1 / (4 * (N + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have h1 := hA k j
          rwa [Matrix.one_apply_ne (Finset.ne_of_mem_erase hj).symm, sub_zero] at h1
      _ = ((Finset.univ.erase k).card : ℝ) * (1 / (4 * (N + 1 : ℝ))) := by simp
      _ ≤ (N : ℝ) * (1 / (4 * (N + 1 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.univ.erase k).card ≤ N := by
            simp
          exact_mod_cast this
      _ ≤ 1 / 4 := hs
  linarith

end HolomorphicOnClosed
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace CartanNeumannIteration
open Filter Topology HolomorphicOnClosed

section iter
variable {N : ℕ}

def neumannIterRight (Q : (ℂ → ℂ) → ℂ → ℂ) (h : ℂ → Matrix (Fin N) (Fin N) ℂ) : ℕ → ℂ → Matrix (Fin N) (Fin N) ℂ
  | 0 => fun _ => 1
  | k + 1 => fun z => Matrix.of fun i j =>
      (1 : Matrix (Fin N) (Fin N) ℂ) i j - Q (fun w => (h w * neumannIterRight Q h k w) i j) z

def neumannProductEntry (Q : (ℂ → ℂ) → ℂ → ℂ) (h : ℂ → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (i j : Fin N) : ℂ → ℂ :=
  fun w => (h w * neumannIterRight Q h k w) i j

def neumannIterLeft (P Q : (ℂ → ℂ) → ℂ → ℂ) (h : ℂ → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (z : ℂ) (i j : Fin N) : ℂ :=
  (1 : Matrix (Fin N) (Fin N) ℂ) i j + P (neumannProductEntry Q h k i j) z

theorem neumannIterRight_succ (Q : (ℂ → ℂ) → ℂ → ℂ) (h : ℂ → Matrix (Fin N) (Fin N) ℂ) (k : ℕ) (z : ℂ) (i j : Fin N) :
    neumannIterRight Q h (k + 1) z i j = (1 : Matrix (Fin N) (Fin N) ℂ) i j - Q (neumannProductEntry Q h k i j) z := rfl

theorem norm_one_entry (i j : Fin N) : ‖(1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem quarter_le : 1 / (4 * (N + 1 : ℝ)) ≤ 1 := by
  rw [div_le_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

theorem norm_le_two {a : ℂ} {i j : Fin N}
    (ha : ‖a - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ))) : ‖a‖ ≤ 2 := by
  have h1 := norm_sub_le (a - (1 : Matrix (Fin N) (Fin N) ℂ) i j) (-(1 : Matrix (Fin N) (Fin N) ℂ) i j)
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h1
  linarith [norm_one_entry (N := N) i j, quarter_le (N := N)]

structure NeumannIterationData (K K₁ K₂ : Set ℂ) (P Q : (ℂ → ℂ) → ℂ → ℂ) (C ε : ℝ)
    (h : ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop where
  sub1 : K ⊆ K₁
  sub2 : K ⊆ K₂
  spl : IsBoundedAdditiveSplitting K K₁ K₂ P Q C
  hol : ∀ i j, ContinuousHolomorphicOn K (fun z => h z i j)
  bd : ∀ z ∈ K, ∀ i j, ‖h z i j‖ ≤ ε
  pos : 0 < ε
  small : max C 1 * ((N + 1 : ℝ) * ε) ≤ 1 / (8 * (N + 1 : ℝ))

variable {K K₁ K₂ : Set ℂ} {P Q : (ℂ → ℂ) → ℂ → ℂ} {C ε : ℝ} {h : ℂ → Matrix (Fin N) (Fin N) ℂ}

theorem NeumannIterationData.splB (H : NeumannIterationData K K₁ K₂ P Q C ε h) {φ : ℂ → ℂ} (hφ : ContinuousHolomorphicOn K φ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z ∈ K, ‖φ z‖ ≤ B) : ContinuousHolomorphicOn K₁ (P φ) ∧ ContinuousHolomorphicOn K₂ (Q φ) ∧ (∀ z ∈ K, φ z = P φ z + Q φ z) ∧
      (∀ z ∈ K₁, ‖P φ z‖ ≤ max C 1 * B) ∧ ∀ z ∈ K₂, ‖Q φ z‖ ≤ max C 1 * B := by
  obtain ⟨h1, h2, h3, h4⟩ := H.spl.1 φ hφ ⟨B, hB⟩
  obtain ⟨h5, h6⟩ := h4 B hB
  have hc : C * B ≤ max C 1 * B := mul_le_mul_of_nonneg_right (le_max_left _ _) hB0
  exact ⟨h1, h2, h3, fun z hz => (h5 z hz).trans hc, fun z hz => (h6 z hz).trans hc⟩

theorem NeumannIterationData.phiReg (H : NeumannIterationData K K₁ K₂ P Q C ε h) {k : ℕ}
    (hG : ∀ i j, ContinuousHolomorphicOn K₂ (fun z => neumannIterRight Q h k z i j)) (hB : ∀ z ∈ K₂, ∀ i j, ‖neumannIterRight Q h k z i j‖ ≤ 2)
    (i j : Fin N) : ContinuousHolomorphicOn K (neumannProductEntry Q h k i j) ∧ ∀ z ∈ K, ‖neumannProductEntry Q h k i j z‖ ≤ (N + 1 : ℝ) * (ε * 2) :=
  ⟨continuousHolomorphicOn_matrix_mul H.hol (fun i j => continuousHolomorphicOn_mono H.sub2 (hG i j)) i j, fun z hz =>
    norm_matMul_le (H.bd z hz) (hB z (H.sub2 hz)) H.pos.le (by norm_num) i j⟩

theorem NeumannIterationData.bound0 (H : NeumannIterationData K K₁ K₂ P Q C ε h) : 0 ≤ (N + 1 : ℝ) * (ε * 2) := by
  have := H.pos
  positivity

theorem NeumannIterationData.phiSmall (H : NeumannIterationData K K₁ K₂ P Q C ε h) :
    max C 1 * ((N + 1 : ℝ) * (ε * 2)) ≤ 1 / (4 * (N + 1 : ℝ)) := by
  have h1 := H.small
  calc max C 1 * ((N + 1 : ℝ) * (ε * 2)) = 2 * (max C 1 * ((N + 1 : ℝ) * ε)) := by ring
    _ ≤ 2 * (1 / (8 * (N + 1 : ℝ))) := by linarith
    _ = 1 / (4 * (N + 1 : ℝ)) := by
        have : (N + 1 : ℝ) ≠ 0 := by positivity
        field_simp; norm_num

theorem NeumannIterationData.reg (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) :
    (∀ i j, ContinuousHolomorphicOn K₂ (fun z => neumannIterRight Q h k z i j)) ∧ ∀ z ∈ K₂, ∀ i j, ‖neumannIterRight Q h k z i j‖ ≤ 2 := by
  induction k with
  | zero =>
    exact ⟨fun i j => continuousHolomorphicOn_const _ _, fun z _ i j => (norm_one_entry i j).trans (by norm_num)⟩
  | succ k ih =>
    have hs := fun i j => H.splB (H.phiReg ih.1 ih.2 i j).1 H.bound0 (H.phiReg ih.1 ih.2 i j).2
    refine ⟨fun i j => continuousHolomorphicOn_const_sub _ (hs i j).2.1, fun z hz i j => ?_⟩
    refine norm_le_two (i := i) (j := j) ?_
    rw [neumannIterRight_succ, sub_sub_cancel_left, norm_neg]
    exact ((hs i j).2.2.2.2 z hz).trans H.phiSmall

theorem NeumannIterationData.splitting_neumannProductEntry_bound (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) (i j : Fin N) :
    ContinuousHolomorphicOn K₁ (P (neumannProductEntry Q h k i j)) ∧ ContinuousHolomorphicOn K₂ (Q (neumannProductEntry Q h k i j)) ∧
      (∀ z ∈ K, neumannProductEntry Q h k i j z = P (neumannProductEntry Q h k i j) z + Q (neumannProductEntry Q h k i j) z) ∧
      (∀ z ∈ K₁, ‖P (neumannProductEntry Q h k i j) z‖ ≤ 1 / (4 * (N + 1 : ℝ))) ∧
      ∀ z ∈ K₂, ‖Q (neumannProductEntry Q h k i j) z‖ ≤ 1 / (4 * (N + 1 : ℝ)) := by
  have r := H.reg k
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.splB (H.phiReg r.1 r.2 i j).1 H.bound0 (H.phiReg r.1 r.2 i j).2
  exact ⟨h1, h2, h3, fun z hz => (h4 z hz).trans H.phiSmall, fun z hz => (h5 z hz).trans H.phiSmall⟩

theorem NeumannIterationData.norm_neumannIterRight_sub_one_le (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) {z : ℂ} (hz : z ∈ K₂) (i j : Fin N) :
    ‖neumannIterRight Q h (k + 1) z i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ)) := by
  rw [neumannIterRight_succ, sub_sub_cancel_left, norm_neg]
  exact (H.splitting_neumannProductEntry_bound k i j).2.2.2.2 z hz

theorem NeumannIterationData.norm_neumannIterLeft_sub_one_le (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) {z : ℂ} (hz : z ∈ K₁) (i j : Fin N) :
    ‖neumannIterLeft P Q h k z i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ)) := by
  rw [neumannIterLeft, add_sub_cancel_left]
  exact (H.splitting_neumannProductEntry_bound k i j).2.2.2.1 z hz

theorem NeumannIterationData.diffStep (H : NeumannIterationData K K₁ K₂ P Q C ε h) {k : ℕ} {d : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ z ∈ K₂, ∀ i j, ‖neumannIterRight Q h (k + 1) z i j - neumannIterRight Q h k z i j‖ ≤ d) (i j : Fin N) :
    (∀ z ∈ K₁, ‖P (neumannProductEntry Q h (k + 1) i j) z - P (neumannProductEntry Q h k i j) z‖ ≤ d / 2) ∧
    ∀ z ∈ K₂, ‖Q (neumannProductEntry Q h (k + 1) i j) z - Q (neumannProductEntry Q h k i j) z‖ ≤ d / 2 := by
  have r1 := H.reg k
  have r2 := H.reg (k + 1)
  have ha := H.phiReg r2.1 r2.2 i j
  have hb := H.phiReg r1.1 r1.2 i j
  have hsub := H.spl.2 _ _ ha.1 hb.1 ⟨_, ha.2⟩ ⟨_, hb.2⟩
  have hdb : ∀ z ∈ K, ‖(neumannProductEntry Q h (k + 1) i j - neumannProductEntry Q h k i j) z‖ ≤ (N + 1 : ℝ) * (ε * d) := by
    intro z hz
    have e : (neumannProductEntry Q h (k + 1) i j - neumannProductEntry Q h k i j) z =
        (h z * (neumannIterRight Q h (k + 1) z - neumannIterRight Q h k z)) i j := by
      simp only [neumannProductEntry, Pi.sub_apply, mul_sub, Matrix.sub_apply]
    rw [e]
    refine norm_matMul_le (H.bd z hz) (fun i j => ?_) H.pos.le hd0 i j
    rw [Matrix.sub_apply]
    exact hd z (H.sub2 hz) i j
  have h0 : 0 ≤ (N + 1 : ℝ) * (ε * d) := mul_nonneg (by positivity) (mul_nonneg H.pos.le hd0)
  have hs := H.splB (continuousHolomorphicOn_sub ha.1 hb.1) h0 hdb
  have e8 : 1 / (8 * (N + 1 : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hcd : max C 1 * ((N + 1 : ℝ) * (ε * d)) ≤ d / 2 := by
    calc max C 1 * ((N + 1 : ℝ) * (ε * d)) = (max C 1 * ((N + 1 : ℝ) * ε)) * d := by ring
      _ ≤ 1 / 2 * d := mul_le_mul_of_nonneg_right (H.small.trans e8) hd0
      _ = d / 2 := by ring
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rw [← hsub.1 z hz]; exact (hs.2.2.2.1 z hz).trans hcd
  · rw [← hsub.2 z hz]; exact (hs.2.2.2.2 z hz).trans hcd

theorem NeumannIterationData.norm_neumannIterRight_succ_sub_le (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) :
    ∀ z ∈ K₂, ∀ i j, ‖neumannIterRight Q h (k + 1) z i j - neumannIterRight Q h k z i j‖ ≤ (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro z hz i j
    exact (H.norm_neumannIterRight_sub_one_le 0 hz i j).trans (by simpa using quarter_le (N := N))
  | succ k ih =>
    intro z hz i j
    have h1 := (H.diffStep (by positivity) ih i j).2 z hz
    have e : neumannIterRight Q h (k + 1 + 1) z i j - neumannIterRight Q h (k + 1) z i j =
        -(Q (neumannProductEntry Q h (k + 1) i j) z - Q (neumannProductEntry Q h k i j) z) := by
      rw [neumannIterRight_succ, neumannIterRight_succ]; ring
    rw [e, norm_neg, pow_succ]
    linarith

theorem NeumannIterationData.norm_neumannIterLeft_succ_sub_le (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) :
    ∀ z ∈ K₁, ∀ i j, ‖neumannIterLeft P Q h (k + 1) z i j - neumannIterLeft P Q h k z i j‖ ≤ (1 / 2 : ℝ) ^ k := by
  intro z hz i j
  have h1 := (H.diffStep (by positivity) (H.norm_neumannIterRight_succ_sub_le k) i j).1 z hz
  have e : neumannIterLeft P Q h (k + 1) z i j - neumannIterLeft P Q h k z i j =
      P (neumannProductEntry Q h (k + 1) i j) z - P (neumannProductEntry Q h k i j) z := by
    simp only [neumannIterLeft]; ring
  rw [e]
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  linarith

theorem NeumannIterationData.neumannIterRight_add_mul_eq_neumannIterLeft (H : NeumannIterationData K K₁ K₂ P Q C ε h) (k : ℕ) {z : ℂ} (hz : z ∈ K) (i j : Fin N) :
    neumannIterRight Q h (k + 1) z i j + (h z * neumannIterRight Q h k z) i j = neumannIterLeft P Q h k z i j := by
  have e : (h z * neumannIterRight Q h k z) i j = P (neumannProductEntry Q h k i j) z + Q (neumannProductEntry Q h k i j) z :=
    (H.splitting_neumannProductEntry_bound k i j).2.2.1 z hz
  rw [e, neumannIterRight_succ, neumannIterLeft]; ring

theorem NeumannIterationData.core (H : NeumannIterationData K K₁ K₂ P Q C ε h) :
    ∃ f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ, (∀ i j, ContinuousHolomorphicOn K₁ (fun z => f₁ z i j)) ∧ (∀ z ∈ K₁, (f₁ z).det ≠ 0) ∧
      (∃ B, ∀ z ∈ K₁, ∀ i j, ‖f₁ z i j‖ ≤ B) ∧ (∀ i j, ContinuousHolomorphicOn K₂ (fun z => f₂ z i j)) ∧ (∀ z ∈ K₂, (f₂ z).det ≠ 0) ∧
      (∃ B, ∀ z ∈ K₂, ∀ i j, ‖f₂ z i j‖ ≤ B) ∧ ∀ z ∈ K, f₁ z = (1 + h z) * f₂ z := by
  have hG : ∀ i j, ∃ v, ContinuousHolomorphicOn K₂ v ∧ ∀ z ∈ K₂, Tendsto (fun k => neumannIterRight Q h k z i j) atTop (𝓝 (v z)) :=
    fun i j => exists_continuousHolomorphicOn_limit (u := fun k z => neumannIterRight Q h k z i j) (fun k => (H.reg k).1 i j)
      (fun k z hz => H.norm_neumannIterRight_succ_sub_le k z hz i j)
  have hF : ∀ i j, ∃ v, ContinuousHolomorphicOn K₁ v ∧ ∀ z ∈ K₁, Tendsto (fun k => neumannIterLeft P Q h k z i j) atTop (𝓝 (v z)) :=
    fun i j => exists_continuousHolomorphicOn_limit (u := fun k z => neumannIterLeft P Q h k z i j)
      (fun k => continuousHolomorphicOn_const_add _ (H.splitting_neumannProductEntry_bound k i j).1) (fun k z hz => H.norm_neumannIterLeft_succ_sub_le k z hz i j)
  choose g hgH hgT using hG
  choose f hfH hfT using hF
  have nearg : ∀ z ∈ K₂, ∀ i j, ‖g i j z - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ)) :=
    fun z hz i j => le_of_tendsto'
      (((tendsto_add_atTop_iff_nat 1).2 (hgT i j z hz)).sub_const _).norm fun k => H.norm_neumannIterRight_sub_one_le k hz i j
  have nearf : ∀ z ∈ K₁, ∀ i j, ‖f i j z - (1 : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ 1 / (4 * (N + 1 : ℝ)) :=
    fun z hz i j => le_of_tendsto' ((hfT i j z hz).sub_const _).norm fun k => H.norm_neumannIterLeft_sub_one_le k hz i j
  refine ⟨fun z => Matrix.of fun i j => f i j z, fun z => Matrix.of fun i j => g i j z, hfH,
    fun z hz => det_ne_zero_near (nearf z hz), ⟨2, fun z hz i j => norm_le_two (nearf z hz i j)⟩, hgH,
    fun z hz => det_ne_zero_near (nearg z hz), ⟨2, fun z hz i j => norm_le_two (nearg z hz i j)⟩, ?_⟩
  intro z hz
  ext i j
  have hz1 := H.sub1 hz
  have hz2 := H.sub2 hz
  have t2 : Tendsto (fun k => neumannIterRight Q h (k + 1) z i j + (h z * neumannIterRight Q h k z) i j) atTop
      (𝓝 (g i j z + ∑ l, h z i l * g l j z)) := by
    refine ((tendsto_add_atTop_iff_nat 1).2 (hgT i j z hz2)).add ?_
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum _ fun l _ => (hgT l j z hz2).const_mul _
  have e := tendsto_nhds_unique (hfT i j z hz1) (t2.congr fun k => H.neumannIterRight_add_mul_eq_neumannIterLeft k hz i j)
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact e

end iter
end CartanNeumannIteration

theorem stNeu : CartanOfBoundedSplittingNeumann := by
  intro N K K₁ K₂ P Q C hK hS
  have hc : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM : (0 : ℝ) < N + 1 := by positivity
  have hε : 0 < 1 / (8 * max C 1 * (N + 1 : ℝ) ^ 2) := by positivity
  refine ⟨_, hε, fun h hh hb => ?_⟩
  exact CartanNeumannIteration.NeumannIterationData.core (K := K) (K₁ := K₁) (K₂ := K₂) (P := P) (Q := Q) (C := C) (h := h)
    ⟨fun z hz => (hK hz).1, fun z hz => (hK hz).2, hS, hh, hb, hε, le_of_eq (by field_simp)⟩

end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleInBall
theorem rect_mono {a b p q a' b' p' q' : ℝ} (h1 : a ≤ a') (h2 : b' ≤ b) (h3 : p ≤ p') (h4 : q' ≤ q) :
    Rect a' b' p' q' ⊆ Rect a b p q := fun z hz =>
  ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
theorem rect_ball {x y w : ℝ} : Rect x (x + w) y (y + w) ⊆ Metric.ball ((x : ℂ) + y * Complex.I) (2 * w) := by
  intro z hz
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rw [Metric.mem_ball, dist_eq_norm]
  refine lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _) ?_
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]
  linarith
end RectangleInBall
open RectangleInBall in
theorem sweep_of (hR : StGlueR) (hV : StGlueV) : FrameOverEverySquare := by
  intro N ι _ U R g hc M hM
  obtain ⟨δ, hδ, hL⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : ℂ) (3 * (M + 1)))
    hc.op (fun z _ => Set.mem_iUnion.2 (hc.cov z))
  set w := min (δ / 2) 1 with hw
  have hw0 : 0 < w := lt_min (by linarith) one_pos
  have hw1 : w ≤ 1 := min_le_right _ _
  have hw2 : 2 * w ≤ δ := by have := min_le_left (δ / 2) 1; linarith
  have loc : ∀ x y : ℝ, -M - 1 ≤ x → x ≤ M + 1 → -M - 1 ≤ y → y ≤ M + 1 →
      HasFrm U g (Rect x (x + w) y (y + w)) := by
    intro x y h1 h2 h3 h4
    have hm : (x : ℂ) + y * Complex.I ∈ Metric.closedBall (0 : ℂ) (3 * (M + 1)) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, Complex.add_im, Complex.mul_im]
      have a1 : |x + (y * 0 - 0 * 1)| ≤ M + 1 := by rw [abs_le]; constructor <;> linarith
      have a2 : |0 + (y * 1 + 0 * 0)| ≤ M + 1 := by rw [abs_le]; constructor <;> linarith
      linarith
    obtain ⟨e, he⟩ := hL _ hm
    exact LocalFrameMonotone.loc_has hc (fun z hz => he (Metric.ball_subset_ball hw2 (rect_ball hz)))
  have row : ∀ y : ℝ, -M - 1 ≤ y → y ≤ M + 1 → ∀ p' q' : ℝ, y < p' → p' < q' → q' < y + w →
      HasFrm U g (Rect (-M - 1) (M + 1) p' q') := by
    intro y h3 h4 p' q' hp hpq hq
    exact ChainGluing.chain (fun a b p q => HasFrm U g (Rect a b p q))
      (fun a b p q a' b' p' q' h1 h2 h3 h4 h => LocalFrameMonotone.has_mono h (rect_mono h1 h2 h3 h4))
      (fun a b b' c p q p' q' h1 h2 h3 h4 h5 h6 hl hr => hR N ι U R g hc a b b' c p q p' q' h1 h2 h3 h4 h5 h6 hl hr)
      (A := -M - 1) (B := M + 1) (w := w) (p := y) (q := y + w) hw0
      (fun x h1 h2 => loc x y h1 h2 h3 h4) (by linarith) (M + 1) (by linarith) p' q' hp hpq hq
  have col := ChainGluing.chain (fun a b p q => HasFrm U g (Rect p q a b))
      (fun a b p q a' b' p' q' h1 h2 h3 h4 h => LocalFrameMonotone.has_mono h (rect_mono h3 h4 h1 h2))
      (fun a b b' c p q p' q' h1 h2 h3 h4 h5 h6 hl hr => hV N ι U R g hc a b b' c p q p' q' h1 h2 h3 h4 h5 h6 hl hr)
      (A := -M - 1 + w / 4) (B := M) (w := w / 2) (p := -M - 1) (q := M + 1) (by linarith)
      (fun y' h1 h2 => row (y' - w / 4) (by linarith) (by linarith) y' (y' + w / 2) (by linarith) (by linarith)
        (by linarith))
      (by linarith) M (by linarith) (-M) M (by linarith) (by linarith) (by linarith)
  exact LocalFrameMonotone.has_mono col (rect_mono le_rfl le_rfl (by linarith) le_rfl)
end UniformisedCohomology
end
end
