import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Thom

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology Finset FormsAsCovers.Infinity
open FormsAsCovers.Near (NearConvex Within)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open scoped Matrix ComplexConjugate
variable {P : Type} [Divisors P] {k : ℕ}

def sqLen (v : Fin k → ℂ) : ℝ := ∑ j, ‖v j‖ ^ 2

def ray (v : Fin k → ℂ) (i j : Fin k) : ℂ := v i * conj (v j) / sqLen v

def part (ι : Finset (Fin k)) (v : Fin k → ℂ) (j : Fin k) : ℂ := if j ∈ ι then v j else 0

def IsCoord (z : P → ℝ) (f : P → ℂ) : Prop := (∃ C, ∀ q, ‖f q‖ ≤ C) ∧ ∀ c : ℂ, (fun q => z q * (c * f q).re) ∈ (whole P).Div

def IsLeaf (z W : P → ℝ) (Z : Set P) (pt : P → Point k) : Prop := ∃ τ ∈ (whole P).Div, ∃ (L : ℝ) (H : P → ℝ), IsConvex H ∧ ∀ (U : Ultrafilter P) (l : ℝ),
  (∀ᶠ q in U, q ∈ Z ∧ 0 < z q ∧ L * z q < W q ∧ τ q ≤ l * z q) → ∃ y : Point k, y.2.1 ≠ 0 ∧ (∀ j, y.2.2 j ≠ 0) ∧
    (∀ f : Point k → ℂ, IsUnitScalingInvariant f → ContinuousAt f y → Tendsto (f ∘ pt) U (𝓝 (f y))) ∧
    ∀ w h, HasWeight w h → Patch.FlatAt y h → ∃ E ∈ (whole P).Div, z ≤ᶠ[U] E ∧ ∃ v, IsConvex v ∧ ∀ q ∈ Z, 0 < z q → 0 < E q → v q = H q + z q * h (pt q)

structure Flags (c : ℝ) (z W : P → ℝ) (Z : Set P) (g : P → Matrix (Fin k) (Fin k) ℂ) (Θ : Tests.Poly P) where
  (α p : P → Fin k → ℂ)
  x : Finset (Fin k) → P → ℝ
  X : Fin k → P → ℝ
  (ξ η : P → ℝ)
  A : Finset (Fin k) → Fin k → Fin k → P → ℂ
  (B E : Fin k → Fin k → P → ℂ)
  div_x (ι) : x ι ∈ (whole P).Div
  div_X (j) : X j ∈ (whole P).Div
  div_ξ : ξ ∈ (whole P).Div
  div_η : η ∈ (whole P).Div
  coord_A (ι i j) : IsCoord z (A ι i j)
  coord_B (i j) : IsCoord z (B i j)
  coord_E (i j) : IsCoord z (E i j)
  flat_x (j) : NearConvex (whole P) z W Z (x {j}) ∧ NearConvex (whole P) z W Z (-x {j})
  flat_X (j) : letI S := {q ∈ Z | η q - X j q < W q}; NearConvex (whole P) z W S (X j) ∧ NearConvex (whole P) z W S (-X j)
  ne {q} : q ∈ Z → 0 < z q → IsUnit (g q) ∧ ∀ j, α q j ≠ 0 ∧ ((g q)⁻¹ *ᵥ p q) j ≠ 0
  x_eq {q ι} : q ∈ Z → 0 < z q → ι.Nonempty → x ι q = z q * (Real.log (sqLen (part ι (α q))) + c)
  A_eq {q ι} : q ∈ Z → 0 < z q → ι.Nonempty → ∀ i j, A ι i j q = ray (part ι (α q)) j i
  ξ_eq {q} : q ∈ Z → 0 < z q → ξ q = z q * (Real.log (sqLen (α q ᵥ* (g q)⁻¹)) + c)
  η_eq {q} : q ∈ Z → 0 < z q → η q = z q * (Real.log (sqLen (p q)) + c)
  B_eq {q} : q ∈ Z → 0 < z q → ∀ i j, B i j q = ray (p q) i j
  E_near : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ q ∈ Z, 0 < z q → l * z q < W q → ∀ i j, ‖E i j q - ray (α q ᵥ* (g q)⁻¹) j i‖ ≤ ε
  X_near (j) : ∀ ε > 0, Within z W {q ∈ Z | 0 < z q} ε fun q =>
    min (η q - X j q) (W q) - min (-z q * Real.log (‖((g q)⁻¹ *ᵥ p q) j‖ ^ 2 / sqLen (p q))) (W q)
  edge : ∀ᶠ l : ℕ in atTop, ∀ q ∈ Z, 0 < z q → l * z q < W q → ‖α q ⬝ᵥ (g q)⁻¹ *ᵥ p q‖ ^ 2 ≤ Real.exp (-(W q / z q)) * (sqLen (α q) * sqLen ((g q)⁻¹ *ᵥ p q))
  x_max {q ι} : q ∈ Z → z q = 0 → ∀ h : ι.Nonempty, x ι q = ι.sup' h fun j => x {j} q
  η_max {q} : q ∈ Z → z q = 0 → IsGreatest (Set.range (X · q)) (η q)
  ξ_max {q} : q ∈ Z → z q = 0 → ξ q = x univ q
  twice {q} : q ∈ Z → z q = 0 → ∀ j, x univ q - x {j} q + (η q - X j q) < W q → ∃ i ≠ j, x {j} q + X j q ≤ x {i} q + X i q
  thom : ∃ u : Thom.Slot k → (whole P).Div, Θ = Thom.thomPoly (Thom.slots fun s => MvPolynomial.X (u s).1) ∧ ∀ q,
    2 * (u (.inl false)).1 q = ξ q - c * z q ∧ 2 * (u (.inl true)).1 q = η q - c * z q ∧ ∀ i j,
      2 * (u (.inr (false, i, j))).1 q = z q * ((E j i q).re + (E j i q).im) ∧ 2 * (u (.inr (true, i, j))).1 q = z q * ((B j i q).re + (B j i q).im)
  star_B (i j q) : conj (B i j q) = B j i q
  star_E (i j q) : conj (E i j q) = E j i q
  leaf : ∃ pt : P → Point k, IsLeaf z W Z pt ∧ ∃ h : Matrix (Fin k) (Fin k) ℂ, IsUnit h ∧ ∀ q, α q = (pt q).2.2 ∧ p q = h *ᵥ (pt q).2.1

variable {c : ℝ} {z W : P → ℝ} {Z : Set P} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}

variable (c z W Z g Θ) in
def HasFlags (u : Bool → P → ℝ) : Prop := ∃ F : Flags c z W Z g Θ, ∀ b q, cond b F.η F.ξ q = 2 * u b q + c * z q

inductive Flags.Holo (F : Flags c z W Z g Θ) : (P → Fin k → ℂ) → Prop
  | left {γ : Matrix (Fin k) (Fin k) ℂ} {ι} : IsUnit γ → ι.Nonempty → Holo F fun q => γ *ᵥ part ι (F.α q)
  | right {γ : Matrix (Fin k) (Fin k) ℂ} : IsUnit γ → Holo F fun q => γ *ᵥ F.p q

end FormsAsCovers.Summit.Height
