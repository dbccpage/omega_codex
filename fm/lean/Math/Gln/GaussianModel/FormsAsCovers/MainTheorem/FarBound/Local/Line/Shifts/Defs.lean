import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.FreeTwist

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Transport

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' : ℕ}

def pole (υ : ι → P' → ℝ) (e : ι × Bool) : P' → ℝ := (bif e.2 then υ e.1 else -υ e.1) ⊔ 0

variable (ι) in
structure Lines (X : Model P d) (X' : Model P' d') where
  fst : P' → P
  υ : ι → P' → ℝ
  zero : P → P'
  hom : X.Hom X' (· ∘ fst)
  slope : (P' → ℝ) →ₗ[ℝ] ι × Bool → ℝ
  unit : AddChar (ι → ℚ) X'.self.Ring
  fst_zero (p : P) : fst (zero p) = p
  υ_zero (i : ι) (p : P) : υ i (zero p) = 0
  convex_unit (c : ℝ) (i : ι) : IsConvex (c • υ i)
  convex_zero {D : P' → ℝ} : IsConvex D → IsConvex (D ∘ zero)
  slope_fst (A : P → ℝ) : slope (A ∘ fst) = 0
  slope_pole (e : ι × Bool) : slope (pole υ e) = Pi.single e 1
  width {D : P' → ℝ} (i : ι) : IsConvex D → 0 ≤ slope D (i, true) + slope D (i, false)
  le_prod {D : P' → ℝ} : IsConvex D → D ≤ D ∘ zero ∘ fst + ∑ e, slope D e • pole υ e
  prod_le {D : P' → ℝ} : IsConvex D → D ∘ zero ∘ fst ≤ D + ∑ e : ι × Bool, slope D (e.1, !e.2) • pole υ e
  central (w : ι → ℚ) : unit w ∈ Subring.center X'.self.Ring
  unit_mem (w : ι → ℚ) : unit w ∈ X'.self.all.sec (∑ i, (w i : ℝ) • υ i)

def cell (T : ℕ) (c : ι × Bool → ℝ) : Set (ι → ℚ) := {a | ∀ i, ∃ m : ℤ, (a i + m * T : ℝ) ∈ Set.Ico (-c (i, false)) (c (i, true))}

variable {X : Model P d} {X' : Model P' d'}

structure Shift (f : Lines ι X X') (Y : X.Over) where
  ring : X'.self.Ring →+* Y.flat.Fn
  diag : ((ι → ℚ) → ℚ) →+* Y.flat.Fn
  const (a : (ι → ℚ) → ℚ) : diag a ∈ Set.range (emb Y.flat.C Y.flat.Fn)
  diag_mem (a : (ι → ℚ) → ℚ) : diag a ∈ Y.wideSec 0
  mem {D : P' → ℝ} {s} : s ∈ X'.self.all.sec D → ring s ∈ Y.wideSec (D ∘ f.zero)
  shift (w : ι → ℚ) (a : (ι → ℚ) → ℚ) : diag a * ring (f.unit w) = ring (f.unit w) * diag fun v => a (w + v)
  norm {T : ℕ} {c : ι × Bool → ℝ} : 0 < T → (∀ i, c (i, true) + c (i, false) ∈ Set.Icc (0 : ℝ) T) →
    ‖diag ((cell T c).indicator 1)‖ = ∏ i, (c (i, true) + c (i, false)) / T
  keeps {H' : (convex P').Convex} {D : Deg H'} {s} {T : ℕ} (c : ι × Bool → ℝ) : 0 < T → s ∈ X'.self.all.sec D →
    diag ((cell T (c + f.slope D)).indicator 1) * ring s * diag ((cell T c).indicator 1) = ring s * diag ((cell T c).indicator 1)
  axes {H : (convex P).Convex} {h : Deg H} : IsAmple (Y.wide.rich H) h → ∃ (𝔸 : Axes (Y.wide.deg H) d) (x : Fin (d + 1) → Subring.center X'.self.Ring),
    𝔸.h = h ∧ Same (Y.wide.axes H) 𝔸 ∧ ∀ j, (x j).1 ∈ X'.self.all.sec (h.1 ∘ f.fst) ∧ ring (x j) ∈ Subring.center Y.flat.Fn ∧ 𝔸.x j = Y.wide.of h (ring (x j))

end FormsAsCovers.Summit.Far.Line
