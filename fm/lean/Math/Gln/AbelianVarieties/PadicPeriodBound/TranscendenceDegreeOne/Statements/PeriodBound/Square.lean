import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily co)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
namespace Cx
abbrev rightProductMap (e : BoxSides c.b c.V) (t : ∀ j, c.AffineMapsAtLevel j) : X₁ e → X₁ e := o₂ c.S e (ι := c.F₁) (κ := c.F₁) fun j => c.pm K (t j) ⊗ₖ (1 : Matrix Unit Unit K)
def IsTranslationByMultiples (μ : ℕ → ℕ) (t : ∀ j, c.AffineMapsAtLevel j) : Prop := ∀ᶠ j in c.UU, (t j).a = 1 ∧ ∀ x s, (μ j : c.Zn j) ∣ (t j).b x s
structure Inv (S : Sp₀ c) (π : c.Pt S.p) (W : Set Ax) where
  i : c.σU → Fin S.J
  ω : ℕ → Ax → MvPowerSeries (Fin n) ℂ_[S.p]
  F' : NameMap₂ c.V c.σU c.σU
  ok : ∀ᶠ j in c.UU, (∀ t, ∀ u ∈ S.W t, π.io ((S.r t).d j) • ω j u = ((S.r t).b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j)) ∧
    (∀ u β, (S.p : ℂ_[S.p]) ^ c.τ j ^ 3 * MvPowerSeries.coeff β (ω j u) ∈ PadicFieldIntegerSubring (π.o.k j)) ∧ ∀ (s : Ax → ℕ) w F, (∀ u, s u ≤ c.Q j) →
      w = Sum.elim (π.xs j) (fun u => ω j u + (s u : ℕ)) → F = Matrix.of (fun α β => auxiliaryTransform s ((S.r (i β)).F j α)) → InC (V := c.V) π.io (c.τ j ^ 3) w ∧ ∀ α β,
        Low (c.κ j ^ 7) (F α β) ∧ Low (c.κ j ^ 7) (auxiliaryTransform s (F' j α β)) ∧ ∀ D, D = ((F' j).map (auxiliaryTransform s) * F - 1) α β → Low (c.κ j ^ 8) D ∧
          (∀ u ∉ W, (∀ t, u ∉ S.W t) → D.degreeOf (Sum.inr u) = 0) ∧ MumfordTateTateForms.LU.S.Tiny (V := c.V) w (2 * k) (fun _ => 4 * k * c.Q₀ j) ((S.p : ℝ) ^ c.Q₀ j)⁻¹ D
end Cx
def FixedFamiliesOfMove : Prop := AllS fun c N e => ∀ (s : c.NodeClassWithJet) W m' h (r : s.JetGridPresentation W c.Q₀ m' h) x 𝒮, 𝒮 = {y | Fam e y ∧ r.ShiftMovesValuesAtMost N x y 0} → 𝒮.Nonempty →
  IsClosed 𝒮 ∧ IsClosedUnderAddSmul 𝒮 ∧ (∀ t, IsTranslationByMultiples 1 t → ∀ y ∈ 𝒮, rightProductMap e t y ∈ 𝒮) ∧
    ∀ y, Fam e y → (∀ t, IsTranslationByMultiples x.2.2 t → rightProductMap e t y = y) → (∀ R, c.Fr N.I R → c.S.ren (N.add R) y = y) → y ∈ 𝒮
def CommonCentreStatement : Prop := ∀ n B : ℕ, ∃ w, AllS fun {_ n' _ _ K _ _ _ _ _ _ Ax _ _} c _ _ => n' = n → c.B = B → ∀ (S : Sp₀ c) (W : Fin w ↪ Ax) (π : c.Pt S.p), (∀ i x, W x ∉ S.W i) →
  (∀ t : K, π.io t = S.j t) → (∀ᶠ j in c.UU, ∀ f, π.φ j f = S.j (f.1 S.y₀)) → Nonempty (Inv S π (Set.range W))
def FixedFamilyFar : Prop := ∀ n B : ℕ, ∃ w, AllS fun {_ n' _ _ _ _ _ _ k _ _ Ax _ _} c N e => n' = n → c.B = B → ∀ (S : Sp₀ c) (W : Fin w ↪ Ax) y n₁ a (s : ℝ), (∀ i x, W x ∉ S.W i) →
  IsG (dw k false) N.G e y → IsPowerInCellRange (c := c) (n₁ * c.μ') → (∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j) → Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 s) →
  a ∈ S.Fix N false 0 n₁ e → (∀ t, IsTranslationByMultiples n₁ t → rightProductMap e t a = a) → card c.σU * (2 * k * s) ≤ dist a (wid c.S e y ⊞₂ FZ' e n₁) ^ 2

end TranscendenceDegreeOne.E
