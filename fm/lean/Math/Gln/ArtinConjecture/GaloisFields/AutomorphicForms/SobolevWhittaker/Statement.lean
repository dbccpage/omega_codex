import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.SpectralTheorem
set_option autoImplicit false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def e (δ : ℝ) (a : LieAlgebraBasisIndex k r) (s : ℝ) : RamanujanSelberg.G k r := complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp (((δ * s : ℝ) : ℂ) • a.X)).unit
def J (δ : ℝ) : List (LieAlgebraBasisIndex k r) → (RamanujanSelberg.G k r → ℝ) → RamanujanSelberg.G k r → ℝ
  | [], φ, g => φ g
  | a :: ls, φ, g => ∫ s in (0 : ℝ)..1, J δ ls φ (g * e δ a s)
def lets : List (LieAlgebraBasisIndex k r) := (Finset.univ : Finset (LieAlgebraBasisIndex k r)).toList
def HasSobolevSmoothness (j : ℕ) (w : RamanujanSelberg.G k r → ℂ) : Prop := ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j → Continuous (der l w) ∧
  (l.length < j → ∀ (a : LieAlgebraBasisIndex k r) g,
    DifferentiableAt ℝ (fun t : ℝ => der l w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0)
end
def WhittakerCompactSetBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ KU : Set (RamanujanSelberg.G k r), IsCompact KU ∧ ∀ w : RamanujanSelberg.G k r → ℂ, Continuous w →
  (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) → ∀ M : ℝ, (∀ g ∈ KU, ‖w g‖ ≤ M) → ‖Z.WhittakerCoefficientAt w 1‖ ≤ M
def LocalSobolevBound : Prop := ForallCMFieldData fun k _ _ _ r _ => ∀ δ : ℝ, 0 < δ → ∃ (j : ℕ) (C : ℝ), ∀ f : RamanujanSelberg.G k r → ℂ, HasSobolevSmoothness j f →
  ∀ (g : RamanujanSelberg.G k r) (B : ℝ), (∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j →
    J δ lets (fun x => ‖der l f x‖) g ≤ B) → ‖f g‖ ≤ C * B
def CubeIntegralCompactBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ δ : ℝ, 0 < δ ∧ ∀ KU : Set (RamanujanSelberg.G k r), IsCompact KU →
  ∃ (C : ℝ) (Ω : Set (RamanujanSelberg.G k r)), IsCompact Ω ∧ ∀ (w : RamanujanSelberg.G k r → ℂ) (L : ℕ) (l : List (LieAlgebraBasisIndex k r)),
    0 < L → Continuous (der l w) → Lev L w → ∀ g ∈ KU,
    ENNReal.ofReal (J δ lets (fun x => ‖der l w x‖) g) ≤
      ENNReal.ofReal (C * (L : ℝ) ^ C) * eLpNorm (der l w) 2 (Z.μ.restrict Ω)
def InvariantFunctionL1Bound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ δ : ℝ, 0 < δ ∧ ∀ KU : Set (RamanujanSelberg.G k r), IsCompact KU →
  ∃ (C : ℝ) (Ω : Set (RamanujanSelberg.G k r)), IsCompact Ω ∧ ∀ (F : RamanujanSelberg.G k r → ℂ) (L : ℕ), 0 < L → Continuous F → Lev L F →
    ∀ g ∈ KU, J δ lets (fun x => ‖F x‖) g ≤ C * (L : ℝ) ^ C * ∫ x in Ω, ‖F x‖ ∂Z.μ
section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def P (δ : ℝ) (t : LieAlgebraBasisIndex k r → ℝ) : RamanujanSelberg.G k r := (lets.map fun a => e δ a (t a)).prod
def LevelCongruenceSet (L : ℕ) : Set (RamanujanSelberg.G k r) := {u | (∀ i j, (u.val i j).1 = if i = j then 1 else 0) ∧
  ∀ v, cpt v u ∈ RamanujanSelberg.KO v r ∧ ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v (L : v.adicCompletion k)}
def S (δ : ℝ) (L : ℕ) : Set (RamanujanSelberg.G k r) := {x | ∃ t ∈ Set.Icc (0 : LieAlgebraBasisIndex k r → ℝ) 1, ∃ u ∈ LevelCongruenceSet L, x = P δ t * u}
end
def CubeJacobianBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∃ δ : ℝ, 0 < δ ∧ 0 < Z.μ (S (k := k) (r := r) δ 1) ∧
  Z.μ (S (k := k) (r := r) δ 1) < ⊤ ∧ ∀ KU : Set (RamanujanSelberg.G k r), IsCompact KU →
  ∃ (C : ℝ) (Ω : Set (RamanujanSelberg.G k r)), IsCompact Ω ∧ ∀ (L : ℕ), 0 < L → ∀ ψ : RamanujanSelberg.G k r → ℝ, Continuous ψ →
    (∀ x, 0 ≤ ψ x) → (∀ u ∈ LevelCongruenceSet (k := k) (r := r) L, ∀ x, ψ (x * u) = ψ x) → ∀ g ∈ KU,
      J δ lets ψ g * (Z.μ (S δ L)).toReal ≤ C * ∫ x in Ω, ψ x ∂Z.μ
def LevelVolumeBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ L : ℕ, 0 < L →
  Z.μ (S (k := k) (r := r) δ L) < ⊤ ∧
    Z.μ (S (k := k) (r := r) δ 1) ≤ ENNReal.ofReal ((L : ℝ) ^ C) * Z.μ (S (k := k) (r := r) δ L)
def CompactSetDerivativeBound : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ Ω : Set (RamanujanSelberg.G k r), IsCompact Ω → ∃ M : ℝ,
  ∀ (w : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)), Continuous (der l w) → (∀ (a : RationalGeneralLinear k r) g, w (a.1 * g) = w g) →
    eLpNorm (der l w) 2 (Z.μ.restrict Ω) ≤ ENNReal.ofReal M * eLpNorm (der l w) 2 (Z.μ.restrict Z.D)
theorem asm (hU : WhittakerCompactSetBound) (h1 : LocalSobolevBound) (h2 : CubeIntegralCompactBound) (hC : CompactSetDerivativeBound) : WhittakerSobolevInequality := by
  intro k _ _ _ r Z hr
  obtain ⟨KU, hKU, hUb⟩ := hU k r Z hr
  obtain ⟨δ, hδ, h2'⟩ := h2 k r Z hr
  obtain ⟨C1, Ω, hΩ, hB2⟩ := h2' KU hKU
  obtain ⟨j, C0, hB1⟩ := h1 k r Z hr δ hδ
  obtain ⟨M, hM⟩ := hC k r Z hr Ω hΩ
  refine ⟨j, max (|C0| * |C1| * max M 0) |C1|, ?_⟩
  intro w L B hw hL hLev hB hS
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  set a := max (C1 * (L : ℝ) ^ C1) 0 with ha
  set X := a * (max M 0 * B) with hX
  have ha0 : 0 ≤ a := le_max_right _ _
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hX0 : 0 ≤ X := mul_nonneg ha0 (mul_nonneg hM0 hB)
  have hSm : HasSobolevSmoothness j w := fun l hl => ⟨(hS l hl).1, (hS l hl).2.2⟩
  have hpt : ∀ g ∈ KU, ‖w g‖ ≤ C0 * X := by
    intro g hg
    refine hB1 w hSm g X fun l hl => ?_
    have e1 := hB2 w L l hL (hS l hl).1 hLev g hg
    have e2 := hM w l (hS l hl).1 hw
    have e3 := (hS l hl).2.1
    have e4 : ENNReal.ofReal (J δ lets (fun x => ‖der l w x‖) g) ≤ ENNReal.ofReal X := by
      calc _ ≤ ENNReal.ofReal (C1 * (L : ℝ) ^ C1) * eLpNorm (der l w) 2 (Z.μ.restrict Ω) := e1
        _ ≤ ENNReal.ofReal a * (ENNReal.ofReal (max M 0) * ENNReal.ofReal B) := by
          gcongr
          · exact le_max_left _ _
          · calc _ ≤ ENNReal.ofReal M * eLpNorm (der l w) 2 (Z.μ.restrict Z.D) := e2
              _ ≤ _ := by gcongr; exact le_max_left _ _
        _ = ENNReal.ofReal X := by
          rw [hX, ENNReal.ofReal_mul ha0, ENNReal.ofReal_mul hM0]
    exact (ENNReal.ofReal_le_ofReal_iff hX0).1 e4
  have hW := hUb w (hS [] (Nat.zero_le _)).1 hw (C0 * X) hpt
  refine hW.trans ?_
  have hp1 : (L : ℝ) ^ C1 ≤ (L : ℝ) ^ |C1| := Real.rpow_le_rpow_of_exponent_le hL1 (le_abs_self C1)
  have hp0 : 0 ≤ (L : ℝ) ^ |C1| := Real.rpow_nonneg (by linarith) _
  have hp2 : (L : ℝ) ^ |C1| ≤ (L : ℝ) ^ (max (|C0| * |C1| * max M 0) |C1|) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have haB : a ≤ |C1| * (L : ℝ) ^ |C1| := by
    refine max_le ?_ (mul_nonneg (abs_nonneg _) hp0)
    calc C1 * (L : ℝ) ^ C1 ≤ |C1| * (L : ℝ) ^ C1 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (by linarith) _)
      _ ≤ |C1| * (L : ℝ) ^ |C1| := mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  have hc : |C0| * |C1| * max M 0 ≤ max (|C0| * |C1| * max M 0) |C1| := le_max_left _ _
  calc C0 * X ≤ |C0| * X := mul_le_mul_of_nonneg_right (le_abs_self _) hX0
    _ ≤ |C0| * ((|C1| * (L : ℝ) ^ |C1|) * (max M 0 * B)) := by
        gcongr
        rw [hX]; exact mul_le_mul_of_nonneg_right haB (mul_nonneg hM0 hB)
    _ = (|C0| * |C1| * max M 0) * (L : ℝ) ^ |C1| * B := by ring
    _ ≤ max (|C0| * |C1| * max M 0) |C1| * (L : ℝ) ^ (max (|C0| * |C1| * max M 0) |C1|) * B := by
        gcongr
end ArtinGalois.AutomorphicHeckeAnalysis
