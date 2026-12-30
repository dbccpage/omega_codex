import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.IteratedDerivatives
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

def CapelliCoefficientBound (r : ℕ) (p : InfinitePlace k) (cj : Bool) (u : ℂ) : ℝ := 1 + ((capelliWeightedWords (r := r) p cj u).map fun q => ‖q.1‖).sum

theorem one_le_Kc (p : InfinitePlace k) (cj : Bool) (u : ℂ) : 1 ≤ CapelliCoefficientBound r p cj u := by
  have : 0 ≤ ((capelliWeightedWords (r := r) p cj u).map fun q => ‖q.1‖).sum :=
    List.sum_nonneg (fun x hx => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx; exact norm_nonneg _)
  unfold CapelliCoefficientBound; linarith

theorem sobolev_capelli (Z : Fix k r) {j : ℕ} {B : ℝ} {f : RamanujanSelberg.G k r → ℂ} (hB : 0 ≤ B) (hf : Z.Sob (j + r) B f)
    (p : InfinitePlace k) (cj : Bool) (u : ℂ) : Z.Sob j (CapelliCoefficientBound r p cj u * B) (RamanujanSelberg.capelli (Jof p cj) u f) := by
  have hd : Dif r f := differentiable_of_sobolev Z (sobolev_mono Z (Nat.le_add_left r j) le_rfl hf)
  rw [capelli_eq hd p cj u]
  refine sobolev_mono Z le_rfl ?_ (sobolev_eval_words Z hB hf _ (length_capelliWeightedWords p cj u))
  unfold CapelliCoefficientBound
  nlinarith

theorem lev_capelli {L : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hd : Dif r f) (h : Lev L f) (p : InfinitePlace k) (cj : Bool)
    (u : ℂ) : Lev L (RamanujanSelberg.capelli (Jof p cj) u f) := by
  rw [capelli_eq hd p cj u]; exact lev_ev h _

def capWd (l : List (InfinitePlace k × Bool × ℂ)) (w : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ :=
  l.foldr (fun q f => RamanujanSelberg.capelli (Jof q.1 q.2.1) q.2.2 f) w

def Kw (r : ℕ) (l : List (InfinitePlace k × Bool × ℂ)) : ℝ := (l.map fun q => CapelliCoefficientBound r q.1 q.2.1 q.2.2).prod

theorem one_le_Kw : ∀ l : List (InfinitePlace k × Bool × ℂ), 1 ≤ Kw r l
  | [] => by simp [Kw]
  | q :: l => by
      have h1 := one_le_Kc (r := r) q.1 q.2.1 q.2.2
      have h2 := one_le_Kw l
      show 1 ≤ CapelliCoefficientBound r q.1 q.2.1 q.2.2 * Kw r l
      nlinarith

theorem iter (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (L jc : ℕ)
    (hInH : ∀ (w : RamanujanSelberg.G k r → ℂ) (B : ℝ) (p : InfinitePlace k) (cj : Bool) (u : ℂ), Z.InPoincareClosure Sg w → Lev L w →
      Z.Sob jc B w → Z.InPoincareClosure Sg (RamanujanSelberg.capelli (Jof p cj) u w)) :
    ∀ (l : List (InfinitePlace k × Bool × ℂ)) (m : ℕ) (w : RamanujanSelberg.G k r → ℂ) (B : ℝ), jc ≤ m → 0 ≤ B →
      Z.InPoincareClosure Sg w → Lev L w → Z.Sob (m + r * l.length) B w →
      Z.InPoincareClosure Sg (capWd l w) ∧ Lev L (capWd l w) ∧ Z.Sob m (Kw r l * B) (capWd l w)
  | [], m, w, B, hm, hB, h1, h2, h3 => by
      refine ⟨h1, h2, ?_⟩
      simpa [Kw, capWd] using h3
  | q :: l, m, w, B, hm, hB, h1, h2, h3 => by
      have e : m + r * (q :: l).length = (m + r) + r * l.length := by simp; ring
      rw [e] at h3
      obtain ⟨i1, i2, i3⟩ := iter Z Sg L jc hInH l (m + r) w B (by omega) hB h1 h2 h3
      have hK : 0 ≤ Kw r l * B := mul_nonneg (by linarith [one_le_Kw (r := r) l]) hB
      refine ⟨hInH _ _ _ _ _ i1 i2 (sobolev_mono Z (by omega) le_rfl i3),
        lev_capelli (differentiable_of_sobolev Z (sobolev_mono Z (Nat.le_add_left r m) le_rfl i3)) i2 _ _ _, ?_⟩
      have := sobolev_capelli Z hK i3 q.1 q.2.1 q.2.2
      have e2 : Kw r (q :: l) * B = CapelliCoefficientBound r q.1 q.2.1 q.2.2 * (Kw r l * B) := by
        show (CapelliCoefficientBound r q.1 q.2.1 q.2.2 * Kw r l) * B = _; ring
      rw [e2]; exact this

end ArtinGaloisProofs.ArchCapelliSobolev
