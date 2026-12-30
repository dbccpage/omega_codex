import Gln.ArtinConjecture.GaloisFields.TraceFormula.TrivialSlices.SliceAgreement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TrivialSliceTruncatedMeasures
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

theorem finprod_norm_le {α : Type} (f : α → ℂ) (F : Finset α) (B : α → ℝ) (hB : ∀ a, 1 ≤ B a)
    (h1 : ∀ a ∉ F, ‖f a‖ ≤ 1) (h2 : ∀ a ∈ F, ‖f a‖ ≤ B a) : ‖∏ᶠ a, f a‖ ≤ ∏ a ∈ F, B a := by
  have hone : (1 : ℝ) ≤ ∏ a ∈ F, B a := by
    calc (1 : ℝ) = ∏ a ∈ F, (1 : ℝ) := by simp
      _ ≤ ∏ a ∈ F, B a := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun a _ => hB a)
  by_cases hfin : (Function.mulSupport f).Finite
  · rw [finprod_eq_prod_of_mulSupport_subset f (s := hfin.toFinset ∪ F) (by intro x hx; simp [hx])]
    rw [norm_prod]
    calc ∏ a ∈ hfin.toFinset ∪ F, ‖f a‖ ≤ ∏ a ∈ hfin.toFinset ∪ F, (if a ∈ F then B a else 1) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun a _ => by
            split_ifs with ha
            · exact h2 a ha
            · exact h1 a ha)
      _ = ∏ a ∈ F, B a := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
          congr 1
          ext a; simp only [Finset.mem_filter, Finset.mem_union]; tauto
  · rw [finprod_of_infinite_mulSupport hfin, norm_one]; exact hone

theorem pow_bdd_one {x B : ℝ} (hx : 0 < x) (h1 : ∀ n : ℕ, x ^ n ≤ B) (h2 : ∀ n : ℕ, x⁻¹ ^ n ≤ B) : x = 1 := by
  rcases lt_trichotomy x 1 with h | h | h
  · exfalso
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (one_lt_inv₀ hx |>.2 h)
    exact absurd (h2 n) (not_le.2 hn)
  · exact h
  · exfalso
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B h
    exact absurd (h1 n) (not_le.2 hn)

section Js
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem inS_scalar_mul_of_norm_one (hC : ConjStd) {N : ℕ} (z : (RamanujanSelberg.Ad k)ˣ) (hz : z.val * g.c z.val = 1) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) :
    g.InAdelicSymmetricSpace (RamanujanSelberg.blockScalarDiagonal N z * s) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  set d : RamanujanSelberg.G k N := RamanujanSelberg.blockScalarDiagonal N z with hd
  have hdv : d.val = Matrix.diagonal fun _ => z.val := by
    rw [hd]; ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, i.isLt]
  have hcomm : ∀ y : RamanujanSelberg.G k N, d * y = y * d := by
    intro y; apply Units.ext
    rw [Units.val_mul, Units.val_mul, hdv]
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hb : d * g.bar d = 1 := by
    apply Units.ext
    rw [Units.val_mul, Units.val_one]
    have : (g.bar d).val = Matrix.diagonal fun _ => g.c z.val := by
      show d.val.map g.c = _
      rw [hdv]; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [this, hdv, Matrix.diagonal_mul_diagonal]
    ext i j; simp [Matrix.diagonal_apply, hz, Matrix.one_apply]
  rw [show g.bar (d * s) = g.bar d * g.bar s by simp [GlobalChoices.bar, map_mul]]
  calc d * s * (g.bar d * g.bar s) = s * (d * g.bar d) * g.bar s := by
        rw [hcomm s]; group
    _ = 1 := by rw [hb, mul_one, hs]
end Js
end ArtinGaloisProofs.TrivialSliceTruncatedMeasures
