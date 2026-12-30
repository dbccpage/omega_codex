import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.UnipotentCocompact
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.StandardAdelicCharacterNontrivial
open ArtinSoluble.X.A12.GlEx LocalHarmonicAnalysis.StrongMultiplicityOne₂

theorem std_ne (k : Type) [Field k] [NumberField k] : std k ≠ 1 := by
  intro h
  have hn : (0 : ℚ) < (Module.finrank ℚ k : ℚ) := by exact_mod_cast Module.finrank_pos
  let q : k := algebraMap ℚ k (1 / (2 * (Module.finrank ℚ k : ℚ)))
  have htr : Algebra.trace ℚ k q = 1 / 2 := by
    simp only [q, Algebra.trace_algebraMap, nsmul_eq_mul]
    field_simp
  let x : RamanujanSelberg.Ad k := (algebraMap k (InfiniteAdeleRing k) q, 0)
  have hx := DFunLike.congr_fun h x
  rw [std_apply, AddChar.one_apply] at hx
  have h2 : finiteAdeleAddChar (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) = 1 := AddChar.map_zero_eq_one _
  have h1 : trInf (algebraMap k (InfiniteAdeleRing k) q) = 1 / 2 := by
    rw [trInf_rat, htr]; norm_num
  change Circle.exp (2 * Real.pi * trInf (algebraMap k (InfiniteAdeleRing k) q)) * finiteAdeleAddChar (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) = 1 at hx
  rw [h1, h2, mul_one, Circle.exp_eq_one] at hx
  obtain ⟨m, hm⟩ := hx
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm' : (1 : ℝ) = 2 * m := by
    have := hm
    field_simp at this
    linarith
  have : (1 : ℤ) = 2 * m := by exact_mod_cast hm'
  omega

theorem fix_ne (k : Type) [Field k] [NumberField k] (r : ℕ) : Nonempty (ArtinGalois.AdelicMeasuresSpectralDensities.Fix k r) :=
  let ⟨Z, _⟩ := exists_fix (std k) std_cont (std_ne k) std_rat r
  ⟨Z⟩
end ArtinGaloisProofs.StandardAdelicCharacterNontrivial
