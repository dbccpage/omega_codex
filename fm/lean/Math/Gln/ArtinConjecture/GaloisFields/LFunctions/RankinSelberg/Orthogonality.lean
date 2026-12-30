import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.BrauerOrthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.LogarithmicGrowth
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.e_orth
open ArtinGalois.Pair ArtinGalois.Aut

theorem main {F : Type} [Field F] [NumberField F] (f g : RamanujanSelberg.Form F) (hf : Sph f.φ) (hg : Sph g.φ) :
    ∃ G : ℂ → ℂ, MeromorphicOn G Set.univ ∧ (∀ z : ℂ, 0 < z.re → G z = Complex.exp (Z (cuspFormDatum f) (cuspFormDatum g) z)) ∧
      (∀ z : ℂ, z.re ≠ 0 → AnalyticAt ℂ G z) ∧
      Tendsto (fun x : ℝ => Z (cuspFormDatum f) (cuspFormDatum g) x / (Real.log (1 / x) : ℂ)) (𝓝[>] 0)
        (𝓝 (if Near f g then 1 else 0)) := by
  obtain ⟨n, m, π, π', α, β, hn, hm, hu, hu', hα, hβ, e, e0, du⟩ := pair_data f g hf hg
  have cf := conv f hf
  have cg := conv g hg
  obtain ⟨P1, P2⟩ := RankinSelbergTheory.Main.part F n m π π' _ α β hn hm hu hu' hα hβ
  have cY : ContinuousOn (fun x : ℝ => Z (cuspFormDatum f) (cuspFormDatum g) x) (Set.Ioi 0) := cont_Z cf cg
  by_cases h : ∃ t, RankinSelbergTheory.Du π π' t
  · obtain ⟨t, ht, h0⟩ : ∃ t, RankinSelbergTheory.Du π π' t ∧ (Near f g → t = 0) := by
      by_cases hN : Near f g
      · exact ⟨0, du.2 hN, fun _ => rfl⟩
      · exact ⟨h.choose, h.choose_spec, fun k => absurd k hN⟩
    obtain ⟨φ, L, hφ, -, hL, nz, eq⟩ := P2 t ht
    have dφ : Differentiable ℂ fun z : ℂ => φ (1 + z) := hφ.comp (differentiable_id.const_add 1)
    have ex : ∀ z : ℂ, 0 < z.re → φ (1 + z) / (z - t * I) = Complex.exp (Z (cuspFormDatum f) (cuspFormDatum g) z) := fun z hz => by
      rw [exp_Z hn hm hu hu' hα hβ cf cg e e0 hL hz, eq (1 + z) (by simpa using hz)]
      have ne : z - t * I ≠ 0 := fun h => by
        have := congrArg Complex.re h
        simp at this
        linarith
      rw [show 1 + z - 1 - (t : ℂ) * I = z - t * I by ring]
      field_simp
    refine ⟨fun z => φ (1 + z) / (z - t * I), fun z _ => ?_, ex, fun z hz => ?_, ?_⟩
    · exact ((dφ.analyticAt z).meromorphicAt).div (analyticAt_id.sub analyticAt_const).meromorphicAt
    · refine (dφ.analyticAt z).div (analyticAt_id.sub analyticAt_const) fun h => hz ?_
      have := congrArg Complex.re h
      simpa using this
    · by_cases hN : Near f g
      · rw [if_pos hN]
        refine lim_log (H := fun x : ℝ => φ (1 + (x : ℂ))) cY (dφ.continuous.comp Complex.continuous_ofReal)
          (nz _ (by simp)) fun x hx => ?_
        rw [← ex x (by simpa using hx), h0 hN, one_mul, ← Complex.ofReal_exp, Real.exp_log (one_div_pos.2 hx)]
        push_cast
        simp [div_eq_mul_inv]
      · rw [if_neg hN]
        have t0 : t ≠ 0 := fun k => hN (du.1 (k ▸ ht))
        have ne : ∀ x : ℝ, (x : ℂ) - t * I ≠ 0 := fun x h => by
          have := congrArg Complex.im h
          simp at this
          exact t0 this
        refine lim_log (H := fun x : ℝ => φ (1 + (x : ℂ)) / ((x : ℂ) - t * I)) cY
          ((dφ.continuous.comp Complex.continuous_ofReal).div (Complex.continuous_ofReal.sub continuous_const) ne)
          (div_ne_zero (nz _ (by simp)) (ne 0)) fun x hx => ?_
        rw [← ex x (by simpa using hx)]
        simp
  · have hN : ¬ Near f g := fun k => h ⟨0, du.2 k⟩
    push Not at h
    obtain ⟨L, dL, -, hL, nz⟩ := P1 h
    have dφ : Differentiable ℂ fun z : ℂ => L (1 + z) := dL.comp (differentiable_id.const_add 1)
    have ex : ∀ z : ℂ, 0 < z.re → L (1 + z) = Complex.exp (Z (cuspFormDatum f) (cuspFormDatum g) z) := fun z hz =>
      (exp_Z hn hm hu hu' hα hβ cf cg e e0 hL hz).symm
    refine ⟨fun z => L (1 + z), fun z _ => (dφ.analyticAt z).meromorphicAt, ex, fun z _ => dφ.analyticAt z, ?_⟩
    rw [if_neg hN]
    refine lim_log (H := fun x : ℝ => L (1 + (x : ℂ))) cY (dφ.continuous.comp Complex.continuous_ofReal)
      (nz _ (by simp)) fun x hx => ?_
    rw [← ex x (by simpa using hx)]
    simp

end ArtinGaloisProofs.e_orth

open ArtinGalois.Pair in
theorem ArtinGalois.ComparisonReductions.nOrth_holds : ArtinGalois.ComparisonReductions.OrthogonalityOfLocalGlobal := by
  unfold ArtinGalois.ComparisonReductions.OrthogonalityOfLocalGlobal ArtinGalois.LocalConstantReductions.OrthogonalityReduction
  intro _ _ _ _
  refine ⟨?_, ?_⟩
  · intro F _ _ f g hf hg
    obtain ⟨G, h1, h2, -, h4⟩ := ArtinGaloisProofs.e_orth.main f g hf hg
    exact ⟨⟨G, ⟨Set.univ, isOpen_univ, fun _ _ => trivial, h1⟩, h2⟩, ArtinGaloisProofs.e_orth.conv f hf, ArtinGaloisProofs.e_orth.conv g hg, h4⟩
  · intro F _ _ f g hf hg
    obtain ⟨G, h1, h2, h3, -⟩ := ArtinGaloisProofs.e_orth.main f g hf hg
    exact ⟨G, h1, h2, h3⟩
