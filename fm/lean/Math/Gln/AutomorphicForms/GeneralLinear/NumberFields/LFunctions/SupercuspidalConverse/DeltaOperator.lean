import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.SupercuspidalConverse.ConstantTermPositive

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
open GeneralLinearForms.Main.Top

theorem s_delta (k : Type) [Field k] [NumberField k] (hk : St_hecke k) : St_delta k := fun v m h un => by
  obtain ⟨p, A, sy, vl, al, an, r, r0, hr⟩ := s_alt m h
  obtain ⟨-, ϖ, -, hϖ⟩ := Proofs₂.AuxiliaryChoice.exists_level_and_uniformizer adelic_analysis_basis_statement numberFieldPlaces_residueCard_holds adelic_analysis_aux_one v
  obtain ⟨ν, H, e⟩ := hk v m ϖ p un hϖ sy
  refine ⟨ν, ⟨H.det, H.fix, fun φ α hα s => by rw [H.eig φ α hα s, vl α hα]⟩, r, r0, fun W hW fx su => ?_⟩
  have d0 : (dg fun j : Fin m => ϖ ^ (0 : Fin m → ℤ) j) = 1 := by ext a b; simp [dg]
  rw [e W (fun l => A l * W 1) hW fx (fun σ l => by simp only [al σ l, mul_assoc]) fun l hl => ?_, ← hr, Finsupp.sum_mul]
  · simp only [mul_assoc]
  · rw [an l hl]
    split_ifs with z
    · subst z; rw [d0]; simp [twoRhoPairing]
    · refine (zero_mul _).trans (mul_eq_zero_of_right _ (by_contra fun c => z ?_)).symm
      obtain ⟨y, hy, hx⟩ := su _ c
      exact (everyPlace_iwa_holds k v m ϖ hϖ (dg fun j => ϖ ^ l j)).unique ⟨1, 1, fun a b _ => by simp [Matrix.one_apply], one_mem _, by simp⟩
        ⟨y, _, hy, hx, by rw [d0]; simp⟩

end GeneralLinearForms.Converse
