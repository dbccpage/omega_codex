import Gln.AutomorphicForms.GeneralLinear.NumberFieldPlaces.Statement

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.TowerIntegers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.NumberFieldPlaces

section gal
variable {k L : Type} [Field k] [NumberField k] [Field L] [NumberField L] [Algebra k L]

theorem coe_smul (σ : Gal(L/k)) (x : 𝓞 L) : ((σ • x : 𝓞 L) : L) = σ (x : L) := rfl

instance isInv [IsGalois k L] : Algebra.IsInvariant (𝓞 k) (𝓞 L) Gal(L/k) := by
  have h := (Algebra.isInvariant_of_isGalois (𝓞 k) k L (𝓞 L)).isInvariant
  refine ⟨fun b hb => h b (fun g => ?_)⟩
  change galRestrict (𝓞 k) k L (𝓞 L) g b = b
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [algebraMap_galRestrict_apply]
  exact congrArg (algebraMap (𝓞 L) L) (hb g)

theorem frob_exists [IsGalois k L] (W : Pl L) : ∃ σ : Gal(L/k), IsArithFrobAt (𝓞 k) σ W.asIdeal := by
  have := W.isMaximal
  exact IsArithFrobAt.exists_of_isInvariant (𝓞 k) Gal(L/k) W.asIdeal

theorem frob_pow [IsGalois k L] {σ : Gal(L/k)} {W : Pl L} (h : IsArithFrobAt (𝓞 k) σ W.asIdeal) (n : ℕ) (x : 𝓞 L) :
    σ ^ n • x - x ^ (Nat.card (𝓞 k ⧸ W.asIdeal.under (𝓞 k)) ^ n) ∈ W.asIdeal := by
  rw [← Ideal.Quotient.eq]
  set N := Nat.card (𝓞 k ⧸ W.asIdeal.under (𝓞 k)) with hN
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hx : Ideal.Quotient.mk W.asIdeal (σ • x) = Ideal.Quotient.mk W.asIdeal (x ^ N) :=
      Ideal.Quotient.eq.2 (h x)
    rw [pow_succ, mul_smul, ih, map_pow, hx, ← map_pow, ← pow_mul, pow_succ, mul_comm]

theorem card_q (v : Pl k) : (Nat.card (𝓞 k ⧸ v.asIdeal) : ℝ) = q v := by
  simp [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
end gal

section tw
variable {k K L : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]

theorem under_under' (W : Pl L) : (W.under (𝓞 K)).under (𝓞 k) = W.under (𝓞 k) :=
  HeightOneSpectrum.ext (Ideal.under_under _)

theorem coe_algebraMap (x : 𝓞 K) : ((algebraMap (𝓞 K) (𝓞 L) x : 𝓞 L) : L) = algebraMap K L (x : K) := by
  exact (IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L x).symm.trans (IsScalarTower.algebraMap_apply (𝓞 K) K L x)
end tw

end GeneralLinearForms.Proofs₂.TowerIntegers
