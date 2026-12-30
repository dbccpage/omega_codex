import Gln.AutomorphicForms.GeneralLinear.PrimeOrderCharacters.CyclotomicExtensions
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.TowerIntegers

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set
open scoped ComplexConjugate Classical NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimeOrderDirichletCharacters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis

def DirCyc : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) [NeZero m],
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (_ : IsGalois k L)
    (t : Gal(L/k) →* (ZMod m)ˣ), Function.Injective t ∧ t.range.index ≤ Module.finrank ℚ k ∧
    ∀ W : Pl L, (m : 𝓞 k) ∉ (W.under (𝓞 k)).asIdeal →
      (∀ s ∈ W.asIdeal.inertia Gal(L/k), t s = 1) ∧
      ∀ σ : Gal(L/k), IsArithFrobAt (𝓞 k) σ W.asIdeal →
        ((t σ : (ZMod m)ˣ) : ZMod m) = (Ideal.absNorm (W.under (𝓞 k)).asIdeal : ZMod m)

def DirKer : Prop := ∀ Θ : CuspFormTheory, Θ.Ok → ∀ (k L : Type) [Field k] [NumberField k] [Field L] [NumberField L]
  [Algebra k L] [IsGalois k L] (ψ : Gal(L/k) →* ℂˣ),
  (∀ᶠ v : Pl k in cofinite, ∀ (W : Pl L) (σ : Gal(L/k)), W.under (𝓞 k) = v →
    IsArithFrobAt (𝓞 k) σ W.asIdeal → ψ σ = 1) → ψ = 1

theorem core : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → DirCyc → DirKer → GeneralLinearForms.PrimeOrderCharacters.St_dir := by
  intro _ hup hcyc hker Θ hok k _ _ hchr m _ T hT
  obtain ⟨L, _, _, _, _, t, -, hidx, hW⟩ := hcyc k m
  refine ⟨t.range, hidx, fun χ => ⟨?_, ?_⟩⟩
  · exact hchr.2 m χ T (NeZero.ne m) hT
  · intro hae x hx
    obtain ⟨σ, rfl⟩ := hx
    have hψ : χ.toUnitHom.comp t = 1 := by
      refine hker Θ hok k L _ ((hae.and T.finite_toSet.eventually_cofinite_notMem).mono ?_)
      rintro v ⟨hv, hvT⟩ W σ' hWv hσ'
      have hm : (m : 𝓞 k) ∉ (W.under (𝓞 k)).asIdeal := by
        rw [hWv]; exact fun h => hvT (hT v h)
      apply Units.ext
      rw [MonoidHom.comp_apply, MulChar.coe_toUnitHom, (hW W hm).2 σ' hσ', hWv, Units.val_one]
      exact hv
    have := congrArg (fun f : Gal(L/k) →* ℂˣ => ((f σ : ℂˣ) : ℂ)) hψ
    simpa [MulChar.coe_toUnitHom] using this

end GeneralLinearForms.Proofs₂.PrimeOrderDirichletCharacters
