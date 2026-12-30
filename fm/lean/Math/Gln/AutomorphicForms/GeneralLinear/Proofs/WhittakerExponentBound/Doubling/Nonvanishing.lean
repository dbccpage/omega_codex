import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.DoublingInequality
import Gln.AutomorphicForms.GeneralLinear.SaturatedPlaceSets.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DoublingNonvanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.WhittakerExponentBound

variable {k : Type} [Field k] [NumberField k]

theorem tensor_assoc₆ (a b c : Multiset ℂ) : ten (ten a b) c = ten a (ten b c) := by
  unfold ten
  simp only [Multiset.bind_assoc, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp_def, mul_assoc]

theorem main : NumberFieldPlaces.St_q1 → SaturatedPlaceSets.St_sat → EulerProductPoles.AllFieldsEulerProductRules → WhittakerExponentBound.St_ex → WhittakerExponentBound.UnitarySatakeOfExactProducts → WhittakerExponentBound.TemperedWeakProductHasNoShifts → WhittakerExponentBound.ExponentAgainstUnshiftedIsobaric → WhittakerExponentBound.St_nz := by
  intro hq hsat _ hex htv hns hnzc k _ _ _ _ v hP c d α α' S₀ a b m hPa hPb hR hR'
  intro τ S' bτ _ hτT hS'0 hvS' hPτ hnd S₁
  obtain ⟨T, hTsub, hT0⟩ := hsat k (S₀ ∪ S' ∪ {v})
  have hS₀T : S₀ ⊆ T := fun x hx => hTsub (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  have hS'T : S' ⊆ T := fun x hx => hTsub (Finset.mem_union_left _ (Finset.mem_union_right _ hx))
  have hPbT : Par d T b := fun u hu => hPb u fun h => hu (hS₀T h)
  have hPaT : Par c T a := fun u hu => hPa u fun h => hu (hS₀T h)
  have hPτT : Par τ T bτ := fun u hu => hPτ u fun h => hu (hS'T h)
  obtain ⟨W, hW⟩ := hP T hT0 d τ b bτ hPbT hPτT
  have hWP : IsWeakProduct d τ W := by
    have : {u | ¬ ∃ x y, Sat u d.φ x ∧ Sat u τ.φ y ∧ W.HasIsobaricSatakeParameters u (ten x y)} ⊆ (T : Set (Pl k)) := fun u hu => by
      by_contra h; exact hu ⟨b u, bτ u, hPbT u h, hPτT u h, hW u h⟩
    exact T.finite_toSet.subset this
  have hx0 := hns k d τ W hτT hWP
  have hn1 := htv k τ S' bτ (hP S' hS'0) hτT hPτ v hvS'
  obtain ⟨S, hS, H, π, _, hd, hE, hz⟩ := hnzc k v c α W T a (fun w => ten (b w) (bτ w)) {ρ | ∃ β ∈ bτ v, ρ = α' * β} hPaT hW hx0 hR
    (fun ρ ⟨β, hβ, hρ⟩ => by
      obtain ⟨i, hi⟩ := hex k v d τ W (bτ v) α' hR' (hPτ v hvS') hnd hn1 hWP β hβ
      refine ⟨i, ?_⟩
      rw [hx0 i, Real.rpow_zero, Complex.ofReal_one, mul_one] at hi
      rw [hρ]; exact hi) S₁
  refine ⟨S, hS, H, π, hd, ?_, fun s β hβ hs => hz s (α' * β) ⟨β, hβ, rfl⟩ (by rw [← hs]; ring)⟩
  simpa only [tensor_assoc₆] using hE

end GeneralLinearForms.Proofs₂.DoublingNonvanishing
