import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
set_option autoImplicit false
namespace ArtinGaloisProofs.StabilizerLimitField
open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly
variable {p : ℕ}

theorem exists_stab (y : Qb) (hy : IsAlgebraic ℚ y) :
    ∃ M : LimitField p, IsFixedField M.toSubgroup ∧ ∀ g, g ∈ M ↔ toAbsoluteGalois p g y = y := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {y}) :=
    IntermediateField.adjoin.finiteDimensional hy.isIntegral
  refine ⟨LimitField.ofField p (IntermediateField.adjoin ℚ {y}), fun g h => ?_, fun g => ?_⟩
  · show toAbsoluteGalois p g ∈ (IntermediateField.adjoin ℚ {y}).fixingSubgroup
    rw [h]; exact one_mem _
  · show toAbsoluteGalois p g ∈ (IntermediateField.adjoin ℚ {y}).fixingSubgroup ↔ _
    rw [IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun h => h y (IntermediateField.mem_adjoin_simple_self ℚ y), fun h z hz =>
      (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ (toAbsoluteGalois p g)).2 (fun w hw => hw.symm ▸ h) z hz⟩

end ArtinGaloisProofs.StabilizerLimitField

open ArtinSoluble ArtinSoluble.R ArtinGalois.ReciprocityTheoremAssembly in
theorem ArtinGalois.ReciprocityTheoremAssembly.n_R11_2_holds : ArtinGalois.ReciprocityTheoremAssembly.AuxiliaryPrimeLemmaAssembly := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.AuxiliaryPrimeLemmaAssembly
  intro hS hRS hA hB p _ D u S₀ hu hS₀ hfix hu₀
  have hF : IsFixedField D.F.toSubgroup := fun g h => D.K_le_F (D.K_fixed g h)
  obtain ⟨S, hIS, hsub, huS⟩ := (hRS hS p D.F hF).1 u S₀ hu hS₀ hfix hu₀
  obtain ⟨x, hx⟩ := hIS.2.2 u hu huS
  refine ⟨S, _, hIS.1, hsub, huS, hA hS hRS p D S u x hIS hu huS hx, ?_⟩
  rintro g ⟨g1, gfix, y, hy, gy⟩ n hn
  obtain ⟨M₁, hM₁, hroots⟩ := (hRS hS p D.F hF).2 S hIS.1.toIsPrimeSet hIS.2.1 n
  obtain ⟨My, hMy, hmy⟩ := ArtinGaloisProofs.StabilizerLimitField.exists_stab (p := p) y (Algebra.IsAlgebraic.isAlgebraic y)
  refine ⟨M₁ ⊓ D.K1 ⊓ My, fun a h => ⟨⟨hM₁ a h, D.K1_fixed a h⟩, hMy a h⟩, ?_⟩
  intro l φ hl hlS hI hφ hgφ
  have hK1F : D.K1 ≤ D.F := D.K1_le_K.trans D.K_le_F
  have eφ : φ = g * (g⁻¹ * φ) := by group
  refine ⟨hφ.D_le D.K1.isClosed (fun a ha => (hI ha.1).1.2) ?_, hB hS p D.p_ne_two D.F hF S u l x n hIS hu huS hx hn hl hlS ?_ ?_⟩
  · rw [eφ]; exact mul_mem g1 hgφ.1.2
  · intro a haD haF z hz
    obtain ⟨Mz, -, hmz⟩ := ArtinGaloisProofs.StabilizerLimitField.exists_stab (p := p) z (Algebra.IsAlgebraic.isAlgebraic z)
    refine (hmz a).1 (hφ.D_le (H := Mz.toSubgroup) Mz.isClosed (fun b hb => (hmz b).2 (hroots b (hI hb.1).1.1 z hz)) ?_ ⟨haD, haF⟩)
    rw [eφ]; exact mul_mem ((hmz g).2 (gfix n z hz)) ((hmz _).2 (hroots _ hgφ.1.1 z hz))
  · refine ⟨φ, hφ.mem_D, hφ.mem, y, hy, fun e => gy ?_⟩
    have h1 : toAbsoluteGalois p (g⁻¹ * φ) y = y := (hmy _).1 hgφ.2
    rw [eφ, map_mul] at e
    change toAbsoluteGalois p g (toAbsoluteGalois p (g⁻¹ * φ) y) = y at e
    rwa [h1] at e
