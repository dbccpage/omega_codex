import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedSeparatingElement.FixedTranscendental

noncomputable section
namespace PadicSections
namespace G
namespace FixedSeparatingElement₂

open Polynomial IntermediateField

theorem descend {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L] (p : ℕ) [hp : Fact p.Prime]
    [CharP (HE.Cl K) p] [CharP L p] (hL : B.IsFunField (HE.Cl K) L) (mA : HE.GK K → L ≃+* L)
    (hc0 : ∃ c : L, Transcendental (HE.Cl K) c ∧ ∀ g, mA g c = c) :
    ∃ t : L, TowerReductionStatements.IsSeparatingTranscendental₂ (K := K) t ∧ ∀ g, mA g t = t := by
  classical
  obtain ⟨x0, -, hsep⟩ := exists_separating_transcendental₂ hL
  have hex : ∃ n, ∃ c : L, Transcendental (HE.Cl K) c ∧ (∀ g, mA g c = c) ∧
      Module.finrank (HE.Cl K)⟮c⟯ L = n := by
    obtain ⟨c, hc, hcf⟩ := hc0
    exact ⟨_, c, hc, hcf, rfl⟩
  obtain ⟨c, hc, hcf, hcn⟩ := Nat.find_spec hex
  refine ⟨c, ⟨hc, ?_⟩, hcf⟩
  by_contra hns
  obtain ⟨d, hd⟩ := RootSubfieldMembership.exists_root p hL (x := x0) hc hns
  have hdf : ∀ g, mA g d = d := by
    intro g
    apply frobenius_inj L p
    rw [frobenius_def, frobenius_def, ← map_pow, hd, hcf]
  have hdt : Transcendental (HE.Cl K) d := fun h => hc (hd ▸ h.pow p)
  have hdc : d ∉ (HE.Cl K)⟮c⟯ := fun h => RatFuncNotPower.notPow hc hp.out.two_le d h hd
  have hle : (HE.Cl K)⟮c⟯ ≤ (HE.Cl K)⟮d⟯ := by
    rw [adjoin_simple_le_iff, ← hd]; exact pow_mem (mem_adjoin_simple_self _ d) p
  have hlt : (HE.Cl K)⟮c⟯ < (HE.Cl K)⟮d⟯ :=
    lt_of_le_of_ne hle (fun h => hdc (h ▸ mem_adjoin_simple_self _ d))
  have : FiniteDimensional (HE.Cl K)⟮c⟯ L := (HR.of_transc hL hc).2
  have h1 := IntermediateField.finrank_lt_of_gt hlt
  have h2 := Nat.find_min' hex ⟨d, hdt, hdf, rfl⟩
  omega

theorem fixedSeparatingElement_holds : TowerReductionStatements.FixedSeparatingElement := by
  intro p n g hp hn ka K _ _ _ _ _ hK L A _ _ _ _ S hC mA hA
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP L p := charP_of_injective_algebraMap (algebraMap (HE.Cl K) L).injective p
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have hL : B.IsFunField (HE.Cl K) L := hC.1
  obtain ⟨x0, hx0, -⟩ := exists_separating_transcendental₂ hL
  exact descend p hL mA (FiniteOrbitFixedElement.exists_fixed mA hA.1 hA.2.2.1 hL.2.2 x0 hx0)

end FixedSeparatingElement₂
end G
end PadicSections
