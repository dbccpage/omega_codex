import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.CochainDefs
import Gln.ArtinConjecture.AllFields.Chains.HomologicalDimension
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SmithTheory.FarrellTheorem.Main
namespace ArtinAllFields.SphereSpectrum.SmithTheory
open Ch
variable {p : ℕ} [Fact p.Prime] {Γ I L : Type} [Group Γ] [MulAction Γ I] [AddCommGroup L] [DistribMulAction Γ L]

theorem farrell_exact_top [Countable Γ] {b m : ℕ} (dim : HasHomologicalDimensionLE Γ b) (char : ∀ x : L, p • x = 0) (stab : ∀ i : I, Nat.card (MulAction.stabilizer Γ i) ∣ p)
    {S N : List I → AddSubgroup L} (hS : IsFreeSheaf Γ S) (hN : IsFreeSheaf Γ N) (le : ∀ s, N s ≤ S s)
    (fin : ∀ H : Subgroup Γ, Finite H → IsPGroup p H → ∀ n ≥ m, EquivariantCochainsExactAt H S N n) : ∀ n ≥ m + b + 2, EquivariantCochainsExactAt (⊤ : Subgroup Γ) S N n := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + b + 2 := ⟨n - b - 2, by omega⟩
  exact Far.ex_iff.2 (Far.invEx_top (p := p) dim (fun c => funext fun s => char (c s)) ArtinSoluble.Z.K.cochainRep_cob (fun _ => funext fun _ => ArtinSoluble.Z.K.cob_cob)
    (Far.mean_co char stab hS) (Far.mean_co char stab hN) (fun _ _ h => Far.mem_co.2 ((Far.mem_co.1 h).imp_left fun h s l => le s (h s l)))
    (Far.cob_co hS) (Far.cob_co hN) fun H f pg n _ => Far.ex_iff.1 (fin H f pg n (by omega)))

end ArtinAllFields.SphereSpectrum.SmithTheory
