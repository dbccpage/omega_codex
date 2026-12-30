import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.Defs
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation

set_option autoImplicit false

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

def ResDegCop : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4)
  (d6 : I6 d5) (d7 : I7 d6) (d8 : I8 d7) (d9 : I9 d8) (K0 : DworkFamily.St.Fld), d1.Q' ≤ K0 → ArtinGalois.BEnd.Sol K0 d1.L →
  ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → ∀ f2 : ℕ,
    DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P ^ f2 → ¬ p ∣ f2

theorem isDeg_pow {k : Fld} [FiniteDimensional ℚ k] {P : Ideal Zb} [P.IsMaximal] {g : G} (h : IsFrob k P g) (m : ℕ) : WeilDeligneTheory.IsDeg k P (g ^ m) m := by
  induction m with
  | zero => simpa using WeilDeligneTheory.isDeg_zero.2 (Subgroup.one_mem _)
  | succ m ih =>
    rw [pow_succ]
    have := ih.mul (WeilDeligneTheory.frob_iff.1 h)
    simpa using this

theorem frobUp (hC : ResDegCop) : FrobUp := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol P hP hp
  haveI := hP
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have : FiniteDimensional ℚ d9.K := ArtinGaloisProofs.PolarizedExtensionReduction.K_fd d9
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.PolarizedExtensionReduction.finiteDimensional_Mt₂
  have : NumberField d1.L := ⟨⟩
  have : NumberField K0 := ArtinGaloisProofs.TameLinkPieces.nfLe hSol.1
  have hKL : d1.L ≤ d9.K := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hA : K0 ⊔ d2.k ⊔ d9.F ≤ d9.K :=
    sup_le (sup_le (hSol.1.trans hKL) (ArtinGaloisProofs.PolarizedExtensionReduction.k_le_K d9)) (ArtinGaloisProofs.PolarizedExtensionReduction.F_le_K d9)
  have hBC : K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt ≤ d9.K ⊔ d6.Mt := sup_le (hA.trans le_sup_left) le_sup_right
  have hFB : d9.F ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := le_sup_right.trans le_sup_left
  obtain ⟨f1, hf1, h1⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ (k := K0 ⊔ d2.k ⊔ d9.F) (k' := K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) le_sup_left P
  obtain ⟨f2, -, h2⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ hBC P
  refine ⟨f1, f2, h1, h2, hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol P hP hp f2 h2, hf1,
    WeilDeligneTheory.one_lt_residueCard₁₃ _ P, WeilDeligneTheory.ex_frob _ P, fun g hg => ?_⟩
  obtain ⟨φC, hφC⟩ := WeilDeligneTheory.ex_frob (d9.K ⊔ d6.Mt) P
  obtain ⟨φ₀, hφ₀, hτ⟩ := ArtinGaloisProofs.PolarizedExtensionReduction.frob_pow hBC h2 hφC
  have hσ : (φ₀ ^ f2)⁻¹ * g ^ f2 ∈ WeilDeligneTheory.LocalInertiaGroup (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P := by
    have := (WeilDeligneTheory.isDeg_iff hφ₀).1 (isDeg_pow hg f2)
    simpa using this
  have hkey : φC⁻¹ * g ^ f2 ∈ WeilDeligneTheory.LocalInertiaGroup (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P := by
    have e : φC⁻¹ * g ^ f2 = ((φ₀ ^ f2)⁻¹ * φC)⁻¹ * ((φ₀ ^ f2)⁻¹ * g ^ f2) := by group
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hτ) hσ
  have hC' : φC⁻¹ * g ^ f2 ∈ WeilDeligneTheory.LocalInertiaGroup (d9.K ⊔ d6.Mt) P := by
    refine ⟨hkey.1, ArtinGaloisProofs.PolarizedExtensionReduction.mem_gal.2 fun x hx => ?_⟩
    exact d9.large.1 P hP _ ⟨hkey.1, ArtinGaloisProofs.PolarizedExtensionReduction.gal_le hFB hkey.2⟩ x hx
  apply WeilDeligneTheory.frob_iff.2
  have := (WeilDeligneTheory.isDeg_iff (n := 1) hφC).2 (by simpa using hC')
  exact this

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
