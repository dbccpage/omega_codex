import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.FrobeniusRoots.FrobeniusPower
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.KrullTopology
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.RadicalFields

set_option autoImplicit false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.FrobeniusEigenvalueRoots₂

theorem resDegCop : ResDegCop := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 K0 hQ hSol P hP hp f2 h2 hdiv
  haveI := hP
  have : FiniteDimensional ℚ d1.L := d1.fdL
  have : FiniteDimensional ℚ d9.F := (ArtinGaloisProofs.PolarizedExtensionReduction.F_facts d9).2
  have : FiniteDimensional ℚ d9.K := ArtinGaloisProofs.PolarizedExtensionReduction.K_fd d9
  have : FiniteDimensional ℚ d6.Mt := ArtinGaloisProofs.PolarizedExtensionReduction.finiteDimensional_Mt₂
  haveI : NumberField d1.L := ⟨⟩
  haveI : NumberField K0 := ArtinGaloisProofs.TameLinkPieces.nfLe hSol.1
  have hKL : d1.L ≤ d9.K := le_sup_left.trans (le_sup_left.trans le_sup_left)
  have hA : K0 ⊔ d2.k ⊔ d9.F ≤ d9.K :=
    sup_le (sup_le (hSol.1.trans hKL) (ArtinGaloisProofs.PolarizedExtensionReduction.k_le_K d9)) (ArtinGaloisProofs.PolarizedExtensionReduction.F_le_K d9)
  have hBC : K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt ≤ d9.K ⊔ d6.Mt := sup_le (hA.trans le_sup_left) le_sup_right
  have hQB : d1.Q' ≤ K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt := hQ.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
  have hCle : d9.K ⊔ d6.Mt ≤ (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) ⊔ d1.L ⊔ DworkFamily.St.cyc p := by
    refine sup_le (sup_le (sup_le (sup_le (le_sup_right.trans le_sup_left) ?_) ?_) le_sup_right) ?_
    · exact ((le_sup_right.trans le_sup_left).trans le_sup_left).trans (le_sup_left.trans le_sup_left)
    · exact (le_sup_right.trans le_sup_left).trans (le_sup_left.trans le_sup_left)
    · exact le_sup_right.trans (le_sup_left.trans le_sup_left)
  obtain ⟨φ₀, hφ₀⟩ := WeilDeligneTheory.ex_frob (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) P
  set dL := Module.finrank d1.Q' (IntermediateField.extendScalars d1.le) with hdL
  set N := dL * (p - 1) with hN
  have hφQ : φ₀ ∈ DworkFamily.St.Gal d1.Q' := ArtinGaloisProofs.b1_omega.Gal_anti hQB hφ₀.1
  have hL : φ₀ ^ N ∈ DworkFamily.St.Gal d1.L := by
    rw [hN, pow_mul]; exact pow_mem (ArtinGaloisProofs.b1_omega.pow_fin_mem d1.le d1.gal φ₀ hφQ) _
  have hcyc : φ₀ ^ N ∈ DworkFamily.St.Gal (DworkFamily.St.cyc p) := by
    rw [hN, mul_comm, pow_mul]; exact pow_mem (ArtinGaloisProofs.b1_omega.pow_cyc p φ₀) _
  have hB : φ₀ ^ N ∈ DworkFamily.St.Gal (K0 ⊔ d2.k ⊔ d9.F ⊔ d6.Mt) := pow_mem hφ₀.1 _
  have hC : φ₀ ^ N ∈ DworkFamily.St.Gal (d9.K ⊔ d6.Mt) :=
    ArtinGaloisProofs.b1_omega.Gal_anti hCle (ArtinGaloisProofs.b1_omega.inf_le_Gal_sup _ _
      ⟨ArtinGaloisProofs.b1_omega.inf_le_Gal_sup _ _ ⟨hB, hL⟩, hcyc⟩)
  have hdeg := isDeg_pow hφ₀ N
  have hW : φ₀ ^ N ∈ WeilDeligneTheory.WW (d9.K ⊔ d6.Mt) P := by
    rw [WeilDeligneTheory.weilGroup_eq_inf_gal hBC]; exact ⟨WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, hdeg⟩, hC⟩
  have e := WeilDeligneTheory.deg_sub hBC h2 hW
  rw [hdeg.deg_eq] at e
  have hfN : f2 ∣ N := by
    have : (f2 : ℤ) ∣ (N : ℤ) := ⟨_, e⟩
    exact_mod_cast this
  have hpN : p ∣ N := hdiv.trans hfN
  have hdvd : dL ∣ Module.finrank ℚ d1.L := Dvd.intro_left _ (ArtinGaloisProofs.b1_omega.finrank_tower d1.le)
  have hp := (Fact.out : p.Prime)
  have hcL : Nat.Coprime p dL := d3.cop.coprime_dvd_right hdvd
  have hp1 : Nat.Coprime p (p - 1) :=
    Nat.coprime_of_lt_prime (n := p - 1) (by have := d3.ge7; omega) (by have := d3.ge7; omega) hp
  have hcop : Nat.Coprime p N := Nat.Coprime.mul_right hcL hp1
  exact hp.one_lt.ne' ((Nat.Coprime.eq_one_of_dvd hcop hpN))

end ArtinGaloisProofs.FrobeniusEigenvalueRoots₂
