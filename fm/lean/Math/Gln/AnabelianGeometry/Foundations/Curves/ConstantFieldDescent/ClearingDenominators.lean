import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldDescent.ExactPoleOrder
import Gln.AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.DivisorClassFunctions

noncomputable section

open Classical

namespace PadicSections.G.FractionAuxiliary

open PadicSections.B PadicSections.G.DefinableFunctionsPart1 PadicSections.G.OnePlaceRiemannRochSpace PadicSections.G.ExactPoleOrder₂

variable {k Fk : Type} [Field k] [Field Fk] [Algebra k Fk]

theorem frac_aux (hK : IsAlgClosed k) (hF : IsFunField k Fk) {g : ℤ} (hg : IsGenus k Fk g)
    (v : HPlace k Fk) (s : Fk) : ∃ h : Fk, h ≠ 0 ∧ ∃ N N' : ℕ,
      h ∈ LSp ((N : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) ∧
      h * s ∈ LSp ((N' : ℤ) • Finsupp.single v (1 : ℤ) : HDiv k Fk) := by
  have := hK
  obtain ⟨-, hu, hdiv, -, -, hd1, -⟩ := PadicSections.V.CBaseT_base k Fk hF
  by_cases hs : s = 0
  · refine ⟨1, one_ne_zero, 0, 0, ?_, ?_⟩
    · exact (mem_L_iff _ _ _).2 ⟨fun W t _ _ => by rw [map_one], fun t _ => by simp⟩
    · rw [hs, mul_zero]; exact Submodule.zero_mem _
  obtain ⟨E, hE⟩ := hdiv s hs
  let En : HDiv k Fk := (E.erase v).mapRange (fun z => min z 0) (by simp)
  let N : ℕ := (g - HDiv.deg En).toNat + (E v).toNat
  let D : HDiv k Fk := Finsupp.single v (N : ℤ) + En
  have hEnv : En v = 0 := by simp [En]
  have hEnW : ∀ W, W ≠ v → En W = min (E W) 0 := fun W hW => by
    simp [En, Finsupp.erase_ne hW]
  have hDv : D v = N := by simp [D, hEnv]
  have hDW : ∀ W, W ≠ v → D W = min (E W) 0 := fun W hW => by
    simp [D, Finsupp.single_eq_of_ne hW, hEnW W hW]
  have hdeg : HDiv.deg D = N + HDiv.deg En := by
    rw [PadicSections.G.DivisorClassFunctionCount.deg_add, PadicSections.G.UltralimitFunctionField.divisor_deg_single₇, hd1 v]
    simp
  have hrk := (hg.1 D).2
  have hpos : 0 < Module.finrank k (LSp D) := by
    have : (0 : ℤ) < Module.finrank k (LSp D) := by
      have h1 : g ≤ HDiv.deg D := by
        rw [hdeg]
        have := Int.self_le_toNat (g - HDiv.deg En)
        have := Int.self_le_toNat (E v)
        push_cast [N]
        omega
      omega
    exact_mod_cast this
  have := (hg.1 D).1
  obtain ⟨h, hhD, hh0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LSp D)
    (fun hb => by rw [hb, finrank_bot] at hpos; exact lt_irrefl 0 hpos)
  have hin := PadicSections.G.FunctionsWithSameDivisor.mem_riemannRochSpace_iff₃.1 hhD
  refine ⟨h, hh0, N, (N - E v).toNat, ?_, ?_⟩
  · refine (mem_L_iff _ _ _).2 ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
    · refine (hin W t ht).trans ?_
      rw [hDW W hW, le_one_iff ht]
      omega
    · have := hin v t ht
      rwa [hDv] at this
  · refine (mem_L_iff _ _ _).2 ⟨fun W t ht hW => ?_, fun t ht => ?_⟩
    · rw [map_mul, hE W t ht]
      refine (mul_le_mul_left (hin W t ht) _).trans ?_
      rw [hDW W hW, ← zpow_add₀ (val_unif_ne_zero ht), le_one_iff ht]
      omega
    · rw [map_mul, hE v t ht]
      refine (mul_le_mul_left (hin v t ht) _).trans ?_
      rw [hDv, ← zpow_add₀ (val_unif_ne_zero ht)]
      have h3 : ((N - E v).toNat : ℤ) = N - E v := by
        apply Int.toNat_of_nonneg
        have := Int.self_le_toNat (E v)
        push_cast [N]
        omega
      rw [h3]
      exact le_of_eq (by congr 1; ring)

end PadicSections.G.FractionAuxiliary
