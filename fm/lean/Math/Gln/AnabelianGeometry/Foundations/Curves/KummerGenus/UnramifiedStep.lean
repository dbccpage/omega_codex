import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.GenusFromChain
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.DivisorPullback
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.TowerLemmas

noncomputable section

namespace PadicSections
namespace G

open B IntermediateField

variable {L M : Type} [Field L] [Field M] [Algebra L M]

theorem not_mem_pow_of_relfinrank_eq_prime {l : ℕ} (hl : l.Prime) (C E : IntermediateField L M) {w : M}
    (hE : E = adjoin L ((C : Set M) ∪ {w})) {ζ : M} (hζ : IsPrimitiveRoot ζ l) (hζC : ζ ∈ C)
    (c : Cˣ) (hw : w ^ l = ((c : C) : M)) (hdeg : C.relfinrank E = l) : c ∉ twPow C l := by
  rintro ⟨u, hu⟩
  have hu' : (((u : C) : M)) ^ l = ((c : C) : M) := by
    have := congrArg (fun v : Cˣ => ((v : C) : M)) hu
    simpa using this
  have hmem := mem_of_pow_eq_pow_of_primitiveRoot_mem hl C hζ hζC (u : C).2 (hw.trans hu'.symm)
  have hle : E ≤ C := by
    rw [hE, adjoin_le_iff]
    rintro x (hx | hx)
    · exact hx
    · rw [Set.mem_singleton_iff.1 hx]; exact hmem
  rw [(relfinrank_eq_one_iff).2 hle] at hdeg
  exact hl.one_lt.ne hdeg

theorem divisor_divisible_of_intermediateField_le {k₁ : Type} [Field k₁] [IsAlgClosed k₁] [Algebra k₁ L] (hLF : IsFunField k₁ L)
    (N C : IntermediateField L M) [FiniteDimensional L N] [FiniteDimensional L C] (hNC : N ≤ C)
    {l : ℤ} (f : N)
    (hf : letI := (grdOneIota (k₁ := k₁) N).toAlgebra
      ∃ D : HDiv k₁ N, IsDivOf k₁ N f D ∧ ∀ V, l ∣ D V) :
    letI := (grdOneIota (k₁ := k₁) C).toAlgebra
    ∃ D : HDiv k₁ C, IsDivOf k₁ C (inclusion hNC f) D ∧ ∀ V, l ∣ D V := by
  letI := (grdOneIota (k₁ := k₁) N).toAlgebra
  letI := (grdOneIota (k₁ := k₁) C).toAlgebra
  obtain ⟨D, hD, hDl⟩ := hf
  haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k₁ L C := IsScalarTower.of_algebraMap_eq' rfl
  have hFN : IsFunField k₁ N := isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hLF
  have hFC : IsFunField k₁ C := isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hLF
  let z : N →ₐ[k₁] C := { toRingHom := (inclusion hNC).toRingHom, commutes' := fun c => rfl }
  exact exists_isDivOf_pullback_dvd hFN hFC z hD hDl

theorem kummer_root_chain_step {k₁ : Type} [Field k₁] [IsAlgClosed k₁] [Algebra k₁ L] (hLF : IsFunField k₁ L)
    {l : ℕ} (hl : l.Prime) (N C E : IntermediateField L M) [FiniteDimensional L N]
    [FiniteDimensional L C] (hNC : N ≤ C) (hle : C ≤ E) {w : M} (hwE : w ∈ E)
    (hE : E = adjoin L ((C : Set M) ∪ {w})) {ζ : M} (hζ : IsPrimitiveRoot ζ l) (hζC : ζ ∈ C)
    (f : Nˣ) (hw : w ^ l = ((f : N) : M))
    (hf : letI := (grdOneIota (k₁ := k₁) N).toAlgebra
      ∃ D : HDiv k₁ N, IsDivOf k₁ N (f : N) D ∧ ∀ V, (l : ℤ) ∣ D V)
    (hdeg : C.relfinrank E = l) : IsUnramifiedKummerStep (k₁ := k₁) l C E := by
  refine ⟨hle, ?_⟩
  letI := (grdOneIota (k₁ := k₁) C).toAlgebra
  letI : Algebra C E := (inclusion hle).toAlgebra
  let fC : Cˣ := Units.mk0 (inclusion hNC (f : N)) ((map_ne_zero _).2 f.ne_zero)
  refine ⟨⟨w, hwE⟩, fC, ?_, adjoin_simple_eq_top_of_eq_adjoin_union C E hle hwE hE,
    not_mem_pow_of_relfinrank_eq_prime hl C E hE hζ hζC fC hw hdeg, divisor_divisible_of_intermediateField_le hLF N C hNC (f : N) hf⟩
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow]
  exact hw

end G
end PadicSections
