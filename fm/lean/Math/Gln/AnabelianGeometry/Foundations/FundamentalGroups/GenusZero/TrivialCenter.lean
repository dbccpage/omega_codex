import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.IntertwiningSteps
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation

noncomputable section

namespace PadicSections
namespace G

theorem of_tyL (hT : TypeZeroMarkedProperties) : Nf0SL2.TypeZeroKernelTrivialCentre := by
  intro l n hl hn E' _ _ _ _ _ _ F hF c' hty z hz
  have : Fact l.Prime := ⟨hl⟩
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  obtain ⟨ch, hD⟩ := hT l n hn E' F hF c' hty
  obtain ⟨hsep, -, -, hCe, -, hAb2, -, hpow⟩ := hD
  set x : Fin (n - 1) → F := fun i => c' (Fin.castLE (Nat.sub_le n 1) i) with hx
  let i0 : Fin (n - 1) := ⟨0, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  have hAb : NrLE.AbelianizationIndependence x := (NrLE.padicCharactersFirstFiltrationStep_holds l F (Fin (n - 1)) x i0 ch hAb2 ⟨i1, h01.symm⟩ hsep).1 hpow
  have descentField1 : ∀ i, z ∈ Subgroup.centralizer {x i} := by
    intro i
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    exact (hz _).symm
  have hz0 : z ∈ NrLE.ZpowersClosure x i0 := hCe i0 (descentField1 i0)
  have hz1 : z⁻¹ ∈ NrLE.ZpowersClosure x i1 := Subgroup.inv_mem _ (hCe i1 (descentField1 i1))
  exact hAb i0 i1 h01 z hz0 z⁻¹ hz1 (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)

end G
end PadicSections
