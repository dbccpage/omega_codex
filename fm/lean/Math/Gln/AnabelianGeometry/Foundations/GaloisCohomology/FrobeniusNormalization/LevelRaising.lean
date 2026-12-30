import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.TrivialCharacter

noncomputable section

namespace PadicSections
namespace G
namespace TwistLevelRaising

open HE

variable {K : Type} [Field K] {p l : ℕ} {D : Datum K}

theorem si'_zero [Fact p.Prime] {si si' : Cl K → Cl K} (h : IsInverseConstantAutPair p si si') : si' 0 = 0 := by
  have k0 : (0 : Cl K) ∈ kSet (K := K) p := ⟨1, le_rfl, by simp [(Fact.out : p.Prime).ne_zero]⟩
  have hsi0 : si 0 = 0 := by
    have := (h.2.2.2.2 0 k0 0 k0).1
    rw [add_zero] at this
    exact (left_eq_add.mp this)
  have := (h.2.2.1 0 k0).2
  rwa [hsi0] at this

theorem fix_mem [Fact p.Prime] [CharP (Cl K) p] {g : GK K} (hc : ∀ a ∈ kSet (K := K) p, g a = a)
    (M : ℕ) (hg : g ∈ (D.Km M).fixingSubgroup) :
    g ∈ barPart (K := K) p ⊤ ∧ g ∈ barPart (K := K) p (D.Km M).fixingSubgroup :=
  ⟨⟨Subgroup.mem_top g, hc⟩, ⟨hg, hc⟩⟩

theorem raise [Fact p.Prime] [CharP (Cl K) p] (hl : l.Prime) (hpl : p ≠ l) (hO : OmAx l D)
    {io : D.Om → Cl K} {ch : ℕ → ℕ → D.Om → GK K → Cl K} (hKo : EmbeddingWithCharacters p l D io ch)
    (hQ : ∀ b, 1 ≤ b → 0 < Qb l D b - 1) {x : D.Om} (hx0 : x ≠ 0) {f : Cl K}
    {si : Cl K → Cl K} {m' C M : ℕ} {U : Set (GK K)} (hm : m' ≤ M) (hxm : x ∈ D.Omm m')
    (hA : ∀ b, 1 ≤ b → ∀ g ∈ U, g ∈ barPart (K := K) p ⊤ → g ∈ GLa l D m' b →
      ∀ w : Cl K, w ^ (Qb l D b - 1) = f → ch m' b x g ^ C = si (g w / w) ^ C)
    {g : GK K} (hgU : g ∈ U) (hgM : g ∈ (D.Km M).fixingSubgroup)
    (hc : ∀ a ∈ kSet (K := K) p, g a = a) :
    ∀ b, 1 ≤ b → ∀ w : Cl K, w ^ (Qb l D b - 1) = f → ch M b x g ^ C = si (g w / w) ^ C := by
  intro b hb w hw
  have hgL : g ∈ GLa l D M b := RootsOfConstants.mem_levelGroup_of_fix_constants hl hpl hgM hc
  rw [RootsOfConstants.character_eq_of_level_le hKo hb hm (hQ b hb) hxm hx0 hgL]
  exact hA b hb g hgU (fix_mem hc M hgM).1 (RootsOfConstants.GLa_antitone hO hm hgL) w hw

theorem open_fix (hO : OmAx l D) (M : ℕ) : IsOpen ((D.Km M).fixingSubgroup : Set (GK K)) := by
  haveI := (hO.2.2.2.2.2.2.2.1 M).1
  exact IntermediateField.fixingSubgroup_isOpen (D.Km M)

end TwistLevelRaising
end G
end PadicSections
