import Gln.ArtinConjecture.AllFields.IwahoriLevel.IwahoriFactorization
import Gln.ArtinConjecture.AllFields.IwahoriLevel.Defs
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Loc
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {F : Type} [NormedField F] [IsUltrametricDist F] [ProperSpace F]
  {Λ : Type} [CommRing Λ] {U : Subgroup Fˣ}

theorem mem_maxCompact {g : GL ι F} : g ∈ maxCompact ι F ↔ ∀ i j, ‖g.val i j‖ ≤ 1 ∧ ‖g⁻¹.val i j‖ ≤ 1 := IwahoriGroup₂.mem_maxCompact'

theorem mem_iwahori_iff₇ (hU : IsTame U) {g : GL ι F} : g ∈ iwahoriSubgroupWithDiagonal ι U ↔
    (∀ i j, ‖g.val i j‖ ≤ 1) ∧ (∀ i j, j < i → ‖g.val i j‖ < 1) ∧ ∀ i, ∃ u ∈ U, g.val i i = u := (IwahoriGroup₂.mem_iw' hU).trans and_assoc

theorem iwahori_le_maxCompact (hU : IsTame U) : iwahoriSubgroupWithDiagonal ι U ≤ maxCompact ι F := IwahoriGroup₂.iwahori_le_maxCompact_of_isTame hU
theorem isOpen_iwahori₈ (hU : IsTame U) : IsOpen (iwahoriSubgroupWithDiagonal ι U : Set (GL ι F)) := IwahoriGroup₂.isOpen_iw' hU
theorem isCompact_maxCompact : IsCompact (maxCompact ι F : Set (GL ι F)) := IwahoriGroup₂.isCompact_maxCompact'

theorem finite_orbit (hU : IsTame U) {J J' : Subgroup (GL ι F)} (h : J ≤ maxCompact ι F) (h' : iwahoriSubgroupWithDiagonal ι U ≤ J') (x : GL ι F ⧸ J') :
    (MulAction.orbit J x).Finite := IwahoriGroup₂.finite_orbit' hU h h' x

theorem exists_lower_mul_unip (hU : IsTame U) {g : GL ι F} (hg : g ∈ iwahoriSubgroupWithDiagonal ι U) :
    ∃ b ∈ iwahoriSubgroupWithDiagonal ι U, ∃ n ∈ unip ι F, (∀ i j, i < j → b.val i j = 0) ∧ g = b * n := IwahoriGroup₂.exists_lower_mul_unip' hU hg

theorem bruhat (hU : IsTame U) (g : GL ι F) : ∃ a ∈ iwahoriSubgroupWithDiagonal ι U, ∃ m ∈ monomials ι F, ∃ b ∈ iwahoriSubgroupWithDiagonal ι U, g = a * m * b := IwahoriGroup₂.bruhat' g

theorem iwasawa (hU : IsTame U) (g : GL ι F) : ∃ a ∈ iwahoriSubgroupWithDiagonal ι U, ∃ m ∈ monomials ι F, ∃ n ∈ unip ι F, g = a * m * n := IwahoriGroup₂.iwasawa' g

theorem monomial_unique (hU : IsTame U) {a b m m' : GL ι F} (ha : a ∈ iwahoriSubgroupWithDiagonal ι U) (hb : b ∈ iwahoriSubgroupWithDiagonal ι U ∨ b ∈ unip ι F)
    (hm : m ∈ monomials ι F) (hm' : m' ∈ monomials ι F) (h : a * m = m' * b) :
    ∃ t : ι → Fˣ, (∀ i, t i ∈ U) ∧ m' = m * diag t := IwahoriGroup₂.monomial_unique' hU ha hb hm hm' h

theorem mem_apartment (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) {ζ : Fˣ} (hζ : ζ ∈ U)
    (h1 : ‖(ζ : F) - 1‖ = 1) {x : GL ι F ⧸ J} (h : ∀ i : ι, diag (Pi.mulSingle i ζ) • x = x) :
    ∃ m ∈ monomials ι F, x = (m : GL ι F ⧸ J) := IwahoriGroup₂.mem_apartment' hU hJ h1 h

theorem fixed_of_fixed (hU : IsTame U) {J : Subgroup (GL ι F)} (hJ : J = iwahoriSubgroupWithDiagonal ι U ∨ J = maxCompact ι F) {ζ u : Fˣ} (hu : u ∈ U)
    (h1 : ‖(ζ : F) - 1‖ = 1) {x : GL ι F ⧸ J} {i : ι} (h : diag (Pi.mulSingle i ζ) • x = x) :
    diag (Pi.mulSingle i u) • x = x := IwahoriGroup₂.fixed_of_fixed' hU hJ hu h1 h

theorem exists_subgroup_iwahori_panel (hU : IsTame (units F)) {i j : ι} (h : i ⋖ j) : ∃ P : Subgroup (GL ι F), ∀ g, g ∈ P ↔ g ∈ iwahoriSubgroupWithDiagonal ι (units F) ∨
    ∃ a ∈ iwahoriSubgroupWithDiagonal ι (units F), ∃ b ∈ iwahoriSubgroupWithDiagonal ι (units F), g = a * perm (Equiv.swap i j) * b := IwahoriGroup₂.exists_subgroup_iwahori_panel_of_covBy hU h
end ArtinAllFields.Loc
