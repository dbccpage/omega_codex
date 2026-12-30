import Gln.AnabelianGeometry.TeichmullerForms.Moduli.ConstantExtension
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Gluing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Cusps
open Filter Topology MulAction Forms.Rigidity Descent
open AnabelianReciprocityLaw (Extension)
open scoped Pointwise

namespace PuncturedCover
variable [RiemannExistence] {p : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] [IsAlgClosed k] [CharZero k]
  {X : Extension K} (Y : PuncturedCover p X k) (hX : IsProHyperbolic p X)
include hX

theorem eventually_two_le_genus : ∀ᶠ N in atBot, 2 ≤ genus k (Y.level (geometricPart N).toSubgroup) := by
  filter_upwards [Y.eventually_exists_filling hX] with N ⟨A, g, hg, hP⟩
  obtain ⟨Z, φ, hφ⟩ := A.exists_cover Y
  obtain ⟨e⟩ := hφ.nonempty_equiv_level (L := Z.F) fun _ => Z.mem_level_top
  have h : Forms.Moduli.IsConstantExtension (.id k) e.toRingHom :=
    ⟨e.commutes, top_unique fun y _ => IntermediateField.subset_adjoin _ _ (e.surjective y)⟩
  rwa [h.genus_eq, Z.genus_eq hP]

theorem eq_one_of_isSymmetry {ε : Y.E ≃+* Y.E} (h : Y.IsSymmetry 1 1 ε) : ε = 1 := RingEquiv.ext fun y =>
  have ⟨N, deep, hy⟩ := ((Y.eventually_exists_filling hX).and (Y.eventually_mem_filled y)).exists
  (h.isIsoOn hX N).unique deep (IsSymmetry.one.isIsoOn hX N) hy

end PuncturedCover
end MainClauses.AnabelianReciprocity.ProP.Cusps
