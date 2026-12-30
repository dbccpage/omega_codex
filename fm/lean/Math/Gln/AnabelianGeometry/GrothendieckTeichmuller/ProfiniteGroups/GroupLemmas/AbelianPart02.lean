import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GroupLemmas.Preliminaries

namespace PadicSections.GrothendieckTeichmullerTheory

theorem AbelianizationVanishing.kill (H : PureBraidPremises) {P : Type} [Group P] [TopologicalSpace P] [IsProfiniteGroup P]
    (K : Subgroup P) (w : P →ₜ* ProfiniteInt₃) : ∀ p ∈ dr K, w p = 1 := by
  have hc : ∀ m n : ProfiniteInt₃, m * n = n * m := H.h1.zh.1
  have hcl : IsClosed ((w.toMonoidHom.ker : Subgroup P) : Set P) := by
    have : ((w.toMonoidHom.ker : Subgroup P) : Set P) = {p | w p = 1} := by
      ext p; simp [MonoidHom.mem_ker]
    rw [this]
    exact isClosed_eq w.continuous continuous_const
  have hle : ⁅K, K⁆ ≤ w.toMonoidHom.ker := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_def]
    rw [hc (w.toMonoidHom a) (w.toMonoidHom b)]
    group
  intro p hp
  have := Subgroup.topologicalClosure_minimal _ hle hcl hp
  simpa [MonoidHom.mem_ker] using this

end PadicSections.GrothendieckTeichmullerTheory
