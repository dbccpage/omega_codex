import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ProcyclicOpenIntersection
import Mathlib.GroupTheory.Transfer

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem mul_comm_of_mem_cyc₃ (h : F) [T2Space F] {a b : F} (ha : a ∈ Cyc h) (hb : b ∈ Cyc h) :
    a * b = b * a := by
  letI := (Subgroup.zpowers h).commGroupTopologicalClosure (fun x y => by
    obtain ⟨_, i, rfl⟩ := x
    obtain ⟨_, j, rfl⟩ := y
    exact Subtype.ext (by simp only [Subgroup.coe_mul]; exact (zpow_mul_comm h i j)))
  have := mul_comm (⟨a, ha⟩ : (Subgroup.zpowers h).topologicalClosure) ⟨b, hb⟩
  exact congrArg Subtype.val this

theorem exists_zpow_inv_mul_conj_mem_of_mem_cyc (g : F) (V : Subgroup F) (hV : IsOpen (V : Set F)) {s : F} (hs : s ∈ Cyc g)
    (b : F) : ∃ k : ℤ, (b⁻¹ * (g ^ k)⁻¹ * s * b) ∈ V := by
  have hc : Continuous fun y : F => b⁻¹ * y⁻¹ * s * b := by fun_prop
  have hO : IsOpen ((fun y : F => b⁻¹ * y⁻¹ * s * b) ⁻¹' (V : Set F)) := hV.preimage hc
  have hsO : s ∈ (fun y : F => b⁻¹ * y⁻¹ * s * b) ⁻¹' (V : Set F) := by
    show b⁻¹ * s⁻¹ * s * b ∈ V
    simp
  have hcl : s ∈ closure ((Subgroup.zpowers g : Subgroup F) : Set F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hs
  obtain ⟨y, hyO, hyS⟩ := mem_closure_iff.1 hcl _ hO hsO
  obtain ⟨k, rfl⟩ := hyS
  exact ⟨k, hyO⟩

theorem relIndex_cyc_eq_relIndex_zpowers [T2Space F] (h : F) (V : Subgroup F) (hV : IsOpen (V : Set F)) :
    V.relIndex (Cyc h) = V.relIndex (Subgroup.zpowers h) := by
  set L := Cyc h
  have hHL : Subgroup.zpowers h ≤ L := Subgroup.le_topologicalClosure _
  let H' := (Subgroup.zpowers h).subgroupOf L
  let K' := V.subgroupOf L
  haveI : K'.Normal := ⟨fun n _ g => by
    have : g * n * g⁻¹ = n := by
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [mul_comm_of_mem_cyc₃ h g.2 n.2]; group
    rw [this]; assumption⟩
  have htop : H' ⊔ K' = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    obtain ⟨k, hk⟩ := exists_zpow_inv_mul_conj_mem_of_mem_cyc h V hV z.2 1
    have hv : (h ^ k)⁻¹ * (z : F) ∈ V := by simpa using hk
    have hvL : (h ^ k)⁻¹ * (z : F) ∈ L := L.mul_mem (L.inv_mem (hHL (Subgroup.zpow_mem_zpowers h k))) z.2
    have e : z = (⟨h ^ k, hHL (Subgroup.zpow_mem_zpowers h k)⟩ : L) * ⟨_, hvL⟩ := by
      apply Subtype.ext; simp
    rw [e]
    exact Subgroup.mul_mem_sup (by simp [H', Subgroup.mem_subgroupOf, Subgroup.zpow_mem_zpowers])
      (by simpa [K', Subgroup.mem_subgroupOf] using hv)
  have h1 := Subgroup.relIndex_sup_right (H := H') (K := K')
  rw [htop, Subgroup.relIndex_top_right] at h1
  rw [Subgroup.relIndex_subgroupOf hHL] at h1
  exact h1

end
end
end AbsoluteGrothendieck.CrossedProductTowers.CP
