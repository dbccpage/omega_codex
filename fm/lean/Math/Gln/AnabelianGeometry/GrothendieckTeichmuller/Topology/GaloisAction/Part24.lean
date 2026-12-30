import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers

theorem functionAlgebraImplication3_holds : galoisTopologyStatement9 := by
  intro hR0 X _ O J l h hO hh hl f hf
  have key : ModuliFunctionAlgebra J ≤ O.comap (ContinuousMap.compRightAlgHom ℂ ℂ l) := by
    refine Algebra.adjoin_le ?_
    rintro g ⟨i, j, k, m, hkm, hg⟩
    show g.comp l ∈ O
    have hne : ∀ x, h k x - h m x ≠ 0 := by
      intro x hx
      obtain ⟨a, ha, -⟩ := hl x
      have e1 : a.1 k = h k x := by rw [ha]
      have e2 : a.1 m = h m x := by rw [ha]
      exact hkm (a.2 (by rw [e1, e2]; exact sub_eq_zero.mp hx))
    let u : C(X, ℂ) := h k - h m
    let v : C(X, ℂ) := ⟨fun x => (u x)⁻¹, u.continuous.inv₀ (fun x => hne x)⟩
    have huv : u * v = 1 := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply]
      exact mul_inv_cancel₀ (hne x)
    have hu : u ∈ O := O.sub_mem (hh k) (hh m)
    have hv : v ∈ O := (hR0 X O hO).2 u hu v huv
    have heq : g.comp l = (h i - h j) * v := by
      ext x
      obtain ⟨a, ha, hlx⟩ := hl x
      have e := hg a
      have q : ∀ n, a.1 n = h n x := fun n => by rw [ha]
      rw [q, q, q, q] at e
      simp only [ContinuousMap.comp_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply]
      rw [hlx]
      show g (mk a) = (h i x - h j x) * (u x)⁻¹
      rw [← e]
      show g (mk a) = g (mk a) * (h k x - h m x) * (h k x - h m x)⁻¹
      rw [mul_assoc, mul_inv_cancel₀ (hne x), mul_one]
    rw [heq]
    exact O.mul_mem (O.sub_mem (hh i) (hh j)) hv
  exact key hf

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
