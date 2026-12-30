import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Topology.RelativeHomology.RelativeCycle
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.v6_join
open ArtinGalois.Z ArtinGalois.SmallRelativeCycleSubdivision

theorem cs_add {Z : Type} {d : ℕ} (A B : (Fin d → Z) →₀ ℤ) (f : (Fin d → Z) → ℂ) :
    cs (A + B) f = cs A f + cs B f := by
  unfold cs
  have h := Finsupp.sum_add_index' (f := A) (g := B) (h := fun σ (k : ℤ) => (k : ℂ) * f σ)
    (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  simp only [Finsupp.sum] at h
  exact h

theorem boundarySum_add {Z : Type} {m : ℕ} (A B : (Fin (m + 1) → Z) →₀ ℤ) (f : (Fin m → Z) → ℂ) :
    bs (A + B) f = bs A f + bs B f := by
  unfold bs
  have h := Finsupp.sum_add_index' (f := A) (g := B)
    (h := fun τ (k : ℤ) => (k : ℂ) * ∑ j : Fin (m + 1), (-1 : ℂ) ^ j.val * f (fun i => τ (j.succAbove i)))
    (fun _ => by simp) (fun _ _ _ => by push_cast; ring)
  simp only [Finsupp.sum] at h
  exact h

theorem boundarySum_zero {Z : Type} {m : ℕ} (f : (Fin m → Z) → ℂ) : bs (0 : (Fin (m + 1) → Z) →₀ ℤ) f = 0 := by
  simp [bs]

theorem mem_add {α : Type} {A B : α →₀ ℤ} {x : α} (h : x ∈ (A + B).support) : x ∈ A.support ∨ x ∈ B.support :=
  Finset.mem_union.1 (Finsupp.support_add h)

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem short_mono (X : Setup K N) {c c' : ℝ} (h : c ≤ c') {z : X.Z} (hz : X.Short c z) : X.Short c' z := by
  obtain ⟨v, hv, hl, hn⟩ := hz
  exact ⟨v, hv, hl, lt_of_lt_of_le hn h⟩

theorem boundaryCondition_mono₂ (X : Setup K N) {c c' : ℝ} (h : c ≤ c') {s : Finset X.Z} (hs : X.Bdc c s) : X.Bdc c' s := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := hs
  exact ⟨a, ha, v, hv, hl, fun y hy' => lt_of_lt_of_le (hy y hy') h⟩

theorem vertexAction_inv_vertexAction₂ (X : Setup K N) (g : GL (Fin N) K) (z : X.Z) : X.vertexAction₂ g⁻¹ (X.vertexAction₂ g z) = z := by
  rw [← ArtinGaloisProofs.RelativeCycle.vertexAction_mul₂, inv_mul_cancel, ArtinGaloisProofs.RelativeCycle.vertexAction_one]

end ArtinGaloisProofs.v6_join
