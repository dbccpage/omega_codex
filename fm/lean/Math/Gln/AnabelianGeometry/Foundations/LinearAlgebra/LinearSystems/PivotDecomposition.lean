import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField

namespace PadicSections.G.LocalCurveModels.Q

theorem mem_span_map_of_mem_span {F K : Type} [Field F] [Field K] (j : F →+* K) {IA ι κ : Type} [Fintype ι] [Fintype κ]
    {a : ι → IA → F} {b : κ → IA → F} {i : ι} (h : a i ∈ Submodule.span F (Set.range b)) :
    (fun q => j (a i q)) ∈ Submodule.span K (Set.range fun r q => j (b r q)) := by
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun r => j (γ r), ?_⟩
  funext q
  rw [← hγ]
  simp [map_sum, map_mul]

theorem solutionSet_smul_of_ne_zero {Rg L : Type} [CommRing Rg] [Field L] (φ : Rg →+* L) {IA IN IN' IA' IC : Type} [Fintype IA]
    [Fintype IN] [Fintype IN'] [Fintype IA'] (Em : Set (IA → Rg)) (E' : Set (IN' → Rg))
    (μ : IA → IN' → IC → Rg) (μ' : IN → IA' → IC → Rg) (s : IN → L) {a : L} (ha : a ≠ 0) :
    KernelTransporter φ Em E' μ μ' (a • s) = KernelTransporter φ Em E' μ μ' s := by
  have key : ∀ (c : L) (s0 : IN → L), KernelTransporter φ Em E' μ μ' (c • s0) ⊆ KernelTransporter φ Em E' μ μ' s0 := by
    rintro c s0 x ⟨hx1, hx2⟩
    refine ⟨hx1, fun s' hs' => ?_⟩
    obtain ⟨x', hx'⟩ := hx2 s' hs'
    refine ⟨c • x', fun k => ?_⟩
    rw [hx' k]
    simp only [Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun b _ => by ring))
  apply Set.Subset.antisymm (key a s)
  have h1 := key a⁻¹ (a • s)
  rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1

theorem eq_sum_pivot_smul_of_mem_span {K : Type} [Field K] {IA : Type} {p : ℕ} (u : Fin p → IA → K) (piv : Fin p → IA)
    (hpiv : ∀ i i', u i (piv i') = if i = i' then 1 else 0) {w : IA → K}
    (hw : w ∈ Submodule.span K (Set.range u)) : w = ∑ i, w (piv i) • u i := by
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hw
  have hc : ∀ i', w (piv i') = γ i' := by
    intro i'
    rw [← hγ]
    simp [Finset.sum_apply, hpiv]
  rw [← hγ]
  congr 1
  funext i
  rw [← hγ] at hc
  rw [hc i]

end PadicSections.G.LocalCurveModels.Q
