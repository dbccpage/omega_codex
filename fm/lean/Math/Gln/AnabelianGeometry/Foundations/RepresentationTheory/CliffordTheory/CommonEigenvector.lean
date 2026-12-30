import Mathlib

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open Matrix

theorem exists_common_eigenvector_of_commutative {k : Type} [Field k] [IsAlgClosed k] {G : Type} [Group G] [Finite G] {m : ℕ}
    (U : G →* Matrix.GeneralLinearGroup (Fin m) k) (A : Subgroup G)
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (hm : 0 < m) :
    ∃ χ : G → k, ∃ v : Fin m → k, v ≠ 0 ∧
      ∀ a ∈ A, ((U a).1 : Matrix (Fin m) (Fin m) k) *ᵥ v = χ a • v := by
  classical
  let := Fintype.ofFinite G
  let T : G → Module.End k (Fin m → k) := fun g => Matrix.toLin' ((U g).1 : Matrix (Fin m) (Fin m) k)
  have hT : ∀ g v, ((U g).1 : Matrix (Fin m) (Fin m) k) *ᵥ v = T g v :=
    fun g v => (Matrix.toLin'_apply _ _).symm
  have hcomm : ∀ a ∈ A, ∀ b ∈ A, ∀ v, T a (T b v) = T b (T a v) := by
    intro a ha b hb v
    have e : U a * U b = U b * U a := by rw [← map_mul, ← map_mul, hA a ha b hb]
    simp only [T, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
    rw [← Units.val_mul, ← Units.val_mul, e]
  have key : ∀ s : Finset G, ∃ W : Submodule k (Fin m → k), W ≠ ⊥ ∧
      (∀ a ∈ A, ∀ w ∈ W, T a w ∈ W) ∧ ∀ a ∈ s, a ∈ A → ∃ μ : k, ∀ w ∈ W, T a w = μ • w := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨⊤, ?_, fun _ _ _ _ => Submodule.mem_top, fun a ha => absurd ha (Finset.notMem_empty a)⟩
      intro h
      have : (Pi.single (⟨0, hm⟩ : Fin m) (1 : k) : Fin m → k) ∈ (⊤ : Submodule k (Fin m → k)) :=
        Submodule.mem_top
      rw [h, Submodule.mem_bot] at this
      have := congrFun this ⟨0, hm⟩
      simp at this
    | insert b s hbs ih =>
      obtain ⟨W, hW0, hWi, hWs⟩ := ih
      by_cases hb : b ∈ A
      · have hbW : ∀ w ∈ W, T b w ∈ W := hWi b hb
        let f : Module.End k W := (T b).restrict (fun w hw => hbW w hw)
        have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
        obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue f
        obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
        let W' : Submodule k (Fin m → k) := W ⊓ Module.End.eigenspace (T b) μ
        refine ⟨W', ?_, ?_, ?_⟩
        · intro h
          have hw' : (w : Fin m → k) ∈ W' := by
            refine ⟨w.2, ?_⟩
            rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
            have := hw.apply_eq_smul
            have := congrArg Subtype.val this
            simpa [f, LinearMap.restrict_apply] using this
          rw [h, Submodule.mem_bot] at hw'
          exact hw.2 (Subtype.ext hw')
        · intro a ha v hv
          refine ⟨hWi a ha v hv.1, ?_⟩
          have h2 := hv.2
          rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at h2 ⊢
          rw [hcomm b hb a ha v, h2, map_smul]
        · intro a has haA
          rcases Finset.mem_insert.1 has with rfl | has
          · exact ⟨μ, fun v hv => Module.End.mem_eigenspace_iff.1 hv.2⟩
          · obtain ⟨ν, hν⟩ := hWs a has haA
            exact ⟨ν, fun v hv => hν v hv.1⟩
      · refine ⟨W, hW0, hWi, ?_⟩
        intro a has haA
        rcases Finset.mem_insert.1 has with rfl | has
        · exact absurd haA hb
        · exact hWs a has haA
  obtain ⟨W, hW0, -, hWs⟩ := key Finset.univ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
  have h : ∀ a, a ∈ A → ∃ μ : k, T a v = μ • v := by
    intro a ha
    obtain ⟨μ, hμ⟩ := hWs a (Finset.mem_univ a) ha
    exact ⟨μ, hμ v hv⟩
  choose! χ hχ using h
  exact ⟨χ, v, hv0, fun a ha => by rw [hT]; exact hχ a ha⟩

end GreenBrauerCharacters
end G
end PadicSections
