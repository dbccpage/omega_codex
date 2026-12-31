import Gln.AnabelianGeometry.Foundations.Parts.Part01Key

namespace PadicSections
namespace G
namespace Hzk

theorem semilinearStable_gen {A C : Type} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C]
    (t : A) (κ R : ℕ) (htk : t ^ κ = 0)
    (hA : ∀ e < κ, ∀ b : A, t ^ e * b = 0 → b ∈ Ideal.span {t})
    (hM : (Ideal.span {algebraMap A C t}).IsMaximal)
    (hfix : ∀ x : C, x ^ R - x ∈ Ideal.span {algebraMap A C t} →
      ∃ a : A, x - algebraMap A C a ∈ Ideal.span {algebraMap A C t})
    (si0 : C →ₐ[A] C) (hsi : ∀ x, si0 x - x ^ R ∈ Ideal.span {algebraMap A C t})
    (n : ℕ) (g : Fin n → Cˣ) (hg : ∀ i j, g i = g j ∨ ∀ z : C,
      ((g i : C) * ((g j)⁻¹ : Cˣ) - z ^ (R - 1)) ∉ Ideal.span {algebraMap A C t})
    (Bt : Submodule C (Fin n → C)) (hBt : ∀ x ∈ Bt, (fun i => (g i : C) * si0 (x i)) ∈ Bt) :
    ∃ Vs : Set (Fin n → A), (∀ v ∈ Vs, ∀ i j, v i ≠ 0 → v j ≠ 0 → g i = g j) ∧
      Bt = Submodule.span C ((fun v i => algebraMap A C (v i)) '' Vs) := by
  classical
  have main : ∀ k : ℕ, k ≤ n →
      (∃ V : Set (Fin n → A), (∀ v ∈ V, ∀ i j, v i ≠ 0 → v j ≠ 0 → g i = g j) ∧
        Bt ⊓ InitialCoordSubmodule C n k = Submodule.span C ((fun v i => algebraMap A C (v i)) '' V)) ∧
      (∀ i : Fin n, ∀ ξ ∈ InitialCoordSubmodule C n k,
        (fun l => (g l : C) * si0 (ξ l)) - (g i : C) • ξ ∈ Bt →
        ∃ η : Fin n → A, (∀ l : Fin n, k ≤ l.val → η l = 0) ∧ (∀ l, η l ≠ 0 → g l = g i) ∧
          ξ - (fun l => algebraMap A C (η l)) ∈ Bt) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ∀ x ∈ InitialCoordSubmodule C n 0, x = 0 := fun x hx => funext fun l => hx l (Nat.zero_le _)
      refine ⟨⟨∅, by simp, ?_⟩, ?_⟩
      · rw [Set.image_empty, Submodule.span_empty, eq_bot_iff]
        intro x hx
        exact (Submodule.mem_bot C).mpr (h0 x (Submodule.mem_inf.mp hx).2)
      · intro i ξ hξ _
        refine ⟨0, fun _ _ => rfl, fun l hl => absurd rfl hl, ?_⟩
        rw [h0 ξ hξ]
        have : ((0 : Fin n → C) - fun l => algebraMap A C ((0 : Fin n → A) l)) = 0 := by
          funext l; simp
        rw [this]; exact Bt.zero_mem
    | succ k ih =>
      intro hk
      obtain ⟨⟨V, hV1, hV2⟩, key⟩ := ih (by omega)
      set kf : Fin n := ⟨k, by omega⟩ with hkf
      obtain ⟨m, v, hvP, hvk, hvc, hvB, hI⟩ :=
        initialCoordSubmodule_pivot t κ htk hM si0 g Bt hBt kf key
      refine ⟨⟨insert v V, ?_, ?_⟩,
        HzkBfvKey_step t κ R htk hA hM hfix si0 hsi g hg Bt kf key m v hvP hvk hvc hvB hI⟩
      · intro w hw i j hi hj
        rcases Set.mem_insert_iff.mp hw with rfl | hw
        · exact (hvc i hi).trans (hvc j hj).symm
        · exact hV1 w hw i j hi hj
      · have hmono : Bt ⊓ InitialCoordSubmodule C n k ≤ Bt ⊓ InitialCoordSubmodule C n (k + 1) :=
          inf_le_inf_left _ (fun x hx l hl => hx l (by omega))
        rw [Set.image_insert_eq, Submodule.span_insert, ← hV2]
        apply le_antisymm
        · intro x hx
          obtain ⟨hxB, hxP⟩ := Submodule.mem_inf.mp hx
          obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (hI x hx)
          refine Submodule.mem_sup.mpr ⟨c • (fun l => algebraMap A C (v l)),
            Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _),
            x - c • (fun l => algebraMap A C (v l)), ?_, by abel⟩
          refine Submodule.mem_inf.mpr ⟨Bt.sub_mem hxB (Bt.smul_mem _ hvB), ?_⟩
          intro l hl
          rcases eq_or_ne l kf with rfl | hlk
          · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvk, map_pow]
            have : x kf = c * algebraMap A C t ^ m := hc.symm
            rw [this, sub_self]
          · have hl' : k + 1 ≤ l.val := by
              have : l.val ≠ k := fun h => hlk (Fin.ext h); omega
            simp [hxP l hl', hvP l hl']
        · apply sup_le _ hmono
          rw [Submodule.span_singleton_le_iff_mem]
          exact Submodule.mem_inf.mpr ⟨hvB, fun l hl => by simp [hvP l hl]⟩
  obtain ⟨⟨V, hV1, hV2⟩, _⟩ := main n le_rfl
  refine ⟨V, hV1, ?_⟩
  rw [← hV2]
  have htop : InitialCoordSubmodule C n n = ⊤ := eq_top_iff.mpr fun x _ l hl => absurd l.isLt (by omega)
  rw [htop, inf_top_eq]

end Hzk
end G
end PadicSections
