import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.BoundedConductorFiniteness
set_option autoImplicit false
open LocalCorrespondence (WD)
noncomputable section
namespace ArtinGaloisProofs.BoundedConductorFiniteness₂

def weilDeligneGLHom {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) : x.W →* GL (Fin n) ℂ := V.ρ.toHomUnits

theorem weilDeligneGLHom_val {x : LocalCorrespondence.LF} {n : ℕ} (V : WD x n) (w : x.W) : (weilDeligneGLHom V w).val = V.ρ w := rfl

theorem open_abel (hJ : ArtinGalois.WeilRepBoundedConductorFiniteness.Jordan) (n : ℕ) : ∃ J : ℕ, ∀ (x : LocalCorrespondence.LF) (V : WD x n), (Set.range V.ρ).Finite →
    ∃ H : Subgroup x.W, IsOpen (H : Set x.W) ∧ 0 < H.index ∧ H.index ≤ J ∧
      ∀ a ∈ H, ∀ b ∈ H, V.ρ a * V.ρ b = V.ρ b * V.ρ a := by
  obtain ⟨J, hJ⟩ := hJ n
  refine ⟨J, fun x V hfin => ?_⟩
  have hG : Finite (weilDeligneGLHom V).range := by
    have : Set.Finite (Set.range (weilDeligneGLHom V)) := by
      have h2 : Set.range (weilDeligneGLHom V) ⊆ (fun M => (M : Matrix (Fin n) (Fin n) ℂ)) ⁻¹' Set.range V.ρ := by
        rintro _ ⟨w, rfl⟩; exact ⟨w, rfl⟩
      exact Set.Finite.subset (Set.Finite.preimage (fun a _ b _ h => Units.ext h) hfin) h2
    exact this.to_subtype
  obtain ⟨A, hAG, hAc, hAi⟩ := hJ (weilDeligneGLHom V).range hG
  refine ⟨A.comap (weilDeligneGLHom V), ?_, ?_, ?_, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := (weilDeligneGLHom V).ker) ?_ ?_
    · intro w hw
      simp only [Subgroup.mem_comap, MonoidHom.mem_ker.mp hw]
      exact A.one_mem
    · have : ((weilDeligneGLHom V).ker : Set x.W) = {w | V.ρ w = 1} := by
        ext w; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
        constructor
        · intro h; rw [← weilDeligneGLHom_val, h]; rfl
        · intro h; exact Units.ext h
      rw [this]; exact V.smooth
  · rw [Subgroup.index_comap]
    exact Nat.pos_of_ne_zero (show (A.subgroupOf (weilDeligneGLHom V).range).index ≠ 0 from Subgroup.index_ne_zero_of_finite)
  · rw [Subgroup.index_comap]; exact hAi
  · intro a ha b hb
    have h := congrArg Units.val (hAc _ ha _ hb)
    rw [Units.val_mul, Units.val_mul] at h
    exact h

end ArtinGaloisProofs.BoundedConductorFiniteness₂
