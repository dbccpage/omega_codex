import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.RestrictionToIntersection
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.GenusComparison

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace PicardLevelTransport

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem exists_ω₂ (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (Z : IntermediateField k 𝒯.T)
    (hkeep : ∀ g ∈ 𝒯.d.ker, ∀ z : Z, ∃ z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z) (ω : Z ≃ₐ[k] Z)
    (hω : ∀ g ∈ 𝒯.d.ker, ∀ z z₁ : Z, (z₁ : 𝒯.T) = 𝒯.ρ g z → ((ω z₁ : Z) : 𝒯.T) = 𝒯.ρ g (ω z : Z)) :
    ∃ ω₂ : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≃ₐ[k] ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ∀ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ((ω₂ z : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))) : 𝒯.T) =
      ((ω ⟨z, (inf_le_left : Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅) ≤ Z) z.2⟩ : Z) : 𝒯.T) := by
  have hF : ∀ x ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)), ∀ g ∈ 𝒯.d.ker, 𝒯.ρ g x = x := fun x hx g hg =>
    LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 _ (fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg) g
      ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).2 hg) x hx
  have hFin : ∀ x : 𝒯.T, (∀ g ∈ 𝒯.d.ker, 𝒯.ρ g x = x) → x ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := fun x hx =>
    IntermediateField.subset_adjoin k _ (fun g hg => hx g ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg))
  have hf : ∀ z : Z, (z : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) → ((ω z : Z) : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    intro z hz
    refine hFin _ (fun g hg => ?_)
    exact (hω g hg z z (hF _ hz g hg).symm).symm
  have hb : ∀ z : Z, (z : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) → ((ω.symm z : Z) : 𝒯.T) ∈ (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := by
    intro z hz
    refine hFin _ (fun g hg => ?_)
    obtain ⟨w₁, hw₁⟩ := hkeep g hg (ω.symm z)
    have h1 := hω g hg (ω.symm z) w₁ hw₁
    rw [AlgEquiv.apply_symm_apply, hF _ hz g hg] at h1
    have h2 : w₁ = ω.symm z := by
      apply ω.injective; rw [AlgEquiv.apply_symm_apply]; exact Subtype.ext h1
    rw [← hw₁, h2]
  exact ⟨LevelInvolutionRestriction.resω Z (fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ω hf hb, fun z => rfl⟩

theorem sab_empty_rho_eq_sab_empty (𝒯 : T2 K k) : Sab 𝒯.d 𝒯.ρ ∅ = Sab 𝒯.d 𝒯.ρ' ∅ := by
  ext g
  rw [LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker, LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker]

def picTransport (𝒯 : T2 K k) {M M' : Subgroup 𝒯.Pg} (h : M = M') :
    B.Pic k (fx k 𝒯.ρ M) →+ B.Pic k (fx k 𝒯.ρ M') := by
  subst h; exact AddMonoidHom.id _

theorem exists_isDivOf_and_picTransport_mk_eq (𝒯 : T2 K k) {M M' : Subgroup 𝒯.Pg} (h : M' = M) (f : fx k 𝒯.ρ M)
    (D : B.HDiv k (fx k 𝒯.ρ M)) (c : ℕ) (hd : B.IsDivOf k (fx k 𝒯.ρ M) f (c • D)) :
    ∃ (f' : fx k 𝒯.ρ M') (D' : B.HDiv k (fx k 𝒯.ρ M')), (f' : 𝒯.T) = f ∧
      B.IsDivOf k (fx k 𝒯.ρ M') f' (c • D') ∧ picTransport 𝒯 h (QuotientAddGroup.mk D') = QuotientAddGroup.mk D := by
  subst h
  exact ⟨f, D, rfl, hd, rfl⟩

end PicardLevelTransport

end PadicSections.G.Mv
