import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.IntersectionStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace LevelInvolutionRestriction

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem mem_sab_empty_iff_mem_ker (𝒯 : T2 K k) {X : Type} [Field X] [Algebra k X] (ρ : 𝒯.Pg →* RingAut X) (g : 𝒯.Pg) :
    g ∈ Sab 𝒯.d ρ ∅ ↔ g ∈ 𝒯.d.ker := by
  simp [Sab]

theorem apply_eq_of_mem_fx (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (M : Subgroup 𝒯.Pg) (hM : M ≤ 𝒯.d.ker) (g : 𝒯.Pg) (hg : g ∈ M) (x : 𝒯.T) (hx : x ∈ fx k 𝒯.ρ M) :
    𝒯.ρ g x = x := by
  let S : Subfield 𝒯.T := RingHom.eqLocusField (𝒯.ρ g).toRingHom (RingHom.id 𝒯.T)
  let S' : IntermediateField k 𝒯.T := S.toIntermediateField (fun c => by
    change 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T c
    rw [hT1, show 𝒯.d g = 1 from hM hg]; rfl)
  have hle : fx k 𝒯.ρ M ≤ S' := IntermediateField.adjoin_le_iff.2 (fun y hy => hy g hg)
  exact hle hx

def resω {T : Type} [Field T] [Algebra k T] (Z F : IntermediateField k T) (ω : Z ≃ₐ[k] Z)
    (hf : ∀ z : Z, (z : T) ∈ F → ((ω z : Z) : T) ∈ F)
    (hb : ∀ z : Z, (z : T) ∈ F → ((ω.symm z : Z) : T) ∈ F) : ↥(Z ⊓ F) ≃ₐ[k] ↥(Z ⊓ F) where
  toFun z := ⟨ω ⟨z, (IntermediateField.mem_inf.1 z.2).1⟩,
    IntermediateField.mem_inf.2 ⟨(ω _).2, hf _ (IntermediateField.mem_inf.1 z.2).2⟩⟩
  invFun z := ⟨ω.symm ⟨z, (IntermediateField.mem_inf.1 z.2).1⟩,
    IntermediateField.mem_inf.2 ⟨(ω.symm _).2, hb _ (IntermediateField.mem_inf.1 z.2).2⟩⟩
  left_inv z := by
    apply Subtype.ext
    simp
  right_inv z := by
    apply Subtype.ext
    simp
  map_mul' x y := by
    apply Subtype.ext
    have : (⟨(x * y : ↥(Z ⊓ F)), (IntermediateField.mem_inf.1 (x * y).2).1⟩ : Z) =
        ⟨x, (IntermediateField.mem_inf.1 x.2).1⟩ * ⟨y, (IntermediateField.mem_inf.1 y.2).1⟩ := rfl
    simp only [this, map_mul]
    rfl
  map_add' x y := by
    apply Subtype.ext
    have : (⟨(x + y : ↥(Z ⊓ F)), (IntermediateField.mem_inf.1 (x + y).2).1⟩ : Z) =
        ⟨x, (IntermediateField.mem_inf.1 x.2).1⟩ + ⟨y, (IntermediateField.mem_inf.1 y.2).1⟩ := rfl
    simp only [this, map_add]
    rfl
  commutes' c := by
    apply Subtype.ext
    have : (⟨((algebraMap k ↥(Z ⊓ F) c : ↥(Z ⊓ F)) : T), (IntermediateField.mem_inf.1 (algebraMap k ↥(Z ⊓ F) c).2).1⟩ : Z) =
        algebraMap k Z c := rfl
    simp only [this, AlgEquiv.commutes]
    rfl

theorem resω_coe {T : Type} [Field T] [Algebra k T] (Z F : IntermediateField k T) (ω : Z ≃ₐ[k] Z) hf hb
    (z : ↥(Z ⊓ F)) : ((resω Z F ω hf hb z : ↥(Z ⊓ F)) : T) = ((ω ⟨z, (inf_le_left : Z ⊓ F ≤ Z) z.2⟩ : Z) : T) := rfl

end LevelInvolutionRestriction

end PadicSections.G.Mv

