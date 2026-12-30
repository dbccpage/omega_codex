import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.FaithfulAction
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FreeProL.Density
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.SeparatingCharacters

namespace PadicSections
namespace G

def openKerCharacters (l : ℕ) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : Subgroup (H →* Multiplicative (ZMod l)) where
  carrier := {f | IsOpen ((f.ker : Subgroup H) : Set H)}
  one_mem' := by simp [MonoidHom.ker_one]
  mul_mem' := by
    intro a b ha hb
    change IsOpen ((a.ker : Subgroup H) : Set H) at ha
    change IsOpen ((b.ker : Subgroup H) : Set H) at hb
    change IsOpen (((a * b).ker : Subgroup H) : Set H)
    have hab : IsOpen (((a.ker ⊓ b.ker : Subgroup H)) : Set H) := by
      rw [Subgroup.coe_inf]; exact ha.inter hb
    refine Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) ?_ hab
    intro y hy
    simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hy
    simp [MonoidHom.mem_ker, hy.1, hy.2]
  inv_mem' := by
    intro a ha
    have : ((a⁻¹).ker : Subgroup H) = a.ker := by
      ext y; simp [MonoidHom.mem_ker]
    change IsOpen ((a.ker : Subgroup H) : Set H) at ha
    change IsOpen (((a⁻¹).ker : Subgroup H) : Set H)
    rw [this]; exact ha

theorem cgTopGen_holds (l : ℕ) : PadicSections.G.DenseGenerationOfCharacterCount l := by
  intro G _ _ _ _ _ d hl hP hd
  set T := (⊤ : Subgroup G)
  set V := openKerCharacters l T
  have hV : Nat.card V = l ^ d := by
    rw [← hd]; exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Iff.rfl))
  obtain ⟨x, hx⟩ := cgTopGenAlg_sep hl d V hV
    (fun t => (MonoidHom.eval t).comp V.subtype) (by
      intro w hw
      apply Subtype.ext
      ext t
      simpa using hw t)
  refine ⟨fun i => (x i).1, ?_⟩
  refine cgA1Dense_holds l G d hl hP _ ?_
  intro χ₁ χ₂ h
  have hm : χ₁.1 * χ₂.1⁻¹ ∈ V := V.mul_mem χ₁.2 (V.inv_mem χ₂.2)
  have := hx ⟨_, hm⟩ (fun i => by
    have hi : (χ₁.1 : T →* Multiplicative (ZMod l)) (x i) = χ₂.1 (x i) := h i
    change (χ₁.1 * χ₂.1⁻¹ : T →* Multiplicative (ZMod l)) (x i) = 1
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, hi, mul_inv_cancel])
  have h2 : χ₁.1 * χ₂.1⁻¹ = 1 := congrArg Subtype.val this
  exact Subtype.ext (mul_inv_eq_one.mp h2)

end G
end PadicSections
