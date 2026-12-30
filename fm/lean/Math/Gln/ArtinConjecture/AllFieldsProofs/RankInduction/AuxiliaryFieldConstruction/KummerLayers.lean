import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AuxiliaryFieldConstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.Fields
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KummerTowerLayer.SingleInteger
noncomputable section
namespace ArtinAllFieldsProofs.AuxiliaryFieldChoice
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def HasKummerInertiaWitness (L : PField p) (x : PadicHodge.Fl p) : Prop :=
  ∃ s ∈ L.fixingSubgroup, HasDeg s 0 ∧ PadicHodge.σF s x = x ∧ ¬ (p : ℤ_[p]) ^ 2 ∣ epsL s - 1

theorem layer (𝒦 L : PField p) (x : PadicHodge.Fl p) (hT : IsGaloisTower₂ 𝒦 L) (hL : Plain L) (hW : HasKummerInertiaWitness L x)
    (hx : ∃ π ∈ L, ((PreTilt.untilt x : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (π : ℂ_[p]))
    (S : Finset (PadicAlgCl p)) (hS : ∀ a ∈ S, a ∈ L ∧ ‖a‖ ≤ 1) (N₀ : ℕ) :
    ∃ L' : PField p, IsGaloisTower₂ L L' ∧ Plain L' ∧ HasKummerInertiaWitness L' x ∧
      ∀ a ∈ S, ∃ N ≥ N₀, ∃ w ∈ L', w ^ p ^ N = (p : PadicAlgCl p) * w + a := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty => exact ⟨L, Relation.ReflTransGen.refl, hL, hW, fun a ha => by simp at ha⟩
  | insert a S haS ih =>
    obtain ⟨L₁, hT₁, hL₁, hW₁, hroots₁⟩ :=
      ih L hT hL hW hx (fun b hb => hS b (Finset.mem_insert_of_mem hb))
    have hle₁ := ArtinAllFieldsProofs.CyclotomicCharacterModPSquared.le_of_tower₁₅ hT₁
    obtain ⟨haL, ha1⟩ := hS a (Finset.mem_insert_self a S)
    obtain ⟨π, hπ, hπx⟩ := hx
    obtain ⟨L₂, hT₂, hL₂, hW₂, N, hN, w, hw, hwe⟩ :=
      ArtinAllFieldsProofs.CyclotomicCharacterModPSquared.step L₁ x hL₁ hW₁ ⟨π, hle₁ hπ, hπx⟩ a (hle₁ haL) ha1 N₀
    refine ⟨L₂, hT₁.trans hT₂, hL₂, hW₂, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨N, hN, w, hw, hwe⟩
    · obtain ⟨N', hN', w', hw', hwe'⟩ := hroots₁ b hb
      exact ⟨N', hN', w', ArtinAllFieldsProofs.CyclotomicCharacterModPSquared.le_of_tower₁₅ hT₂ hw', hwe'⟩

end ArtinAllFieldsProofs.AuxiliaryFieldChoice
