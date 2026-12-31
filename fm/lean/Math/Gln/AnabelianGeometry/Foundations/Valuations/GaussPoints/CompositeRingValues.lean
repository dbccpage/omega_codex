import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.CompositeRing
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ClassBound
import Gln.AnabelianGeometry.Foundations.Curves.ReductionConnectedness.Main
import Gln.AnabelianGeometry.Foundations.Valuations.ReductionData.Main

noncomputable section

namespace PadicSections
namespace G

open B

section Tr

variable {k₁ F Fb : Type} [Field k₁] [Field F] [Algebra k₁ F] [Field Fb]
  (O : ValuationSubring k₁) [Algebra (IsLocalRing.ResidueField O) Fb]
  (W : ValuationSubring F) (res : W →+* Fb) (hker : ∀ a : W, res a = 0 ↔ W.valuation (a : F) < 1)
  (hWO : W.comap (algebraMap k₁ F) = O)
  (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
    res ⟨_, h⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))

include hWO hcomp in
theorem reductionPreimageValuationRing_comap (x : HPlace (IsLocalRing.ResidueField O) Fb) :
    (reductionPreimageValuationRing W res hker x.1).comap (algebraMap k₁ F) = O := by
  ext c
  rw [ValuationSubring.mem_comap, reductionPreimageValuationRing_mem]
  constructor
  · rintro ⟨h, _⟩
    rw [← hWO, ValuationSubring.mem_comap]; exact h
  · intro hc
    have h : algebraMap k₁ F c ∈ W := by rw [← ValuationSubring.mem_comap, hWO]; exact hc
    exact ⟨h, by rw [hcomp c hc h]; exact x.2.1 _⟩

include hWO hcomp in
theorem hasValueAtPoint_reductionPreimage_iff (x : HPlace (IsLocalRing.ResidueField O) Fb) (b : F) (c : O) :
    hasValueAtPoint (reductionPreimageValuationRing W res hker x.1) b (c : k₁) ↔
      ∃ h : b ∈ W, x.1.valuation (res ⟨b, h⟩ - algebraMap _ Fb (IsLocalRing.residue O c)) < 1 := by
  have hcW : algebraMap k₁ F c ∈ W := by rw [← ValuationSubring.mem_comap, hWO]; exact c.2
  have hc' : res ⟨_, hcW⟩ = algebraMap _ Fb (IsLocalRing.residue O c) := hcomp (c : k₁) c.2 hcW
  have heq : ∀ hb : b ∈ W, res ⟨b - algebraMap k₁ F c, W.sub_mem hb hcW⟩ =
      res ⟨b, hb⟩ - algebraMap _ Fb (IsLocalRing.residue O c) := fun hb => by
    rw [← hc', ← map_sub]; rfl
  unfold hasValueAtPoint
  constructor
  · intro h
    have hdu := ((reductionPreimageValuationRing W res hker x.1).valuation_le_one_iff _).1 h.le
    obtain ⟨hd, _⟩ := (reductionPreimageValuationRing_mem W res hker x.1 _).1 hdu
    have hb : b ∈ W := by
      have := add_mem hd hcW
      rwa [sub_add_cancel] at this
    refine ⟨hb, ?_⟩
    rw [← heq hb]
    exact (reductionPreimageValuationRing_valuation_lt_one_iff W res hker x.1 _ (W.sub_mem hb hcW)).1 h
  · rintro ⟨hb, h⟩
    rw [reductionPreimageValuationRing_valuation_lt_one_iff W res hker x.1 _ (W.sub_mem hb hcW), heq hb]
    exact h

end Tr

end G
end PadicSections
