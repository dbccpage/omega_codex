import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.PlaceOfReduction
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] (O : ValuationSubring k₁)
  (W : ValuationSubring F) {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
  (res : W →+* Fb)

def reductionPlaceOfPoint (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
      res ⟨_, h⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (u : ValuationSubring F) (hu : u < W) (hO : u.comap (algebraMap k₁ F) = O) :
    HPlace (IsLocalRing.ResidueField O) Fb :=
  ⟨reductionImageValuationRing W res hsurj hker u hu.le, fun c => by
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc0 : algebraMap k₁ F (c0 : k₁) ∈ u := by
      have : (c0 : k₁) ∈ u.comap (algebraMap k₁ F) := by rw [hO]; exact c0.2
      exact this
    have e := hcomp c0 c0.2 (hu.le hc0)
    rw [← e]
    exact (reductionImageValuationRing_mem W res hsurj hker u hu.le _).2 hc0,
   fun htop => by
    obtain ⟨a, haW, hau⟩ := SetLike.exists_of_lt hu
    have : res ⟨a, haW⟩ ∈ reductionImageValuationRing W res hsurj hker u hu.le := by
      rw [htop]; exact ValuationSubring.mem_top _
    exact hau ((reductionImageValuationRing_mem W res hsurj hker u hu.le _).1 this)⟩

theorem reduction_valuation_sub_lt_one_iff_hasValueAtPoint (hsurj : Function.Surjective res) (hker : ∀ a, res a = 0 ↔ W.valuation (a : F) < 1)
    (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
      res ⟨_, h⟩ = algebraMap _ Fb (IsLocalRing.residue O ⟨c, hc⟩))
    (u : ValuationSubring F) (hu : u < W) (hO : u.comap (algebraMap k₁ F) = O) (b : F) (c : O) :
    (∃ h : b ∈ W, (reductionPlaceOfPoint O W res hsurj hker hcomp u hu hO).1.valuation
      (res ⟨b, h⟩ - algebraMap _ Fb (IsLocalRing.residue O c)) < 1) ↔ hasValueAtPoint u b (c : k₁) := by
  have hcu : algebraMap k₁ F (c : k₁) ∈ u := by
    have : (c : k₁) ∈ u.comap (algebraMap k₁ F) := by rw [hO]; exact c.2
    exact this
  have hcW := hu.le hcu
  have e := hcomp c c.2 hcW
  rw [← e]
  have key : ∀ h : b ∈ W, res ⟨b, h⟩ - res ⟨_, hcW⟩ =
      res ⟨b - algebraMap k₁ F c, sub_mem h hcW⟩ := by
    intro h; rw [← map_sub]; rfl
  unfold hasValueAtPoint
  constructor
  · rintro ⟨h, hv⟩
    rw [key h] at hv
    exact (reductionImageValuationRing_lt W res hsurj hker u hu.le _).1 hv
  · intro hv
    have hsu : b - algebraMap k₁ F c ∈ u := (u.valuation_le_one_iff _).1 hv.le
    have hb : b ∈ W := by
      have := add_mem (hu.le hsu) hcW; simpa using this
    refine ⟨hb, ?_⟩
    rw [key hb]
    exact (reductionImageValuationRing_lt W res hsurj hker u hu.le ⟨_, sub_mem hb hcW⟩).2 hv

end

end G
end PadicSections
