import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.ResidueImagePlace
import Gln.AnabelianGeometry.Foundations.Valuations.GaussPoints.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k₁ F : Type} [Field k₁] [Field F] [Algebra k₁ F] (O : ValuationSubring k₁)
  (W : ValuationSubring F) [Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W)]
  (hcomp : ∀ (c : k₁) (hc : c ∈ O) (h : algebraMap k₁ F c ∈ W),
    IsLocalRing.residue W ⟨_, h⟩ = algebraMap _ (IsLocalRing.ResidueField W) (IsLocalRing.residue O ⟨c, hc⟩))

def residueFieldPlaceOfPoint (u : ValuationSubring F) (hu : u < W)
    (hO : u.comap (algebraMap k₁ F) = O) :
    HPlace (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField W) :=
  ⟨residueImageValuationRing W u hu.le, fun c => by
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    have hc0 : algebraMap k₁ F (c0 : k₁) ∈ u := by
      have : (c0 : k₁) ∈ u.comap (algebraMap k₁ F) := by rw [hO]; exact c0.2
      exact this
    rw [← hcomp c0 c0.2 (hu.le hc0)]
    exact (residueImageValuationRing_mem W u hu.le _).2 hc0,
   residueImageValuationRing_ne_top W u hu⟩

theorem residueFieldPlaceOfPoint_valuation_sub_lt_one (u : ValuationSubring F) (hu : u < W)
    (hO : u.comap (algebraMap k₁ F) = O) (b : F) (c : k₁) (hc : c ∈ O) (hb : hasValueAtPoint u b c) :
    ∃ h : b ∈ W, (residueFieldPlaceOfPoint O W hcomp u hu hO).1.valuation
      (IsLocalRing.residue W ⟨b, h⟩ - algebraMap _ (IsLocalRing.ResidueField W)
        (IsLocalRing.residue O ⟨c, hc⟩)) < 1 := by
  obtain ⟨ha, hv⟩ := residueImageValuationRing_valuation_residue_lt_one W u hu.le _ hb
  have hcu : algebraMap k₁ F c ∈ u := by
    have : c ∈ u.comap (algebraMap k₁ F) := by rw [hO]; exact hc
    exact this
  have hcW : algebraMap k₁ F c ∈ W := hu.le hcu
  have hbW : b ∈ W := by
    have e : b = (b - algebraMap k₁ F c) + algebraMap k₁ F c := by ring
    rw [e]; exact add_mem ha hcW
  refine ⟨hbW, ?_⟩
  rw [← hcomp c hc hcW, ← map_sub]
  have e : (⟨b, hbW⟩ - ⟨_, hcW⟩ : W) = ⟨b - algebraMap k₁ F c, ha⟩ := Subtype.ext rfl
  rw [e]; exact hv

theorem mem_of_residueFieldPlace_valuation_lt_one (u : ValuationSubring F) (hu : u < W)
    (hO : u.comap (algebraMap k₁ F) = O) (b : F) (c : O)
    (hb : ∃ h : b ∈ W, (residueFieldPlaceOfPoint O W hcomp u hu hO).1.valuation
      (IsLocalRing.residue W ⟨b, h⟩ - algebraMap _ (IsLocalRing.ResidueField W)
        (IsLocalRing.residue O c)) < 1) : b ∈ u := by
  obtain ⟨h, hv⟩ := hb
  set V := residueFieldPlaceOfPoint O W hcomp u hu hO
  have h1 : IsLocalRing.residue W ⟨b, h⟩ - algebraMap _ (IsLocalRing.ResidueField W)
      (IsLocalRing.residue O c) ∈ V.1 := (V.1.valuation_le_one_iff _).1 hv.le
  have h2 := V.2.1 (IsLocalRing.residue O c)
  have h3 : IsLocalRing.residue W ⟨b, h⟩ ∈ V.1 := by
    have := add_mem h1 h2; simpa using this
  exact (residueImageValuationRing_mem W u hu.le _).1 h3

theorem residueFieldPlaceOfPoint_injective (u u' : ValuationSubring F) (hu : u < W) (hu' : u' < W)
    (hO : u.comap (algebraMap k₁ F) = O) (hO' : u'.comap (algebraMap k₁ F) = O)
    (he : residueFieldPlaceOfPoint O W hcomp u hu hO = residueFieldPlaceOfPoint O W hcomp u' hu' hO') :
    u = u' := by
  have hv : residueImageValuationRing W u hu.le = residueImageValuationRing W u' hu'.le :=
    congrArg Subtype.val he
  ext a
  constructor
  · intro ha
    have hm := (residueImageValuationRing_mem W u hu.le ⟨a, hu.le ha⟩).2 ha
    rw [hv] at hm; exact (residueImageValuationRing_mem W u' hu'.le _).1 hm
  · intro ha
    have hm := (residueImageValuationRing_mem W u' hu'.le ⟨a, hu'.le ha⟩).2 ha
    rw [← hv] at hm; exact (residueImageValuationRing_mem W u hu.le _).1 hm

end

end G
end PadicSections
