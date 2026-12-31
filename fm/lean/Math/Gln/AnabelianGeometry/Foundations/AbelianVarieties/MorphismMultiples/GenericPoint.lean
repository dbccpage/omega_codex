import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MorphismMultiples.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.ConjugateGenericPoints
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.RelativeTranscendenceDegree

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties
namespace GenericPoint₂

theorem trdeg_adjoin_fl_le {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p g : ℕ} {T₀ : ThetaVarietyData k Ω}
    (hT₀ : T₀.IsThetaVariety p k g) (L : IntermediateField k Ω) (hL : Algebra.trdeg k L < Cardinal.aleph0)
    (X : T₀.M) :
    Algebra.trdeg L (IntermediateField.adjoin L (T₀.fl X : Set Ω)) ≤ g := by
  have h1 := PadicSections.G.RelativeTranscendenceDegree.trdeg_rel L (T₀.fl X)
  have h2 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le L (T₀.fl X)
  have h3 : Algebra.trdeg k L + Algebra.trdeg L (IntermediateField.adjoin L (T₀.fl X : Set Ω)) ≤
      Algebra.trdeg k L + (g : Cardinal) := by
    rw [← h1]; exact h2.trans (add_le_add le_rfl (hT₀.o5b X))
  rw [add_comm (Algebra.trdeg k L), add_comm (Algebra.trdeg k L)] at h3
  exact (Cardinal.add_le_add_iff_of_lt_aleph0 hL).1 h3

theorem fstOfGenericIsGeneric_of (hNoc : Noc) (hNod : Nod) : Lemmas₃.FstOfGenericIsGeneric := by
  intro p k Ω _ _ _ hp hU g T₀ hT₀ r T hT ι pr hPw A a₀ hA hG
  have hL : IsAlgClosedFiniteTrdeg (k0 k k Ω) := PadicSections.G.Mv.Lemmas₃.cl0_holds p k Ω hU
  obtain ⟨y, hy⟩ := hT₀.o6c _ hL
  obtain ⟨-, hred⟩ := hT.o6d _ hL A hG
  obtain ⟨s, hs, hsY, -⟩ := hred (Quotient.out (ι 0 (ZarhinThetaJacobians.cl T₀ y)))
  have e0 : ZarhinThetaJacobians.cl T (T.red s A) = ZarhinThetaJacobians.cl T (Quotient.out (ι 0 (ZarhinThetaJacobians.cl T₀ y))) :=
    (QuotientAddGroup.eq_iff_sub_mem).2 hsY
  have e1 : ZarhinThetaJacobians.cl T (T.red s A) = ι 0 (ZarhinThetaJacobians.cl T₀ y) := by
    rw [e0]; exact Quotient.out_eq _
  have hH := ((hPw.1 0).2.1 A a₀ hA).2 s hs
  rw [e1, hPw.2.1 0 0, if_pos rfl] at hH
  have hLc : ZarhinThetaJacobians.cl T₀ y ∈ Lc k T₀ a₀ := ⟨s, hs, hH⟩
  obtain ⟨-, hor⟩ := hNoc p k k Ω hp hU g T₀ hT₀ a₀ y hLc
  rcases hor with heq | hlt
  · obtain ⟨σ, hσ, hσy⟩ := hNod p k k Ω hp hU g T₀ hT₀ a₀ y heq
    have hneg : y - σ • a₀ ∈ T₀.Λ := by
      have := T₀.Λ.neg_mem hσy; rwa [neg_sub] at this
    have f1 : T₀.fl (σ • a₀) ≤ T₀.fl y := by
      have := hT₀.o5d y (y - σ • a₀)
      rwa [sub_sub_cancel, hT₀.o5c _ hneg, sup_bot_eq] at this
    have f2 : T₀.fl y ≤ T₀.fl (σ • a₀) := by
      have := hT₀.o5d (σ • a₀) (σ • a₀ - y)
      rwa [sub_sub_cancel, hT₀.o5c _ hσy, sup_bot_eq] at this
    have hfl : T₀.fl (σ • a₀) = T₀.fl y := le_antisymm f1 f2
    have hGs : T₀.Gen g (k0 k k Ω) (σ • a₀) := by
      unfold ThetaVarietyData.Gen; rw [hfl]; exact hy
    exact (PadicSections.G.ThetaVarieties.ThetaProductGaloisAction.gen_smul T₀ g (k0 k k Ω) hL.2 σ hσ a₀ ((hT₀.o4 σ).2.1 a₀)).1 hGs
  · exfalso
    have hb := trdeg_adjoin_fl_le hT₀ (k0 k k Ω) hL.2 a₀
    unfold ThetaVarietyData.Gen at hy
    rw [hy] at hlt
    exact absurd (hlt.trans_le hb) (lt_irrefl _)

end GenericPoint₂
end PadicSections.G.Mv
