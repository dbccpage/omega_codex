import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.ContinuationRootBounds
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.LocalParameterMatching
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFactorLogarithmicSeries
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem conjOf_inj : Function.Injective (conjOf (k := k)) := fun a b h => by
  rw [← ArtinGaloisProofs.g1true.conjOf_conjOf a, h, ArtinGaloisProofs.g1true.conjOf_conjOf]

theorem dim_conjugateDual (π : Form k) : (conjugateDualForm π).out.1.n = π.out.1.n := by
  by_cases h : ∃ g : NormalizedSphericalForm k, ∀ᶠ w in cofinite, ∀ m, 0 < m →
      ArtinGalois.Pair.cuspFormDatum g.1 w m = star (ArtinGalois.Pair.cuspFormDatum π.out.1 (conjOf w) m)
  · rw [conjugateDualForm, dif_pos h]
    have hg := h.choose_spec
    have hout : ArtinGalois.Pair.Near (Quotient.out (⟦h.choose⟧ : Form k)).1 h.choose.1 := Quotient.mk_out h.choose
    have e1 := ArtinGaloisProofs.sameFam.near_n _ _ (Quotient.out (⟦h.choose⟧ : Form k)).2.1 h.choose.2.1 hout
    rw [← e1]
    have : Infinite (RamanujanSelberg.Pl k) := ArtinGaloisProofs.e_e51.infinite_places₄ k
    have hπc : ∀ᶠ w in cofinite, ∃ a, RamanujanSelberg.Sat (conjOf w) π.out.1.φ a :=
      (conjOf_inj (k := k)).tendsto_cofinite.eventually π.out.2.1
    obtain ⟨w, hw, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (hg.and (h.choose.2.1.and hπc)).exists
    have e2 : ArtinGalois.Pair.sat h.choose.1.φ w = a := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ ha
    have e3 : ArtinGalois.Pair.sat π.out.1.φ (conjOf w) = b := ArtinGaloisProofs.WeakTransferDataEquality.sat_eq _ hb
    have eab : a = b.map (starRingEnd ℂ) := by
      refine ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero h.choose.1.cusp.ne ha) ?_ fun m hm => ?_
      · intro h0
        obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 h0
        have : x = 0 := by simpa using hx0
        exact ArtinGaloisProofs.WeakTransferDataEquality.sat_zero π.out.1.cusp.ne hb (this ▸ hx)
      · have := hw m hm
        simp only [ArtinGalois.Pair.cuspFormDatum, e3] at this
        rw [← e2]
        refine this.trans ?_
        rw [ArtinGalois.Pair.ps, ArtinGalois.Pair.ps, Multiset.map_map, Complex.star_def, map_multiset_sum,
          Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun x _ => ?_
        simp
    rw [← ha.1, ← hb.1, eab, Multiset.card_map]
  · rw [conjugateDualForm, dif_neg h]

theorem rank_conjugateDual (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) :
    (base T).rank (conjugateDualForm π) = (base T).rank π := dim_conjugateDual π

end ArtinGaloisProofs.LocalFactorLogarithmicSeries
