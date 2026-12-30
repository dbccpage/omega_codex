import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.RationalFieldAgreement
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparatingElement
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.TranscendentalShift
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.AutomorphismFixesRoot
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.SeparableRoot
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem places_eq_of_congruent_ringHom {k L A F AA : Type} [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Algebra k A] [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F]
    [Field AA] [Algebra F AA] (hB : IsBaseChangeFunctionField k L A F) (hAA : IsAlgClosed AA) (xi0 : L →+* A)
    (P P' : ValuationSubring F) (hA : ∀ a, algebraMap A F a ∈ P) (hA' : ∀ a, algebraMap A F a ∈ P')
    (hP : ∀ c : L, P.valuation (algebraMap L F c - algebraMap A F (xi0 c)) < 1)
    (hP' : ∀ c : L, P'.valuation (algebraMap L F c - algebraMap A F (xi0 c)) < 1) :
    ∀ f, f ∈ P ↔ f ∈ P' := by
  have : IsAlgClosed k := hB.1
  obtain ⟨x, hxT, hsep⟩ := exists_separating_transcendental₂ hB.2.1
  set ιF := algebraMap F AA
  set αA : A →+* AA := ιF.comp (algebraMap A F)
  set t : F := algebraMap L F x - algebraMap A F (xi0 x)
  set K0 : Subfield AA := Subfield.closure (Set.range αA ∪ {ιF t})
  set E2 := algebraicClosure K0 AA
  set N := separableClosure K0 E2
  have hGal : IsGalois K0 N := inferInstance
  set jN : N →+* AA := (algebraMap E2 AA).comp (algebraMap N E2)
  have hjK : ∀ c : K0, jN (algebraMap K0 N c) = (c : AA) := fun c => rfl
  obtain ⟨QQ, hQQ⟩ := exists_valuationSubring_comap_eq₆ ιF P
  obtain ⟨QQ', hQQ'⟩ := exists_valuationSubring_comap_eq₆ ιF P'
  set Q := QQ.comap jN
  set Q' := QQ'.comap jN
  have hαK : ∀ a, αA a ∈ K0 := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
  set αN : A →+* N := (algebraMap K0 N).comp (αA.codRestrict K0 hαK)
  have hjα : ∀ a, jN (αN a) = αA a := fun a => rfl
  have hAQ : ∀ a, αA a ∈ QQ := fun a => (map_mem_iff_of_comap_eq ιF hQQ _).2 (hA a)
  have hAQ' : ∀ a, αA a ∈ QQ' := fun a => (map_mem_iff_of_comap_eq ιF hQQ' _).2 (hA' a)
  have hT : ∀ p : A[X], p ≠ 0 → p.eval₂ αA (ιF t) ≠ 0 := fun p hp h => by
    have : p.eval₂ αA (ιF t) = ιF (p.eval₂ (algebraMap A F) t) := by
      rw [Polynomial.hom_eval₂]
    rw [this, map_eq_zero_iff _ ιF.injective] at h
    exact eval_sub_const_ne_zero_of_transcendental hB hxT (xi0 x) p hp h
  have htr : ∀ c : K0, algebraMap K0 N c ∈ Q ↔ algebraMap K0 N c ∈ Q' := fun c => by
    change jN (algebraMap K0 N c) ∈ QQ ↔ jN (algebraMap K0 N c) ∈ QQ'
    rw [hjK]
    exact mem_iff_mem_of_mem_closure_simple αA (ιF t) QQ QQ' hAQ hAQ' ((valuation_map_lt_one_iff_of_comap_eq₃ ιF hQQ t).2 (hP x))
      ((valuation_map_lt_one_iff_of_comap_eq₃ ιF hQQ' t).2 (hP' x)) hT c.2
  obtain ⟨σ, hσ⟩ := PadicSections.K.S3ValT.main K0 N hGal Q Q' htr
  have hsmall : ∀ (R : ValuationSubring AA) (P0 : ValuationSubring F), R.comap ιF = P0 →
      (∀ c : L, P0.valuation (algebraMap L F c - algebraMap A F (xi0 c)) < 1) →
      ∀ (c : L) (w : N), jN w = ιF (algebraMap L F c) →
        (R.comap jN).valuation (w - αN (xi0 c)) < 1 := fun R P0 hR hP0 c w hw => by
    rw [← valuation_map_lt_one_iff_of_comap_eq₃ jN rfl, map_sub, hw, hjα]
    change R.valuation (ιF (algebraMap L F c) - ιF (algebraMap A F (xi0 c))) < 1
    rw [← map_sub, valuation_map_lt_one_iff_of_comap_eq₃ ιF hR]
    exact hP0 c
  set K := IntermediateField.adjoin k ({x} : Set L)
  have hxK : ∀ c : K, ιF (algebraMap L F (c : L)) ∈ K0 := by
    let S : Subfield L := K0.comap (ιF.comp (algebraMap L F))
    have hk : ∀ c : k, algebraMap k L c ∈ S := fun c => by
      show ιF (algebraMap L F (algebraMap k L c)) ∈ K0
      rw [← hB.2.2.2.2.1 c]
      exact hαK _
    let SI : IntermediateField k L := S.toIntermediateField hk
    have hle : K ≤ SI := by
      rw [IntermediateField.adjoin_simple_le_iff]
      show ιF (algebraMap L F x) ∈ K0
      have : ιF (algebraMap L F x) = ιF t + αA (xi0 x) := by simp [t, αA, ιF]
      rw [this]
      exact K0.add_mem (Subfield.subset_closure (Or.inr rfl)) (hαK _)
    intro c
    exact hle c.2
  set h : L →+* AA := ιF.comp (algebraMap L F)
  set g0 : K →+* K0 := (h.comp K.val.toRingHom).codRestrict K0 (fun c => hxK c)
  have hg0 : (algebraMap K0 AA).comp g0 = h.comp K.val.toRingHom := rfl
  have hjK' : jN.comp (algebraMap K0 N) = algebraMap K0 AA := RingHom.ext hjK
  have hjev : ∀ (q : K[X]) (z : L) (w : N), jN w = h z →
      jN (((q.map g0).map (algebraMap K0 N)).eval w) = h (Polynomial.aeval z q) := by
    intro q z w hw
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hjK', hw, Polynomial.eval₂_map, hg0,
      Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hfixL : ∀ c : L, ∃ w : N, jN w = h c ∧ σ w = w := by
    intro c
    set mp := minpoly K c
    have hmsep : mp.Separable := Algebra.IsSeparable.isSeparable K c
    set pK := mp.map g0
    have hpK : pK.Separable := hmsep.map
    have haev : Polynomial.aeval (h c) pK = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg0, ← Polynomial.hom_eval₂]
      have : mp.eval₂ K.val.toRingHom c = 0 := minpoly.aeval K c
      rw [this, map_zero]
    obtain ⟨w, hw⟩ := root_separable_mem_separableClosure K0 pK hpK haev
    have hw' : jN w = h c := hw
    refine ⟨w, hw', ?_⟩
    set p := pK.map (algebraMap K0 N)
    have hr : p.eval w = 0 := by
      apply jN.injective
      rw [map_zero, hjev mp c w hw', minpoly.aeval, map_zero]
    set z : L := Polynomial.aeval c (Polynomial.derivative mp)
    have hz : z ≠ 0 := hmsep.aeval_derivative_ne_zero (minpoly.aeval K c)
    have hjd : jN (p.derivative.eval w) = h z := by
      rw [show p.derivative = ((Polynomial.derivative mp).map g0).map (algebraMap K0 N) by
        simp [p, pK, Polynomial.derivative_map]]
      exact hjev _ c w hw'
    refine apply_simple_root_eq_of_places Q Q' σ.toRingEquiv hσ αN (fun a => σ.commutes _) (fun a => hAQ a)
      (fun a => hAQ' a) p (fun i => ?_) (fun i => ?_) hr (hsmall QQ P hQQ hP c w hw')
      (hsmall QQ' P' hQQ' hP' c w hw') ((map_ne_zero xi0).2 hz)
      (hsmall QQ' P' hQQ' hP' z _ hjd)
    · rw [Polynomial.coeff_map]; exact σ.commutes _
    · rw [Polynomial.coeff_map]
      change jN (algebraMap K0 N (pK.coeff i)) ∈ QQ'
      rw [hjK, Polynomial.coeff_map]
      change h (mp.coeff i : L) ∈ QQ'
      exact (map_mem_iff_of_comap_eq ιF hQQ' _).2 (mem_of_valuation_sub_const_lt_one P' (algebraMap A F) hA' (hP' _))
  let FixN : Subfield N := (σ.toRingEquiv.toRingHom).eqLocusField (RingHom.id N)
  let Fx : Subfield F := (FixN.map jN).comap ιF
  have hFxA : ∀ a, algebraMap A F a ∈ Fx := fun a => ⟨αN a, σ.commutes _, rfl⟩
  let FxI : IntermediateField A F := Fx.toIntermediateField hFxA
  have hle : IntermediateField.adjoin A (Set.range (algebraMap L F)) ≤ FxI := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    obtain ⟨w, hw, hσw⟩ := hfixL c
    exact ⟨w, hσw, hw⟩
  rw [hB.2.2.2.2.2.2] at hle
  intro f
  obtain ⟨w, hσw, hw⟩ := hle (IntermediateField.mem_top (x := f))
  rw [← map_mem_iff_of_comap_eq ιF hQQ, ← map_mem_iff_of_comap_eq ιF hQQ', ← hw]
  change w ∈ Q ↔ w ∈ Q'
  rw [← hσ w]
  rw [show σ w = w from hσw]

end G
end PadicSections
