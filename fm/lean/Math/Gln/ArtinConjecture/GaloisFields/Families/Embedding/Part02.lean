import Gln.ArtinConjecture.GaloisFields.Families.HidaControl.QuotientFibres
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.FittingIdempotent.LimitIsomorphism
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Main
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.MatrixComplexes.GluingPart02
import Gln.ArtinConjecture.GaloisFields.Families.LimitComparison.Gluing
set_option autoImplicit false
open CategoryTheory Matrix NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EmbeddingPart02
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem finite_P {B : Base} (D : Datum B) : Finite {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} := by
  have := ArtinGaloisProofs.RationalComparisonGluing.finite_iota D 0
  exact Finite.of_injective (Sum.inl : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} → InvertibleOperatorIndex D 0) Sum.inl_injective

set_option maxHeartbeats 1600000 in
theorem twistedCohomologyEmbedding_of_finiteCochainModel (hL : NebentypusDataPinned) (hQ : LatticeQuotientFibrePinned) (hN : UpNilpotentOnCochains) (hM : FiniteCochainModel) : TwistedCohomologyEmbedding := by
  unfold TwistedCohomologyEmbedding
  intro h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hr hEv hn1 hun I hI hfin hcpl
  obtain ⟨W, ε, εA, cc, U, Uw, hD, hP⟩ := hL h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hr hEv hn1 hun I hI hfin hcpl
  have hQm := hQ h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hr hEv hn1 hun I hI hfin hcpl W ε εA cc U Uw hD hP
  obtain ⟨πU, hπU, hMatch⟩ := hN h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hr hEv hn1 hun I hI hfin hcpl W ε εA cc U Uw
    hD hQm
  obtain ⟨rkZ, dZ, hdd, uZ, tZ, huZ, htZ, hbd, hcomm, hG, E, hE, hT⟩ :=
    hM h1 h2 h3 h4 B D c W0 C hOK hSp χ f0 hδ hr hEv hn1 hun I hI hfin hcpl W ε εA cc U Uw hD πU hπU
  have hfinP := finite_P D
  let nZ0 : Empty → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) f0.range := fun e => e.elim
  have hnZ0 : ∀ k, IsCM dZ dZ (nZ0 k) := fun k => k.elim
  have hmod : ∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk 0 i)) (f0.range ⧸ I m))
      (hF : IsCM (fun i => (rangeDifferential C f0 i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
      (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
        LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
          ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ0 k).map (Ideal.Quotient.mk (I m))) i)) ∧
      ∀ t, MatrixFamiliesHomotopic (fun i => (rangeDifferential C f0 i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
        (fun i => F i * (rangeHeckeOperator C f0 t i).map (Ideal.Quotient.mk (I m)))
        (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i) := by
    intro m
    let _ : Algebra c.O (f0.range ⧸ I m) :=
      ((Ideal.Quotient.mk (I m)).comp (f0.rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c 0)))).toAlgebra
    have hO : IsQuotientAsCoefficientAlgebra f0 I m (Ideal.Quotient.mk (I m)) :=
      ⟨fun o => rfl, Ideal.Quotient.mk_surjective, fun a => Ideal.Quotient.eq_zero_iff_mem⟩
    obtain ⟨ψT, ψU, hops, f, hf1, hf2⟩ := hMatch m (f0.range ⧸ I m) (Ideal.Quotient.mk (I m)) hO
    obtain ⟨G, hG1, hGU, hGT⟩ := hG m (f0.range ⧸ I m) (Ideal.Quotient.mk (I m)) hO ψT ψU hops
    exact ArtinGaloisProofs.FiniteModelGluing.glueP (RingEquiv.refl (f0.range ⧸ I m)) f G hG1
      (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ0 k i).map (Ideal.Quotient.mk (I m)))
      (fun j => (huZ j).map (Ideal.Quotient.mk (I m))) (fun k => (hnZ0 k).map (Ideal.Quotient.mk (I m)))
      (fun t i => (rangeHeckeOperator C f0 t i).map (Ideal.Quotient.mk (I m))) (fun t => (isChainMap_rangeHeckeOperator C f0 t).map (Ideal.Quotient.mk (I m)))
      (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m))) (fun t => (htZ t).map (Ideal.Quotient.mk (I m)))
      (fun w => cochainMapOfHom D (ψU w)) (fun e => e.elim) (fun t => cochainMapOfHom D (ψT t.1 t.2)) hf1 hf2 hGU (fun k => k.elim) hGT
      (fun i => (rangeDifferential C f0 i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun j i => (uZ j i).map (Ideal.Quotient.mk (I m))) (fun k i => (nZ0 k i).map (Ideal.Quotient.mk (I m)))
      (fun t i => (rangeHeckeOperator C f0 t i).map (Ideal.Quotient.mk (I m))) (fun t i => (tZ t i).map (Ideal.Quotient.mk (I m)))
      (fun j => (huZ j).map (Ideal.Quotient.mk (I m))) (fun k => (hnZ0 k).map (Ideal.Quotient.mk (I m)))
      (fun i => Matrix.ext fun _ _ => rfl) (fun i => Matrix.ext fun _ _ => rfl)
      (fun j i => Matrix.ext fun _ _ => rfl) (fun k i => Matrix.ext fun _ _ => rfl)
      (fun t i => Matrix.ext fun _ _ => rfl) (fun t i => Matrix.ext fun _ _ => rfl)
  have hbdd : ∃ m0, ∀ i, m0 < i → C.rk 0 i = 0 ∧ rkZ i = 0 := by
    obtain ⟨a, ha⟩ := C.bnd
    obtain ⟨b, hb⟩ := hbd
    exact ⟨max a b, fun i hi => ⟨ha 0 i (lt_of_le_of_lt (le_max_left _ _) hi),
      hb i (lt_of_le_of_lt (le_max_right _ _) hi)⟩⟩
  obtain ⟨g, hg0, hgim, hgT⟩ := finiteFamilyLimitIsoReduction_holds core_holds B f0.range I (C.rk 0) rkZ
    (rangeDifferential C f0) dZ {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w} Empty (PlaceOutsideLevel D 0 × Fin D.N) uZ nZ0
    (rangeHeckeOperator C f0) tZ huZ hnZ0 (isChainMap_rangeHeckeOperator C f0) htZ (rangeDifferential_mul_rangeDifferential C f0) hdd hbdd
    hn1 hun hI hfin hcpl hcomm hmod D.β
  let dYQ : ∀ i, Matrix (Fin (C.rk 0 (i + 1))) (Fin (C.rk 0 i)) (Ql B.p) :=
    fun i => ((C.d 0 i).map f0.rangeRestrict).map f0.range.subtype
  let gbar : MatrixComplexCohomology dYQ D.β →ₗ[Ql B.p] MatrixComplexCohomology (fun i => (dZ i).map f0.range.subtype) D.β :=
    ((Bd dYQ D.β).comap (Cy dYQ D.β).subtype).liftQ (g ∘ₗ (Cy dYQ D.β).subtype) (by
      intro x hx
      rw [LinearMap.mem_ker]
      exact (hg0 x.1 x.2).2 hx)
  have hgbar : ∀ x : Cy dYQ D.β, gbar (Submodule.Quotient.mk x) = g x.1 := fun x => rfl
  obtain ⟨hTw, hLev, hUle, hε, -, -⟩ := hD
  refine ⟨W, ε, cc, U, Uw, hTw, hLev, hUle, hε, E ∘ₗ gbar, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 (fun z hz => ?_)
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      have hmem : g x.1 ∈ (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map f0.range.subtype) D.β)) ⊓
          ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ0 k).map f0.range.subtype) D.β) := by
        rw [← hgim]
        exact Submodule.mem_map_of_mem x.2
      have hz' : E (g x.1) = 0 := by
        rw [← hgbar x]
        exact hz
      have h0 : g x.1 = 0 := hE _ (Submodule.mem_inf.1 hmem).1 hz'
      rw [Submodule.Quotient.mk_eq_zero]
      exact (hg0 x.1 x.2).1 h0
  · intro w j
    obtain ⟨ψ, hψ, hψE⟩ := hT w j
    refine ⟨ψ, hψ, fun h z => ?_⟩
    induction z using Submodule.Quotient.induction_on with
    | H x =>
      have hstep : gbar (cohomologyMapOfChainMap h D.β (Submodule.Quotient.mk x)) =
          g (((C.opT 0 (T D c 0 w (j.val + 1)) D.β).map f0.rangeRestrict).map f0.range.subtype *ᵥ x.1) := rfl
      have hT2 := hgT (w, j) x.1 x.2
      simp only [LinearMap.comp_apply]
      rw [hstep, hT2, hψE, hgbar]
end ArtinGaloisProofs.EmbeddingPart02

theorem ArtinGalois.Fam.cohomologyEmbeddingOfPinned_holds : ArtinGalois.Fam.CohomologyEmbeddingOfPinned := by
  unfold ArtinGalois.Fam.CohomologyEmbeddingOfPinned
  intro hL hQ hN hM
  exact ArtinGaloisProofs.EmbeddingPart02.twistedCohomologyEmbedding_of_finiteCochainModel hL hQ hN hM
