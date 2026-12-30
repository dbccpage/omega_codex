import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.VanishingCriterion
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.LocusFromRelations
import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.FractionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.ProperQuotient
import Gln.AnabelianGeometry.Foundations.FieldTheory.TranscendenceDegree.AlgebraicBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SpecializationLocus.PointFieldAlgebraic

noncomputable section

open Classical

namespace PadicSections.G.LocusTranscendenceDegree

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.LocusZeroForward PadicSections.G.SpecializationKernel PadicSections.G.LocusZeroBackward

theorem trdeg_mono {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {S S' : IntermediateField F Ω}
    (hle : S ≤ S') : Algebra.trdeg F S ≤ Algebra.trdeg F S' := by
  let ι : S →ₐ[F] S' :=
    { toFun := fun a => ⟨a, hle a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine trdeg_le_of_injective ι ?_
  intro a b hab
  apply Subtype.ext
  have e := congrArg Subtype.val hab
  exact e

theorem locus_trdeg_of_hypotheses (hS0a : S0a) (hS0b : S0b) (hS0c : S0c) (hS0d : S0d) (hPs : ThetaFunctionFourthStatement) (hSp0 : RingHomExtendsToSpecialization) (hC0 : C0) :
    Noc := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT x y hy
  have hZ := lcZ hS0a hS0b hS0c hS0d hPs hSp0 p K k Ω hp hU h T hT
  have part1 : ∀ z z' : T.M, ZarhinThetaJacobians.cl T z' ∈ Lc k T z → Lc k T z' ⊆ Lc k T z := by
    intro z z' hz' w hw
    have hwo : ZarhinThetaJacobians.cl T (Quotient.out w) = w := Quotient.out_eq w
    rw [← hwo] at hw ⊢
    exact (hZ z _).2 fun n A f hn hA hf hfz =>
      (hZ z' _).1 hw n A f hn hA hf ((hZ z z').1 hz' n A f hn hA hf hfz)
  refine ⟨part1 x y hy, ?_⟩
  by_cases heq : Lc k T y = Lc k T x
  · exact Or.inl heq
  right
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun σ _ => smul_zero σ
  have hL := closed_constants₂ hU
  obtain ⟨m, hm, hpm⟩ := m_exists hp
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨N, ψ, hψ, hcov, hsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  obtain ⟨j, hjy⟩ := hcov y
  have hxy := (hZ x y).1 hy
  have hjx : ψ j x ≠ 0 := fun h' => hjy (hxy _ 0 _ (by nlinarith) h0 (hψ j) h')
  have hkxy := ker_le hS0a hS0d hp hU hT hm2 hψ j hjx hjy hxy
  obtain ⟨P, hPy, hPx⟩ : ∃ P : MvPolynomial (Fin N) (k0 K k Ω),
      MvPolynomial.aeval (fun i => ψ i y / ψ j y) P = 0 ∧
        MvPolynomial.aeval (fun i => ψ i x / ψ j x) P ≠ 0 := by
    by_contra hno
    apply heq
    have hyx : ZarhinThetaJacobians.cl T x ∈ Lc k T y :=
      PadicSections.G.LocusFromRelations.lc_of_ker hS0b hSp0 hp hU hT hm2 hψ hcov hsep j hjy hjx fun Q hQ => by
        by_contra hne
        exact hno ⟨Q, hQ, hne⟩
    exact le_antisymm (part1 x y hy) (part1 y x hyx)
  set rx : Fin N → Ω := fun i => ψ i x / ψ j x
  set ry : Fin N → Ω := fun i => ψ i y / ψ j y
  have hAx : (MvPolynomial.aeval (R := (k0 K k Ω)) rx).range = Algebra.adjoin (k0 K k Ω) (Set.range rx) :=
    (Algebra.adjoin_range_eq_range_aeval (k0 K k Ω) rx).symm
  have hAy : (MvPolynomial.aeval (R := (k0 K k Ω)) ry).range = Algebra.adjoin (k0 K k Ω) (Set.range ry) :=
    (Algebra.adjoin_range_eq_range_aeval (k0 K k Ω) ry).symm
  let fx : MvPolynomial (Fin N) (k0 K k Ω) →ₐ[(k0 K k Ω)] Algebra.adjoin (k0 K k Ω) (Set.range rx) :=
    (Subalgebra.equivOfEq _ _ hAx).toAlgHom.comp (MvPolynomial.aeval (R := (k0 K k Ω)) rx).rangeRestrict
  let fy : MvPolynomial (Fin N) (k0 K k Ω) →ₐ[(k0 K k Ω)] Algebra.adjoin (k0 K k Ω) (Set.range ry) :=
    (Subalgebra.equivOfEq _ _ hAy).toAlgHom.comp (MvPolynomial.aeval (R := (k0 K k Ω)) ry).rangeRestrict
  have hfxv : ∀ Q, ((fx Q : Algebra.adjoin (k0 K k Ω) (Set.range rx)) : Ω) = MvPolynomial.aeval rx Q := fun Q => rfl
  have hfyv : ∀ Q, ((fy Q : Algebra.adjoin (k0 K k Ω) (Set.range ry)) : Ω) = MvPolynomial.aeval ry Q := fun Q => rfl
  have hfx : Function.Surjective fx :=
    (Subalgebra.equivOfEq _ _ hAx).surjective.comp (AlgHom.rangeRestrict_surjective _)
  have hfy : Function.Surjective fy :=
    (Subalgebra.equivOfEq _ _ hAy).surjective.comp (AlgHom.rangeRestrict_surjective _)
  have H : RingHom.ker fx.toRingHom ≤ RingHom.ker fy.toRingHom := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have h1 := congrArg Subtype.val ha
    apply Subtype.ext
    exact hkxy a (by simpa [hfxv] using h1)
  let π := AlgHom.liftOfSurjective fx hfx fy H
  have hπ : ∀ Q, π (fx Q) = fy Q := fun Q => AlgHom.liftOfSurjective_apply _ _ _ _ Q
  have hπs : Function.Surjective π := by
    intro b
    obtain ⟨Q, rfl⟩ := hfy b
    exact ⟨fx Q, hπ Q⟩
  have : Algebra.FiniteType (k0 K k Ω) (Algebra.adjoin (k0 K k Ω) (Set.range rx)) := Algebra.FiniteType.of_surjective fx hfx
  have hc : fx P ≠ 0 := fun h' => hPx (by rw [← hfxv, h']; rfl)
  have hπc : π (fx P) = 0 := by rw [hπ]; exact Subtype.ext (by rw [hfyv]; exact hPy)
  have hlt := PadicSections.G.TrdegStrictDrop.trdeg_lt π hπs hc hπc
  rw [← PadicSections.G.TrdegFractionField.trdeg_frac, ← PadicSections.G.TrdegFractionField.trdeg_frac] at hlt
  have hb := fun i => hS0b p K k Ω hp hU h T hT _ hL (m ^ 2) 0 (ψ i) (by nlinarith) h0 (hψ i)
  have hΦx : IntermediateField.adjoin (k0 K k Ω) (Set.range rx) ≤ IntermediateField.adjoin (k0 K k Ω) (T.fl x : Set Ω) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e := (((hb i).2.2.2 (ψ j) (hψ j)).1 x hjx).1
    simp only [Pi.div_apply] at e
    have hs : (k0 K k Ω) ⊔ T.fl x ≤ (IntermediateField.adjoin (k0 K k Ω) (T.fl x : Set Ω)).restrictScalars K :=
      sup_le (fun c hc => IntermediateField.algebraMap_mem _ (⟨c, hc⟩ : (k0 K k Ω)))
        (fun c hc => IntermediateField.subset_adjoin (k0 K k Ω) _ hc)
    exact hs e
  have hy1 := PadicSections.G.TrdegAlgebraicBound.trdeg_le_of_alg (k0 K k Ω) Ω (IntermediateField.adjoin (k0 K k Ω) (Set.range ry))
    (T.fl y : Set Ω) (PadicSections.G.FiniteTranscendenceDegreeField.isAlgebraic_adjoin_ratios hS0b hC0 hp hU hT hm2 hψ hsep j hjy)
  exact lt_of_le_of_lt hy1 (lt_of_lt_of_le hlt (trdeg_mono hΦx))

end PadicSections.G.LocusTranscendenceDegree
