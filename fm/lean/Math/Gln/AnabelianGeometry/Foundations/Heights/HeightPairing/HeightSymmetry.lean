import Mathlib
import Gln.AnabelianGeometry.Foundations.Heights.HeightPairing.PointsOverCurve
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.HomRank.ParallelogramLaw

noncomputable section

open Classical

namespace PadicSections.G.HeightSwapNeg

open PadicSections.B PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.PointsAlgebraicOverParameter

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem keep (hFx : FxP) {p h h' : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {T T' : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {u : ThetaQuotientGroup T →+ ThetaQuotientGroup T'} (hu : u ∈ Hom k T T') (τ : Ω)
    (y : T.M) (y' : T'.M) (hy : IsAlgebraicOverSimpleExtension k T τ y) (he : u (cl T y) = cl T' y') : IsAlgebraicOverSimpleExtension k T' τ y' := by
  intro a ha
  by_contra hna
  obtain ⟨σ, hσ0, hσS, hσa⟩ := hFx p K k Ω hp hU τ (T.fl y) (hT.o5a y) hy a hna
  have h1 : cl T (σ • y) = cl T y := QuotientAddGroup.eq_iff_sub_mem.2 (hT.o5e y σ hσS)
  have h2 := (hu y y' he).1 σ hσ0
  rw [h1, he] at h2
  have h3 : σ • y' - y' ∈ T'.Λ := QuotientAddGroup.eq_iff_sub_mem.1 h2.symm
  exact hσa (hT'.o5f y' σ h3 a ha)

theorem Ov_of_mem_Lambda {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (τ : Ω) {y : T.M} (hy : y ∈ T.Λ) :
    IsAlgebraicOverSimpleExtension k T τ y := by
  intro a ha
  rw [hT.o5c y hy, IntermediateField.mem_bot] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [IsScalarTower.algebraMap_apply K k Ω]
  exact alg_k τ _

theorem Ov_of_cl_eq {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {τ : Ω} {y y' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y)
    (he : cl T y = cl T y') : IsAlgebraicOverSimpleExtension k T τ y' := by
  have h0 : y - y' ∈ T.Λ := QuotientAddGroup.eq_iff_sub_mem.1 he
  have := definedOverCurve_sub hT hy (Ov_of_mem_Lambda hT τ h0)
  simpa using this

section H

variable {p h : ℕ} {T : ThetaVarietyData K Ω} {τ : Ω}

theorem hinv (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (htr : Transcendental k τ)
    {y y' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T τ y') (he : cl T y = cl T y') :
    ht k T τ y = ht k T τ y' :=
  (hHt p K k Ω hp hU h T hT τ htr y y' hy hy').2.2.2.1 (QuotientAddGroup.eq_iff_sub_mem.1 he)

theorem hpar (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (htr : Transcendental k τ)
    {y y' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T τ y') :
    ht k T τ (y + y') + ht k T τ (y - y') = 2 * ht k T τ y + 2 * ht k T τ y' :=
  (hHt p K k Ω hp hU h T hT τ htr y y' hy hy').2.2.2.2.1

theorem hswap (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (htr : Transcendental k τ)
    {y y' : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) (hy' : IsAlgebraicOverSimpleExtension k T τ y') :
    ht k T τ (y - y') = ht k T τ (y' - y) := by
  have a := hpar hHt hp hU hT htr hy hy'
  have b := hpar hHt hp hU hT htr hy' hy
  rw [add_comm y' y] at b
  linarith

theorem hneg (hHt : HeightStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) (htr : Transcendental k τ)
    {y : T.M} (hy : IsAlgebraicOverSimpleExtension k T τ y) : ht k T τ (-y) = ht k T τ y := by
  have a := hswap hHt hp hU hT htr (definedOverCurve_zero hT τ) hy
  simpa using a

end H

end PadicSections.G.HeightSwapNeg
