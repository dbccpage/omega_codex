import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.ImageField
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ} (P : gaussFieldModel p d) (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
theorem imageField_totally_ramified (E : IntermediateField (imageField P K) P.Cl.F.Cp)
    (hE : FiniteDimensional (imageField P K) E) :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ imageField P K, ‖π‖ = ‖vp‖ ^ Module.finrank (imageField P K) E) ∧
      (∀ x ∈ imageField P K, x ≠ 0 →
        ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank (imageField P K) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank (imageField P K) E) → P.Cl.F.Cp,
        (∀ i, a i ∈ imageField P K) ∧ z = ∑ i, a i * vp ^ (i : ℕ)) := by
  have hinj : Function.Injective P.PadicComplexEmbeddingPart.io := injective_gaussPoint_io P
  have hio := P.PadicComplexEmbeddingPart.io_norm
  have hEr : ∀ y ∈ E, ∃ x : ℂ_[p], P.PadicComplexEmbeddingPart.io x = y := by
    intro y hy
    have halg : IsAlgebraic (imageField P K) (⟨y, hy⟩ : E) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic (imageField P K) y := by
      have := (IsAlgebraic.algebraMap (A := P.Cl.F.Cp) halg)
      simpa using this
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (mem_fieldRange_of_isAlgebraic_imageField P K y h2)
    exact ⟨x, hx⟩
  let E0 : IntermediateField K ℂ_[p] :=
    (E.toSubfield.comap P.PadicComplexEmbeddingPart.io).toIntermediateField (fun x => by
      change P.PadicComplexEmbeddingPart.io (x : ℂ_[p]) ∈ E
      exact E.algebraMap_mem ⟨P.PadicComplexEmbeddingPart.io x, io_mem_imageField P K x x.2⟩)
  have hmemE0 : ∀ x : ℂ_[p], x ∈ E0 ↔ P.PadicComplexEmbeddingPart.io x ∈ E := fun x => Iff.rfl
  let j0 : E0 →+* E :=
    (P.PadicComplexEmbeddingPart.io.comp (E0.val : E0 →+* ℂ_[p])).codRestrict E (fun x => (hmemE0 x).1 x.2)
  have hj : Function.Bijective j0 := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hab)
    · intro y
      obtain ⟨x, hx⟩ := hEr y y.2
      exact ⟨⟨x, (hmemE0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let i := imageFieldEquiv P K
  let j := RingEquiv.ofBijective j0 hj
  have hc : (algebraMap (imageField P K) E).comp i.toRingHom =
      j.toRingHom.comp (algebraMap K E0) := by
    ext x; rfl
  have hn : Module.finrank K E0 = Module.finrank (imageField P K) E :=
    Algebra.finrank_eq_of_equiv_equiv i j hc
  have hE0 : FiniteDimensional K E0 := by
    apply Module.finite_of_finrank_pos
    rw [hn]; exact Module.finrank_pos
  obtain ⟨v0, hv0, hv0p, hv01, ⟨π0, hπ0, hπ0n⟩, hdisc, hbasis⟩ := finiteExt_totally_ramified K E0 hE0
  rw [hn] at hπ0n hdisc
  refine ⟨P.PadicComplexEmbeddingPart.io v0, (hmemE0 v0).1 hv0, by rwa [hio], by rwa [hio],
    ⟨P.PadicComplexEmbeddingPart.io π0, io_mem_imageField P K π0 hπ0, by rw [hio, hio]; exact hπ0n⟩, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨x0, hx0m, rfl⟩ := Subfield.mem_map.1 hx
    have hx00 : x0 ≠ 0 := by rintro rfl; exact hx0 (map_zero P.PadicComplexEmbeddingPart.io)
    obtain ⟨k, hk⟩ := hdisc x0 hx0m hx00
    exact ⟨k, by rw [hio, hio]; exact hk⟩
  · intro z hz
    obtain ⟨z0, hzz⟩ := hEr z hz
    subst hzz
    have hz0 : z0 ∈ E0 := (hmemE0 z0).2 hz
    have hb2 := hbasis z0 hz0
    have ha := hb2.choose_spec.1
    have hza := hb2.choose_spec.2
    refine ⟨fun k => P.PadicComplexEmbeddingPart.io (hb2.choose (Fin.cast hn.symm k)), fun k => io_mem_imageField P K _ (ha _), ?_⟩
    calc P.PadicComplexEmbeddingPart.io z0 = P.PadicComplexEmbeddingPart.io (∑ i, hb2.choose i * v0 ^ (i : ℕ)) := congrArg P.PadicComplexEmbeddingPart.io hza
      _ = ∑ i, P.PadicComplexEmbeddingPart.io (hb2.choose i) * P.PadicComplexEmbeddingPart.io v0 ^ (i : ℕ) := by
          simp only [map_sum, map_mul, map_pow]
      _ = _ := (Fin.sum_congr' (fun i => P.PadicComplexEmbeddingPart.io (hb2.choose i) * P.PadicComplexEmbeddingPart.io v0 ^ (i : ℕ))
          hn.symm).symm

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
