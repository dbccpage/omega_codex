import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem finite_extension_totally_ramified_of_isometry {Cp : Type} [NontriviallyNormedField Cp] (io : ℂ_[p] →+* Cp)
    (hio : ∀ x, ‖io x‖ = ‖x‖)
    (hC : ∀ y : Cp, IsAlgebraic ((completedMaxUnramified p).map io) y → y ∈ io.fieldRange)
    (E : IntermediateField ((completedMaxUnramified p).map io) Cp) (hE : FiniteDimensional ((completedMaxUnramified p).map io) E) :
    ∃ vp ∈ E, 0 < ‖vp‖ ∧ ‖vp‖ < 1 ∧
      (∃ π ∈ (completedMaxUnramified p).map io, ‖π‖ = ‖vp‖ ^ Module.finrank ((completedMaxUnramified p).map io) E) ∧
      (∀ x ∈ (completedMaxUnramified p).map io, x ≠ 0 →
        ∃ k : ℤ, ‖x‖ = ‖vp‖ ^ ((Module.finrank ((completedMaxUnramified p).map io) E : ℤ) * k)) ∧
      (∀ z ∈ E, ∃ a : Fin (Module.finrank ((completedMaxUnramified p).map io) E) → Cp,
        (∀ i, a i ∈ (completedMaxUnramified p).map io) ∧ z = ∑ i, a i * vp ^ (i : ℕ)) := by
  have hinj : Function.Injective io := io.injective
  have hEr : ∀ y ∈ E, ∃ x : ℂ_[p], io x = y := by
    intro y hy
    have halg : IsAlgebraic ((completedMaxUnramified p).map io) (⟨y, hy⟩ : E) := Algebra.IsAlgebraic.isAlgebraic _
    have h2 : IsAlgebraic ((completedMaxUnramified p).map io) y := by
      have := (IsAlgebraic.algebraMap (A := Cp) halg)
      simpa using this
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (hC y h2)
    exact ⟨x, hx⟩
  let E0 : IntermediateField (completedMaxUnramified p) ℂ_[p] :=
    (E.toSubfield.comap io).toIntermediateField (fun x => by
      change io (x : ℂ_[p]) ∈ E
      exact E.algebraMap_mem ⟨io x, Subfield.mem_map.2 ⟨x, x.2, rfl⟩⟩)
  have hmemE0 : ∀ x : ℂ_[p], x ∈ E0 ↔ io x ∈ E := fun x => Iff.rfl
  let i0 : completedMaxUnramified p →+* ((completedMaxUnramified p).map io) :=
    (io.comp (completedMaxUnramified p).subtype).codRestrict ((completedMaxUnramified p).map io) (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩)
  have hi : Function.Bijective i0 := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hab)
    · intro y
      obtain ⟨x, hx, hxy⟩ := Subfield.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let j0 : E0 →+* E :=
    (io.comp (E0.val : E0 →+* ℂ_[p])).codRestrict E (fun x => (hmemE0 x).1 x.2)
  have hj : Function.Bijective j0 := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hinj (congrArg Subtype.val hab)
    · intro y
      obtain ⟨x, hx⟩ := hEr y y.2
      exact ⟨⟨x, (hmemE0 x).2 (hx ▸ y.2)⟩, Subtype.ext hx⟩
  let i := RingEquiv.ofBijective i0 hi
  let j := RingEquiv.ofBijective j0 hj
  have hc : (algebraMap ((completedMaxUnramified p).map io) E).comp i.toRingHom = j.toRingHom.comp (algebraMap (completedMaxUnramified p) E0) := by
    ext x; rfl
  have hn : Module.finrank (completedMaxUnramified p) E0 = Module.finrank ((completedMaxUnramified p).map io) E :=
    Algebra.finrank_eq_of_equiv_equiv i j hc
  have hE0 : FiniteDimensional (completedMaxUnramified p) E0 := by
    apply Module.finite_of_finrank_pos
    rw [hn]; exact Module.finrank_pos
  obtain ⟨v0, hv0, hv0p, hv01, ⟨π0, hπ0, hπ0n⟩, hdisc, hbasis⟩ :=
    (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p).KPrimeExtensionsTotallyRamified E0 hE0
  rw [hn] at hπ0n hdisc hbasis
  refine ⟨io v0, (hmemE0 v0).1 hv0, by rwa [hio], by rwa [hio], ⟨io π0, Subfield.mem_map.2 ⟨π0, hπ0, rfl⟩, by rw [hio, hio]; exact hπ0n⟩, ?_, ?_⟩
  · intro x hx hx0
    obtain ⟨x0, hx0m, rfl⟩ := Subfield.mem_map.1 hx
    have hx00 : x0 ≠ 0 := by rintro rfl; exact hx0 (map_zero io)
    obtain ⟨k, hk⟩ := hdisc x0 hx0m hx00
    exact ⟨k, by rw [hio, hio]; exact hk⟩
  · intro z hz
    obtain ⟨z0, rfl⟩ := hEr z hz
    obtain ⟨a, ha, hza⟩ := hbasis z0 ((hmemE0 z0).2 hz)
    refine ⟨fun k => io (a k), fun k => Subfield.mem_map.2 ⟨a k, ha k, rfl⟩, ?_⟩
    rw [hza, map_sum]
    simp [map_mul, map_pow]


end

end AbsoluteGrothendieck.GaussPointSenTheory.G
