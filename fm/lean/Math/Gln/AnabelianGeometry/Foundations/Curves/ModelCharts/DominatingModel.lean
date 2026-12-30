import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.FinitePointsReduction
import Gln.AnabelianGeometry.Foundations.Statements.Models.OrdersOnModels
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXQ
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem transcendental_algHom_apply {E : Type} [Field E] [Algebra Ω E] (p : F →ₐ[Ω] E) {t : F} (ht : Transcendental Ω t) : Transcendental Ω (p t) :=
  fun h => ht ((isAlgebraic_algHom_iff p p.toRingHom.injective).1 h)
theorem exists_dominating_gaussModel (h0 : M0) (h5 : M5) (h7 : M7) {k : FinitePadicSubfield l} (M : GaussModel b F) {r : ℕ} {E : Fin r → Type} [∀ ι, Field (E ι)] [∀ ι, Algebra Ω (E ι)]
    (p q : ∀ ι, F →ₐ[Ω] E ι) (hff : ∀ ι, IsFunField Ω (E ι)) :
    ∃ M' : GaussModel b F, M.ValuationRangeLe M' ∧ ∀ ι (U : ValuationSubring (E ι)), LiesOverGaussPoint₂ b (p ι M.t) U → U.comap (q ι).toRingHom ∈ Set.range M'.V := by
  have hN : ∀ ι, ∃ N : GaussModel b (E ι), N.t = p ι M.t ∧ 0 < N.n := fun ι =>
    ((h0 l Ω (E ι)).2 κ b).2.2 (p ι M.t) (hff ι) (transcendental_algHom_apply (p ι) M.ff.2.1)
  choose N hNt _ using hN
  let S : Set (ValuationSubring F) := Set.range M.V ∪ ⋃ ι, Set.range fun i' => ((N ι).V i').comap (q ι).toRingHom
  have hSf : S.Finite := (Set.finite_range _).union (Set.finite_iUnion fun ι => Set.finite_range _)
  have hSG : ∀ V ∈ S, ∃ u, LiesOverGaussPoint₂ b u V := by
    rintro V (⟨i, rfl⟩ | hV)
    · exact ⟨M.t, (M.ff.2.2.2 _).2 ⟨i, rfl⟩⟩
    · obtain ⟨ι, i', rfl⟩ := Set.mem_iUnion.1 hV
      exact (h7 l Ω κ (E ι) b (N ι) F M (q ι) i').1
  obtain ⟨t', -, ht'T, ht'G⟩ := h5 l Ω κ F b k M.t S M.ff.1 M.ff.2.1 hSf hSG
  obtain ⟨M', hM't, -⟩ := ((h0 l Ω F).2 κ b).2.2 t' M.ff.1 ht'T
  refine ⟨M', ?_, fun ι U hU => ?_⟩
  · rintro V ⟨i, rfl⟩
    have := ht'G (M.V i) (Or.inl ⟨i, rfl⟩)
    rw [← hM't] at this
    exact (M'.ff.2.2.2 _).1 this
  · rw [← hNt ι] at hU
    obtain ⟨i', hi'⟩ := ((N ι).ff.2.2.2 U).1 hU
    have := ht'G _ (Or.inr (Set.mem_iUnion.2 ⟨ι, i', rfl⟩))
    rw [← hM't] at this
    simp only [hi'] at this
    exact (M'.ff.2.2.2 _).1 this
end PXQ
end PadicSections.G.LocalCurveModels
