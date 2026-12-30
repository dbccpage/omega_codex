import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.CriticalPoints.Jets.Finiteness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂
open ArtinSoluble Gal RankInduction₂ Filter
open ArtinSoluble.L (PField)
open EveryFieldAutomorphy (Dom IntegerSubring₂ InV PrimeOutsideSet Pins IsPin)
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {O W C : Type} [CommRing O] [IsScal p O] [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {S : D.K.Lev}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C]
  [CharZero C] [IsAlgClosed C] [Algebra O C] {n : ℕ} {E 𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem holds {V χ} (h : IsChi C χ) {N : Num O C} {z : 𝔹 O D →ₐ[O] N.Λ} (w : z (uB O D).w = 0) (H : ∀ m, Contains V χ m z) : HoldsAt V (N.Λ.val.comp z) := by
  intro R alg tw y c le tr
  have r (a) : R.r (y a) = z a := DFunLike.congr_fun c a
  have nil (a) : z a = 0 ↔ IsNilpotent (y a) := by rw [CriticalJets.nil_iff, r]; exact Subtype.ext_iff
  have bl := le_sup_left.trans le
  have no : IsNoetherianRing (𝔹 O D ⧸ RingHom.ker y) := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective bl)
  obtain ⟨s, sp⟩ : y.range.toSubmodule.FG := Module.Finite.iff_fg.1 (CriticalJets.finite_range y z no nil)
  have l : (centre y).range ≤ N.Λ := by rintro _ ⟨a, rfl⟩; rw [c]; exact (z a).2
  have det := h R y (.of_injective (Subalgebra.inclusion l).toLinearMap (Subalgebra.inclusion_injective l)) bl ((nil _).1 w)
    fun u => let ⟨𝒦, f, e, a, b, _⟩ := tr u; ⟨𝒦, f, e, a, b⟩
  obtain ⟨m, w⟩ := (nil _).1 w
  have per (u : DistinguishedWildPrimes D) : ∃ π : LocalGroupEmbedding u, π.Periods C ((uB O D).map y) := by
    obtain ⟨𝒦, f, e, ⟨g, pl, -, rfl, eq⟩, -, a⟩ := tr u
    exact ⟨⟨g, e, pl, eq⟩, by simpa only [LocalGroupEmbedding.Periods, PeriodsAt, LocalGroupEmbedding.δ, LocalGroupEmbedding.U, chrAt, repAt, EveryFieldAutomorphy.side, apply_ite e, map_inv] using a⟩
  obtain rfl : alg = Scal.algO N.E R := Algebra.algebra_ext _ _ (IsScalarTower.algebraMap_apply O C R)
  have fin {E : Scal O} {R : ArtinLocalAlgebra E.κ} (y : 𝔹 O D →ₐ[O] R) (s : Finset R) (sp : Submodule.span O s = y.range.toSubmodule) : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ a, y a ∈ M :=
    ⟨_, ⟨s, rfl⟩, fun a => Submodule.span_subset_span O _ _ (sp.ge ⟨a, rfl⟩)⟩
  obtain ⟨y', -, k⟩ := H m R ⟨y, z, r, fin (E := N.E) y s sp⟩ rfl (sup_le le det) w fun u _ => per u
  exact ⟨m, y'.f, k⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂
