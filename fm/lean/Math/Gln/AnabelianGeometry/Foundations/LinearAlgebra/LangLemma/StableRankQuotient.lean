import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.QuotientOperator
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Main

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]

theorem range_semilinearQuotientMap_iterate (σ : k →+* k) (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (L : Submodule k V) (hL : ∀ v ∈ L, T v ∈ L) (i : ℕ) :
    Set.range ((semilinearQuotientMap σ T hT L hL)^[i]) = L.mkQ '' Set.range (T^[i]) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨v, rfl⟩ := L.mkQ_surjective y
    exact ⟨T^[i] v, ⟨v, rfl⟩, (semilinearQuotientMap_iter σ T hT L hL i v).symm⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨L.mkQ v, semilinearQuotientMap_iter σ T hT L hL i v⟩

theorem stableRank_eq_quotient_add_finrank (σ : k ≃+* k) (T : V →+ V) (hT : ∀ (c : k) (v : V), T (c • v) = σ c • T v)
    (L : Submodule k V) (hL : ∀ v ∈ L, T v ∈ L) :
    ∃ U : Submodule k V, (U : Set V) = stablePartSet T ∧
      stableRank k T = stableRank k (semilinearQuotientMap (σ : k →+* k) T hT L hL) +
        Module.finrank k (L.comap U.subtype) := by
  obtain ⟨⟨U, hU, -, -⟩, -, h3, -, -⟩ := stableRank_all k σ V T hT
  refine ⟨U, hU, ?_⟩
  have hss : stablePartSet (semilinearQuotientMap (σ : k →+* k) T hT L hL) = ((U.map L.mkQ : Submodule k (V ⧸ L)) : Set (V ⧸ L)) := by
    unfold stablePartSet
    simp_rw [range_semilinearQuotientMap_iterate (σ : k →+* k) T hT L hL]
    rw [(h3 L hL).2, Submodule.map_coe, hU]
  have e1 : stableRank k T = Module.finrank k U := by
    unfold stableRank; rw [← hU, Submodule.span_eq]
  have e2 : stableRank k (semilinearQuotientMap (σ : k →+* k) T hT L hL) = Module.finrank k (U.map L.mkQ) := by
    unfold stableRank; rw [hss, Submodule.span_eq]
  rw [e1, e2]
  have := LinearMap.finrank_range_add_finrank_ker (L.mkQ.comp U.subtype)
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp, Submodule.ker_mkQ] at this
  omega

end FunctionFieldLFunctionRoots
end G
end PadicSections
