import Gln.AnabelianGeometry.Foundations.Curves.Chebotarev.ClassCountStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.Ordinarity.Divisors.ZerosFinite

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

theorem periodicPlaceExists_holds : PeriodicPlaceExists := by
  intro ka E E₁ _ _ _ _ _ _ hF hfd hG σ T
  have := T.ac
  obtain ⟨e, he, -⟩ := hF.2.1
  have hQ : 1 < Nat.card ka ^ T.a :=
    lt_of_lt_of_le (Finite.one_lt_card (α := ka)) (Nat.le_self_pow (by have := T.a_pos; omega) _)
  set t : T.L := algebraMap E₁ T.L (algebraMap E E₁ e) with htdef
  have hfix : T.ps.σ t = t := by
    have h := T.res 1 rfl (algebraMap E E₁ e)
    rw [Function.iterate_one] at h
    rw [htdef, h, AlgEquiv.commutes]
  have htr : Transcendental T.k t := by
    intro halg
    obtain ⟨c, hc⟩ := T.fun_field.2.2 t halg
    have h1 : t ^ (Nat.card ka ^ T.a) = t := by
      have h := T.frob c
      rw [map_pow, hc, hfix] at h
      exact h.symm
    have h2 : e ^ (Nat.card ka ^ T.a) = e := by
      apply (algebraMap E E₁).injective
      apply (algebraMap E₁ T.L).injective
      rw [map_pow, map_pow]
      exact h1
    apply he
    refine ⟨Polynomial.X ^ (Nat.card ka ^ T.a) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero ka hQ, ?_⟩
    simp [h2]
  have ht0 : t ≠ 0 := fun h => htr (h ▸ isAlgebraic_zero)
  obtain ⟨V, hV⟩ := PadicSections.Y.exists_zero_of_transcendental₂ htr
  have hfin := PadicSections.O.nonzeroFunctionZerosFinite_holds T.k T.L T.fun_field t ht0
  set τ := K.PlacePermOfAut T.ps with hτ
  have hsymm : T.ps.σ.symm t = t := by
    rw [RingEquiv.symm_apply_eq]; exact hfix.symm
  have hstep : ∀ W : B.HPlace T.k T.L, W.1.valuation t < 1 → (τ W).1.valuation t < 1 := by
    intro W hW
    change (B.HPlace.push T.ps W).1.valuation t < 1
    rw [← map_one (B.HPlace.push T.ps W).1.valuation, B.HPlace.push_lt_iff, hsymm, map_one, map_one]
    exact hW
  have hmem : ∀ m : ℕ, (⇑τ)^[m] V ∈ {W : B.HPlace T.k T.L | W.1.valuation t < 1} := by
    intro m
    induction m with
    | zero => exact hV
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem hfin
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hinj : Function.Injective (⇑τ)^[i] := τ.injective.iterate i
  refine ⟨V, d + 1, by omega, ?_⟩
  rw [Equiv.Perm.coe_pow]
  apply hinj
  rw [← Function.iterate_add_apply]
  convert heq.symm using 2

end FunctionFieldChebotarev
end G
end PadicSections
