import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRochDuality.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma

universe u

namespace PadicSections
namespace K

open B V

theorem finrank_quotient_eq_sup_span_add_one {k M : Type u} [Field k] [AddCommGroup M] [Module k M]
    (W : Submodule k M) (u : M) (hu : u ∉ W)
    [FiniteDimensional k (M ⧸ (W ⊔ Submodule.span k {u}))] :
    FiniteDimensional k (M ⧸ W) ∧
      Module.finrank k (M ⧸ W) = Module.finrank k (M ⧸ (W ⊔ Submodule.span k {u})) + 1 := by
  let φ : (M ⧸ W) →ₗ[k] (M ⧸ (W ⊔ Submodule.span k {u})) :=
    W.mapQ (W ⊔ Submodule.span k {u}) LinearMap.id (by rw [Submodule.comap_id]; exact le_sup_left)
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨x, rfl⟩ := (W ⊔ Submodule.span k {u}).mkQ_surjective y
    exact ⟨W.mkQ x, rfl⟩
  have hker : LinearMap.ker φ = Submodule.span k {W.mkQ u} := by
    rw [Submodule.ker_mapQ, Submodule.comap_id, Submodule.map_sup,
      Submodule.mkQ_map_self, bot_sup_eq, Submodule.map_span, Set.image_singleton]
  have hx : W.mkQ u ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hr := LinearMap.rank_range_add_rank_ker φ
  have h1 : Module.rank k (Submodule.span k {W.mkQ u}) = 1 := by
    rw [← Module.finrank_eq_rank, finrank_span_singleton hx]; simp
  rw [LinearMap.range_eq_top.2 hsurj, rank_top, hker, h1, ← Module.finrank_eq_rank] at hr
  have hlt : Module.rank k (M ⧸ W) < Cardinal.aleph0 := by
    rw [← hr]
    exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := Module.finrank k (M ⧸ (W ⊔ Submodule.span k {u})) + 1))
  have : FiniteDimensional k (M ⧸ W) := Module.rank_lt_aleph0_iff.1 hlt
  refine ⟨this, Module.finrank_eq_of_rank_eq ?_⟩
  rw [← hr]
  push_cast
  rfl

theorem riemannRochSpace_le_of_le {k F : Type u} [Field k] [Field F] [Algebra k F] {X Y : HDiv k F}
    (h : X ≤ Y) : LSp X ≤ LSp Y := by
  rw [riemannRochSpace_eq_riemannRochSubspace₂, riemannRochSpace_eq_riemannRochSubspace₂]
  exact PadicSections.K.RiemannRochSubspace₂.riemannRochSubspace_mono h

theorem codimEqIndexOfSpeciality_of_orderBoundedSum (hS : OrderBoundedSumAddPlace.{u}) (hT : OrderBoundedSumTopOfLargeDegree.{u})
    (hSt : RiemannRochDimAddPlaceLe.{u}) : CodimEqIndexOfSpeciality.{u} := by
  intro hB hR k F _ _ _ _ hF g hg P0 D
  obtain ⟨-, -, -, -, -, hD1, -⟩ := hB k F hF
  have key : ∀ m : ℕ, ∀ X : HDiv k F, 2 * (g : ℤ) - 1 ≤ X.deg + m →
      FiniteDimensional k (F ⧸ OrderBoundedSumSubmodule P0 X) ∧
        (Module.finrank k (F ⧸ OrderBoundedSumSubmodule P0 X) : ℤ) = IndexOfSpeciality g X := by
    intro m
    induction m with
    | zero =>
      intro X hX
      have hX' : 2 * (g : ℤ) - 1 ≤ X.deg := by simpa using hX
      rw [hT hB hR k F hF g hg P0 X hX']
      have : Subsingleton (F ⧸ (⊤ : Submodule k F)) :=
        Submodule.Quotient.subsingleton_iff.2 rfl
      refine ⟨inferInstance, ?_⟩
      rw [Module.finrank_zero_of_subsingleton]
      have h := hR k F hF g hg X hX'
      unfold IndexOfSpeciality
      push_cast
      omega
    | succ m ih =>
      intro X hX
      have hdeg : (X + Finsupp.single P0 1).deg = X.deg + 1 := by
        rw [CPMove_deg_add, CPMove_deg_single, hD1]; simp
      have ih' := ih (X + Finsupp.single P0 1) (by rw [hdeg]; push_cast at hX; omega)
      have := (hg.1 (X + Finsupp.single P0 1)).1
      have hle : Module.finrank k (LSp X) ≤ Module.finrank k (LSp (X + Finsupp.single P0 1)) :=
        Submodule.finrank_mono (riemannRochSpace_le_of_le (le_add_of_nonneg_right
          (Finsupp.single_nonneg.2 zero_le_one)))
      have hst := hSt k F hF X P0
      rcases (by omega : Module.finrank k (LSp (X + Finsupp.single P0 1)) =
          Module.finrank k (LSp X) + 1 ∨
          Module.finrank k (LSp (X + Finsupp.single P0 1)) = Module.finrank k (LSp X)) with h | h
      · rw [(hS hB k F hF P0 X).1 h] at ih'
        refine ⟨ih'.1, ?_⟩
        rw [ih'.2]
        unfold IndexOfSpeciality
        rw [h, hdeg]
        push_cast
        ring
      · obtain ⟨u, hu, he⟩ := (hS hB k F hF P0 X).2 h
        rw [he] at ih'
        have := ih'.1
        obtain ⟨h1, h2⟩ := finrank_quotient_eq_sup_span_add_one (OrderBoundedSumSubmodule P0 X) u hu
        refine ⟨h1, ?_⟩
        rw [h2]
        push_cast
        rw [ih'.2]
        unfold IndexOfSpeciality
        rw [h, hdeg]
        ring
  exact key (2 * (g : ℤ) - 1 - D.deg).toNat D (by omega)

end K
end PadicSections
