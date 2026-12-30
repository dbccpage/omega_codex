import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.SurfaceGroupMarking.CommutatorPairing

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open scoped commutatorElement

section
variable {P : Type} [Group P]

theorem mk_of_exp {m : ℕ} (f : Fin m → P) (hf : Subgroup.closure (Set.range f) = ⊤) (a : P) :
    ∃ v : Fin m → ℤ, Abelianization.of a = ∏ i, (Abelianization.of (f i)) ^ v i := by
  have h : Abelianization.of a ∈ Subgroup.closure (Set.range fun i => Abelianization.of (f i)) := by
    rw [Set.range_comp' Abelianization.of f, ← MonoidHom.map_closure, hf]
    exact Subgroup.mem_map_of_mem _ (Subgroup.mem_top a)
  exact Subgroup.mem_closure_range_iff_of_fintype.1 h

theorem mk_expand {m : ℕ} (f : Fin m → P) (hf : Subgroup.closure (Set.range f) = ⊤) {z : P}
    (hz : z ∈ mk_L P 1) : ∃ A : Fin m → Fin m → ℤ, (z : P ⧸ mk_L P 2) =
      ((∏ i, ∏ k, mk_lam (Abelianization.of (f i)) (Abelianization.of (f k)) ^ A i k :
        Subgroup.center (P ⧸ mk_L P 2)) : P ⧸ mk_L P 2) := by
  let lamF : Fin m × Fin m → Subgroup.center (P ⧸ mk_L P 2) := fun ik =>
    mk_lam (Abelianization.of (f ik.1)) (Abelianization.of (f ik.2))
  let S := Subgroup.closure (Set.range lamF)
  let R : Subgroup P := (S.map (Subgroup.center _).subtype).comap (QuotientGroup.mk' (mk_L P 2))
  have key : ⁅(⊤ : Subgroup P), ⊤⁆ ≤ R := by
    rw [Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨v, hv⟩ := mk_of_exp f hf a
    obtain ⟨w, hw⟩ := mk_of_exp f hf b
    rw [Subgroup.mem_comap, Subgroup.mem_map]
    refine ⟨mk_lam (Abelianization.of a) (Abelianization.of b), ?_, by rw [Subgroup.subtype_apply, mk_lam_of]; rfl⟩
    rw [hv, hw, mk_lam_exp]
    exact Subgroup.prod_mem _ fun i _ => Subgroup.prod_mem _ fun k _ =>
      Subgroup.zpow_mem _ (Subgroup.subset_closure (Set.mem_range_self (f := lamF) (i, k))) _
  obtain ⟨s, hs, hsz⟩ := Subgroup.mem_map.1 (Subgroup.mem_comap.1 (key hz))
  obtain ⟨B, rfl⟩ := Subgroup.mem_closure_range_iff_of_fintype.1 hs
  refine ⟨fun i k => B (i, k), ?_⟩
  rw [← Fintype.prod_prod_type']
  exact hsz.symm

end
end AbsoluteGrothendieck.CurveSurfaceGroup
