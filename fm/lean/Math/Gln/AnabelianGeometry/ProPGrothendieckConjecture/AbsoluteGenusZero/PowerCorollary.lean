import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
theorem a1_of (ly : LayersGenusZero) (a0 : A0) : A1 := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc O x₀ l m e
  obtain ⟨G, L, -⟩ := ly p n P S O l
  have cv := mc.1
  have g₀ : GeneratesLevelField h O x₀ := ⟨m, e⟩
  obtain ⟨W, w, i⟩ := exists_place_inertiaImage_eq_one mc
  obtain ⟨x, g, j⟩ : ∃ x, GeneratesLevelField h O x ∧ W.valuation x⁻¹ < 1 := by
    by_cases o : x₀ ∈ W
    · obtain ⟨c, q⟩ := exists_valuation_sub_algebraMap_lt_one₂ cv w o
      exact ⟨_, (g₀.of_eq (adjoin_simple_sub_algebraMap _ c)).of_eq (adjoin_simple_inv_eq₅ _), by rwa [inv_inv]⟩
    · exact ⟨_, g₀, (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by rwa [inv_inv]))⟩
  choose V v f using exists_place_inertiaImage_eq_range mc
  choose u q using fun a => exists_valuation_sub_algebraMap_lt_one₂ cv (v a) (z := x) (by_contra fun o => ((g.of_eq (adjoin_simple_inv_eq₅ _)).cl cv G L (v a) w ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr (by rwa [inv_inv]))) j (f a)).1 i)
  have cl := fun a U (t : IsPlaceTrivialOnConstants _ U) o => (g.of_eq (adjoin_simple_sub_algebraMap _ (u a))).cl cv G L (v a) t (q a) o (f a)
  have key : ∀ U a, IsPlaceTrivialOnConstants (PadicAlgCl p) U → InertiaImage h U = Set.range a.1 → U.valuation (x - algebraMap _ F (u a)) < 1 := fun U a t r => by_contra fun o => by
    obtain ⟨b, d, -⟩ := G.third a a
    have ne : u a ≠ u b := fun z => d ((cl b _ (v a) (z ▸ q a)).2 a (f a))
    have g' := g.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin (transcendental_of_le_adjoin_simple cv g.1) ne)
    obtain ⟨y, ey⟩ := IsAlgClosed.exists_pow_nat_eq ((x - algebraMap _ F (u a)) / (x - algebraMap _ F (u b))) (NeZero.pos (p ^ 1))
    have : CharZero F := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) F).injective
    obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F (p ^ 1)
    obtain ⟨s, s1, s2, s3⟩ := exists_inertia_apply_root_eq cv g'.1 (v a) (valuation_sub_div_sub_lt_one (v a) ne (q a)) ey (z := ζ * y) (by rw [mul_pow, z.1, one_mul, ey])
    obtain ⟨s', s4, s5⟩ := ((f a).trans r.symm).subset (⟨s, s3, rfl⟩ : h s ∈ InertiaImage h (V a))
    have s6 := inertia_fixes_root_of_unit₂ t s4 (NeZero.ne _) (ey ▸ valuation_sub_div_sub_eq_one t o fun c => d ((cl b U t c).2 a r)) (ey ▸ (g'.2 s').1 (s5 ▸ (g'.2 s).2 s1))
    have s7 : s'.1.symm (s.1 y) = y := ker_fixes_root_of_cuspidal_divisor cv (fun U e => a0 p n P S F M C h p2 mc O U e G.1) ey (fun s => (g'.2 s).1)
      (fun U t c => valuation_sub_div_sub_eq_one t (fun o => (cl a U t o).1 c) fun o => (cl b U t o).1 c) (s'⁻¹ * s) (by simp [s5])
    rw [AlgEquiv.symm_apply_eq, s6, s2, mul_eq_right₀ (by rintro rfl; exact transcendental_of_le_adjoin_simple cv g'.1 (ey ▸ isAlgebraic_zero.pow _))] at s7
    exact z.ne_one (by simpa using (Fact.out : p.Prime).one_lt) s7
  refine ⟨x, u, ⟨g.1, g.2, key⟩, fun a b => ⟨fun z => (cl a _ (v b) (z ▸ q b)).2 b (f b), ?_⟩⟩
  rintro ⟨y, o, rfl⟩
  obtain ⟨s, rfl⟩ := mc.2.2.1 y
  obtain ⟨U, t, c⟩ := exists_place_apply_mem_iff (v b) s
  exact A.place_residue_unique t (key U _ t (iv_eq_range_smul s c (f b))) ((g.2 s).1 o ▸ (valuation_map_sub_const_lt_one_iff s c x _).2 (q b))
end ProPGrothendieck.AbsoluteGenusZero
