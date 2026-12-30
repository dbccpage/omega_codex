import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspCoordinates.CuspidalDivisorRoots

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
def ATa : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ _ S h => ∃ ζ : ℕ → PadicAlgCl p, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) ∧ ∀ O, IsLayer₂ S O → ∃ (x : _) (v : Cusp₂ S → _), IsLayerCoordinate h O x v ∧ (∀ a b, v a = v b ↔ SameCuspClass O a b) ∧ HasKummerCharacters h ζ O x v
def ATb : Prop := ForAllGenusZeroCurves fun p _ _ _ _ _ _ _ _ _ S h => ∀ (ζ : ℕ → PadicAlgCl p) (u : _ → Cusp₂ S → _) w, (∀ n, IsPrimitiveRoot (ζ n) (p ^ n)) →
  (∀ O, IsLayer₂ S O → IsLayerCoordinate h O (w O) (u O) ∧ (∀ a b, u O a = u O b ↔ SameCuspClass O a b) ∧ HasKummerCharacters h ζ O (w O) (u O)) → IsLayerCoordinateSystem h u w ζ
theorem at_join (x : ATa) (y : ATb) : LayerCoordinateSystemExists := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc
  obtain ⟨ζ, z, e⟩ := x p n P S F M C h p2 mc
  choose! w u e using e
  exact ⟨u, w, ζ, y p n P S F M C h p2 mc ζ u w z e⟩
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {C : Set (ValuationSubring M)} {h : Ge M →* P} {O : Subgroup P} {x x' y : F} {v v' : Cusp₂ S → k} {a b : Cusp₂ S} {ζ : ℕ → k} {n : ℕ}
theorem IsLayerCoordinate.gn (c : IsLayerCoordinate h O x v) : GeneratesLevelField h O x := ⟨c.1, c.2.1⟩
theorem at_appr (t : ℤ_[p]) (n : ℕ) : p ^ n ∣ t.appr n ↔ (p : ℤ_[p]) ^ n ∣ t := by
  rw [← ZMod.natCast_eq_zero_iff, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
variable [IsAlgClosed k]
theorem HasKummerCharacters.sc (u : HasKummerCharacters h ζ O x v) (t : ¬ SameCuspClass O a b) {d : k} (e : y ^ p ^ n = algebraMap k F d * ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b)))) (s : Ge M) (m : h s ∈ O) :
    ζ n ^ (ps O a b (h s)).appr n • s.1 y = y := by
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq d (NeZero.pos (p ^ n))
  obtain rfl | o := eq_or_ne c 0
  · simp [show y = 0 by simpa [NeZero.ne p] using e]
  have := u a b n (c⁻¹ • y) t (by rw [smul_pow, e, ← Algebra.smul_def, inv_pow, inv_smul_smul₀ (pow_ne_zero _ o)]) s m
  rwa [ge_map_smul, smul_comm, smul_right_inj (inv_ne_zero o)] at this
theorem root_generates_next_layer (cv : Cv M C) (L : LayerProperties S O) (z : IsPrimitiveRoot (ζ n) (p ^ n)) (g : GeneratesLevelField h O x) (u : HasKummerCharacters h ζ O x v) (t : ¬ SameCuspClass O a b) (o : v a ≠ v b) {d : k} (d0 : d ≠ 0)
    (e : y ^ p ^ n = algebraMap k F d * ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b)))) : GeneratesLevelField h (sb O a b n) y := by
  have g' := (g.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin (transcendental_of_le_adjoin_simple cv g.1) o)).of_eq (adjoin_simple_algebraMap_mul _ d0)
  rw [← e] at g'
  have l := g'.1.trans (adjoin_simple_le_iff.2 (pow_mem (mem_adjoin_simple_self k y) _))
  have y0 : y ≠ 0 := by simpa using sub_algebraMap_ne_zero_of_transcendental₅ (transcendental_of_le_adjoin_simple cv l) 0
  refine ⟨l, fun s => ?_⟩
  rw [L.mem, ← at_appr, ← z.pow_eq_one_iff_dvd]
  refine ⟨fun m => by simpa [m.2] using u.sc t e s m.1, fun f => ?_⟩
  have m := (g'.2 s).2 (by rw [map_pow, f])
  exact ⟨m, smul_left_injective k y0 (by simpa [f] using u.sc t e s m)⟩
theorem generator_eq_mul_div_of_zero_and_pole [CharZero k] [IsAlgClosed F] (mb : RationalGeneratorsMoebiusRelated) (cv : Cv M C) (c : IsLayerCoordinate h O x v) (o : v a ≠ v b) (g : GeneratesLevelField h O y) {V W : ValuationSubring F} (i : IsPlaceTrivialOnConstants k V) (j : IsPlaceTrivialOnConstants k W)
    (e : InertiaImage h V = Set.range a.1) (f : InertiaImage h W = Set.range b.1) (l : V.valuation y < 1) (m : W.valuation y⁻¹ < 1) : ∃ d ≠ 0, y = algebraMap k F d * ((x - algebraMap k F (v a)) / (x - algebraMap k F (v b))) :=
  have g' := c.gn.of_eq (mobius_adjoin_sub_div_sub_eq_adjoin (transcendental_of_le_adjoin_simple cv c.1) o)
  exists_eq_const_mul_of_same_zero_pole mb (transcendental_of_le_adjoin_simple cv g'.1) (g'.eq cv g) i j (valuation_sub_div_sub_lt_one i o (c.2.2 V a i e)) l (by rw [inv_div]; exact valuation_sub_div_sub_lt_one j o.symm (c.2.2 W b j f)) m
end ProPGrothendieck.AbsoluteGenusZero
