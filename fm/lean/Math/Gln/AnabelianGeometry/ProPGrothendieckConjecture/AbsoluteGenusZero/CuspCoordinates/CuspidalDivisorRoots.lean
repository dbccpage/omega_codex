import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DescentSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TameInertia
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.RootsOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.TowerAutomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F}
  {C : Set (ValuationSubring M)} {h : Ge M →* P} {O : Subgroup P} {x x' y z : F} {V W : ValuationSubring F} {a b : Cusp₂ S}
variable (h O x) in
def GeneratesLevelField : Prop := M ≤ k⟮x⟯ ∧ ∀ s, h s ∈ O ↔ s.1 x = x
theorem geometricGroup_apply_algebraMap (s : Ge M) (c : k) : s.1 (algebraMap k F c) = algebraMap k F c := s.1.commutes ⟨_, M.algebraMap_mem c⟩
theorem ge_map_smul (s : Ge M) (c : k) (z : F) : s.1 (c • z) = c • s.1 z := by rw [Algebra.smul_def, Algebra.smul_def, map_mul, geometricGroup_apply_algebraMap]
theorem ringHom_fixes_of_mem_adjoin_simple {g : F →+* F} (c : ∀ c, g (algebraMap k F c) = algebraMap k F c) (e : g x = x) (m : z ∈ k⟮x⟯) : g z = z := by
  induction m using adjoin_induction with
  | mem _ m => rw [m, e]
  | algebraMap => exact c _
  | add _ _ _ _ u v => rw [map_add, u, v]
  | inv _ _ u => rw [map_inv₀, u]
  | mul _ _ _ _ u v => rw [map_mul, u, v]
theorem geometricGroup_fixes_of_mem_adjoin (s : Ge M) (e : s.1 x = x) (m : z ∈ k⟮x⟯) : s.1 z = z := ringHom_fixes_of_mem_adjoin_simple (g := (s.1 : F →+* F)) (geometricGroup_apply_algebraMap s) e m
omit [TopologicalSpace P] in
theorem GeneratesLevelField.of_eq (g : GeneratesLevelField h O x) (e : k⟮x'⟯ = k⟮x⟯) : GeneratesLevelField h O x' := ⟨e ▸ g.1, fun s => (g.2 s).trans
  ⟨fun o => geometricGroup_fixes_of_mem_adjoin s o (e ▸ mem_adjoin_simple_self k x'), fun o => geometricGroup_fixes_of_mem_adjoin s o (e ▸ mem_adjoin_simple_self k x)⟩⟩
theorem sub_algebraMap_ne_zero_of_transcendental₅ (n : Transcendental k x) (c : k) : x - algebraMap k F c ≠ 0 := fun e => n (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap c)
theorem adjoin_simple_eq_of_mem_of_mem₂ (m : x ∈ k⟮y⟯) (n : y ∈ k⟮x⟯) : k⟮x⟯ = k⟮y⟯ := le_antisymm (adjoin_simple_le_iff.2 m) (adjoin_simple_le_iff.2 n)
theorem adjoin_simple_sub_algebraMap (x : F) (c : k) : k⟮x - algebraMap k F c⟯ = k⟮x⟯ := adjoin_simple_eq_of_mem_of_mem₂ (sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ c))
  (by simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F c)) (IntermediateField.algebraMap_mem _ c))
theorem adjoin_simple_inv_eq₅ (x : F) : k⟮x⁻¹⟯ = k⟮x⟯ := adjoin_simple_eq_of_mem_of_mem₂ (inv_mem (mem_adjoin_simple_self k x)) (by simpa using inv_mem (mem_adjoin_simple_self k x⁻¹))
theorem adjoin_simple_algebraMap_mul (x : F) {c : k} (o : c ≠ 0) : k⟮algebraMap k F c * x⟯ = k⟮x⟯ := adjoin_simple_eq_of_mem_of_mem₂ (mul_mem (IntermediateField.algebraMap_mem _ c) (mem_adjoin_simple_self k x))
  (by simpa [o] using mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) (mem_adjoin_simple_self k (algebraMap k F c * x)))
theorem mobius_adjoin_sub_div_sub_eq_adjoin (n : Transcendental k x) {c d : k} (o : c ≠ d) : k⟮(x - algebraMap k F c) / (x - algebraMap k F d)⟯ = k⟮x⟯ := by
  rw [← adjoin_simple_sub_algebraMap _ 1, ← adjoin_simple_sub_algebraMap x d, ← adjoin_simple_inv_eq₅ (x - _), ← adjoin_simple_algebraMap_mul (x - _)⁻¹ (sub_ne_zero.2 o.symm)]
  have := sub_algebraMap_ne_zero_of_transcendental₅ n d
  congr 2
  rw [map_sub, map_one]; field_simp; ring
theorem valuation_apply_lt_one_iff (s : Ge M) (e : ∀ z, s.1 z ∈ W ↔ z ∈ V) (z : F) : W.valuation (s.1 z) < 1 ↔ V.valuation z < 1 := MarkedLine.ac_lt s.1.toRingEquiv e z
theorem valuation_map_sub_const_lt_one_iff (s : Ge M) (e : ∀ z, s.1 z ∈ W ↔ z ∈ V) (z : F) (c : k) : W.valuation (s.1 z - algebraMap k F c) < 1 ↔ V.valuation (z - algebraMap k F c) < 1 := by
  rw [← valuation_apply_lt_one_iff s e, map_sub s.1, geometricGroup_apply_algebraMap]
theorem valuation_sub_div_sub_eq_one (v : IsPlaceTrivialOnConstants k V) {c d : k} (i : ¬ V.valuation (x - algebraMap k F c) < 1) (j : ¬ V.valuation (x - algebraMap k F d) < 1) : V.valuation ((x - algebraMap k F c) / (x - algebraMap k F d)) = 1 := by
  have u : ∀ {c d : k}, ¬ V.valuation (x - algebraMap k F d) < 1 → V.valuation (x - algebraMap k F c) ≤ V.valuation (x - algebraMap k F d) := fun {c d} j => by
    simpa using V.valuation.map_sub_le le_rfl ((MarkedLine.HasValueAtPlace₄.le v (MarkedLine.hasValueAtPlace_algebraMap_const (c - d))).trans (not_lt.1 j))
  rw [map_div₀, le_antisymm (u j) (u i), div_self (by rintro e; simp [e] at j)]
theorem valuation_sub_div_sub_lt_one (v : IsPlaceTrivialOnConstants k V) {c d : k} (o : c ≠ d) (i : V.valuation (x - algebraMap k F c) < 1) : V.valuation ((x - algebraMap k F c) / (x - algebraMap k F d)) < 1 := by
  rwa [map_div₀, (MarkedLine.HasValueAtPlace₄.sub i (MarkedLine.hasValueAtPlace_algebraMap_const d)).one v (sub_ne_zero.2 o), div_one]
theorem exists_place_apply_mem_iff (v : IsPlaceTrivialOnConstants k V) (s : Ge M) : ∃ W, IsPlaceTrivialOnConstants k W ∧ ∀ z, s.1 z ∈ W ↔ z ∈ V := by
  refine ⟨V.comap (s.1.symm : F →+* F), ⟨fun e => v.1 (top_unique fun z _ => ?_), fun z o => ?_⟩, fun z => by simp⟩
  · simpa using show s.1 z ∈ V.comap (s.1.symm : F →+* F) from e ▸ ValuationSubring.mem_top _
  · exact show (s⁻¹).1 z ∈ V from ((hs_mem _).1 (s⁻¹).2 z o).symm ▸ v.2 z o
omit [TopologicalSpace P] in
theorem iv_eq_conj_image (s : Ge M) (e : ∀ z, s.1 z ∈ W ↔ z ∈ V) : InertiaImage h W = (fun q => h s * q * (h s)⁻¹) '' InertiaImage h V := by
  have : ∀ t : Ge M, (∀ z ∈ W, W.valuation ((s * t * s⁻¹).1 z - z) < 1) ↔ ∀ z ∈ V, V.valuation (t.1 z - z) < 1 := fun t => by
    rw [s.1.surjective.forall]
    refine forall_congr' fun z => ?_
    rw [e, ← valuation_apply_lt_one_iff s e, map_sub s.1]; simp
  ext q
  refine ⟨fun ⟨t, m, o⟩ => ⟨_, ⟨s⁻¹ * t * s, (this _).1 (by simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using (show ∀ z ∈ W, _ from m)), rfl⟩, by simp [mul_assoc, o]⟩, ?_⟩
  rintro ⟨_, ⟨t, m, rfl⟩, rfl⟩
  exact ⟨_, (this t).2 m, by simp⟩
theorem iv_eq_range_smul (s : Ge M) (e : ∀ z, s.1 z ∈ W ↔ z ∈ V) (i : InertiaImage h V = Set.range a.1) : InertiaImage h W = Set.range (h s • a).1 := by
  rw [iv_eq_conj_image s e, i, ← Set.range_comp]; rfl
theorem cl_of_gn_mem_range (g : IsGenusZeroSubgroup S O) (l : LayerProperties S O) (e : gn O a ∈ Set.range b.1) : SameCuspClass O a b := by_contra fun n => by
  obtain ⟨c, u, w⟩ := g.third a b
  obtain ⟨t, e⟩ := e
  obtain ⟨i, -, m, f⟩ := l.cusp b
  obtain ⟨t, rfl⟩ := (m t).1 (e ▸ l.gm a)
  have := f _ _ t (l.ps a c)
  rw [e, (l.ps a c).2.2] at this
  simp [dv, SameCuspClass.rfl, mt SameCuspClass.symm n, mt SameCuspClass.symm u, mt SameCuspClass.symm w] at this
theorem cuspGenerator_mem_range (l : LayerProperties S O) (a : Cusp₂ S) : gn O a ∈ Set.range a.1 := let ⟨_, e, _⟩ := l.cusp a; ⟨_, e.symm⟩
theorem cuspGenerator_ne_one (g : IsGenusZeroSubgroup S O) (l : LayerProperties S O) (a : Cusp₂ S) : gn O a ≠ 1 := fun e => by
  obtain ⟨c, u, -⟩ := g.third a a
  exact u (cl_of_gn_mem_range g l ⟨0, by simpa [e] using cusp_map_add c 0 0⟩).symm
theorem exists_place_inertiaImage_eq_range (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (a : Cusp₂ S) : ∃ V, IsPlaceTrivialOnConstants k V ∧ InertiaImage h V = Set.range a.1 := by
  obtain ⟨i, q, e⟩ := a.2
  obtain ⟨V, v, f⟩ := mc.2.2.2.2.2.subset (show Set.range a.1 ∈ CuspidalInertiaGroups S from .inr ⟨i, q, congrArg _ (funext e)⟩)
  exact ⟨V, v, f.symm⟩
theorem exists_place_inertiaImage_eq_one (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) : ∃ V, IsPlaceTrivialOnConstants k V ∧ InertiaImage h V = {1} :=
  let ⟨V, v, f⟩ := mc.2.2.2.2.2.subset (show {1} ∈ CuspidalInertiaGroups S from .inl rfl); ⟨V, v, f.symm⟩
theorem inertiaImage_eq_one_or_eq_range (mc : IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h) (v : IsPlaceTrivialOnConstants k V) : InertiaImage h V = {1} ∨ ∃ a : Cusp₂ S, InertiaImage h V = Set.range a.1 :=
  (mc.2.2.2.2.2.superset (show InertiaImage h V ∈ _ from ⟨V, v, rfl⟩)).imp id fun ⟨i, q, e⟩ => ⟨⟨_, i, q, fun _ => rfl⟩, e⟩
theorem trdeg_eq_one_of_isCurve (cv : Cv M C) : Algebra.trdeg k F = 1 := have := cv.2.2.2.1; (hs_tr M).symm.trans cv.2.1
theorem isAlgebraic_adjoin_of_cv_of_le (cv : Cv M C) (l : M ≤ k⟮x⟯) : Algebra.IsAlgebraic k⟮x⟯ F :=
  ⟨fun z => (cv.2.2.2.1.1 z).tower_top_of_subalgebra_le (A := M.toSubalgebra) (B := k⟮x⟯.toSubalgebra) l⟩
theorem transcendental_of_le_adjoin_simple (cv : Cv M C) (l : M ≤ k⟮x⟯) : Transcendental k x := fun o => by
  have := isAlgebraic_adjoin_of_cv_of_le cv l
  have := isAlgebraic_adjoin_simple o.isIntegral
  have := Algebra.IsAlgebraic.trans k k⟮x⟯ F
  simpa [trdeg_eq_zero] using trdeg_eq_one_of_isCurve cv
variable [IsAlgClosed k]
theorem exists_algebraMap_eq_of_algebraic_constant (o : IsAlgebraic k z) : ∃ c, algebraMap k F c = z := minpoly.mem_range_of_degree_eq_one k z (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
theorem exists_algebraMap_eq_of_pow_eq {n : ℕ} (n0 : n ≠ 0) {c : k} (o : z ^ n = algebraMap k F c) : ∃ d, algebraMap k F d = z := exists_algebraMap_eq_of_algebraic_constant (.of_pow n0.bot_lt (o ▸ isAlgebraic_algebraMap c))
theorem exists_geometricGroup_eq_ringEquiv (g : F ≃+* F) (e : ∀ z ∈ M, g z = z) : ∃ s : Ge M, ∀ z, s.1 z = g z :=
  ⟨⟨.ofRingEquiv (f := g) fun z => e z z.2, (hs_mem _).2 fun _ o => let ⟨c, f⟩ := exists_algebraMap_eq_of_algebraic_constant o; e _ (f ▸ M.algebraMap_mem c)⟩, fun _ => rfl⟩
variable [CharZero k] [IsAlgClosed F] (cv : Cv M C)
include cv
omit [CharZero k] in
theorem exists_valuation_sub_algebraMap_lt_one₂ (v : IsPlaceTrivialOnConstants k V) (m : z ∈ V) : ∃ c : k, V.valuation (z - algebraMap k F c) < 1 := by
  obtain ⟨c, l⟩ := MarkedLine.exists_algebraicClosure_valuation_sub_lt_one (trdeg_eq_one_of_isCurve cv) v m
  obtain ⟨d, e⟩ := exists_algebraMap_eq_of_algebraic_constant (mem_algebraicClosure_iff.1 c.2)
  exact ⟨d, e ▸ l⟩
theorem mem_adjoin_of_forall_fixed (l : M ≤ k⟮x⟯) (e : ∀ s : Ge M, s.1 x = x → s.1 z = z) : z ∈ k⟮x⟯ := by
  have := isAlgebraic_adjoin_of_cv_of_le cv l
  have := hs_gal k⟮x⟯
  obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k⟮x⟯) z).2 fun g => by
    obtain ⟨s, f⟩ := exists_geometricGroup_eq_ringEquiv (M := M) g.toRingEquiv fun z m => g.commutes ⟨z, l m⟩
    exact (f z).symm.trans (e s ((f x).trans (g.commutes ⟨x, mem_adjoin_simple_self k x⟩)))
  exact w.2
omit [TopologicalSpace P] in
theorem GeneratesLevelField.eq (g : GeneratesLevelField h O x) (g' : GeneratesLevelField h O x') : k⟮x⟯ = k⟮x'⟯ :=
  adjoin_simple_eq_of_mem_of_mem₂ (mem_adjoin_of_forall_fixed cv g'.1 fun s o => (g.2 s).1 ((g'.2 s).2 o)) (mem_adjoin_of_forall_fixed cv g.1 fun s o => (g'.2 s).1 ((g.2 s).2 o))
theorem exists_conj_zeros_and_roots (l : M ≤ k⟮x⟯) (v : IsPlaceTrivialOnConstants k V) (w : IsPlaceTrivialOnConstants k W) (i : V.valuation x < 1) (j : W.valuation x < 1) {n : ℕ} (e : y ^ n = x) (f : z ^ n = x) :
    ∃ s : Ge M, s.1 x = x ∧ s.1 y = z ∧ ∀ t, s.1 t ∈ W ↔ t ∈ V := by
  have t := transcendental_of_le_adjoin_simple cv l
  obtain ⟨g, g1, g2, g3⟩ := MarkedLine.exists_ringEquiv_conj_valuationSubring (trdeg_eq_one_of_isCurve cv) (u := y) (t := z) (fun o => t (e ▸ o.pow n)) (A.place_algebraMap_mem v) (lt_of_pow_lt_pow_left' n (by rwa [← map_pow, e, one_pow]))
    (fun o => t (f ▸ o.pow n)) (A.place_algebraMap_mem w) (lt_of_pow_lt_pow_left' n (by rwa [← map_pow, f, one_pow]))
  have o : g x = x := by rw [← e, map_pow, g2, f, e]
  obtain ⟨s, u⟩ := exists_geometricGroup_eq_ringEquiv (M := M) g fun _ m => ringHom_fixes_of_mem_adjoin_simple (g := (g : F →+* F)) g1 o (l m)
  exact ⟨s, (u _).trans o, (u _).trans g2, fun t => u t ▸ g3 t⟩
theorem exists_inertia_apply_root_eq (l : M ≤ k⟮x⟯) (v : IsPlaceTrivialOnConstants k V) (i : V.valuation x < 1) {n : ℕ} (e : y ^ n = x) (f : z ^ n = x) :
    ∃ s : Ge M, s.1 x = x ∧ s.1 y = z ∧ ∀ t ∈ V, V.valuation (s.1 t - t) < 1 :=
  let ⟨s, u, u', w⟩ := exists_conj_zeros_and_roots cv l v v i i e f; ⟨s, u, u', (MarkedLine.stabilizes_iff_inertia (trdeg_eq_one_of_isCurve cv) v s).1 w⟩
theorem GeneratesLevelField.cl (g : GeneratesLevelField h O x) (G : IsGenusZeroSubgroup S O) (L : LayerProperties S O) (v : IsPlaceTrivialOnConstants k V) (w : IsPlaceTrivialOnConstants k W) (i : V.valuation x < 1) (j : W.valuation x < 1) (e : InertiaImage h V = Set.range a.1) :
    InertiaImage h W ≠ {1} ∧ ∀ b : Cusp₂ S, InertiaImage h W = Set.range b.1 → SameCuspClass O a b := by
  obtain ⟨s, u, -, f⟩ := exists_conj_zeros_and_roots cv g.1 v w i j (pow_one x) (pow_one x)
  have o := iv_eq_range_smul s f e ▸ cuspGenerator_mem_range L (h s • a)
  exact ⟨fun n => cuspGenerator_ne_one G L _ (by simpa [n] using o), fun b n => SameCuspClass.trans (.symm ⟨_, (g.2 s).2 u, rfl⟩) (cl_of_gn_mem_range G L (n ▸ o))⟩
omit cv [CharZero k] [IsAlgClosed F] [IsAlgClosed k] in
theorem exists_eq_const_mul_of_same_zero_pole (mb : RationalGeneratorsMoebiusRelated) (n : Transcendental k x) (e : k⟮x⟯ = k⟮y⟯) (v : IsPlaceTrivialOnConstants k V) (w : IsPlaceTrivialOnConstants k W) (i : V.valuation x < 1) (i' : V.valuation y < 1) (j : W.valuation x⁻¹ < 1) (j' : W.valuation y⁻¹ < 1) :
    ∃ c ≠ 0, y = algebraMap k F c * x := by
  obtain ⟨a, b, c, d, o, f⟩ := mb k F x y n e
  have u : ∀ {U : ValuationSubring F} {t : F}, U.valuation t < 1 → MarkedLine.HasValueAtPlace₄ U t (0 : k) := fun l => by simpa [MarkedLine.HasValueAtPlace₄] using l
  simp only [Algebra.smul_def] at f
  have x0 : x ≠ 0 := by simpa using sub_algebraMap_ne_zero_of_transcendental₅ n 0
  obtain rfl : b = 0 := by
    have := ((u i').mul v (A.place_valuation_add_sub_lt_one ((MarkedLine.hasValueAtPlace_algebraMap_const c).mul v (u i)) (MarkedLine.hasValueAtPlace_algebraMap_const d))).sub ((MarkedLine.hasValueAtPlace_algebraMap_const a).mul v (u i))
    rw [f, add_sub_cancel_left] at this
    simpa using (MarkedLine.hasValueAtPlace_algebraMap_const b).uniq v this
  have a0 : a ≠ 0 ∧ d ≠ 0 := by simpa using o
  have y0 : y ≠ 0 := by rintro rfl; simp [x0, a0.1] at f
  obtain rfl : c = 0 := by
    have := ((MarkedLine.hasValueAtPlace_algebraMap_const a).mul w (u j')).sub ((MarkedLine.hasValueAtPlace_algebraMap_const d).mul w (u j))
    rw [show algebraMap k F a * y⁻¹ - algebraMap k F d * x⁻¹ = algebraMap k F c by rw [map_zero] at f; field_simp; linear_combination -f] at this
    simpa using (MarkedLine.hasValueAtPlace_algebraMap_const c).uniq w this
  refine ⟨a / d, div_ne_zero a0.1 a0.2, ?_⟩
  rw [map_div₀, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero _).2 a0.2)]
  simpa using f
omit cv [CharZero k] [IsAlgClosed F] [IsAlgClosed k] in
theorem inertia_fixes_root_of_unit₂ (v : IsPlaceTrivialOnConstants k V) {s : Ge M} (i : ∀ t ∈ V, V.valuation (s.1 t - t) < 1) {n : ℕ} (n0 : n ≠ 0) (o : V.valuation (y ^ n) = 1) (e : s.1 (y ^ n) = y ^ n) : s.1 y = y := by
  have y0 : y ≠ 0 := by rintro rfl; simp [n0] at o
  exact (div_eq_one_iff_eq y0).1 (MarkedLine.eq_one_of_inertia_apply_eq_mul v i ((pow_eq_one_iff_left n0).1 (map_pow V.valuation y n ▸ o))
    (.of_pow n0.bot_lt (by rw [div_pow, ← map_pow, e, div_self (pow_ne_zero n y0)]; exact isAlgebraic_one)) (div_mul_cancel₀ _ y0).symm)
omit [CharZero k] [IsAlgClosed F] [IsAlgClosed k] [TopologicalSpace P] in
theorem ker_fixes_root_of_cuspidal_divisor (a0 : ∀ (U : Subgroup (Ge M)) e, IsOpen (U : Set (Ge M)) → (U.subgroupOf (O.comap h)).Normal → U.relIndex (O.comap h) = p ^ e →
      (∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → ∀ s : Ge M, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → s ∈ U) → h.ker ≤ U) {n : ℕ} (e : y ^ p ^ n = z) (f : ∀ s, h s ∈ O → s.1 z = z)
    (u : ∀ V, IsPlaceTrivialOnConstants k V → InertiaImage h V = {1} → V.valuation z = 1) (s : Ge M) (o : h s = 1) : s.1 y = y := by
  obtain rfl | y0 := eq_or_ne y 0
  · simp
  have := cv.2.2.2.1
  have w : ∀ s : O.comap h, (s.1.1 y / y) ^ p ^ n = 1 := fun s => by rw [div_pow, ← map_pow, e, f _ s.2, div_self (e ▸ pow_ne_zero _ y0)]
  let χ : O.comap h →* rootsOfUnity (p ^ n) F := .mk' (fun s => rootsOfUnity.mkOfPowEq _ (w s)) fun s t => Subtype.ext (Units.ext (by
    have := (hs_mem _).1 s.1.2 _ (.of_pow (NeZero.pos _) (w t ▸ isAlgebraic_one))
    change s.1.1 (t.1.1 y) / y = s.1.1 y / y * (t.1.1 y / y)
    have z0 : s.1.1 y ≠ 0 := by simpa using y0
    rw [← this, map_div₀]; field_simp))
  let U := (MulAction.stabilizer (F ≃ₐ[M] F) y).comap (Ge M).subtype
  have q : U.subgroupOf (O.comap h) = χ.ker := Subgroup.ext fun s => by
    rw [MonoidHom.mem_ker, Subtype.ext_iff, Units.ext_iff]; exact (div_eq_one_iff_eq y0).symm
  obtain ⟨m, c⟩ := IsPGroup.iff_card.1 (IsPGroup.to_subgroup (p := p) (fun t => ⟨n, Subtype.ext t.2⟩) χ.range)
  refine a0 U m (((MarkedLine.isLocallyConstant_algEquiv_apply₃ (A := M) y).comp_continuous continuous_subtype_val).isOpen_fiber y) (q ▸ inferInstance) (by rw [Subgroup.relIndex, q, Subgroup.index_ker, c]) (fun V v i t l => ?_) o
  have : h t ∈ InertiaImage h V := ⟨t, l, rfl⟩
  exact inertia_fixes_root_of_unit₂ v l (NeZero.ne _) (e ▸ u V v i) (e ▸ f t ((show h t = 1 from i.subset this) ▸ O.one_mem))
end ProPGrothendieck.AbsoluteGenusZero
