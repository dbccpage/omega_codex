import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PuncturedLine
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.Combined
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.UnramifiedAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open ProPGrothendieck.MarkedLine
theorem add_eq_add_of_Km_Kz {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {ζ y : ℕ → Ω} (ep : IsCompatiblePrimitiveRootSystem₄ p ζ) (s : Ω →+* Ω) {c f1 f2 f3 f4 : Ω} {t w1 w2 w3 w4 : ℤ_[p]}
    (e : c * (f1 * f2) = f3 * f4) (n3 : f3 ≠ 0) (n4 : f4 ≠ 0) (y1 : ∀ m, y m ^ p ^ m = c) (y2 : Km p ζ t s y) (k1 : MovesRootsByKummerValue p ζ w1 s f1) (k2 : MovesRootsByKummerValue p ζ w2 s f2) (k3 : MovesRootsByKummerValue p ζ w3 s f3) (k4 : MovesRootsByKummerValue p ζ w4 s f4) :
    t + (w1 + w2) = w3 + w4 := by
  choose r hr using fun (f : Ω) m => IsAlgClosed.exists_pow_nat_eq f (pow_pos hp.out.pos m)
  have z : ∀ {u f : Ω} {m}, u ^ p ^ m = f → f ≠ 0 → u ≠ 0 := fun h o w => o (by rw [← h, w, zero_pow (pow_pos hp.out.pos _).ne'])
  have a := fun m a b => (((rootsOfUnity_holds p Ω).2 ζ ep).2.1 m a b).1
  have b : ∀ m, (y m * (r f1 m * r f2 m)) ^ p ^ m = f3 * f4 := fun m => by rw [mul_pow, mul_pow, y1, hr, hr, e]
  refine hasKummerValue_unique (r := fun m => y m * (r f1 m * r f2 m)) (σ := s) ep (fun m => z (b m) (mul_ne_zero n3 n4)) (fun m => ?_) fun m => ?_
  · simp only [map_mul s, y2 m, k1 m _ (hr _ m), k2 m _ (hr _ m), a]; ring
  · have := k4 m (y m * (r f1 m * r f2 m) / r f3 m) (by rw [div_pow, b, hr, mul_div_cancel_left₀ _ n3])
    have o := z (hr f3 m) n3
    rw [map_div₀, div_eq_iff ((map_ne_zero s).2 o), k3 m _ (hr _ m)] at this
    simp only [this, a]; field_simp
theorem exists_conjugators_with_character_values {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
    (mk : IsProPPuncturedSphereGroup p x) (pp : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) (n4 : 3 < n) {c : MulAut Q} (st : PreservesMarks p x c 1) (v : Fin n → Fin n → ℤ_[p])
    (h0 : ∀ i i' j k, MarkedLine.MarkIndicesDistinct i i' j k → ka p x i i' j k c = v i j - v i k - (v i' j - v i' k)) : ∃ (q : Q) (t : Fin n → Q), ∀ i, q * c (x i) * q⁻¹ = t i * x i * (t i)⁻¹ ∧
      ∀ l : Q →* Multiplicative ℤ_[p], Continuous l → (l (t i)).toAdd = ∑ j, v i j * (l (x j)).toAdd := by
  classical
  obtain ⟨-, u, hu⟩ := st
  obtain ⟨pz, lf, -, -, -, hk⟩ := markedLine_G1 p Q n x mk pp
  let o : Fin n := ⟨2, by omega⟩
  choose L hL using fun j => (lf j o).exists
  have D : ∀ j k l, IsMarkDifferenceCharacter p x j k l → ∀ y, (l y).toAdd = (L j y).toAdd - (L k y).toAdd := fun j k l h y => by
    rw [(lf j k).unique h (y₂ := L j / L k) ⟨(hL j).1.div' (hL k).1, fun m => by simp [(hL _).2]⟩]; simp
  have U : ∀ i, c (x i) = u i * x i * (u i)⁻¹ := fun i => by
    obtain ⟨e, -, a, b⟩ := hu i
    rw [a] at b; conv_rhs => rw [b]
    group
  let a := fun i j => (L j (u i)).toAdd - v i j
  have A : ∀ i i' j k, i ≠ j → i ≠ k → i' ≠ j → i' ≠ k → a i j - a i k = a i' j - a i' k := fun i i' j k a1 a2 a3 a4 => by
    obtain ⟨l, h, -⟩ := lf j k
    have := (hk i i' j k ⟨a1, a2, a3, a4⟩).1 c 1 u l hu h
    rw [h0 i i' j k ⟨a1, a2, a3, a4⟩, D j k l h, D j k l h] at this
    simp only [a]; linear_combination -this
  have E : ∀ s : Finset (Fin n), s.card < n → ∃ i, i ∉ s := fun s h => by
    by_contra! H; rw [Finset.eq_univ_of_forall H] at h; simp at h
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ_[p], ∀ i j k, i ≠ j → i ≠ k → a i j + d j = a i k + d k := by
    choose f hf using fun j => E {j, o} (Finset.card_le_two.trans_lt (by omega))
    refine ⟨fun j => a (f j) o - a (f j) j, fun i j k a1 a2 => ?_⟩
    obtain ⟨m, hm⟩ := E {j, k, o} (Finset.card_le_three.trans_lt n4)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm hf
    linear_combination A i m j k a1 a2 hm.1 hm.2.1 + A m _ j o hm.1 hm.2.2 (hf j).1 (hf j).2 - A m _ k o hm.2.1 hm.2.2 (hf k).1 (hf k).2
  choose P hP _ using pz
  choose f hf using fun j => E {j} (by simp; omega)
  simp only [Finset.mem_singleton] at hf
  have q : ∀ j, (L j (List.ofFn fun m => P (x m) (d m)).prod).toAdd = d j - d o := fun j => by
    simp [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod, toAdd_map_eq_mul_of_padicPow (hP _ _) (hL j).1, (hL j).2, mul_sub]
  refine ⟨(List.ofFn fun m => P (x m) (d m)).prod, fun i => (List.ofFn fun m => P (x m) (d m)).prod * u i * P (x i) (a i (f i) + d (f i) - a i i - d i), fun i => ⟨?_, fun l h => ?_⟩⟩
  · obtain ⟨e, ec, e1, e2⟩ := hP (x i) (a i (f i) + d (f i) - a i i - d i)
    simp only [U, ← e2, mul_inv_rev, mul_assoc, mul_right_inj]
    rw [← e1, ← mul_assoc (e _) (e _), ← map_mul, mul_comm _ (Multiplicative.ofAdd 1), map_mul, mul_assoc, mul_inv_cancel_left]
  have w : ∀ j, d j + a i j + (if i = j then a i (f i) + d (f i) - a i i - d i else 0) = a i (f i) + d (f i) := fun j => by
    split_ifs with h
    · subst h; ring
    · linear_combination hd i j (f i) h (Ne.symm (hf i))
  have z : ∑ j, (l (x j)).toAdd = 0 := by simpa [map_list_prod, List.map_ofFn, List.prod_ofFn, toAdd_prod] using congrArg (fun y => (l y).toAdd) mk.2.1
  have g : ∀ y, (l y).toAdd = ∑ j, (l (x j)).toAdd * (L j y).toAdd := fun y => by
    have k : ∀ y, ((∏ j, (g1_m (l (x j)).toAdd).comp (L j)) y).toAdd = ∑ j, (l (x j)).toAdd * (L j y).toAdd := fun y => by simp [toAdd_prod, padicMulHom_apply]
    rw [← k, g1_ext (MarkedLine.marksGenerate_holds p Q n x mk pp).1 h (g := ∏ j, (g1_m (l (x j)).toAdd).comp (L j))
      ((continuous_finsetProd .univ fun j _ => (g1_mc (l (x j)).toAdd).comp (hL j).1).congr fun y => by simp) fun m => Multiplicative.toAdd.injective (by
        rw [k]; simp only [(hL _).2, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z]; simp)]
  rw [g, ← sub_zero (∑ j, v i j * _), ← mul_zero (v i o), ← z, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, mul_comm, D _ _ _ (hL j)]
  congr 1
  simp only [map_mul, toAdd_mul, q, toAdd_map_eq_mul_of_padicPow (hP _ _) (hL _).1, (hL _).2, mul_sub, mul_ite, mul_one, mul_zero]
  have := (w j).trans (w o).symm
  simp only [a] at this ⊢
  linear_combination this
open IntermediateField Polynomial in
set_option maxHeartbeats 800000 in
theorem genusZero_ML0_holds : SurfaceActionLimitTower.PuncturedLineExamples := by
  classical
  intro p n hp h2 h3 H
  have := Fact.mk hp
  obtain ⟨Ω, _, _, _, t, o, _⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℚ_[p] Ω) (_ : IsAlgClosed Ω) (t : Ω), Transcendental ℚ_[p] t ∧ Algebra.IsAlgebraic ℚ_[p]⟮t⟯ Ω := by
    refine ⟨AlgebraicClosure (RatFunc ℚ_[p]), _, inferInstance, inferInstance, algebraMap (RatFunc ℚ_[p]) _ RatFunc.X,
      (transcendental_algebraMap_iff (algebraMap (RatFunc ℚ_[p]) _).injective).2 RatFunc.transcendental_X, isAlgebraic_intermediateField_of_algebraMap_mem (A := RatFunc ℚ_[p]) _ fun r => ?_⟩
    have := (IntermediateField.mem_map _ (f := IsScalarTower.toAlgHom ℚ_[p] (RatFunc ℚ_[p]) (AlgebraicClosure (RatFunc ℚ_[p])))).2 ⟨r, RatFunc.adjoin_X.ge trivial, rfl⟩
    rwa [adjoin_map, Set.image_singleton] at this
  have sp := (charZero_and_subPadic_of_finiteDimensional p ℚ_[p]).2
  obtain ⟨Q, _, _, _, _, _, _, x, mk, hP⟩ := mk_ex p (n := n + 1) (by omega) o sp
  have cv := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t o
  have := isAlgClosure_of_isAlgClosed_of_isAlgebraic cv.2.2.2.1
  obtain ⟨z, hz⟩ : ∃ z : ℚ_[p]⟮t⟯, z.1 = t := ⟨AdjoinSimple.gen _ t, rfl⟩
  have zt : Transcendental ℚ_[p] z := fun h => o (hz ▸ isAlgebraic_iff.1 h)
  have zc : ∀ c, algebraMap _ Ω (z - algebraMap ℚ_[p] _ c) = t - algebraMap ℚ_[p] Ω c := fun c => congrArg (· - algebraMap ℚ_[p] Ω c) hz
  obtain ⟨e, e1⟩ : ∃ e : Fin (n + 1) → ℚ_[p], Function.Injective e := ⟨fun i => i.1, fun a b h => Fin.ext (Nat.cast_injective h)⟩
  obtain ⟨i0, g0⟩ : ∃ i, i = Fin.last n := ⟨_, rfl⟩
  obtain ⟨a, a0, a1⟩ : ∃ a : Fin (n + 1) → ℚ_[p]⟮t⟯, a i0 = z ∧ ∀ i ≠ i0, a i = algebraMap _ _ (e i) := ⟨fun i => if i = i0 then z else algebraMap _ _ (e i), if_pos rfl, fun _ h => if_neg h⟩
  have r0 : ∀ i, z - algebraMap _ _ (e i) ≠ 0 := fun i h => zt (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap _)
  obtain ⟨D, fD, hD⟩ : ∃ D : Set (ValuationSubring ℚ_[p]⟮t⟯), D.Finite ∧ ∀ U, IsPlaceTrivialOnConstants ℚ_[p] U → (U.comap (algebraMap _ Ω) ∉ D ↔ ∀ i, U.valuation (t - algebraMap _ Ω (e i)) = 1) := by
    refine ⟨_, Set.finite_iUnion fun i => (rationalPointDecomposition_holds _ Ω _ _ ⊤ cv).2.2 _ (r0 i), fun U u => Set.mem_iUnion.not.trans (not_exists.trans (forall_congr' fun i => ?_))⟩
    refine (and_iff_right fun c => u.2 _ (isAlgebraic_algebraMap c)).not.trans ?_
    rw [not_not, le_antisymm_iff, le_antisymm_iff, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← not_lt, ← not_lt, cm_lt, ValuationSubring.mem_comap, zc]
  replace cv : Cv ℚ_[p]⟮t⟯ D := ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, fD⟩
  have un : ∀ U : ValuationSubring Ω, IsPlaceTrivialOnConstants ℚ_[p] U → ∀ i j, i ≠ j → (i = i0 → U.valuation (t - algebraMap _ Ω (e j)) = 1) → (j = i0 → U.valuation (t - algebraMap _ Ω (e i)) = 1) →
      U.valuation ((a i).1 - a j) = 1 := fun U u i j h d1 d2 => by
    obtain rfl | b := eq_or_ne i i0
    · rw [a0, a1 j h.symm, hz]; exact d1 rfl
    obtain rfl | c := eq_or_ne j i0
    · rw [a0, a1 i b, hz, Valuation.map_sub_swap]; exact d2 rfl
    rw [a1 i b, a1 j c]
    exact ((hasValueAtPlace_algebraMap_const _).sub (hasValueAtPlace_algebraMap_const _)).one u (sub_ne_zero.2 (e1.ne h))
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] Ω).injective
  obtain ⟨ζ, ⟨T⟩⟩ := ty_holds₂ p Q _ x mk hP _ Ω (vs_holds₂ p _ _ (fg_top_iff.2 (essFiniteType_iff.2 cv.1)) sp) a fun i j h => by_contra fun r => by
    obtain rfl | b := eq_or_ne i i0
    · exact r0 j (by rw [← a0, h, a1 j (Ne.symm r), sub_self])
    obtain rfl | c := eq_or_ne j i0
    · exact r0 i (by rw [← a0, ← h, a1 i r, sub_self])
    exact r (e1 ((algebraMap ℚ_[p] ℚ_[p]⟮t⟯).injective (by rw [← a1 i b, h, a1 j c])))
  have tz := ti_holds₂ p ℚ_[p] Ω _ z ζ (hz.symm ▸ rfl) zt T.ep
  obtain ⟨E, _, _, _, _, _, j, π, j1, j2, π1, π2, k, R⟩ := exists_group_extension_of_markedLine_action T
  obtain ⟨B, g⟩ := markedLineOuterActionExists_holds p Q _ x mk hP _ Ω _ _ T
  have : j.range.Normal := k ▸ inferInstance
  obtain ⟨ρ, r⟩ := exists_conj_mulAut_hom_of_range_normal j2
  have S : ∀ e, PreservesMarks p x (ρ e) (ck p (π e)) := fun e => by
    obtain ⟨f, f1, f2⟩ := (g _ _).1 ((R _ _).1 ⟨e, rfl, r e⟩)
    exact f1 ▸ DFunLike.coe_injective f2 ▸ B.st f
  have pw := (markedLine_G1 p Q _ x mk hP).1
  have pj : ∀ q, π (j q) = 1 := fun q => k.ge ⟨q, rfl⟩
  choose _ u u1 u2 _ using fun i => (pw (x i) 1).exists
  refine H p ℚ_[p] Ω Q E _ D n x j π u h2 h3 cv mk hP j1 j2 π1 π2 k (fun U ⟨u, d⟩ s i => ?_) (fun i => ⟨u1 i, u2 i, fun e => ?_⟩) rfl rfl (g0 ▸ fun i b => ?_)
  · have m : t ∈ U := by simpa using add_mem ((U.valuation_le_one_iff _).1 ((hD U u).1 d i0).le) (u.2 _ (isAlgebraic_algebraMap (e i0)))
    obtain ⟨c, c1, q, c2⟩ := exists_ac_io_id_of_distinct_residues cj_holds₂ markedLineOuterActionExists_holds kq_holds ty_holds₂ ti_holds₂ rootsOfUnity_holds mk hP o T u m (fun i => (eq_or_ne i i0).elim (fun h => by rwa [h, a0, hz]) fun h => a1 i h ▸ u.2 _ (isAlgebraic_algebraMap (e i)))
      (fun i j h => by_contra fun r => h.ne (un U u i j r (fun _ => (hD U u).1 d _) fun _ => (hD U u).1 d _)) i
    obtain ⟨f, rfl, f2⟩ := (R _ _).2 c1
    exact ⟨(j q)⁻¹ * f, by simp [pj], fun y => by rw [mul_assoc, eq_mul_inv_iff_mul_eq.1 (f2 y) |>.symm, c2]; simp [mul_assoc]⟩
  · obtain ⟨w, h⟩ := (S e).2
    exact ⟨w i, by rw [← r, ← ck, (pw _ _).unique ⟨u i, u1 i, u2 i, rfl⟩ (h i)]; simp [mul_assoc]⟩
  obtain ⟨⟨V, v1, v2⟩, v3⟩ := tz.2.2 _ (isAlgebraic_algebraMap (e i))
  obtain ⟨s, s1, s2⟩ := (v3 V v1 v2).2.1 1
  obtain ⟨f, f1⟩ := π2 s.1
  have c0 : ∀ {i j}, i ≠ j → (a i).1 - a j ≠ 0 := fun h => sub_ne_zero.2 (Subtype.val_injective.ne (T.inj.ne h))
  obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → Fin (n + 1) → ℤ_[p], w = fun c d => if c = i ∧ d = i0 ∨ c = i0 ∧ d = i then 1 else 0 := ⟨_, rfl⟩
  have kz : ∀ {c d}, c ≠ d → MovesRootsByKummerValue p ζ (w c d) s.1 ((a c).1 - a d) := fun {c d} h => by
    simp only [hw]
    split_ifs with l
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := l
      · exact fun m y y1 => by simpa using s2 m (-y) (by rw [((hp.odd_of_ne_two h2).pow).neg_pow, y1, neg_sub, a0, a1 c b]; rfl)
      · rw [a0, a1 d b]; exact s2
    obtain ⟨κ, -, k1, k2⟩ := tz.1 _ (c0 h) fun s => s.1.commutes (a c - a d)
    have y : ∀ c ≠ i, V.valuation (t - algebraMap _ Ω (e c)) = 1 := fun c h => hz ▸ (HasValueAtPlace₄.sub v2 (hasValueAtPlace_algebraMap_const _)).one v1 (sub_ne_zero.2 (e1.ne h.symm))
    exact (k1 s 0).2 (by rw [k2 V v1 (un V v1 c d h (fun o => y d fun r => l (.inr ⟨o, r⟩)) fun o => y c fun r => l (.inl ⟨r, o⟩)) s s1]; rfl)
  obtain ⟨q, τ, h⟩ := exists_conjugators_with_character_values mk hP (by omega) (cyclotomic_eq_one_of_mem_geometricGalois p s.2 ▸ f1 ▸ S f) (fun c d => -w c d) fun c c' d d' q => by
    obtain ⟨y, y1, y2⟩ := (kq_holds p Q _ x mk hP _ Ω _ _ T).2 _ _ _ _ q
    have := add_eq_add_of_Km_Kz T.ep (s.1 : Ω →+* Ω) (by
      have := c0 q.1; have := c0 q.2.2.2
      simp only [cr, map_div₀, map_mul, map_sub, IntermediateField.algebraMap_apply]; field_simp) (c0 q.2.2.1) (c0 q.2.1) y1 (y2 _ _ ((R _ _).1 ⟨f, f1, r f⟩))
      (kz q.2.2.2) (kz q.1) (kz q.2.2.1) (kz q.2.1)
    linear_combination this
  refine ⟨j q * f, τ, -1, by rw [map_mul, pj, one_mul, f1]; exact s.2, by simp, fun c => ⟨by rw [← (h c).1, map_mul, map_mul, r, map_inv]; group, fun l l1 => ?_⟩⟩
  rw [(h c).2 l l1, hw]
  split_ifs with b1 b2
  · simp [b1, b]
  · simp [b2, b.symm]
  · simp [b1, b2]
end ProPGrothendieck.SurfaceGroupOuterActions.K
