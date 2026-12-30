import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Kita
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConjugationExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CentralisingLifts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.ConstantsQuadraticExtension

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A
open scoped Classical
theorem exists_valuation_pow_eq_of_isAlgebraic {L K Γ : Type} [Field L] [Field K] [Algebra L K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ) {a : K} (a0 : a ≠ 0) (h : IsAlgebraic L a) :
    ∃ n ≠ 0, ∃ b : L, w a ^ n = w (algebraMap L K b) := by
  obtain ⟨P, P0, e⟩ := h
  rw [aeval_def, eval₂_eq_sum, sum_def] at e
  have c0 : ∀ i ∈ P.support, w (algebraMap L K (P.coeff i)) ≠ 0 := fun i m => by simpa using m
  have k : ∀ i j, j ∈ P.support → i < j → w (algebraMap L K (P.coeff i) * a ^ i) = w (algebraMap L K (P.coeff j) * a ^ j) → ∃ n ≠ 0, ∃ b : L, w a ^ n = w (algebraMap L K b) := fun i j m l o => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt l
    refine ⟨n + 1, by omega, P.coeff i / P.coeff (i + n + 1), ?_⟩
    rw [map_div₀, map_div₀, eq_div_iff (c0 _ m)]
    rw [map_mul, map_mul, map_pow, map_pow, add_assoc i, pow_add, mul_left_comm, mul_comm] at o
    rw [mul_left_cancel₀ (pow_ne_zero _ ((map_ne_zero w).2 a0)) o, mul_comm, add_assoc]
  obtain ⟨j, m, l⟩ := P.support.exists_max_image (fun i => w (algebraMap L K (P.coeff i) * a ^ i)) (support_nonempty.2 P0)
  by_contra n
  rw [← Finset.add_sum_erase _ _ m, add_eq_zero_iff_eq_neg] at e
  refine (w.map_sum_lt (g := w (algebraMap L K (P.coeff j) * a ^ j)) (by simpa [a0] using m) fun i o => ?_).ne' ((congrArg w e).trans (w.map_neg _))
  obtain ⟨o1, o2⟩ := Finset.mem_erase.1 o
  exact (l i o2).lt_of_ne fun q => n (o1.lt_or_gt.elim (k i j m · q) (k j i o2 · q.symm))
variable {k Q : Type} [Field k] [Group Q] [TopologicalSpace Q] (T : LocalGaloisTower k Q)
theorem tower_trdeg_eq_one {x : T.KK} (t : Transcendental k x) : Algebra.trdeg k T.KK = 1 := by
  obtain ⟨y, -, a⟩ := T.alg
  refine (AbsoluteGenusZero.N.trdeg_eq_of_isAlgebraic_intermediate k⟮y⟯).symm.trans (FourPuncturedLine.pt_tr fun o => t ?_)
  have := adjoin.finiteDimensional o.isIntegral
  exact (Algebra.IsAlgebraic.trans k k⟮y⟯ T.KK).1 x
theorem tower_isAlgebraic_adjoin_transcendental {x : T.KK} (t : Transcendental k x) : Algebra.IsAlgebraic k⟮x⟯ T.KK := (trdeg_eq_one_and_isAlgebraic_of_transcendental_mem (tower_trdeg_eq_one T t) _ (mem_adjoin_simple_self k x) t).2
theorem exists_valuation_sub_algebraMap_lt_one₅ [IsAlgClosed k] {V : ValuationSubring T.KK} (h : IsPlaceTrivialOnConstants k V) {a} (m : a ∈ V) : ∃ c : k, V.valuation (a - algebraMap k _ c) < 1 :=
  let ⟨y, _, _⟩ := T.alg; place_exists_residue y h m
variable [IsTopologicalGroup Q] [CompactSpace Q]
theorem exists_primitive_element_fixedField (V : Subgroup Q) (hV : IsOpen (V : Set Q)) : ∃ z ∈ fx k T.af V, fx k T.af V = (fx k T.af ⊤)⟮z⟯.restrictScalars k := by
  have := (section12_lemma17 T V hV).1
  have := galois_section12_lemma8 T
  obtain ⟨z, hz⟩ := Field.exists_primitive_element (fx k T.af ⊤) (extendScalars (section12_lemma16 T V))
  have f : extendScalars (section12_lemma16 T V) = (fx k T.af ⊤)⟮z.1⟯ := by rw [← lift_adjoin_simple, hz, lift_top]
  exact ⟨z, z.2, by rw [← f]; rfl⟩
theorem sum_orbit_mem_fixedField_top (y : T.KK) : ∑ a ∈ (isLocallyConstant_orbit_map₂ T.lin.2 y).range_finite.toFinset, a ∈ fx k T.af ⊤ := (section12_lemma24 T _).2 fun d => by
  rw [map_sum]
  refine Finset.sum_equiv (T.af d).toEquiv (fun w => ?_) fun _ _ => rfl
  simp only [Set.Finite.mem_toFinset]
  exact ⟨fun ⟨c, e⟩ => ⟨d * c, (section12_lemma20 ..).trans (congrArg _ e)⟩, fun ⟨c, e⟩ => ⟨d⁻¹ * c, (T.af d).injective (by rw [← section12_lemma20, mul_inv_cancel_left]; exact e)⟩⟩
theorem valuation_le_parameter_of_trivial_stabilizer [Infinite k] [TotallyDisconnectedSpace Q] {V : ValuationSubring T.KK} (pl : IsPlaceTrivialOnConstants k V) (ur : ∀ d, (∀ a, T.af d a ∈ V ↔ a ∈ V) → d = 1) {t : T.KK} (t1 : V.valuation t < 1)
    (ht : ∀ a ∈ fx k T.af ⊤, V.valuation a < 1 → V.valuation a ≤ V.valuation t) (z : T.KK) (z1 : V.valuation z < 1) : V.valuation z ≤ V.valuation t := by
  have := galois_section12_lemma8 T
  have cl : ∀ c, V.valuation (algebraMap k _ c) ≤ 1 := fun c => (V.valuation_le_one_iff _).2 (place_algebraMap_mem pl c)
  have gen : ∀ u, ∃ c : k, ∀ d, 1 ≤ V.valuation (T.af d u - algebraMap k _ c) ∧ V.valuation (T.af d u) ≤ V.valuation (T.af d u - algebraMap k _ c) := fun u => by
    obtain ⟨c, o⟩ := ((isLocallyConstant_orbit_map₂ T.lin.2 u).range_finite.biUnion (t := fun y => {c : k | V.valuation (y - algebraMap k _ c) < 1}) fun y _ => Set.Subsingleton.finite fun _ a _ b => place_residue_unique pl a b).exists_notMem
    refine ⟨c, fun d => ?_⟩
    have : 1 ≤ V.valuation (T.af d u - algebraMap k _ c) := not_lt.1 fun l => o (Set.mem_biUnion ⟨d, rfl⟩ l)
    exact ⟨this, by simpa using V.valuation.map_add_le le_rfl ((cl c).trans this)⟩
  obtain ⟨N, hN⟩ := SurfaceActionWeightCriterion.exists_openNormalSubgroup_fixes T.lin.2 z
  have : Finite (Q ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := Fintype.ofFinite (Q ⧸ N.toSubgroup)
  have mv : ∀ g, ∀ a ∈ fx k T.af N.toSubgroup, T.af g a ∈ fx k T.af N.toSubgroup := fun g a m => (section12_lemma19 T _ _).2 fun d o => by
    rw [← section12_lemma20, ← mul_inv_cancel_left g (d * g), section12_lemma20, ← mul_assoc, (section12_lemma19 T _ _).1 m _ (N.isNormal'.conj_mem' d o g)]
  have F : ∀ g, ∃ f ∈ fx k T.af N.toSubgroup, (∀ d, V.valuation (T.af d f) ≤ 1) ∧ 1 ≤ V.valuation f ∧ (g ∉ N.toSubgroup → V.valuation (T.af g f) ≤ V.valuation t) := fun g => by
    by_cases g1 : g ∈ N.toSubgroup
    · exact ⟨1, one_mem _, by simp, by simp, fun o => absurd g1 o⟩
    obtain ⟨u, u1, u2, u3⟩ : ∃ u ∈ fx k T.af N.toSubgroup, u ∈ V ∧ T.af g u ∉ V := by
      by_contra! H
      have it : ∀ n : ℕ, ∀ a ∈ fx k T.af N.toSubgroup, a ∈ V → T.af (g ^ n) a ∈ V := fun n a m o => by
        induction n with
        | zero => simpa using o
        | succ n ih => rw [pow_succ', section12_lemma20]; exact H _ (mv _ a m) ih
      obtain ⟨d, d1, d2⟩ := section12_lemma4 T N.toOpenSubgroup V (V.comap (T.af g : T.KK →+* T.KK)) fun a m => ⟨H a m, fun o => by
        have := it (N.toSubgroup.index - 1) _ (mv g a m) o
        rwa [← section12_lemma20, pow_sub_one_mul Subgroup.index_ne_zero_of_finite, (section12_lemma19 T _ _).1 m _ (N.toSubgroup.pow_index_mem g)] at this⟩
      exact g1 (by rw [eq_inv_of_mul_eq_one_left (ur (g * d) fun a => by rw [section12_lemma20]; exact d2 a)]; exact inv_mem d1)
    obtain ⟨c, hc⟩ := gen u
    have l : 1 < V.valuation (T.af g u - algebraMap k _ c) := (not_le.1 (mt (V.valuation_le_one_iff _).1 u3)).trans_le (hc g).2
    obtain ⟨n, n0, b, e⟩ := exists_valuation_pow_eq_of_isAlgebraic (L := fx k T.af ⊤) V.valuation (a := (T.af g u - algebraMap k _ c)⁻¹) (inv_ne_zero fun o => by simp [o] at l) (Algebra.IsAlgebraic.isAlgebraic _)
    have q : ∀ d, V.valuation (T.af d ((u - algebraMap k _ c)⁻¹ ^ n)) = (V.valuation (T.af d u - algebraMap k _ c))⁻¹ ^ n := fun d => by
      rw [map_pow, map_inv₀, map_sub, T.lin.1, map_pow, map_inv₀]
    rw [map_inv₀] at e
    refine ⟨(u - algebraMap k _ c)⁻¹ ^ n, pow_mem (inv_mem (sub_mem u1 (IntermediateField.algebraMap_mem _ c))) n, fun d => (q d).trans_le (pow_le_one' (inv_le_one_of_one_le₀ (hc d).1) n), ?_, fun _ => ?_⟩
    · have := (hc 1).1
      rw [map_one, RingAut.one_apply] at this
      rw [map_pow, map_inv₀, le_antisymm ((V.valuation_le_one_iff _).2 (sub_mem u2 (place_algebraMap_mem pl c))) this, inv_one, one_pow]
    · rw [q, e]
      exact ht _ b.2 (e.symm.trans_lt (pow_lt_one₀ zero_le (inv_lt_one_of_one_lt₀ l) n0))
  choose f f1 f2 f3 f4 using F
  obtain ⟨c, hc⟩ := gen z
  have c1 : V.valuation (z - algebraMap k _ c) = 1 := le_antisymm (V.valuation.map_sub_le z1.le (cl c)) (by simpa using (hc 1).1)
  have zN := (section12_lemma19 T N.toSubgroup z).2 hN
  obtain ⟨y, y1, y2, y3⟩ : ∃ y ∈ fx k T.af N.toSubgroup, V.valuation y = V.valuation z ∧ ∀ g ∉ N.toSubgroup, V.valuation (T.af g y) ≤ V.valuation t := by
    refine ⟨z / (z - algebraMap k _ c) * ∏ q : Q ⧸ N.toSubgroup, f q.out, mul_mem (div_mem zN (sub_mem zN (IntermediateField.algebraMap_mem _ c))) (prod_mem fun q _ => f1 _), ?_, fun g o => ?_⟩
    · rw [map_mul, map_div₀, c1, div_one, map_prod, Finset.prod_eq_one fun q _ => le_antisymm (by simpa using f2 _ 1) (f3 _), mul_one]
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
    have := f4 _ (e ▸ fun m => o ((Subgroup.mul_mem_cancel_right _ n.2).1 m) : (g : Q ⧸ N.toSubgroup).out ∉ N.toSubgroup)
    rw [congrArg T.af e, section12_lemma20, (section12_lemma19 T _ _).1 (f1 _) _ n.2] at this
    rw [map_mul, map_div₀, map_sub, T.lin.1, map_prod, map_mul, map_div₀, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (g : Q ⧸ N.toSubgroup))]
    exact mul_le_of_le_one_of_le (div_le_one_of_le₀ (hc g).2 zero_le) (mul_le_of_le_of_le_one this (Finset.prod_le_one' fun q _ => f2 _ g))
  have s := sum_orbit_mem_fixedField_top T y
  rw [← Finset.add_sum_erase _ _ ((Set.Finite.mem_toFinset _).2 (show y ∈ Set.range fun d => T.af d y from ⟨1, by simp⟩))] at s
  have r1 : V.valuation (∑ a ∈ (isLocallyConstant_orbit_map₂ T.lin.2 y).range_finite.toFinset.erase y, a) ≤ V.valuation t := V.valuation.map_sum_le fun a m => by
    obtain ⟨o, m⟩ := Finset.mem_erase.1 m
    obtain ⟨g, rfl⟩ := (Set.Finite.mem_toFinset _).1 m
    exact y3 g fun i => o ((section12_lemma19 T _ _).1 y1 g i)
  simpa only [add_sub_cancel_right, y2] using V.valuation.map_sub_le (ht _ s (V.valuation.map_add_lt (y2 ▸ z1) (r1.trans_lt t1))) r1
end ProPGrothendieck.CurveTowers.T.L
