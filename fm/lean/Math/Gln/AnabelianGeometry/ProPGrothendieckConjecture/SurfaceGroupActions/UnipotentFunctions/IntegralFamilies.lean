import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.OpenSubgroupsFree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.FiniteImageAtOrigin

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix MvPowerSeries ProPGrothendieck.SurfaceGroupOuterActions.M
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n] {Y : Fr p} (T : Y.F →ₗ[ℂ_[p]] Y.F)
open Filter in
theorem in_tr (an : LogarithmConvergenceBounds₂) (r : Y.Q →* Matrix n n ℂ_[p]) (c : ∀ k l, IsLocallyConstant fun q => r q k l) : ∃ P : GL n ℂ_[p], ∀ q k l, ‖(P⁻¹.1 * r q * P.1 - 1) k l‖ < 1 := by
  have d : ∀ (l : List Y.Q) i j y, IteratedDifference₂ l (r · i j) y = ((l.reverse.map (r · - 1)).prod * r y) i j := fun l => by
    induction l with
    | nil => simp [IteratedDifference₂]
    | cons a l h => simp [IteratedDifference₂, h, mul_assoc, sub_mul, mul_sub]
  have o : IsOpen (r.ker : Set Y.Q) := by
    convert isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun l => (c k l).isOpen_fiber ((1 : Matrix n n ℂ_[p]) k l)
    exact Set.ext fun q => by simp only [Set.mem_iInter]; exact Matrix.ext_iff.symm
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨N, h⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => show ∀ᶠ N : ℕ in atTop, ∀ l : List Y.Q, l.length = N + 1 → ‖IteratedDifference₂ l (r · i j) 1‖ ≤ ‖(p : ℂ_[p])‖ by
    obtain ⟨M, δ, x, -, y⟩ := ((an p Y).2 r.ker 1 o).1 _ ⟨(c i j).continuous, fun l e u => funext fun y => by
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
      simp [d, show r a = 1 from u a (by simp)]⟩
    by_cases z : 0 ≤ δ
    · exact ((((tendsto_pow_atTop_nhds_zero_of_lt_one z x).comp (tendsto_add_atTop_nat 1)).const_mul M).eventually_le_const (by simpa using p0)).mono fun N u l e =>
        (y l 1).trans (e ▸ u)
    obtain rfl : M = 0 := by
      have := (norm_nonneg _).trans (y [] 1)
      have := (norm_nonneg _).trans (y [1] 1)
      simp only [List.length_nil, pow_zero, mul_one, List.length_singleton, pow_one] at *
      nlinarith
    exact .of_forall fun N l _ => (y l 1).trans (by simp)).exists
  obtain ⟨w, e⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) N.succ_pos
  have w0 : w ≠ 0 := fun z => p0 (by simp [← e, z])
  have w1 : ‖w‖ < 1 := lt_of_pow_lt_pow_left₀ N.succ zero_le_one (by
    rw [← norm_pow, e, one_pow, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  obtain ⟨P, u⟩ := in_lat (Set.range fun q => w⁻¹ • (r q - 1)) (by
    rw [Set.range_comp' (fun A => w⁻¹ • (A - 1)) r]
    exact ((Set.Finite.pi' fun k => Set.Finite.pi' fun l => (c k l).range_finite).subset (by rintro _ ⟨q, rfl⟩ k l; exact ⟨q, rfl⟩)).image _) N fun l x i j => by
      obtain ⟨l, rfl⟩ := (Set.rangeFactorization_surjective.list_map.comp List.reverse_surjective) l
      have := h i j l (by simpa using x)
      rw [d, map_one, mul_one] at this
      rw [Function.comp, List.map_map]
      show ‖(List.map ((w⁻¹ • ·) ∘ (r · - 1)) l.reverse).prod i j‖ ≤ 1
      rw [← List.map_map, ← List.smul_prod, Matrix.smul_apply, norm_smul, show List.length _ = N + 1 by simpa using x,
        inv_pow, e, norm_inv]
      exact inv_mul_le_one_of_le₀ this (norm_nonneg _)
  refine ⟨P, fun q k l => ?_⟩
  rw [show P⁻¹.1 * r q * P.1 - 1 = w • (P⁻¹.1 * w⁻¹ • (r q - 1) * P.1) by simp [smul_smul, w0, mul_sub, sub_mul], Matrix.smul_apply, norm_smul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) w1 (u _ ⟨q, rfl⟩ k l)
theorem in_gen (an : LogarithmConvergenceBounds₂) (h : ∀ ρ : Y.Q →* Matrix n n (PS p σ), IsIntegralFamily₂ ρ → HasFiniteImageAtOrigin₂ ρ → IsInnerUpToScalar₂ ρ (cw T ρ)) (R : Y.Q →* Matrix n n (PS p σ))
    (c : ∀ k l I, (Continuous fun q => R q k l I) ∧ ∀ q, ‖R q k l I‖ ≤ 1) (f : HasFiniteImageAtOrigin₂ R) : IsInnerUpToScalar₂ R (cw T R) := by
  obtain ⟨P, u⟩ := in_tr an ((constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p]).toMonoidHom.comp R) f
  obtain ⟨M, m⟩ := (Set.finite_range fun x : n × n × n × n => ‖P⁻¹.1 x.1 x.2.1 * P.1 x.2.2.1 x.2.2.2‖).bddAbove
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] (inv_pos.2 (lt_max_of_lt_left zero_lt_one : 0 < max 1 M))
  have t2 : ‖t‖ ≤ 1 := t1.le.trans (inv_le_one_of_one_le₀ (le_max_left _ _))
  obtain ⟨φ, e⟩ : ∃ φ : GL n ℂ_[p] → ℂ_[p] → Matrix n n (PS p σ) →+* Matrix n n (PS p σ), ∀ P t D, φ P t D = P⁻¹.1.map C * D.map (rescale fun _ => t) * P.1.map C :=
    ⟨fun P t => (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (GeneralLinearGroup.map (C : ℂ_[p] →+* PS p σ) P⁻¹))).comp (rescale fun _ => t).mapMatrix, fun _ _ _ => rfl⟩
  have v : ∀ q k l, φ P t (R q) k l 0 = (P⁻¹.1 * (R q).map constantCoeff * P.1) k l := fun q k l => by
    simp only [e, in_co, mul_apply, Finset.sum_mul, Finsupp.prod_zero_index, mul_one]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have o : ∀ k l, (1 : Matrix n n (PS p σ)) k l 0 = (1 : Matrix n n ℂ_[p]) k l := fun k l => congrFun₂ (map_one (constantCoeff.mapMatrix : _ →+* Matrix n n ℂ_[p])) k l
  refine (h ((φ P t).toMonoidHom.comp R) (fun k l I => ⟨?b, fun q => ⟨?c, (congrArg norm (congrArg₂ (· - ·) (v q k l) (o k l))).trans_lt (u q k l)⟩⟩) fun k l => ?d).elim fun s z => ?a
  rotate_right
  · obtain ⟨Z, s0, z⟩ := z
    have b : ∀ D, φ P⁻¹ t⁻¹ (φ P t D) = D := fun D => by
      have : ∀ A : Matrix n n ℂ_[p], (A.map C).map (rescale fun _ : σ => t⁻¹) = A.map C := fun A => Matrix.ext fun i j => MvPowerSeries.ext fun I => by
        classical
        simp only [map_apply, coeff_rescale, coeff_C]; split_ifs with y <;> simp [y]
      rw [e, e, Matrix.map_mul, Matrix.map_mul, this, this, map_map, ← RingHom.coe_comp, ← rescale_mul, show _ * _ = (1 : σ → ℂ_[p]) from
        funext fun _ => mul_inv_cancel₀ (norm_pos_iff.1 t0), rescale_one, inv_inv, ← mul_assoc, ← mul_assoc, mul_assoc _ (P.1.map C), ← Matrix.map_mul]
      simp
    refine ⟨rescale (fun _ => t⁻¹) s, φ P⁻¹ t⁻¹ Z, fun y => s0 ?_, fun q => ?_⟩
    · simpa [rescale_rescale, show (fun _ : σ => t⁻¹) * (fun _ => t) = 1 from funext fun _ => inv_mul_cancel₀ (norm_pos_iff.1 t0)] using congrArg (rescale fun _ => t) y
    have w : cw T ((φ P t).toMonoidHom.comp R) q = φ P t (cw T R q) := Matrix.ext fun k l => funext fun I => by
      show T (fun y => φ P t (R y) k l I) q = _
      simp only [e, in_co]
      rw [show (fun y => ∑ j, ∑ i, _ * R y i j I) = ∑ j, ∑ i, (P⁻¹.1 k i * P.1 j l * I.prod fun _ m => t ^ m) • fun y => R y i j I from
        funext fun y => by simp only [Finset.sum_apply]; rfl]
      simp only [map_sum, map_smul, Finset.sum_apply]; rfl
    have := congrArg (φ P⁻¹ t⁻¹) (z q)
    rw [w, map_sub, map_mul, map_mul, show φ _ _ (MonoidHom.comp _ R q) = _ from b (R q), e, Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, smul_mul_assoc, ← e, b] at this
    exact this
  · show Continuous fun q => φ P t (R q) k l I
    simp only [e, in_co]
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (c i j I).1.const_mul _
  · show ‖φ P t (R q) k l I‖ ≤ 1
    obtain rfl | y := eq_or_ne I 0
    · rw [v, ← sub_add_cancel (_ * P.1) 1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (u q k l).le (by rw [one_apply]; split_ifs <;> simp))
    rw [e, in_co]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
    rw [norm_mul, norm_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum, norm_pow]
    exact mul_le_one₀ ((mul_le_mul ((m ⟨(k, i, j, l), rfl⟩).trans (le_max_right 1 M)) ((pow_le_of_le_one t0.le t2 (mt (Finsupp.degree_eq_zero_iff I).1 y)).trans t1.le)
      (by positivity) (by positivity)).trans mul_inv_le_one) (norm_nonneg _) ((c i j I).2 q)
  · exact (funext (v · k l) : _ = _) ▸ (((IsLocallyConstant.iff_eventually_eq fun q => (R q).map constantCoeff).2 fun q => (Filter.eventually_all.2 fun i =>
      Filter.eventually_all.2 fun j => (f i j).eventually_eq q).mono fun _ => Matrix.ext).comp fun A => (P⁻¹.1 * A * P.1) k l :)
theorem integralFamilies_of_analytic (an : LogarithmConvergenceBounds₂) : mIN := by
  classical
  intro p _ Y T V o h σ n _ _ _ _ ρ f
  have := V.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (Y.Q ⧸ V)
  obtain ⟨s, s1, s2⟩ : ∃ s : Y.Q ⧸ V → Y.Q, (∀ x, (s x : Y.Q ⧸ V) = x) ∧ s (1 : Y.Q) = 1 :=
    ⟨fun x => if x = (1 : Y.Q) then 1 else x.out, fun x => by dsimp only; split_ifs with e <;> simp [e], if_pos rfl⟩
  obtain ⟨E, e⟩ : ∃ E : Y.Q → Matrix n n (PS p σ), ∀ q, E q = if h : q ∈ V then ρ ⟨q, h⟩ else 0 := ⟨_, fun _ => rfl⟩
  have e0 : ∀ q ∉ V, E q = 0 := fun q m => (e q).trans (dif_neg m)
  have e1 : ∀ q : V, E q = ρ q := fun q => (e q).trans (dif_pos q.2)
  have e2 : ∀ x ∈ V, ∀ y, E (x * y) = E x * E y := fun x m y => by
    by_cases u : y ∈ V
    · exact (e1 (⟨x, m⟩ * ⟨y, u⟩)).trans ((map_mul ρ _ _).trans (congrArg₂ _ (e1 _).symm (e1 _).symm))
    · rw [e0 y u, e0 _ (mt (V.mul_mem_cancel_left m).1 u), mul_zero]
  have m : ∀ x q y, (s x)⁻¹ * q * s y ∈ V ↔ y = (q⁻¹ * s x : Y.Q) := fun x q y => by rw [← s1 y, eq_comm, QuotientGroup.eq, s1]; simp
  obtain ⟨R, r⟩ : ∃ R : Y.Q →* Matrix ((Y.Q ⧸ V) × n) ((Y.Q ⧸ V) × n) (PS p σ), ∀ q k l, R q k l = E ((s k.1)⁻¹ * q * s l.1) k.2 l.2 :=
    ⟨(compRingEquiv _ n _).toMonoidHom.comp ⟨⟨fun q => of fun x y => E ((s x)⁻¹ * q * s y), Matrix.ext fun x y => by
      obtain rfl | u := eq_or_ne x y
      · simpa using e1 1
      · rw [one_apply_ne u]; exact e0 _ fun w => u (by simpa [s1] using ((m _ _ _).1 w).symm)⟩, fun a b => Matrix.ext fun x y => by
      simp only [mul_apply, of_apply]
      rw [Finset.sum_eq_single ((a⁻¹ * s x : Y.Q) : Y.Q ⧸ V) (fun z _ u => by rw [e0 _ (mt (m _ _ _).1 u), zero_mul]) (by simp), ← e2 _ ((m _ _ _).2 rfl)]
      simp [mul_assoc]⟩, fun _ _ _ => rfl⟩
  have cl : IsClopen (V : Set Y.Q) := ⟨V.isClosed_of_isOpen o, o⟩
  obtain ⟨t, Z, t0, z⟩ := in_gen T an (h σ _) R (fun k l I => by
    simp only [r]
    refine ⟨(continuousOn_univ.1 (Set.union_compl_self (V : Set Y.Q) ▸ ContinuousOn.union_of_isOpen (f := fun q => E q k.2 l.2 I) (continuousOn_iff_continuous_domRestrict.2
      ((f k.2 l.2 I).1.congr fun v => by rw [← e1]; rfl)) ((continuousOn_const (c := (0 : Matrix n n (PS p σ)) k.2 l.2 I)).congr fun x n => by rw [e0 x n]) o cl.compl.2)).comp (by fun_prop), fun q => ?_⟩
    rw [e]; split_ifs
    exacts [((f _ _ I).2 _).1, zero_mem (s3O p σ) I]) fun k l => by
      simp only [r]
      refine IsLocallyConstant.comp_continuous (g := fun q => E q k.2 l.2 0) ?_ (by fun_prop)
      convert ((LocallyConstant.const Y.Q ((1 : Matrix n n (PS p σ)) k.2 l.2 0)).indicator cl).2 with q
      by_cases u : q ∈ V
      · refine .trans ?_ (LocallyConstant.indicator_of_mem _ cl u).symm
        exact (congrArg (· k.2 l.2 0) (e1 ⟨q, u⟩)).trans (sub_eq_zero.1 ((f _ _ 0).2 _).2)
      · exact (congrArg (· k.2 l.2 0) (e0 q u)).trans (LocallyConstant.indicator_of_notMem _ cl u).symm
  refine ⟨t, of fun k l => Z ((1 : Y.Q), k) ((1 : Y.Q), l), t0, fun q k l => .trans (congrArg (t * ·) (funext fun I => congrArg (T · q.1) (funext fun y => ?_)))
    ((congrFun₂ (z q) ((1 : Y.Q), k) ((1 : Y.Q), l)).trans ?_)⟩
  · rw [r, s2, inv_one, one_mul, mul_one, e]; split_ifs <;> rfl
  have a1 : ∀ x ≠ ((1 : Y.Q) : Y.Q ⧸ V), s x ∉ V := fun x u w => u (s1 x ▸ (QuotientGroup.eq.2 (by simpa using w)).symm)
  simp only [Matrix.sub_apply, mul_apply, of_apply, Fintype.sum_prod_type, r, s2, inv_one, one_mul, mul_one]
  rw [Finset.sum_eq_single ((1 : Y.Q) : Y.Q ⧸ V) (fun x _ u => by simp [e0 _ (mt (V.mul_mem_cancel_right q.2).1 (mt V.inv_mem_iff.1 (a1 x u)))]) (by simp),
    Finset.sum_eq_single ((1 : Y.Q) : Y.Q ⧸ V) (fun x _ u => by simp [e0 _ (mt (V.mul_mem_cancel_left q.2).1 (a1 x u))]) (by simp)]
  simp [s2, e1]
end ProPGrothendieck.SurfaceGroupOuterActions.K
