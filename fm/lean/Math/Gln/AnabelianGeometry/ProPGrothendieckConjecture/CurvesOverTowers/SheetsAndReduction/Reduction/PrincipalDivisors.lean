import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.SheetUnits
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.LimitPoints

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (U : CurveWithCusps X)
def s3M : Set X.Ω := {x | ∀ s ∈ U.J, s x = x}
def s3O (W : X.ValuationRings) (w : X.Ω) (n : ℤ) : Prop := ∀ u, IsUniformiserIn X (s3M U) W u → W.valuation w = W.valuation u ^ n
def placeOrbitSetoid₂ : Setoid X.ValuationRings := ⟨fun W W' => ∃ s ∈ U.J, s • W = W', fun W => ⟨1, one_mem _, one_smul _ W⟩, fun ⟨s, a, e⟩ => ⟨s⁻¹, inv_mem a, inv_smul_eq_iff.2 e.symm⟩,
  fun ⟨s, a, e⟩ ⟨s', a', e'⟩ => ⟨s' * s, mul_mem a' a, by rw [mul_smul, e, e']⟩⟩
abbrev curvePoints₂ : Type := Quotient (placeOrbitSetoid₂ U)
abbrev curvePointOfPlace (W : X.ValuationRings) : curvePoints₂ U := Quotient.mk (placeOrbitSetoid₂ U) W
def IsDivisorOffCusps (w : X.Ω) (D : curvePoints₂ U →₀ ℤ) : Prop := w ≠ 0 ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → W ∉ U.C → s3O U W w (D (curvePointOfPlace U W))
theorem exists_transcendental_level_le_fixing_insert : ∃ t, Transcendental (Qb p) t ∧ U.J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃) := by
  obtain ⟨S, -, e, t, m, h⟩ := U.lv
  exact ⟨t, h, e ▸ Fx_le_Fx_of_subset (Set.insert_subset (.inl m) Set.subset_union_right)⟩
theorem s3_gm (w : X.Ω) : AutomorphismCondition X (· ∈ U.J ⊓ X.PointwiseFixingSubgroup {w}) := by
  obtain ⟨S, f, e, -⟩ := U.lv
  exact ⟨insert w S, f.insert w, fun s m => ⟨e ▸ Fx_le_Fx_of_subset (Set.union_subset_union_left _ (Set.subset_insert _ _)) m, Fx_le_Fx_of_subset (by simp) m⟩⟩
theorem s3_g : AutomorphismCondition X (· ∈ U.J) := (s3_gm U 0).imp fun _ h => ⟨h.1, fun s m => (h.2 s m).1⟩
variable {U} {W W' : X.ValuationRings} {s g : X.Au} {u w w' : X.Ω} {n n' : ℤ} {D D' : curvePoints₂ U →₀ ℤ}
theorem s3_k : curvePointOfPlace U W = curvePointOfPlace U W' ↔ ∃ s ∈ U.J, s • W = W' := Quotient.eq
theorem s3_cs (m : s ∈ U.J) (a) : s (X.c a) = X.c a := (exists_transcendental_level_le_fixing_insert U).elim fun _ h => (mem_Fx_insert_Cs_iff.1 (h.2 m)).2 a
theorem level_normalizes_of_mem_group (m : s ∈ U.J) : U.NormalisesGroupAndCusps s := ⟨fun _ => by rw [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m], fun V => ⟨fun h => by simpa using (U.st _ h).2 _ (inv_mem m), fun h => (U.st _ h).2 _ m⟩⟩
theorem s3_o1 (h : IsUniformiserIn X (s3M U) W u) : s3O U W w n ↔ W.valuation w = W.valuation u ^ n :=
  ⟨fun o => o u h, fun o u' h' => by rw [o, le_antisymm (h'.2.2 u h.1 h.2.1) (h.2.2 u' h'.1 h'.2.1)]⟩
theorem apply_mem_levelField_iff_of_normalizes (h : U.NormalisesGroupAndCusps g) (z) : g z ∈ s3M U ↔ z ∈ s3M U := by
  simp only [s3M, Set.mem_ofPred_eq]
  rw [(au_conj_surjective g).forall]
  simp only [h.1, AlgEquiv.mul_apply, au_inv_apply_apply, g.injective.eq_iff]
theorem s3_mv (h : U.NormalisesGroupAndCusps g) : s3O U (g • W) (g w) n ↔ s3O U W w n := by
  simp only [s3O]
  rw [g.surjective.forall]
  simp only [uniformizer_smul_apply_iff (apply_mem_levelField_iff_of_normalizes h), ← map_zpow₀, smul_valuation_apply_eq_iff]
theorem order_pow_mul_iff {m : ℕ} (m0 : m ≠ 0) : s3O U W (w ^ m) (m * n) ↔ s3O U W w n := forall₂_congr fun u _ => by
  rw [map_pow, mul_comm, zpow_mul, zpow_natCast, pow_left_inj₀ zero_le zero_le m0]
variable (hp : p ≠ 2)
include hp
section
variable (v : IsPlaceTrivialOnConstants ℚ_[p] W)
include v
variable (U) in
theorem exists_uniformizer_stabilizer_mem_group : ∃ u, IsUniformiserIn X (s3M U) W u ∧ u ≠ 0 ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert u X.ConstantField₃), s • W = W → s ∈ U.J := by
  obtain ⟨t, ht, le⟩ := exists_transcendental_level_le_fixing_insert U
  obtain ⟨-, L, -, e1, e2, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t U.J ht le (s3_g U)
  obtain ⟨⟨u, hu⟩, -, q⟩ := lp_cg padicSimpson_w0 p X hp L t ((Set.ext_iff.1 e2 t).2 fun s a => (mem_Fx_insert_Cs_iff.1 (le a)).1) ht (e1 ▸ s3_g U) W v
  exact ⟨u, by rwa [e2] at hu, (q u hu).1, fun s m e => e1 ▸ ((((q u hu).2.2 u hu.1 1 (pow_one _).symm).2 one_ne_zero).2 u (pow_one _) s m e).2 (mem_Fx_insert_Cs_iff.1 m).1⟩
theorem s3_sub (h : s3O U W w n) (h' : s3O U W w' n') : s3O U W (w / w') (n - n') := by
  obtain ⟨u, a, u0, -⟩ := exists_uniformizer_stabilizer_mem_group U hp v
  rw [s3_o1 a] at h h' ⊢
  rw [map_div₀, h, h', zpow_sub₀ (by simpa using u0)]
theorem order_at_place_unique (h : s3O U W w n) (h' : s3O U W w n') : n = n' := by
  obtain ⟨u, a, u0, -⟩ := exists_uniformizer_stabilizer_mem_group U hp v
  exact zpow_right_injective₀ (zero_lt_iff.2 (by simpa using u0)) a.2.1.ne ((h u a).symm.trans (h' u a))
theorem s3_fix {a} (m : s ∈ U.J) (e : s • W = W) (f : s w = X.c a * w) (h : s3O U W w n) : a = 1 := by
  obtain ⟨u, b, u0, -⟩ := exists_uniformizer_stabilizer_mem_group U hp v
  have z := (valuation_eq_one_iff_mem_and_ev_ne_zero v (f := w / u ^ n)).1 (by rw [map_div₀, map_zpow₀, h u b, div_self (zpow_ne_zero _ (by simpa using u0))])
  have := ev_smul_apply_of_fixes_c v (s3_cs m) z.1
  rw [e, map_div₀, map_zpow₀, b.1 s m, f, mul_div_assoc, place_ev_c_mul v _ z.1] at this
  exact (mul_eq_right₀ z.2).1 this
theorem s3_ord (w0 : w ≠ 0) (h : ∀ s ∈ U.J, s • W = W → s w = w) : ∃ n, s3O U W w n := by
  obtain ⟨u, b, u0, c⟩ := exists_uniformizer_stabilizer_mem_group U hp v
  have m := (W.valuation_le_one_iff u).1 b.2.1.le
  obtain ⟨k, e⟩ := exists_valuation_eq_valuation_sub_zpow hp (t := u) (fun o => by obtain ⟨a, rfl⟩ := isAlgebraic_Qb_iff_mem_Cs.1 o; exact u0 (by rw [(valuation_c_lt_one_iff v).1 b.2.1, map_zero])) (J := U.J ⊓ X.PointwiseFixingSubgroup {w})
    (fun s m => mem_Fx_insert_Cs_iff.2 ⟨b.1 s m.1, s3_cs m.1⟩) (s3_gm U w) (B := Set.univ) ⟨v, m, trivial⟩ (fun s m e => ⟨c s m e, mem_Fx_singleton_iff.2 (h s (c s m e) e)⟩) (fun s m => mem_Fx_singleton_iff.1 m.2) w0
  rw [(ev_eq_zero_iff_valuation_lt_one v m).2 b.2.1, map_zero, sub_zero] at e
  exact ⟨k, (s3_o1 b).2 e⟩
end
theorem s3_fib {t} (ht : Transcendental (Qb p) t) (le : U.J ≤ X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) (z) : (curvePointOfPlace U '' X.PP t {z}).Finite := by
  obtain ⟨V, a⟩ := (((ev_holds₂ p X hp).2 t ht).2.1 z).1
  have : (U.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))).FiniteIndex := ⟨((kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 t U.J ht le (s3_g U)).1⟩
  refine (Set.finite_range fun q : _ ⧸ U.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃)) => curvePointOfPlace U (q.out.1⁻¹ • V)).subset ?_
  rintro _ ⟨W, b, rfl⟩
  obtain ⟨s, m, rfl⟩ := exists_smul_eq_of_mem_PP_singleton ht b a
  obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul (U.J.subgroupOf (X.PointwiseFixingSubgroup (insert t X.ConstantField₃))) ⟨s, m⟩
  exact ⟨(⟨s, m⟩ : X.PointwiseFixingSubgroup _), s3_k.2 ⟨_, n.2, by simp [e, mul_smul]⟩⟩
theorem s3_fin (w0 : w ≠ 0) : (curvePointOfPlace U '' {W | IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.valuation w ≠ 1}).Finite := by
  obtain ⟨t, ht, le⟩ := exists_transcendental_level_le_fixing_insert U
  refine ((Set.Finite.biUnion (((ev_holds₂ p X hp).2 t ht).2.2 w w0) fun z _ => s3_fib hp ht le z).union (s3_fib hp (t := t⁻¹) (fun o => ht (IsAlgebraic.inv_iff.1 o))
    (fun s m => mem_Fx_insert_Cs_iff.2 ⟨by rw [map_inv₀, (mem_Fx_insert_Cs_iff.1 (le m)).1], s3_cs m⟩) 0)).subset ?_
  rintro _ ⟨W, b, rfl⟩
  by_cases m : t ∈ W
  · exact .inl (Set.mem_biUnion (x := X.ev W t) (fun q => b.2 (q W ⟨b.1, m, rfl⟩)) ⟨W, ⟨b.1, m, rfl⟩, rfl⟩)
  · exact .inr ⟨W, ⟨b.1, inv_mem_and_ev_inv_eq_zero_of_notMem b.1 m⟩, rfl⟩
theorem s3_ex (w0 : w ≠ 0) (m : w ∈ s3M U) : ∃ D, IsDivisorOffCusps U w D := by
  have ex : ∀ o, ∃ n : ℤ, (n ≠ 0 → o ∈ curvePointOfPlace U '' {W | IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.valuation w ≠ 1}) ∧ ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → curvePointOfPlace U W = o → s3O U W w n := fun o => by
    by_cases q : o ∈ curvePointOfPlace U '' {W | IsPlaceTrivialOnConstants ℚ_[p] W ∧ W.valuation w ≠ 1}
    · obtain ⟨V, a, rfl⟩ := id q
      obtain ⟨n, h⟩ := s3_ord hp a.1 w0 fun s j _ => m s j
      refine ⟨n, fun _ => q, fun W _ e => ?_⟩
      obtain ⟨s, j, rfl⟩ := s3_k.1 e
      exact (s3_mv (level_normalizes_of_mem_group j)).1 (by rwa [m s j])
    · exact ⟨0, fun n => absurd rfl n, fun W v e u _ => by simpa using by_contra fun n => q ⟨W, ⟨v, n⟩, e⟩⟩
  choose k k1 k2 using ex
  exact ⟨Finsupp.ofSupportFinite k ((s3_fin hp w0).subset k1), w0, fun W v _ => k2 _ W v rfl⟩
theorem exists_torsion_class_of_root_isDivisorOffCusps {G : Type} [AddCommGroup G] (ψ : AddChar G (Qb p)) (i : Function.Injective ψ) {m : ℕ} (m0 : m ≠ 0) (sj : ∀ a, a ^ m = 1 → ∃ x, ψ x = a) (f : w ^ m ∈ s3M U) (d : IsDivisorOffCusps U w D) :
    ∃ l : X.Au → G, U.IsHomExtendedByZero (pure 0) l ∧ m • l = 0 ∧ ∀ s ∈ U.J, s w = X.c (ψ (l s)) * w := by
  have ex : ∀ s : X.Au, ∃ x, m • x = 0 ∧ (s ∉ U.J → x = 0) ∧ (s ∈ U.J → s w = X.c (ψ x) * w) := fun s => by
    by_cases j : s ∈ U.J
    · have e : (s w / w) ^ m = 1 := by rw [div_pow, ← map_pow, f s j, div_self (pow_ne_zero _ d.1)]
      obtain ⟨a, h⟩ := isAlgebraic_Qb_iff_mem_Cs.1 (IsIntegral.of_pow (R := Qb p) (Nat.pos_of_ne_zero m0) (e ▸ isIntegral_one)).isAlgebraic
      have e' : a ^ m = 1 := X.c.injective (by rw [map_pow, h, e, map_one])
      obtain ⟨x, rfl⟩ := sj a e'
      exact ⟨x, i (by rw [ψ.map_nsmul_eq_pow, e', ψ.map_zero_eq_one]), fun n => (n j).elim, fun _ => by rw [h, div_mul_cancel₀ _ d.1]⟩
    · exact ⟨0, smul_zero _, fun _ => rfl, fun n => (j n).elim⟩
  choose l l1 l2 l3 using ex
  have k : ∀ s ∈ U.J, ∀ x, s w = X.c (ψ x) * w → l s = x := fun s j x e => i (X.c.injective (mul_right_cancel₀ d.1 ((l3 s j).symm.trans e)))
  refine ⟨l, ⟨fun s j s' j' => k _ (mul_mem j j') _ ?_, l2, fun Z z => ⟨U.J ⊓ X.PointwiseFixingSubgroup {w}, ⟨inf_le_left, s3_gm U w, fun V v c s j e => ⟨j, mem_Fx_singleton_iff.2 ?_⟩⟩, fun s j => ?_⟩⟩, funext l1, l3⟩
  · rw [AlgEquiv.mul_apply, l3 s' j', map_mul, s3_cs j, l3 s j, ψ.map_add_eq_mul, map_mul]
    ring
  · rw [l3 s j, s3_fix hp v j e (l3 s j) (d.2 V v c), map_one, one_mul]
  · rw [k s j.1 0 (by rw [mem_Fx_singleton_iff.1 j.2, ψ.map_zero_eq_one, map_one, one_mul])]
    exact z
theorem exists_eigenvector_of_character_hilbert90 (κ : X.Au → Qb p) (k0 : ∀ s, κ s ≠ 0) (cc : ∀ s ∈ U.J, ∀ s' ∈ U.J, κ (s * s') = κ s * κ s') (g : AutomorphismCondition X (κ · = 1)) : ∃ w ≠ 0, ∀ s ∈ U.J, s w = X.c (κ s) * w := by
  obtain ⟨t, ht, le⟩ := exists_transcendental_level_le_fixing_insert U
  obtain ⟨S, fS, hS⟩ := g
  let N := (X.PointwiseFixingSubgroup S).subgroupOf U.J
  have : N.FiniteIndex := finiteIndex_Fx_subgroupOf ev_holds₂ hp ht (le.trans (Fx_le_Fx_of_subset (by simp))) fS
  let _ := N.fintypeQuotientOfFiniteIndex
  let E := IntermediateField.adjoin ℚ_[p] S
  have li := (linearIndependent_monoidHom E X.Ω).comp (fun q : U.J ⧸ N => (q.out.1 : X.Ω →* X.Ω).comp (E.val : E →* X.Ω)) fun q q' e => by
    rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
    exact mem_Fx_iff_forall_apply_eq.2 fun x hx => q.out.1.symm_apply_eq.2 (DFunLike.congr_fun e ⟨x, IntermediateField.subset_adjoin _ _ hx⟩).symm
  obtain ⟨y, hy⟩ : ∃ y : E, ∑ q : U.J ⧸ N, X.c (κ q.out)⁻¹ * q.out.1 (y : X.Ω) ≠ 0 := by
    by_contra! hn
    exact (map_ne_zero X.c).2 (inv_ne_zero (k0 _)) (Fintype.linearIndependent_iff.1 li (fun q => X.c (κ q.out)⁻¹) (funext fun y => (Finset.sum_apply ..).trans (hn y)) (1 : U.J))
  refine ⟨_, hy, fun s j => ?_⟩
  rw [map_sum, ← Equiv.sum_comp (MulAction.toPerm (⟨s, j⟩ : U.J)) fun q : U.J ⧸ N => X.c (κ q.out)⁻¹ * q.out.1 (y : X.Ω), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N (⟨s, j⟩ * q.out)
  have e : (MulAction.toPerm (⟨s, j⟩ : U.J) q : _ ⧸ N) = ((⟨s, j⟩ * q.out : U.J) : _ ⧸ N) := (MulAction.Quotient.mk_smul_out N _ q).symm
  have h1 : κ n.1 = 1 := hS _ (Fx_union_eq_inf S X.ConstantField₃ ▸ ⟨n.2, mem_Fx_Cs_iff.2 (s3_cs n.1.2)⟩)
  rw [e, hn, Subgroup.coe_mul, cc _ (Subtype.prop _) _ n.1.2, h1, mul_one, Subgroup.coe_mul, cc _ j _ q.out.2, AlgEquiv.mul_apply, AlgEquiv.mul_apply, apply_eq_self_of_mem_Fx_of_mem_adjoin (s := n.1.1) n.2 y.2, map_mul, s3_cs j, ← mul_assoc, ← map_mul,
    mul_inv, mul_inv_cancel_left₀ (k0 s)]
theorem isDivisorOffCusps_div (h : IsDivisorOffCusps U w D) (h' : IsDivisorOffCusps U w' D') : IsDivisorOffCusps U (w / w') (D - D') := ⟨div_ne_zero h.1 h'.1, fun W v c => s3_sub hp v (h.2 W v c) (h'.2 W v c)⟩
omit hp in
theorem s3_d1 (h : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → W ∉ U.C → D (curvePointOfPlace U W) = 0) : (1 : X.Ω) ∈ s3M U ∧ IsDivisorOffCusps U 1 D := ⟨fun s _ => map_one s, one_ne_zero, fun W v c u _ => by simp [h W v c]⟩
variable (U) in
def s3N : AddSubgroup (curvePoints₂ U →₀ ℤ) := .ofSub {D | ∃ f ∈ s3M U, IsDivisorOffCusps U f D} ⟨0, 1, s3_d1 fun _ _ _ => rfl⟩ fun _ ⟨f, a, b⟩ _ ⟨f', a', b'⟩ =>
  ⟨f / f', fun s j => by rw [map_div₀, a s j, a' s j], sub_eq_add_neg (G := curvePoints₂ U →₀ ℤ) _ _ ▸ isDivisorOffCusps_div hp b b'⟩
theorem s3_eq (h : ∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → W ∉ U.C → D (curvePointOfPlace U W) = D' (curvePointOfPlace U W)) : (D : _ ⧸ s3N U hp) = D' :=
  QuotientAddGroup.eq_iff_sub_mem.2 ⟨1, s3_d1 fun W v c => by rw [Finsupp.sub_apply, h W v c, sub_self]⟩
theorem exists_root_isDivisorOffCusps_of_nsmul_eq_zero {m : ℕ} (m0 : m ≠ 0) (h : m • (D : _ ⧸ s3N U hp) = 0) : ∃ w, w ^ m ∈ s3M U ∧ IsDivisorOffCusps U w D := by
  obtain ⟨f, a, b⟩ := (QuotientAddGroup.eq_zero_iff (m • D)).1 h
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq f (Nat.pos_of_ne_zero m0)
  exact ⟨w, a, fun e => b.1 (by rw [e, zero_pow m0]), fun W v c => (order_pow_mul_iff m0).1 (by simpa using b.2 W v c)⟩
omit hp
def normalizerActionOnPoints (h : U.NormalisesGroupAndCusps g) : curvePoints₂ U → curvePoints₂ U := Quotient.map (g • ·) fun _ _ ⟨s, a, e⟩ => ⟨_, (h.1 s).2 a, (conj_smul_smul_eq_iff ..).2 e⟩
theorem normalizerActionOnPoints_injective (h : U.NormalisesGroupAndCusps g) : Function.Injective (normalizerActionOnPoints h) := by
  rintro ⟨W⟩ ⟨W'⟩ e
  obtain ⟨s, a, e⟩ := s3_k.1 e
  obtain ⟨s, rfl⟩ := au_conj_surjective g s
  exact s3_k.2 ⟨s, (h.1 s).1 a, (conj_smul_smul_eq_iff ..).1 e⟩
theorem s3_ap (h : U.NormalisesGroupAndCusps g) : D.mapDomain (normalizerActionOnPoints h) (curvePointOfPlace U (g • W)) = D (curvePointOfPlace U W) := Finsupp.mapDomain_apply_of_injective (normalizerActionOnPoints_injective h) D (curvePointOfPlace U W)
theorem isDivisorOffCusps_mapDomain_normalizerActionOnPoints (h : U.NormalisesGroupAndCusps g) (d : IsDivisorOffCusps U w D) : IsDivisorOffCusps U (g w) (D.mapDomain (normalizerActionOnPoints h)) := ⟨(map_ne_zero g).2 d.1, (MulAction.surjective g).forall.2 fun W v c => by
  rw [s3_ap, s3_mv h]
  exact d.2 W (pl_smul_iff.1 v) (mt (h.2 W).2 c)⟩
variable (p) in
theorem exists_injective_addChar_zmod_onto_rootsOfUnity {m : ℕ} (m0 : m ≠ 0) : ∃ ψ : AddChar (ZMod m) (Qb p), Function.Injective ψ ∧ ∀ a, a ^ m = 1 → ∃ x, ψ x = a := by
  have : NeZero m := ⟨m0⟩
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) m
  refine ⟨.zmodChar m z.1, fun x y e => ZMod.val_injective m (z.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) e), fun a h => ?_⟩
  obtain ⟨i, -, rfl⟩ := z.eq_pow_of_pow_eq_one h
  exact ⟨i, AddChar.zmodChar_apply' _ i⟩
include hp
theorem s3_tor {m : ℕ} (m0 : m ≠ 0) (fi : {l : X.Au → ZMod m | U.IsHomExtendedByZero (pure 0) l}.Finite) : {x : _ ⧸ s3N U hp | m • x = 0}.Finite := by
  obtain ⟨ψ, i, sj⟩ := exists_injective_addChar_zmod_onto_rootsOfUnity p m0
  choose w w1 w2 using fun x : {x : _ ⧸ s3N U hp | m • x = 0} => exists_root_isDivisorOffCusps_of_nsmul_eq_zero hp (D := x.1.out) m0 (by rw [QuotientAddGroup.out_eq']; exact x.2)
  choose l l1 l2 l3 using fun x => exists_torsion_class_of_root_isDivisorOffCusps hp ψ i m0 sj (w1 x) (w2 x)
  have := fi.to_subtype
  refine Set.finite_coe_iff.1 (Finite.of_injective (fun x => (⟨l x, l1 x⟩ : {l : X.Au → ZMod m | U.IsHomExtendedByZero (pure 0) l})) fun x y e => Subtype.ext ?_)
  rw [← x.1.out_eq', ← y.1.out_eq']
  refine QuotientAddGroup.eq_iff_sub_mem.2 ⟨_, fun s j => ?_, isDivisorOffCusps_div hp (w2 x) (w2 y)⟩
  rw [map_div₀, l3 x s j, l3 y s j, show l x = l y from congrArg Subtype.val e, mul_div_mul_left]
  exact left_ne_zero_of_mul (l3 y s j ▸ (map_ne_zero s).2 (w2 y).1)
theorem s3_div (eu : EulerRankExistsUnique) (ne : U.C.Nonempty) {q : ℕ} (pq : q.Prime) (x : _ ⧸ s3N U hp) : ∃ y, q • y = x := by
  classical
  have := Fact.mk pq
  obtain ⟨ψ, i, -⟩ := exists_injective_addChar_zmod_onto_rootsOfUnity p pq.ne_zero
  let R := (nsmulAddMonoidHom (α := _ ⧸ s3N U hp) q).range.comap (QuotientAddGroup.mk' (s3N U hp))
  have r : ∀ D : curvePoints₂ U →₀ ℤ, (∀ W, IsPlaceTrivialOnConstants ℚ_[p] W → W ∉ U.C → (q : ℤ) ∣ D (curvePointOfPlace U W)) → D ∈ R := fun D h => ⟨(D.mapRange (· / (q : ℤ)) (by simp) : curvePoints₂ U →₀ ℤ),
    s3_eq hp (D := q • D.mapRange (· / (q : ℤ)) (by simp)) fun W v c => by simp [Int.mul_ediv_cancel' (h W v c)]⟩
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change D ∈ R
  induction D using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add _ _ a b => exact add_mem a b
  | single o n =>
    by_cases h : ∃ V, IsPlaceTrivialOnConstants ℚ_[p] V ∧ V ∉ U.C ∧ curvePointOfPlace U V = o
    swap
    · exact r _ fun W v c => by rw [Finsupp.single_eq_of_ne fun e => h ⟨W, v, c, e⟩]; exact dvd_zero _
    obtain ⟨V, v, c, rfl⟩ := h
    obtain ⟨T, fT, hT⟩ := U.fin
    obtain ⟨l, ⟨l1, -, l2⟩, s, j, e, l3⟩ := ((eu p X hp U ne).2 ⟨U.J, {W | W ∈ U.C ∨ ∃ s ∈ U.J, s • V = W}, U.lv, by
      rintro W (a | ⟨s, j, rfl⟩)
      exacts [⟨(U.st W a).1, fun s j => .inl ((U.st W a).2 s j)⟩, ⟨Pl_smul_valuationSubring v s, fun s' j' => .inr ⟨_, mul_mem j' j, mul_smul ..⟩⟩], insert V T, fT.insert V, by
      rintro W (a | ⟨s, j, rfl⟩)
      exacts [(hT W a).imp fun _ h => ⟨h.1, .inr h.2⟩, ⟨_, inv_mem j, .inl (inv_smul_smul ..)⟩]⟩ V rfl c fun _ => Iff.rfl).2 q
    obtain ⟨H, ⟨-, g, un⟩, l2⟩ := l2 _ (Metric.ball_mem_nhds 0 one_pos)
    have k : ∀ s ∈ H, ψ (PadicInt.toZMod (l s)) = 1 := fun s j => by
      obtain ⟨y, e⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (mem_ball_zero_iff.1 (l2 s j))
      simp [e]
    obtain ⟨w, w0, hw⟩ := exists_eigenvector_of_character_hilbert90 (U := U) hp (fun s => ψ (PadicInt.toZMod (l s))) (fun s => (ψ.val_isUnit _).ne_zero) (fun s j s' j' => by rw [l1 s j s' j', map_add, ψ.map_add_eq_mul]) (g.imp fun _ h => ⟨h.1, fun s m => k s (h.2 s m)⟩)
    have m : w ^ q ∈ s3M U := fun s j => by rw [map_pow, hw s j, mul_pow, ← map_pow, ← ψ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ψ.map_zero_eq_one, map_one, one_mul]
    obtain ⟨D, d⟩ := s3_ex hp (pow_ne_zero q w0) m
    have a : D - Finsupp.single (curvePointOfPlace U V) (D (curvePointOfPlace U V)) ∈ R := r _ fun W v' c' => by
      by_cases o : curvePointOfPlace U V = curvePointOfPlace U W
      · simp [o]
      obtain ⟨n, b⟩ := s3_ord (U := U) hp v' w0 fun s j e => by rw [hw s j, k s (un W v' (fun z => z.elim c' fun z => o (s3_k.2 z)) s j e), map_one, one_mul]
      rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne' o, sub_zero, order_at_place_unique hp v' (d.2 W v' c') ((order_pow_mul_iff pq.ne_zero).2 b)]
      exact dvd_mul_right _ _
    have b : D ∈ R := ⟨0, (map_zero _).trans ((QuotientAddGroup.eq_zero_iff (N := s3N U hp) D).2 ⟨_, m, d⟩).symm⟩
    obtain ⟨α, β, z⟩ : IsCoprime (q : ℤ) (D (curvePointOfPlace U V)) := (Nat.prime_iff_prime_int.1 pq).irreducible.coprime_iff_not_dvd.2 fun ⟨n, z⟩ => by
      have := s3_fix hp v j e (hw s j) ((order_pow_mul_iff pq.ne_zero).1 (z ▸ d.2 V v c))
      rw [l3, map_one, ← ψ.map_zero_eq_one] at this
      exact one_ne_zero (i this)
    convert add_mem (r (Finsupp.single (curvePointOfPlace U V) (q * (n * α))) fun W _ _ => by rw [Finsupp.single_apply]; split_ifs <;> simp) (R.zsmul_mem (sub_mem b a) (n * β)) using 1
    rw [sub_sub_cancel, Finsupp.smul_single, ← Finsupp.single_add, smul_eq_mul]
    congr 1
    linear_combination -n * z
end ProPGrothendieck.CurvesOverTowers
