import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.SO.C Multiplicative Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]} {U O : Subgroup Y.Q} {k : MulAut Y.Q}
theorem isCoprime_geom_sum_sub_one_pow {R : Type} [CommRing R] (a : R) {M : ℕ} (u : IsUnit (M : R)) (m : ℕ) : IsCoprime (∑ i ∈ Finset.range M, a ^ i) ((a - 1) ^ m) := by
  refine IsCoprime.pow_right ?_
  obtain ⟨G, hG⟩ : a - 1 ∣ ∑ i ∈ Finset.range M, a ^ i - M := by
    have : ∑ i ∈ Finset.range M, a ^ i - M = ∑ i ∈ Finset.range M, (a ^ i - 1 ^ i) := by simp
    rw [this]
    exact Finset.dvd_sum fun i _ => sub_dvd_pow_sub_pow a 1 i
  obtain ⟨v, hv⟩ := u
  refine ⟨(v⁻¹ : Rˣ), -(v⁻¹ : Rˣ) * G, ?_⟩
  have e : ∑ i ∈ Finset.range M, a ^ i = (v : R) + (a - 1) * G := by rw [hv, ← hG]; ring
  rw [e]
  have := v.inv_mul
  linear_combination this
theorem unipotent_sub_one_factors_through_pow_sub_one {n m : ℕ} (h : EqOnHomology O ((pb (k ^ n) - 1) ^ m) 0) {M : ℕ} (M0 : M ≠ 0) :
    ∃ A : ℂ_[p][X], ∀ l, IsZeroExtendedHom O l → (pb (k ^ n) - 1) l = (pb (k ^ (n * M)) - 1) (aeval (pb k) A l) := by
  obtain ⟨A, B, hAB⟩ := isCoprime_geom_sum_sub_one_pow ((X : ℂ_[p][X]) ^ n) (M := M) (by simpa using (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 M0 : (M : ℂ_[p]) ≠ 0)).map (C : ℂ_[p] →+* ℂ_[p][X])) m
  refine ⟨A, fun l hl => ?_⟩
  have q : ((X : ℂ_[p][X]) ^ n - 1) = ((X ^ n) ^ M - 1) * A + ((X ^ n - 1) * B) * (X ^ n - 1) ^ m := by
    have gs := geom_sum_mul ((X : ℂ_[p][X]) ^ n) M
    linear_combination (-((X : ℂ_[p][X]) ^ n - 1)) * hAB + A * gs
  have w := congrArg (fun f => aeval (pb k) f l) q
  simp only [map_add, map_mul, map_sub, map_pow, aeval_X, map_one, pb_pow₂, Module.End.mul_apply, LinearMap.add_apply, ← pow_mul] at w
  have z : ((pb (k ^ n) - 1) ^ m) l = 0 := h l hl
  rw [z, map_zero, map_zero, add_zero] at w
  exact w
theorem pa_map_mul_left_eq_add (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) {a b} (ha : a ∈ U) (hb : b ∈ U) (t) : I U (a * b) t = I U a t + I U b t := by
  by_cases m : t ∈ U
  · rw [(h U o).2.1 (a * b) t, (u_ho h o m).2.2 a ha b hb, (h U o).2.1 a t, (h U o).2.1 b t]; ring
  · rw [(u_ho h o ha).2.1 t m, (u_ho h o hb).2.1 t m, (u_ho h o (U.mul_mem ha hb)).2.1 t m, add_zero]
theorem form_eq_of_forall_padicInt_form_eq (o : IsOpen (U : Set Y.Q)) {a b : Y.Q} (z : ∀ L : Y.Q → ℤ_[p], IsZeroExtendedHom U L → L a = L b) (l : Y.Q → ℂ_[p]) (hl : IsZeroExtendedHom U l) : l a = l b := by
  obtain ⟨g, x, L, -, s⟩ := exists_surface_generators_dual_basis Y o
  rw [s.2 l hl a, s.2 l hl b]
  exact Finset.sum_congr rfl fun i _ => by rw [z _ (s.1 i).1]
theorem form_fixed_of_pairs_zero_with_moved (h : IsIntersectionPairingFamily I) (oO : IsOpen (O : Set Y.Q)) (hm : HasMultiplier₂ k 1) (ke : IsOpenInvariant k U) {t} (z : ∀ y ∈ O, y ∈ U → I U (k y * y⁻¹) t = 0) (l : Y.Q → ℂ_[p]) (hl : IsZeroExtendedHom U l) : l (k t) = l t := by
  have o := ke.1
  by_cases m : t ∈ U
  · refine form_eq_of_forall_padicInt_form_eq o (fun L hL => ?_) l hl
    obtain ⟨u, hu, rfl⟩ := ((h U o).1 L).1 hL
    have y0 : k⁻¹ u ∈ U := (ke.inv.2 u).2 hu
    have := O.quotient_finite_of_isOpen oO
    obtain ⟨j, j0, -, q⟩ := O.exists_pow_mem_of_index_ne_zero O.index_ne_zero_of_finite (k⁻¹ u)
    have yj := U.pow_mem y0 j
    have e1 : k ((k⁻¹ u) ^ j) = u ^ j := by rw [map_pow]; simp
    have e2 := pa_map_mul_left_eq_add h o (U.mul_mem (U.pow_mem hu j) (U.inv_mem yj)) yj t
    rw [inv_mul_cancel_right, ← e1, z _ q yj, zero_add, e1] at e2
    have e3 := intersectionPairing_pow_pow h o hu m j 1
    have e4 := intersectionPairing_pow_pow h o y0 m j 1
    rw [pow_one] at e3 e4
    rw [e3, e4] at e2
    have e5 : I U u t = I U (k⁻¹ u) t := by
      have j1 : (j : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 j0.ne'
      exact mul_left_cancel₀ j1 (by simpa using e2)
    have e6 := (h U o).2.2.1 k 1 hm ke (k⁻¹ u) t
    rw [show k (k⁻¹ u) = u by simp] at e6
    rw [e6, e5]; simp
  · rw [hl.2.1 t m, hl.2.1 _ fun a => m ((ke.2 t).1 a)]
theorem form_fixed_pow_mul (c : Continuous k) (ke : IsOpenInvariant k O) {n : ℕ} {t} (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((k ^ n) t) = l t) (j : ℕ) : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((k ^ (n * j)) t) = l t := by
  induction j with
  | zero => intro l _; simp
  | succ j ih =>
    intro l hl
    have := f _ (isForm_comp_of_isOpenInvariant hl (continuous_coe_pow c (n * j)) (ke.pow (n * j)))
    rw [Nat.mul_succ, pow_add, MulAut.mul_apply]
    exact this.trans (ih l hl)
theorem unipotent_fixes_of_pow_fixes (c : Continuous k) (ke : IsOpenInvariant k O) {m r : ℕ} (u : EqOnHomology O ((pb (k ^ m) - 1) ^ r) 0) {n : ℕ} (n0 : n ≠ 0) {t} (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ((k ^ n) t) = l t)
    (l : Y.Q → ℂ_[p]) (hl : IsZeroExtendedHom O l) : l ((k ^ m) t) = l t := by
  obtain ⟨A, hA⟩ := unipotent_sub_one_factors_through_pow_sub_one u n0
  have a := congrFun (hA l hl) t
  have b := form_fixed_pow_mul c ke f m _ (Ho_aeval_pb c ke A hl)
  rw [mul_comm] at b
  simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply] at a
  rw [b, sub_self] at a
  exact sub_eq_zero.1 a
theorem form_fixed_of_pow_eq_pow {O' : Subgroup Y.Q} (le : O' ≤ O) (o' : IsOpen (O' : Set Y.Q)) {s : MulAut Y.Q} (ke : IsOpenInvariant s O) (ke' : IsOpenInvariant s O') {t t' : Y.Q} {a b : ℕ} (a0 : a ≠ 0) (ht : t ∈ O) (ht' : t' ∈ O') (e : t ^ a = t' ^ b)
    (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O' l → l (s t') = l t') (l : Y.Q → ℂ_[p]) (hl : IsZeroExtendedHom O l) : l (s t) = l t := by
  have g := f _ (Ho_indicator_and_eq_zero_of_restrict hl o' le).1
  rw [Set.indicator_of_mem ht', Set.indicator_of_mem ((ke'.2 t').2 ht')] at g
  have e1 := u_n hl ((ke.2 t).2 ht) a
  have e2 := u_n hl (le ((ke'.2 t').2 ht')) b
  have e3 := u_n hl ht a
  have e4 := u_n hl (le ht') b
  rw [← map_pow, e, map_pow, e2, g, ← e4, ← e, e3] at e1
  have a1 : (a : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 a0
  exact (mul_left_cancel₀ a1 (by simpa [nsmul_eq_mul] using e1)).symm
theorem exists_linearIndependent_pullback_pow_sub_one (c : Continuous k) {W : Subgroup Y.Q} (cO : IsOpenCharacteristicSubgroup O) (cW : IsOpenCharacteristicSubgroup W) (le : W ≤ O) {n : ℕ} {N} (g : IsUnipotentLogarithm O (k ^ n) N) {l : Fin 2 → Y.Q → ℂ_[p]} (hl : ∀ i, IsZeroExtendedHom O (l i))
    (li : LinearIndependent ℂ_[p] (N ∘ l)) {M : ℕ} (M0 : M ≠ 0) : ∃ l' : Fin 2 → Y.Q → ℂ_[p], (∀ i, IsZeroExtendedHom W (l' i)) ∧ LinearIndependent ℂ_[p] fun i => (pb (k ^ M) - 1) (l' i) := by
  obtain ⟨m, u, rfl⟩ := g
  have ke := Ke_of_Cr cO c
  have kW := Ke_of_Cr cW c
  obtain ⟨A, hA⟩ := unipotent_sub_one_factors_through_pow_sub_one u M0
  let E : Module.End ℂ_[p] (Y.Q → ℂ_[p]) := ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb (k ^ n) - 1) ^ i
  have e1 : ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb (k ^ n) - 1) ^ (i + 1) = E * (pb (k ^ n) - 1) := by
    simp only [E, Finset.sum_mul, pow_succ, smul_mul_assoc]
  have e2 : pb (k ^ (n * M)) - 1 = (∑ i ∈ Finset.range n, pb (k ^ M) ^ i) * (pb (k ^ M) - 1) := by rw [geom_sum_mul, pb_pow₂, ← pow_mul, mul_comm]
  let f (i : Fin 2) : Y.Q → ℂ_[p] := aeval (pb k) A (l i)
  have hf : ∀ i, IsZeroExtendedHom O (f i) := fun i => Ho_aeval_pb c ke A (hl i)
  have hg : ∀ i, IsZeroExtendedHom O ((pb (k ^ M) - 1) (f i)) := fun i => by
    have := Ho_aeval_pb c ke (X ^ M - 1) (hf i)
    simpa only [map_sub, map_pow, aeval_X, map_one, pb_pow₂] using this
  have l2 : LinearIndependent ℂ_[p] fun i => (pb (k ^ M) - 1) (f i) := by
    refine LinearIndependent.of_comp (E * ∑ i ∈ Finset.range n, pb (k ^ M) ^ i) ?_
    convert li using 1
    funext i
    simp only [Function.comp_apply, e1, Module.End.mul_apply, hA _ (hl i), e2, f]
  refine ⟨fun i => Set.indicator W (f i), fun i => (Ho_indicator_and_eq_zero_of_restrict (hf i) cW.1 le).1, ?_⟩
  have e3 : ∀ i, (pb (k ^ M) - 1) (Set.indicator W (f i)) = Set.indicator W ((pb (k ^ M) - 1) (f i)) := fun i => funext fun y => by
    by_cases a : y ∈ W
    · have b := ((kW.pow M).2 y).2 a
      simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply]
      rw [Set.indicator_of_mem (show y ∈ (W : Set Y.Q) from a), Set.indicator_of_mem (show y ∈ (W : Set Y.Q) from a), Set.indicator_of_mem (show (k ^ M) y ∈ (W : Set Y.Q) from b)]
      simp only [Pi.sub_apply, LinearMap.funLeft_apply]
    · have b : (k ^ M) y ∉ W := fun b => a (((kW.pow M).2 y).1 b)
      simp only [LinearMap.sub_apply, Module.End.one_apply, Pi.sub_apply, LinearMap.funLeft_apply]
      rw [Set.indicator_of_notMem (show y ∉ (W : Set Y.Q) from a), Set.indicator_of_notMem (show y ∉ (W : Set Y.Q) from a), Set.indicator_of_notMem (show (k ^ M) y ∉ (W : Set Y.Q) from b), sub_zero]
  simp only [e3]
  refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 l2 a ?_
  have hs : IsZeroExtendedHom O (∑ i, a i • (pb (k ^ M) - 1) (f i)) := Ho_of_mem_span (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (hg i)))
  refine (Ho_indicator_and_eq_zero_of_restrict hs cW.1 le).2 fun y hy => ?_
  have := congrFun ha y
  simpa only [Finset.sum_apply, Pi.smul_apply, Set.indicator_of_mem (show y ∈ (W : Set Y.Q) from hy), Pi.zero_apply] using this
end ProPGrothendieck.SO.U
