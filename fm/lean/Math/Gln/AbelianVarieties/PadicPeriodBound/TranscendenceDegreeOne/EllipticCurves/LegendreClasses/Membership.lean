import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.LegendreFamily.IsogeniesTransportFrobenius
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.OrbitJoin

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.Sd
open Raw
variable {k : ℕ}

theorem tensor_power_action_mul {S : Type} [CommRing S] (a b : M2 S) (c : TensorCoordinates₂ 1 k S) : tp (a * b) c = tp a (tp b c) := tensorPower_mul₃ a b c
theorem matrix_construction_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (a : M2 S) (c : TensorCoordinates₂ 1 k S) :
    (fun s => f (tp a c s)) = tp (a.map f) fun s => f (c s) := by
  funext s; simp [tp, slotwiseTensorAction]
theorem tensor_power_action_one {S : Type} [CommRing S] (c : TensorCoordinates₂ 1 k S) : tp 1 c = c := by
  funext s
  simp only [tp, slotwiseTensorAction]
  rw [Finset.sum_eq_single s]
  · simp
  · intro b _ h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) (by exact one_apply_ne hi.symm)) _
  · simp
def tl {S : Type} [CommRing S] (k : ℕ) (a : M2 S) : TensorCoordinates₂ 1 k S →ₗ[S] TensorCoordinates₂ 1 k S where
  toFun := tp a
  map_add' x y := by funext s; simp [tp, slotwiseTensorAction, mul_add, Finset.sum_add_distrib]
  map_smul' r x := by funext s; simp [tp, slotwiseTensorAction, Finset.mul_sum, mul_left_comm]
theorem span_range_stable_of_permutes {F J : Type} [Field F] (f : J → TensorCoordinates₂ 1 k F) (a : M2 F) (h : ∀ i, ∃ i', tp a (f i) = f i') : Stab (Submodule.span F (Set.range f)) a :=
  fun _ hc => (Submodule.span_le (p := (Submodule.span F (Set.range f)).comap (tl k a))).2 (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨i', e⟩ := h i
    exact Submodule.subset_span ⟨i', e.symm⟩) hc
theorem exists_finset_span_eq_top₂ {F J : Type} [Field F] (f : J → TensorCoordinates₂ 1 k F) (h : Submodule.span F (Set.range f) = ⊤) :
    ∃ s : Finset J, ∀ t ⊇ f '' s, Submodule.span F t = ⊤ := by
  obtain ⟨b, a, e, l⟩ := exists_linearIndependent F (Set.range f)
  obtain ⟨s, -, fs, e'⟩ := l.setFinite.exists_subset_finite_image_eq (s := Set.univ) (f := f) (by simpa using a)
  exact ⟨fs.toFinset, fun t ht => top_unique (by rw [← h, ← e, ← e']; exact Submodule.span_mono (by simpa using ht))⟩
theorem EventuallyInSubfields.and {P Q} (a : EventuallyInSubfields P) (b : EventuallyInSubfields Q) : EventuallyInSubfields fun K => P K ∧ Q K := by
  obtain ⟨K, l, f, a⟩ := a
  obtain ⟨K', -, f', b⟩ := b
  exact ⟨K ⊔ K', le_sup_of_le_left l, inferInstance, fun L h => ⟨a L (le_sup_left.trans h), b L (le_sup_right.trans h)⟩⟩
theorem EventuallyInSubfields.all {J : Type} {P : J → _} {Q} (q : EventuallyInSubfields Q) (a : ∀ i, EventuallyInSubfields (P i)) (s : Finset J) : EventuallyInSubfields fun K => Q K ∧ ∀ i ∈ s, P i K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using q
  | insert i s _ ih =>
    obtain ⟨K, l, f, h⟩ := ih.and (a i)
    exact ⟨K, l, f, fun L e => ⟨(h L e).1.1, by simpa using ⟨(h L e).2, (h L e).1.2⟩⟩⟩

variable (j : ℂ →+* ℂ_[7]) (k)
structure LegendreNode where
  g : M2 ℤ
  γ : M2 ℤ_[3]
  c : TensorCoordinates₂ 1 k ℤ
  det : ∃ n, g.det = 3 ^ n
  w : W0 c
  tr : Tr j (moebiusAction₄ g z₀) z₀ γ
  cl : EventuallyInSubfields fun K => Φ₃.Class 3 K (moebiusAction₄ g z₀) (tp g c)
variable {j k}
def LegendreNode.u (x : LegendreNode k j) : TensorCoordinates₂ 1 k ℚ_[3] := fun t => (act x.γ (tp x.g x.c) t : ℚ_[3])
def LegendreNode.v (x : LegendreNode k j) : TensorCoordinates₂ 1 k ℂ_[7] := tp (TransportMatrix₃ (tj j (moebiusAction₄ x.g z₀)) (-1)) fun s => j (Φ₃.deRhamFormOfTensor (tp x.g x.c) s (moebiusAction₄ x.g z₀))
theorem z_mem : z₀ ∈ Φ₃.T := by show 0 < I.im; simp
theorem padic_parameter_basePoint_eq_neg_one {p} [Fact p.Prime] (j : ℂ →+* ℂ_[p]) : tj j z₀ = -1 := by simp [tj, z₀, th_I.1]
theorem good_parameter_near_neg_one {x : ℂ_[7]} (h : ‖-1 - x‖ < 1) : Gd x := by
  have two : ‖(2 : ℂ_[7])‖ = 1 := by
    have : ‖((2 : ℕ) : ℚ_[7])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 (by norm_num)
    rwa [← norm_algebraMap' ℂ_[7], map_natCast] at this
  have k : ∀ a : ℂ_[7], ‖a‖ = 1 → ‖-a - (-1 - x)‖ = 1 := fun a e => by
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, norm_neg, e]; exact h.ne'), norm_neg, norm_neg, e, max_eq_left h.le]
  exact ⟨by convert k 1 norm_one using 2; ring, by convert k 2 two using 2; ring⟩
theorem Tr.gd {τ γ} (h : Tr j τ z₀ γ) : Gd (tj j τ) := good_parameter_near_neg_one (padic_parameter_basePoint_eq_neg_one j ▸ h.1)
theorem act_eq (γ : M2 ℤ_[3]) (g : M2 ℤ) (c : TensorCoordinates₂ 1 k ℤ) : act γ (tp g c) = tp (γ * g.map (↑)) fun s => (c s : ℤ_[3]) := by
  have := matrix_construction_map (Int.castRingHom ℤ_[3]) g c
  rw [Int.coe_castRingHom] at this
  rw [tensor_power_action_mul, ← this]; rfl

theorem map2 {S S' : Type} (f : S → S') (a b c d : S) : (!![a, b; c, d] : M2 S).map f = !![f a, f b; f c, f d] := by
  ext x y; fin_cases x <;> fin_cases y <;> rfl
theorem act_one (c : TensorCoordinates₂ 1 k ℤ) : act (1 : M2 ℤ_[3]) c = fun s => (c s : ℤ_[3]) := tensor_power_action_one _
theorem LegendreNode.step (M : LegendreMoebiusStatement) (J : TransportMatrixLemma) (T : LegendreTransportLemma) (S : StepStmt) (C : LegendreClassesLemma) {g₀ : M2 ℤ} {γ₀} (d : g₀.det = 1 ∨ g₀.det = 3)
    (t : Tr j (moebiusAction₄ g₀ z₀) z₀ γ₀) (x : LegendreNode k j) : ∃ y : LegendreNode k j, tp ((γ₀ * g₀.map ((↑) : ℤ → ℤ_[3])).map ((↑) : ℤ_[3] → ℚ_[3])) x.u = y.u ∧
      tp (TransportMatrix₃ (tj j (moebiusAction₄ g₀ z₀)) (-1) * (PeriodChangeMatrix g₀ z₀).map j) x.v = y.v := by
  obtain ⟨n, hn⟩ := x.det
  have m := M.2.2.1 x.g (by rw [hn]; positivity) _ z_mem
  obtain ⟨g, γ', e, t', a, b⟩ := S 7 j g₀ x.γ _ m.1 (by norm_num) d x.tr
  have p : 0 < g.det := by rw [e]; omega
  have m' := M.2.2.1 g p _ m.1
  have m₀ := M.2.2.1 g₀ (e ▸ p) _ z_mem
  have q := (m.2.2.2.2.2.2 g p).1
  have nr : ‖-1 - tj j (moebiusAction₄ g (moebiusAction₄ x.g z₀))‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (tj j z₀ - tj j (moebiusAction₄ g₀ z₀)) (tj j (moebiusAction₄ g₀ z₀) - tj j (moebiusAction₄ g (moebiusAction₄ x.g z₀)))
    rw [sub_add_sub_cancel, padic_parameter_basePoint_eq_neg_one] at this
    exact this.trans_lt (max_lt (padic_parameter_basePoint_eq_neg_one j ▸ t.1) t'.1)
  have u := ((((T _ m'.1).2.2 7 j (by norm_num) (good_parameter_near_neg_one nr)).2.2 _ m₀.1).2 _ t').2 _ z_mem _ t
  refine ⟨⟨g * x.g, γ₀ * γ', x.c, ?_, x.w, q ▸ u, ?_⟩, ?_, ?_⟩
  · rcases d with d | d
    · exact ⟨n, by rw [det_mul, e, d, hn, one_mul]⟩
    · exact ⟨n + 1, by rw [det_mul, e, d, hn, pow_succ']⟩
  · rw [q, tensor_power_action_mul]; exact ((C k).2 _).2 _ g (e ▸ d) x.cl
  · have := matrix_construction_map PadicInt.Coe.ringHom (γ₀ * g₀.map (↑)) (act x.γ (tp x.g x.c))
    refine this.symm.trans (funext fun s => congrArg _ (congrFun ?_ s))
    show _ = act (γ₀ * γ') (tp (g * x.g) x.c)
    rw [tensor_power_action_mul g, act_eq _ g, mul_assoc γ₀ γ', a, ← mul_assoc]
    exact (tensor_power_action_mul _ _ _).symm
  · simp only [LegendreNode.v]
    rw [q, tensor_power_action_mul g, ← tensor_power_action_mul, mul_assoc, ← b, ← mul_assoc, (((J 7 _ (by norm_num) (good_parameter_near_neg_one nr)).2.2 _ t'.1).2 _ nr), tensor_power_action_mul, ← matrix_construction_map j,
      ← m'.2.2.2.2.2.1]

theorem legendre_class_membership_of (M : LegendreMoebiusStatement) (J : TransportMatrixLemma) (V : ValStmt) (T : LegendreTransportLemma) (S : StepStmt) (N : LegendreFamilyAuxiliaryStatement) (D7 : DensityAtSeven) (D3 : DensityAtThree)
    (C : LegendreClassesLemma) (F : LegendreFrobeniusLemma) : LegendreMembership := fun p _ hp => by
  have fam : Φ₃.Fam 3 := sigma_fibre _ 3 Nat.prime_three (by decide) (thetaFamily_raw_moving (by decide))
  have L : Leg 3 Φ₃ z₀ := th_leg fam
  refine ⟨3, inferInstance, Φ₃, z₀, by omega, L, fun k => ?_⟩
  obtain ⟨j⟩ := nonempty_ringHom_complex_padicComplex 7
  have g0 : Gd (tj j z₀) := good_parameter_near_neg_one (by simp [padic_parameter_basePoint_eq_neg_one])
  have T0 := (T _ z_mem).2.2 7 j (by norm_num) g0
  have J0 : TransportMatrix₃ (-1 : ℂ_[7]) (-1) = 1 := (J 7 _ (by norm_num) (padic_parameter_basePoint_eq_neg_one j ▸ g0)).2.1
  let b : ∀ c : TensorCoordinates₂ 1 k ℤ, W0 c → LegendreNode k j := fun c w => ⟨1, 1, c, ⟨0, by simp⟩, w, by rw [M.1]; exact T0.1, by rw [M.1, tensor_power_action_one]; exact ((C k).2 c).1 w⟩
  have ι := M.2.1 0 1 (by norm_num)
  have sι := LegendreNode.step (k := k) (j := j) M J T S C (g₀ := !![0, -1; 1, 0]) (γ₀ := 1) (.inl (by simp [det_fin_two])) (by rw [ι.1]; exact T0.1)
  have s3 : ∀ m, Prim 3 m → ∃ g γ, Ker 3 g m ∧ IsUnit γ ∧ Tr j (moebiusAction₄ g z₀) z₀ γ ∧ Skew (TransportMatrix₃ (tj j (moebiusAction₄ g z₀)) (-1) * (PeriodChangeMatrix g z₀).map j) := fun m h => by
    obtain ⟨g, a, n, s⟩ := N j m h
    have := ((T _ (M.2.2.1 g (by rw [a.1]; norm_num) _ z_mem).1).2.2 7 j (by norm_num) (good_parameter_near_neg_one n)).2.2 _ z_mem
    obtain ⟨γ, t⟩ := this.1 (by rwa [padic_parameter_basePoint_eq_neg_one])
    exact ⟨g, γ, a, (this.2 γ t).1, t, s⟩
  obtain ⟨A, hA⟩ := exists_finset_span_eq_top₂ (LegendreNode.u (k := k) (j := j)) (D3 k _ ⟨1, by simp, fun c w => Submodule.subset_span ⟨b c w, by
      funext s
      simp only [LegendreNode.u, b, tensor_power_action_one, act_one, PadicInt.coe_intCast]⟩⟩ (span_range_stable_of_permutes _ _ fun x => (sι x).imp fun y h => by
      rw [← h.1, one_mul, map2]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
      exact congrArg (tp · x.u) (map2 (S := ℤ_[3]) Subtype.val 0 (-1) 1 0).symm) fun m h => by
    obtain ⟨g, γ, a, u, t, -⟩ := s3 m h
    exact ⟨g, γ, a, u, span_range_stable_of_permutes _ _ fun x => (x.step M J T S C (.inr a.1) t).imp fun y h => h.1⟩)
  obtain ⟨g, γ, a, -, t, sk⟩ := s3 ![1, 0] fun h => by simpa using Int.le_of_dvd one_pos (h 0)
  obtain ⟨B, hB⟩ := exists_finset_span_eq_top₂ (LegendreNode.v (k := k) (j := j)) (D7 k _ (j I) _ ⟨(Φ₃.per z₀).map j, by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact ((fam.per_unit z_mem).map j).ne_zero, fun c w => by
      have : j ((2 * Real.pi * I) ^ k) ≠ 0 := by simp
      refine (Submodule.smul_mem_iff _ this).1 (Submodule.subset_span ⟨b c w, ?_⟩)
      funext s
      simp only [LegendreNode.v, b, M.1, padic_parameter_basePoint_eq_neg_one, J0, tensor_power_action_one]
      simp [deRhamFormOfTensor, tp, slotwiseTensorAction]⟩ (by simp) (span_range_stable_of_permutes _ _ fun x => (sι x).imp fun y h => by
      rw [← h.2, ι.1, ι.2, padic_parameter_basePoint_eq_neg_one, J0, one_mul, map2]; simp only [Int.cast_zero, Int.cast_one, one_mul, zero_add, zero_sub, map_zero, map_neg]) sk
    (span_range_stable_of_permutes _ _ fun x => (x.step M J T S C (.inr a.1) t).imp fun y h => h.2))
  classical
  let e := fun i => ((A ∪ B).equivFin.symm i).1
  have he : ∀ x ∈ A ∪ B, ∃ i, e i = x := fun x h => ⟨(A ∪ B).equivFin ⟨x, h⟩, by simp [e]⟩
  let e' : Option _ → LegendreNode k j := fun i => i.elim (b _ (C k).1) e
  have f := F k _ (fun i => (e' i).g) (fun i => (e' i).c) fun i => ⟨(e' i).det, (e' i).w, by
    obtain ⟨K, -, _, h⟩ := (e' i).cl
    have : thT (moebiusAction₄ (e' i).g z₀ 0) ∈ K := (h K le_rfl).2.1 (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin _ _ (.inr ⟨0, rfl⟩)))
    exact IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨_, this⟩ : K))⟩
  obtain ⟨K, l, fd, h⟩ := ((((C k).2 _).1 (C k).1).and f).all (fun x : LegendreNode k j => x.cl) (A ∪ B)
  obtain ⟨⟨c0, f⟩, c⟩ := h K le_rfl
  have nr : ∀ x : LegendreNode k j, Φ₃.Near j (moebiusAction₄ x.g z₀) (j ∘ Φ₃.y z₀) := fun x _ => x.tr.1
  refine ⟨K, l, fd, c0, 7, inferInstance, j, z₀, _, fun i => moebiusAction₄ (e i).g z₀, fun i => tp (e i).g (e i).c, fun i => (e i).γ, z_mem, c0.2.1,
    (minus_one_disc_transport 3 7 _ _ j L (by decide)).1, fun i => ⟨c _ (Subtype.prop _), nr _, val_const 0, (e i).tr.2⟩, hA _ ?_, hB _ ?_, ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨i, rfl⟩ := he x (Finset.mem_union_left _ m)
    exact ⟨i, rfl⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨i, rfl⟩ := he x (Finset.mem_union_right _ m)
    refine ⟨i, (((V 7 j _ (c _ (Subtype.prop _)).1 (by norm_num) (e i).tr.gd).2 _ (nr _)).2 k _).trans ?_⟩
    exact congrArg (fun y => tp (TransportMatrix₃ _ y) _) (padic_parameter_basePoint_eq_neg_one j)
  · convert f using 2 with i i <;> cases i <;> simp [e', b, M.1, tensor_power_action_one]

end MumfordTateTateForms.LG.Sd
