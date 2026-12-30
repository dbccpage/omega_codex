import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.FaithfulPart

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter Polynomial ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
theorem mu_xi (k : Type) [Field k] [CharZero k] [IsAlgClosed k] : ∃ ξ : AddChar RatModInt₂ k, Function.Injective ξ := by
  let e : ℚ → ℂ := fun x => Complex.exp (x * (2 * Real.pi * Complex.I))
  have ea (x y) : e (x + y) = e x * e y := by simp [e, add_mul, Complex.exp_add]
  have e1 (x) : e x = 1 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    simp only [e, Complex.exp_eq_one_iff, AddSubgroup.mem_zmultiples_iff, mul_left_inj' Complex.two_pi_I_ne_zero, zsmul_one]
    exact exists_congr fun n => ⟨fun h => by exact_mod_cast h.symm, fun h => by rw [← h]; simp⟩
  have al (x) : e x ∈ algebraicClosure ℚ ℂ := by
    refine (mem_algebraicClosure_iff).2 (IsAlgebraic.of_pow x.den_pos ?_)
    have : e x ^ x.den = 1 := by
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
      exact ⟨x.num, by rw [← mul_assoc]; congr 1; exact_mod_cast Rat.den_mul_eq_num x⟩
    rw [this]; exact isAlgebraic_one
  have : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  let ι : algebraicClosure ℚ ℂ →ₐ[ℚ] k := IsAlgClosed.lift
  let f : ℚ →+ Additive k :=
    { toFun := fun x => Additive.ofMul (ι ⟨e x, al x⟩)
      map_zero' := by
        have : (⟨e 0, al 0⟩ : algebraicClosure ℚ ℂ) = 1 := Subtype.ext ((e1 0).2 (zero_mem _))
        rw [this, map_one]; rfl
      map_add' := fun x y => by
        have : (⟨e (x + y), al _⟩ : algebraicClosure ℚ ℂ) = ⟨e x, al x⟩ * ⟨e y, al y⟩ := Subtype.ext (ea x y)
        rw [this, map_mul]; rfl }
  have f0 (x) : f x = 0 ↔ x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rw [← e1]
    change ι ⟨e x, al x⟩ = 1 ↔ _
    rw [map_eq_one_iff ι ι.injective, Subtype.ext_iff]; rfl
  let F : RatModInt₂ →+ Additive k := QuotientAddGroup.lift _ f fun x h => (f0 x).2 h
  refine ⟨AddChar.toAddMonoidHomEquiv.symm F, ?_⟩
  have : Function.Injective F := (injective_iff_map_eq_zero F).2 fun x => QuotientAddGroup.induction_on x fun x h => (QuotientAddGroup.eq_zero_iff x).2 ((f0 x).1 h)
  exact this
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {A U : CurveWithCusps X} {M : Type} [AddCommGroup M]
theorem mu_ap (g s : X.Au) (h : X.Au → M) : cj M g h s = h (g⁻¹ * s * g) := rfl
theorem mu_mul (g g' : X.Au) (h : X.Au → M) : cj M (g * g') h = cj M g (cj M g' h) := by
  ext s; simp [mu_ap, mul_assoc]
theorem mu_pow (g : X.Au) (n : ℕ) : cj M g ^ n = cj M (g ^ n) := by
  induction n with
  | zero => ext h s; simp [mu_ap]
  | succ n ih => rw [pow_succ, ih, pow_succ]; exact LinearMap.ext fun h => (mu_mul _ _ h).symm
theorem mu_in {𝓕} {h : X.Au → M} (a : A.IsHomExtendedByZero 𝓕 h) {u} (m : u ∈ A.J) : cj M u h = h := by
  ext s; rw [mu_ap]
  by_cases j : s ∈ A.J
  · have := a.1 _ m _ (mul_mem (mul_mem (inv_mem m) j) m)
    rw [← mul_assoc, mul_inv_cancel_left, a.1 _ j _ m, add_comm] at this
    exact (add_left_cancel this).symm
  · rw [a.2.1 s j, a.2.1 _ fun c => j (by simpa [mul_assoc] using mul_mem (mul_mem m c) (inv_mem m))]
theorem mu_c (s : X.Au) (a : Qb p) : X.c (X.res s a) = s (X.c a) := AlgEquiv.restrictNormal_commutes s _ a
theorem mu_res {u} (m : u ∈ A.J) : X.res u = 1 := by
  obtain ⟨S, -, e, -⟩ := A.lv
  rw [e] at m
  ext1 a
  exact X.c.injective ((mu_c u a).trans ((mem_fixingSubgroup_iff _).1 m _ (.inr ⟨a, rfl⟩)))
theorem place_smul₃ {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V) (s : X.Au) : IsPlaceTrivialOnConstants ℚ_[p] (s • V) := by
  refine ⟨fun e => v.1 ?_, fun x a => ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2 (v.2 _ (a.algHom (s⁻¹ : X.Au).toAlgHom))⟩
  ext x
  have : s • x ∈ s • V := e ▸ ValuationSubring.mem_top _
  exact iff_of_true (ValuationSubring.smul_mem_pointwise_smul_iff.1 this) (ValuationSubring.mem_top _)
theorem inv_mul_mul_mem_group_iff_of_normalizes {g} (n : A.NormalisesGroupAndCusps g) (s) : g⁻¹ * s * g ∈ A.J ↔ s ∈ A.J := by
  rw [← n.1]; simp [mul_assoc]
theorem hom_conjAction_of_normalizes {𝓕} {h : X.Au → M} (a : A.IsHomExtendedByZero 𝓕 h) {g} (n : A.NormalisesGroupAndCusps g) : A.IsHomExtendedByZero 𝓕 (cj M g h) := by
  refine ⟨fun s m s' m' => ?_, fun s m => a.2.1 _ (mt (inv_mul_mul_mem_group_iff_of_normalizes n s).1 m), fun W w => ?_⟩
  · simp only [mu_ap]
    rw [← a.1 _ ((inv_mul_mul_mem_group_iff_of_normalizes n s).2 m) _ ((inv_mul_mul_mem_group_iff_of_normalizes n s').2 m')]; simp [mul_assoc]
  obtain ⟨H, ⟨l, ⟨S, f, k⟩, i⟩, b⟩ := a.2.2 W w
  have e (s) : s ∈ H.comap (MulAut.conj g⁻¹).toMonoidHom ↔ g⁻¹ * s * g ∈ H := by simp
  refine ⟨H.comap (MulAut.conj g⁻¹).toMonoidHom, ⟨fun s m => (inv_mul_mul_mem_group_iff_of_normalizes n s).1 (l ((e s).1 m)), ⟨g '' S, f.image _, fun s m => (e s).2 (k _ ?_)⟩, fun V v c s m z => (e s).2 (i (g⁻¹ • V) (place_smul₃ v _) ?_ _ ((inv_mul_mul_mem_group_iff_of_normalizes n s).2 m) ?_)⟩, fun s m => b _ ((e s).1 m)⟩
  · refine (mem_fixingSubgroup_iff _).2 fun x hx => ?_
    have : s • g • x = g • x := (mem_fixingSubgroup_iff _).1 m _ (hx.imp (Set.mem_image_of_mem _) fun ⟨y, hy⟩ => ⟨X.res g y, hy ▸ mu_c g y⟩)
    rw [mul_smul, mul_smul, this, inv_smul_smul]
  · rwa [← n.2, smul_inv_smul]
  · rw [mul_smul, mul_smul, smul_inv_smul, z]
theorem mu_inf {H H' : Subgroup X.Au} (a : A.IsCoveringGroup H) (b : A.IsCoveringGroup H') : A.IsCoveringGroup (H ⊓ H') := by
  obtain ⟨S, f, k⟩ := a.2.1
  obtain ⟨S', f', k'⟩ := b.2.1
  refine ⟨inf_le_left.trans a.1, ⟨S ∪ S', f.union f', fun s m => ⟨k s ?_, k' s ?_⟩⟩, fun V v c s m e => ⟨a.2.2 V v c s m e, b.2.2 V v c s m e⟩⟩
  · exact fixingSubgroup_antitone _ _ (Set.union_subset_union_left _ Set.subset_union_left) m
  · exact fixingSubgroup_antitone _ _ (Set.union_subset_union_left _ Set.subset_union_right) m
variable {q : ℕ} {h h' : X.Au → RatModInt₂}
theorem mu_sub (a : IsPrimaryTorsionCharacter U q h) (b : IsPrimaryTorsionCharacter U q h') : IsPrimaryTorsionCharacter U q (h - h') := by
  obtain ⟨a, k, ak⟩ := a
  obtain ⟨b, j, bj⟩ := b
  obtain ⟨H, o, z⟩ := a.2.2 {0} (by simp)
  obtain ⟨H', o', z'⟩ := b.2.2 {0} (by simp)
  refine ⟨⟨fun s m s' m' => ?_, fun s m => by simp [a.2.1 s m, b.2.1 s m], fun W w => ⟨_, mu_inf o o', fun s m => ?_⟩⟩, k + j, ?_⟩
  · simp only [Pi.sub_apply, a.1 s m s' m', b.1 s m s' m']; abel
  · rw [Pi.sub_apply, z s m.1, z' s m.2, sub_zero]; exact w
  · rw [smul_sub, pow_add, mul_smul, mul_smul, bj, smul_comm, ak]; simp
theorem isPrimaryTorsionCharacter_conjAction (a : IsPrimaryTorsionCharacter U q h) {g} (n : U.NormalisesGroupAndCusps g) : IsPrimaryTorsionCharacter U q (cj RatModInt₂ g h) := ⟨hom_conjAction_of_normalizes a.1 n, a.2.imp fun k e => by rw [← map_nsmul, e, map_zero]⟩
variable {N : ℕ} {χ : X.Au → ZMod N}
theorem isInertiaFixingCharacter_of_mem_group (a : A.IsHomExtendedByZero (pure 0) χ) {u} (m : u ∈ A.J) : IsInertiaFixingCharacter A χ u := by
  refine ⟨⟨fun s => ⟨fun c => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem m) c) m, fun c => mul_mem (mul_mem m c) (inv_mem m)⟩, fun V => ⟨fun c => ?_, fun c => (A.st V c).2 u m⟩⟩, mu_res m ▸ one_mem _, mu_in a m⟩
  simpa using (A.st _ c).2 _ (inv_mem m)
theorem Ig_mul_of_Ig {g g'} (a : IsInertiaFixingCharacter A χ g) (b : IsInertiaFixingCharacter A χ g') : IsInertiaFixingCharacter A χ (g * g') :=
  ⟨⟨fun s => by rw [← b.1.1 s, ← a.1.1 (g' * s * g'⁻¹)]; simp [mul_assoc], fun V => by rw [mul_smul, a.1.2, b.1.2]⟩, map_mul X.res g g' ▸ mul_mem a.2.1 b.2.1, by rw [mu_mul, b.2.2, a.2.2]⟩
theorem normalizes_kernel_level_of_isInertiaFixingCharacter (l : A.IsCoveringWithSameCusps U) (k : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) {g} (a : IsInertiaFixingCharacter A χ g) : U.NormalisesGroupAndCusps g := by
  refine ⟨fun s => ?_, fun V => l.2 ▸ a.1.2 V⟩
  have := congrFun a.2.2 (g * s * g⁻¹)
  rw [mu_ap] at this
  rw [k, k, a.1.1, ← this]; simp [mul_assoc]
theorem mu_cm (a : A.IsHomExtendedByZero (pure 0) χ) (k : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) {g u} (i : IsInertiaFixingCharacter A χ g) (m : u ∈ A.J) (d : IsPrimaryTorsionCharacter U q h) : cj RatModInt₂ g (cj RatModInt₂ u h) = cj RatModInt₂ u (cj RatModInt₂ g h) := by
  have c := (inv_mul_mul_mem_group_iff_of_normalizes i.1 _).2 (inv_mem m)
  have z : χ 1 = 0 := by simpa using a.1 1 (one_mem _) 1 (one_mem _)
  have : g⁻¹ * u⁻¹ * g * u ∈ U.J := (k _).2 ⟨mul_mem c m, by rw [a.1 _ c _ m, ← mu_ap g u⁻¹ χ, i.2.2, ← a.1 _ (inv_mem m) _ m, inv_mul_cancel, z]⟩
  conv_rhs => rw [← mu_in d.1 this]
  simp [← mu_mul, mul_assoc]
theorem mu_list (a : A.IsHomExtendedByZero (pure 0) χ) (l : A.IsCoveringWithSameCusps U) (k : ∀ s, s ∈ U.J ↔ s ∈ A.J ∧ χ s = 0) {g} (i : IsInertiaFixingCharacter A χ g) (L : List X.Au) (m : ∀ u ∈ L, u ∈ A.J) (d : IsPrimaryTorsionCharacter U q h) :
    IsPrimaryTorsionCharacter U q ((L.map fun u => cj RatModInt₂ g - cj RatModInt₂ u).prod h) ∧ (∀ x ∈ A.J, cj RatModInt₂ x ((L.map fun u => cj RatModInt₂ g - cj RatModInt₂ u).prod h) = (L.map fun u => cj RatModInt₂ g - cj RatModInt₂ u).prod (cj RatModInt₂ x h)) ∧
    ∀ u ∈ L, ∃ y, IsPrimaryTorsionCharacter U q y ∧ (L.map fun u => cj RatModInt₂ g - cj RatModInt₂ u).prod h = cj RatModInt₂ g y - cj RatModInt₂ u y := by
  induction L with
  | nil => exact ⟨d, fun _ _ => rfl, by simp⟩
  | cons w L ih =>
    obtain ⟨i1, i2, i3⟩ := ih fun u c => m u (List.mem_cons_of_mem _ c)
    have mw := m w List.mem_cons_self
    have st {y} (c : IsPrimaryTorsionCharacter U q y) : IsPrimaryTorsionCharacter U q (cj RatModInt₂ g y - cj RatModInt₂ w y) := mu_sub (isPrimaryTorsionCharacter_conjAction c (normalizes_kernel_level_of_isInertiaFixingCharacter l k i)) (isPrimaryTorsionCharacter_conjAction c (normalizes_kernel_level_of_isInertiaFixingCharacter l k (isInertiaFixingCharacter_of_mem_group a mw)))
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply]
    refine ⟨st i1, fun x c => by rw [map_sub, ← i2 x c, mu_cm a k i c i1, mu_cm a k (isInertiaFixingCharacter_of_mem_group a mw) c i1], fun u c => ?_⟩
    rcases List.mem_cons.1 c with rfl | c
    · exact ⟨_, i1, rfl⟩
    obtain ⟨y, dy, e⟩ := i3 u c
    have mu := m u (List.mem_cons_of_mem _ c)
    refine ⟨_, st dy, ?_⟩
    simp only [e, map_sub]
    rw [mu_cm a k i mu dy, mu_cm a k i mw dy, mu_cm a k (isInertiaFixingCharacter_of_mem_group a mw) mu dy]; abel
end
theorem mu_of (_ : LevelsRanksParameters) (_ : EulerRankExistsUnique) (_ : SheetFunctionsSeriesZerosUnits) (_ : SheetWeierstrassFactorization) (wi : WildInertiaAndTameGroup) (a0 : A0) (_ : S3) (s4 : S4) (_ : F3) (s5 : S5) : InertiaFixingCharacterAction := by
  intro p _ X hp A U q n χ o k v c1 c2 c3 a l kk mo c4 c5 eu g u i hu
  obtain ⟨r, hr⟩ := (wi p hp 1).2.2.1
  obtain ⟨ξ, hξ⟩ := mu_xi (Qb p)
  obtain ⟨τ, hτ, -⟩ := (a0 p hp).1 1 1 0 (by simp)
  replace hτ : InducesDivisorClassMap (fun x => (x.1, x.2 + 1)) τ := by simpa using hτ
  replace s4 := fun j h => s4 p X hp A U q n χ o k v c1 c2 c3 a l kk mo c4 c5 r ξ j h hr hξ
  obtain ⟨dv, fi⟩ := s5 p X hp A U q n χ o k v c1 c2 c3 a l kk mo c4 c5 r ξ hr hξ
  replace fi := fi eu
  have L := fun h => mu_list (q := q) (h := h) a l kk i (List.ofFn u) (by simpa [List.mem_ofFn] using fun j => (hu j).1)
  rw [List.map_ofFn] at L
  unfold KillsFaithfulPart
  set P := (List.ofFn fun j => cj RatModInt₂ g - cj RatModInt₂ (u j)).prod
  replace L : ∀ h, IsPrimaryTorsionCharacter U q h → IsPrimaryTorsionCharacter U q (P h) ∧ (∀ x ∈ A.J, cj RatModInt₂ x (P h) = P (cj RatModInt₂ x h)) ∧ ∀ w ∈ List.ofFn u, ∃ y, IsPrimaryTorsionCharacter U q y ∧ P h = cj RatModInt₂ g y - cj RatModInt₂ w y := L
  have ae {h} (d : IsPrimaryTorsionCharacter U q h) (f : ℤ[X]) : aeval (cj RatModInt₂ o) f (P h) = P (aeval (cj RatModInt₂ o) f h) := by
    induction f using Polynomial.induction_on' with
    | add f f' x y => simp only [map_add, LinearMap.add_apply, x, y]
    | monomial e z => simp only [aeval_monomial, mu_pow, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, (L h d).2.1 _ (pow_mem mo e)]
  have key {h} (d : IsFaithfulTorsionCharacter U q (n * p) o h) : IsFaithfulTorsionCharacter U q (n * p) o (P h) ∧ ∀ j (e : ℕ), IsReducedClassOfCharacter U (v j) r ξ (cj RatModInt₂ (o ^ e) (P h)) 0 := by
    refine ⟨⟨(L h d.1).1, by rw [ae d.1, d.2, map_zero]⟩, fun j e => ?_⟩
    have d' := isPrimaryTorsionCharacter_conjAction d.1 (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (pow_mem mo e)))
    obtain ⟨y, dy, ey⟩ := (L _ d').2.2 (u j) (List.mem_ofFn.2 ⟨j, rfl⟩)
    have ig := Ig_mul_of_Ig (isInertiaFixingCharacter_of_mem_group a (inv_mem (hu j).1)) i
    have du := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk (isInertiaFixingCharacter_of_mem_group a (hu j).1))
    have dg := isPrimaryTorsionCharacter_conjAction dy (normalizes_kernel_level_of_isInertiaFixingCharacter l kk i)
    obtain ⟨⟨c, hc, -⟩, t⟩ := s4 j _ du
    have t2 := (t c hc).2 _ 0 τ ig (hu j).2 hτ
    rw [mu_cm a kk ig (hu j).1 dy, ← mu_mul, mul_inv_cancel_left, pow_zero, Module.End.one_apply] at t2
    obtain ⟨⟨c0, h0, -⟩, t0⟩ := s4 j _ (mu_sub dg du)
    have t3 := (t0 c0 h0).1 _ _ du hc
    rw [sub_add_cancel] at t3
    have : c0 = 0 := by simpa using (s4 j _ dg).1.unique t3 t2
    rwa [(L h d.1).2.1 _ (pow_mem mo e), ey, ← this]
  have dk (e : ℕ) : ∀ h, IsFaithfulTorsionCharacter U q (n * p) o h → ∃ y, IsFaithfulTorsionCharacter U q (n * p) o y ∧ q ^ e • y = h := by
    induction e with
    | zero => exact fun h d => ⟨h, d, by simp⟩
    | succ e ih =>
      intro h d
      obtain ⟨y, dy, rfl⟩ := ih h d
      obtain ⟨z, dz, rfl⟩ := dv y dy
      exact ⟨z, dz, by rw [pow_succ, mul_smul]⟩
  have ev := (eventually_all_finite (l := atTop) fi (p := fun x (e : ℕ) => q ^ e • x = 0)).2 fun x m => by
    obtain ⟨e, he⟩ := m.1.1.2
    filter_upwards [eventually_ge_atTop e] with b hb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' hb
    rw [pow_add, mul_smul, he, smul_zero]
  obtain ⟨e, he⟩ := ev.exists
  intro h d
  obtain ⟨y, dy, rfl⟩ := dk e h d
  rw [map_nsmul]
  exact he _ (key dy)
end ProPGrothendieck.CurvesOverTowers
