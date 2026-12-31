import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Representations.KernelPowers

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n}
theorem innerPart_on_quotient_algebra_is_element (pk : ConjugatingPairFirstFacts) (xc : InnerPartExistsMultiplicative) (o : p ≠ 2) {ζ} (z : IsSemisimplePoint ζ) (cf : TracesAreFixed (X := X) ζ) {O : OpenSubgroup X.F} {R : Type} [Ring R] [Algebra ℂ_[p] R] [Module.Finite ℂ_[p] R] {σ : X.F → R} (α : R ≃ₐ[ℂ_[p]] R)
    (h : IsAdmissibleRepresentation₂ O (Algebra.lmul ℂ_[p] R ∘ σ)) (s : End.IsSemisimple α.toLinearMap) (t : Tr ζ O (Algebra.lmul ℂ_[p] R ∘ σ) (Algebra.lmul ℂ_[p] R ∘ α ∘ σ)) (sp : ∀ O' ≤ O, Submodule.span ℂ_[p] (σ '' O') = ⊤) :
    ∃ u v : R, u * v = 1 ∧ (∀ a, α a * u = u * a) ∧ (∃ P : Polynomial ℂ_[p], P.Separable ∧ Polynomial.aeval u P = 0) ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] O' (τ : X.F → End ℂ_[p] W) π (ψ : R →ₗ[ℂ_[p]] W), IsInnerPart ζ O' τ π → (∀ y ∈ O, ∀ a, ψ (σ y * a) = τ y (ψ a)) → ψ u = π.1 (ψ 1) := by
  have P : IsSemisimpleConjugatingPair ζ O _ (LinearMap.GeneralLinearGroup.ofLinearEquiv α.toLinearEquiv) := ⟨h, s, fun l y m => .trans (congrArg l (LinearMap.ext fun a => by exact show α (σ y * α.symm a) = α (σ y) * a by simp)) (t l y m)⟩
  obtain ⟨O', le, π, I, -⟩ := (xc p g n X O o ζ R z R _ _ h h cf _).1 P
  have K := fun O (W : Type) [AddCommGroup W] [Module ℂ_[p] W] (W' : Type) [AddCommGroup W'] [Module ℂ_[p] W'] ρ ρ' u u' (a : IsSemisimpleConjugatingPair ζ O ρ u) b => ((pk p g n X O o ζ W z W' ρ ρ' a.1 b).2 u u' a).2.2
  have e : π.1 = Algebra.lmul ℂ_[p] R (π.1 1) := LinearMap.ext fun a => by
    simpa using (LinearMap.congr_fun (((K O' R R _ _ π π I.1 I.1.1).2 (LinearMap.mulRight _ a) (fun y _ => LinearMap.ext fun b => mul_assoc _ _ _) I).1 I) 1).symm
  refine ⟨π.1 1, π.inv 1, (LinearMap.congr_fun e _).symm.trans (LinearMap.congr_fun π.val_inv 1), fun a => ?_, ⟨minpoly _ π.1, PerfectField.separable_iff_squarefree.2 I.1.2.1.minpoly_squarefree,
    Algebra.lmul_injective (R := ℂ_[p]) (by rw [← Polynomial.aeval_algHom_apply, ← e, minpoly.aeval, map_zero])⟩, fun W _ _ O'' τ ϖ ψ J q => ?_⟩
  · refine LinearMap.congr_fun (f := LinearMap.mulRight ℂ_[p] (π.1 1) ∘ₗ α.toLinearMap) (g := LinearMap.mulLeft _ (π.1 1)) (LinearMap.ext_on (sp O' le) ?_) a
    rintro _ ⟨y, m, rfl⟩
    have := LinearMap.congr_fun (eq_of_sub_eq_zero ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => (map_sub l _ _).trans (sub_eq_zero.2 ((t l y (le m)).trans (I.1.2.2 l y m).symm)))) (π.1 1)
    refine this.trans ((congrArg (fun b => π.1 (σ y * b)) (LinearMap.congr_fun π.inv_val 1)).trans ?_)
    rw [End.one_apply, mul_one]; exact LinearMap.congr_fun e _
  · have a := (K O' R R _ _ π π I.1 I.1.1).1 (O' ⊓ O'') inf_le_left
    have b := (K O'' W W _ _ ϖ ϖ J.1 J.1.1).1 (O' ⊓ O'') inf_le_right
    exact LinearMap.congr_fun (((K _ R W _ τ π ϖ a.1 b.1.1).2 ψ (fun y m => LinearMap.ext (q y (le m.1))) (a.2.2 I)).1 (b.2.2 J)) 1
theorem xa_ker {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℚ_[p]) : ∃ P C : Matrix ι ι ℚ_[p], M * P = 0 ∧ P = 1 - C * M := by
  obtain ⟨f, e⟩ := (toLin' M).rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨r, d⟩ := (LinearMap.range (toLin' M)).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  refine ⟨_, LinearMap.toMatrix' (f ∘ₗ r), toLin'.injective (LinearMap.ext fun v => ?_), rfl⟩
  have := congrArg Subtype.val ((LinearMap.congr_fun e _).trans (LinearMap.congr_fun d ⟨_, v, rfl⟩))
  simpa [mul_sub, toLin'_mul, sub_eq_zero, -toLin'_apply] using this.symm
theorem xa_t (ai : InnerMapLifting) {C V R : Type} [Field C] [IsAlgClosed C] [AddCommGroup V] [Module C V] [Module.Finite C V] [Ring R] [Algebra C R] {A : Subalgebra C (End C V)} {Z : (End C V)ˣ} {ν : End C V} (sZ : Z.1.IsSemisimple)
    (zA : ∀ a ∈ A, Z.1 * a * Z.inv ∈ A) (νA : ν ∈ A) (cν : ∀ a ∈ A, Commute ν a) (cZ : Commute ν Z) (nil : IsNilpotent ν) {π : A →ₐ[C] R} {α : R → R} {f : End C V → R} (hπ : Function.Surjective π) (ker : ∀ a, π a = 0 ↔ ∃ b ∈ A, a.1 = b * ν)
    (hα : ∀ a ∈ A, α (f a) = f (Z * a * Z.inv)) (hf : ∀ a : A, f a = π a) {u v : R} (uv : u * v = 1) (hu : ∀ a, α a * u = u * a) {P : Polynomial C} (p1 : P.Separable) (p2 : Polynomial.aeval u P = 0) :
    ∃ s : End C V, s.IsSemisimple ∧ Commute s Z ∧ (∀ a ∈ A, Commute s a) ∧ (∀ B, (∀ a ∈ A, Commute B a) → Commute B Z → Commute B s) ∧
      ∀ w', ν w' = 0 → ∃ w, ν w = 0 ∧ s w' = Z.1 w ∧ ∃ ψ : R →ₗ[C] V, ψ u = w' ∧ ∀ a : A, ψ (π a) = a.1 w := by
  obtain ⟨u, rfl⟩ := hπ u
  obtain ⟨v, rfl⟩ := hπ v
  have un : ∀ b ∈ A, IsUnit (u.1 + b * ν) := fun b m => by
    obtain ⟨t, a, e⟩ := (ker ((u + ⟨b, m⟩ * ⟨ν, νA⟩) * v - 1)).1 (by rw [map_sub, map_mul, map_add, (ker (⟨b, m⟩ * ⟨ν, νA⟩)).2 ⟨b, m, rfl⟩, add_zero, uv, map_one, sub_self])
    exact isUnit_of_mul_isUnit_left (y := v.1) ((show (u.1 + b * ν) * v.1 = t * ν + 1 from eq_add_of_sub_eq e) ▸ ((cν t a).symm.isNilpotent_mul_left nil).isUnit_add_one)
  obtain ⟨b, bA, s1, s2, s3⟩ := (ai C _).2 A Z ν u sZ (fun a m => ⟨zA a m, cν a m, (ker (⟨_, zA a m⟩ * u - u * ⟨a, m⟩)).1 (by
    rw [map_sub, map_mul, map_mul, ← hf, ← hα a m, ← hf ⟨a, m⟩, hu, sub_self])⟩) νA u.2 nil cZ (by simpa using un 0 (zero_mem A))
    ⟨P, p1, Polynomial.aeval_subalgebra_coe P A u ▸ (ker (Polynomial.aeval u P)).1 ((Polynomial.aeval_algHom_apply π u P).symm.trans p2)⟩
  obtain ⟨t, ht⟩ := un b bA
  have tA : t.1 ∈ A := ht ▸ add_mem u.2 (mul_mem bA νA)
  rw [← ht] at s1 s2 s3
  refine ⟨Z.1 * t.inv, sZ.mul_of_commute s2.units_inv_left.symm (xa_inv t s1), (Commute.refl _).mul_left s2.units_inv_left, fun a m => ?_, fun B a e => e.mul_right (a _ tA).units_inv_right, fun w w1 => ?_⟩
  · refine Commute.units_inv_left (u := t * Z⁻¹) (Z.mul_right_inj.1 ?_)
    rw [Units.val_mul, s2.units_inv_right.eq, ← mul_assoc, ← mul_assoc, Z.mul_inv, one_mul, ← mul_assoc, ← mul_assoc]
    exact (s3 _ m).symm
  obtain ⟨w, rfl⟩ := ((End.isUnit_iff _).1 t.isUnit).2 w
  have w0 : ν w = 0 := ((End.isUnit_iff _).1 t.isUnit).1 (by rw [← End.mul_apply, ← (cν _ tA).eq, End.mul_apply, w1, map_zero])
  obtain ⟨d, hd⟩ := π.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
  have : ∀ a : A, (d (π a)).1 w = a.1 w := fun a => by
    obtain ⟨b, -, e⟩ := (ker (d (π a) - a)).1 (by rw [map_sub]; exact sub_eq_zero.2 (LinearMap.congr_fun hd _))
    exact sub_eq_zero.1 ((LinearMap.congr_fun e w).trans (by rw [End.mul_apply, w0, map_zero]))
  exact ⟨w, w0, by rw [End.mul_apply, ← End.mul_apply t.inv, t.inv_val, End.one_apply], LinearMap.applyₗ w ∘ₗ A.val.toLinearMap ∘ₗ d, (this u).trans (by rw [ht]; simp [w0]), this⟩
theorem xa_fix {C V : Type} [Field C] [CharZero C] [AddCommGroup V] [Module C V] {a : End C V} (h : IsNilpotent (a - 1)) {m : ℕ} (o : m ≠ 0) {w} (e : (a ^ m) w = w) : (a - 1) w = 0 := by
  obtain ⟨Q, t⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (p := ∑ i ∈ Finset.range m, (Polynomial.X : Polynomial C) ^ i) (a := 1)
  have t := congrArg (Polynomial.aeval a) t
  simp only [map_sub, map_sum, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, map_one] at t
  have u := ((show Commute (a - 1) (Polynomial.aeval a Q) by have := (Commute.all (Polynomial.X - 1) Q).map (Polynomial.aeval a); rwa [map_sub, Polynomial.aeval_X, map_one] at this).isNilpotent_mul_right h).isUnit_add_right_of_commute
    (((Nat.cast_ne_zero (R := C)).2 o).isUnit.map (algebraMap C _)) (Algebra.commute_algebraMap_right _ _)
  rw [← t, Polynomial.eval_finsetSum] at u
  simp only [Polynomial.eval_pow, Polynomial.eval_X, one_pow, Finset.sum_const, Finset.card_range, nsmul_one, sub_add_cancel] at u
  exact ((End.isUnit_iff _).1 u).1 (by rw [← End.mul_apply, geom_sum_mul, map_zero, LinearMap.sub_apply, e]; simp)
variable {N : Type} [Group N] [TopologicalSpace N] [Pf N] {q : N →ₜ* X.E} {c : Multiplicative ℤ_[p] →ₜ* N} {k : ℕ} {U : Subgroup N} (sj : Function.Surjective q)
  (cq : ∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s))) (gd : Gd q c k U) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : N →* Matrix ι ι ℚ_[p]} (cρ : Continuous ρ)
include sj cq gd cρ in
theorem xa_r : ∃ (m : ℕ) (r : X.E → Matrix (Fin m) (Fin m) ℚ_[p]) (E : (ι → ℂ_[p]) ≃ₗ[ℂ_[p]] Fin m → ℂ_[p]), IsOpenSubgroupRepresentation r ∧ ∀ x ∈ U, ∀ w, (li (ρ (c (ofAdd (p ^ k)))) - 1) w = 0 → li (r (q x)) (E w) = E (li (ρ x) w) := by
  obtain ⟨P, C, a, b⟩ := xa_ker (ρ (c (ofAdd (p ^ k))) - 1)
  have I := fun x (m : x ∈ U) => invariant_mul_and_lf_of_invariant gd (Φ := fun x => ρ x * P + (1 - P)) (by fun_prop) (G := ⊤) (fun _ => trivial) (fun x _ => by rw [sub_mul, sub_eq_zero] at a; rw [map_mul, mul_assoc, a, one_mul]) ⟨m, trivial⟩
  have d : ∀ x ∈ U, P * (ρ x * P) = ρ x * P := fun x m => by
    have := add_right_cancel ((I x m).1 (X.χ (X.M.π (q x⁻¹))))
    rw [mul_comm (_ ^ k : ℤ_[p]), ← (cq _).2, inv_inv, mul_assoc, mul_inv_cancel_left, map_mul, mul_assoc] at this
    nth_rw 1 [b]
    rw [sub_mul, mul_assoc, sub_mul, this, one_mul, sub_self, mul_zero, sub_zero]
  have d1 : P * P = P := by simpa using d 1 U.one_mem
  let e := Fintype.equivFin ι
  refine ⟨_, fun x => reindexAlgEquiv ℚ_[p] _ e (ρ (lf q U x) * P + (1 - P)), LinearEquiv.funCongrLeft _ _ e.symm, ⟨xO sj gd, ?_, ?_, ?_⟩, fun x m w h => ?_⟩
  · rintro _ ⟨x, m, rfl⟩
    refine ContinuousAt.continuousWithinAt (((xa_op sj).map_nhds_eq q.continuous.continuousAt ▸ tendsto_map' : Tendsto (_ ∘ q) _ _ → Tendsto _ (𝓝 (q x)) _) ?_)
    exact ContinuousAt.congr (f := fun x => reindexAlgEquiv ℚ_[p] _ e (ρ x * P + (1 - P))) (Continuous.matrix_reindex (by fun_prop) e e).continuousAt
      (mem_of_superset (gd.1.mem_nhds m) fun y u => congrArg _ (I y u).2.symm)
  · have := (I 1 U.one_mem).2
    rw [map_one] at this
    simp only [this, map_one, one_mul, add_sub_cancel]
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, u, rfl⟩
    rw [← map_mul, ← map_mul]
    beta_reduce
    erw [(I x m).2, (I y u).2, (I _ (mul_mem m u)).2]
    congr 1
    simp only [map_mul, add_mul, mul_add, sub_mul, mul_sub, mul_assoc, d y u, d1, one_mul, mul_one]; abel
  · have : li P w = w := by rw [b]; simp [h]
    rw [← show li (ρ x * P + (1 - P)) w = li (ρ x) w by simp [this], ← (I x m).2]
    beta_reduce
    generalize ρ (lf q U (q x)) * P + (1 - P) = M
    exact (submatrix_mulVec_equiv (bc M) (w ∘ e.symm) e.symm e.symm).trans (by rw [show (w ∘ e.symm) ∘ e.symm.symm = w by ext; simp]; rfl)
abbrev lh (ρ : N →* Matrix ι ι ℚ_[p]) : N →* End ℂ_[p] (ι → ℂ_[p]) := li.toMonoidHom.comp ρ
include cq cρ in
theorem xa_st {b} (i : ¬ IsOfFinOrder (X.χ (X.M.π (q b)))) (J : Subgroup N) : ∃ (k : ℕ) (U : _) (A : Subalgebra ℂ_[p] _), IsNilpotent (lh ρ (c (ofAdd (p ^ k))) - 1) ∧ Gd q c k U ∧ (∀ x ∈ U ⊓ J, lh ρ x ∈ A) ∧
    ∀ V ∈ 𝓝 (1 : N), ∀ K : Submodule ℂ_[p] _, (∀ x ∈ V, x ∈ U ⊓ J → lh ρ x ∈ K) → ∀ a ∈ A, a ∈ K := by
  classical
  let L := lh ρ
  let sp := fun V : Subgroup N => Submodule.span ℂ_[p] (L '' (V ⊓ J :))
  have ev := fun V (v : V ∈ 𝓝 (1 : N)) => ((eventually_unipotent_of_conj_pow (η := X.χ.comp (X.M.π.comp q).toMonoidHom) (xn_gm cρ) c i fun x => (cq x).2).and (xa_U cq v)).exists
  have ex : ∃ d, ∃ k U, IsNilpotent (L (c (ofAdd (p ^ k))) - 1) ∧ Gd q c k U ∧ finrank ℂ_[p] (sp U) = d := (ev _ univ_mem).elim fun k h => h.2.elim fun U u => ⟨_, k, U, h.1, u.1, rfl⟩
  obtain ⟨k, U, nil, gd, hd⟩ := Nat.find_spec ex
  have mA : ∀ x ∈ U ⊓ J, L x ∈ sp U := fun x m => Submodule.subset_span ⟨x, m, rfl⟩
  refine ⟨k, U, (sp U).toSubalgebra (map_one L ▸ mA 1 (one_mem _)) fun x y u v => (Submodule.span_mul_span ℂ_[p] _ _).trans_le
    (Submodule.span_mono (by rintro _ ⟨_, ⟨x, u, rfl⟩, _, ⟨y, v, rfl⟩, rfl⟩; exact ⟨_, mul_mem u v, map_mul L _ _⟩)) (Submodule.mul_mem_mul u v), nil, gd, mA, fun V v K m => ?_⟩
  obtain ⟨k', a, U', u, w⟩ := ev _ (inter_mem v (gd.1.mem_nhds U.one_mem))
  exact (Submodule.eq_of_le_of_finrank_le (S₁ := sp U') (S₂ := sp U) (Submodule.span_mono (Set.image_mono fun x r => ⟨(w r.1).2, r.2⟩)) (hd ▸ Nat.find_min' ex ⟨k', U', a, u, rfl⟩)).ge.trans
    (Submodule.span_le.2 (by rintro _ ⟨x, r, rfl⟩; exact m x (w r.1).1 ⟨(w r.1).2, r.2⟩))
variable {ζ : (N → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (k1 : K1) (z : IsSemisimplePoint ζ) {Z : (End ℂ_[p] (ι → ℂ_[p]))ˣ} (ad : ∀ (l : Dual ℂ_[p] _) B, (ζ fun x => l (lh ρ x * B * lh ρ x⁻¹)) = l (Z * B * Z.inv))
include cq cρ k1 z ad in
theorem commute_unipotent_cusp_sub_one (h1 : ζ (ch fun x => X.χ (X.M.π (q x))) = 1) (nil : IsNilpotent (lh ρ (c (ofAdd (p ^ k))) - 1)) : Commute (lh ρ (c (ofAdd (p ^ k))) - 1) Z := by
  refine (Commute.symm ((Units.mul_inv_eq_iff_eq_mul Z).1 (LinearMap.ext fun w => eq_of_sub_eq_zero ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => ?_)))).sub_left (.one_left _)
  have := point_cocycle_eq_of_unipotent k1 z (η := X.χ.comp (X.M.π.comp q).toMonoidHom) (X.ct.comp (X.M.π.comp q).continuous) h1 (a := fun s => lh ρ (c (ofAdd (p ^ k * s)))) (d := fun s => lh ρ (c (ofAdd (p ^ k * s))) w) (w := (lh ρ (c (ofAdd (p ^ k))) - 1) w)
    (fun s => by simp [mul_add, ofAdd_add]) (by rwa [mul_one]) l ((continuous_dual_matrix_action l w).comp (cρ.comp (c.continuous.comp (continuous_ofAdd.comp (continuous_const_mul _)))))
  rw [mul_one] at this
  rw [map_sub, sub_eq_zero, ← this]
  refine (ad (l ∘ₗ LinearMap.applyₗ w) _).symm.trans (congrArg ζ (funext fun x => ?_))
  rw [← map_mul, ← map_mul, (cq x).2, mul_comm (_ ^ k : ℤ_[p])]; rfl
include sj cq gd cρ k1 z ad in
theorem xa_u (pk : ConjugatingPairFirstFacts) (xc : InnerPartExistsMultiplicative) (o : p ≠ 2) (cf : TracesAreFixed (ζ ∘ₗ LinearMap.funLeft _ _ q)) {A : Subalgebra ℂ_[p] _} {J ν} (hJ : J = (X.M.π.comp q).toMonoidHom.ker) (mA : ∀ x ∈ U ⊓ J, lh ρ x ∈ A)
    (st : ∀ V ∈ 𝓝 (1 : N), ∀ K : Submodule ℂ_[p] _, (∀ x ∈ V, x ∈ U ⊓ J → lh ρ x ∈ K) → ∀ a ∈ A, a ∈ K) (hν : ν = lh ρ (c (ofAdd (p ^ k))) - 1) (νA : ν ∈ A) {R : Type} [Ring R] [Algebra ℂ_[p] R] [Module.Finite ℂ_[p] R]
    {π : A →ₐ[ℂ_[p]] R} {α : R ≃ₐ[ℂ_[p]] R} {f : End ℂ_[p] _ →ₗ[ℂ_[p]] R} (hπ : Function.Surjective π) (ker : π ⟨ν, νA⟩ = 0) (hα : ∀ a ∈ A, α (f a) = f (Z * a * Z.inv)) (sα : End.IsSemisimple α.toLinearMap) (hf : ∀ a : A, f a = π a) :
    ∃ u v : R, u * v = 1 ∧ (∀ a, α a * u = u * a) ∧ (∃ P : Polynomial ℂ_[p], P.Separable ∧ Polynomial.aeval u P = 0) ∧ ∀ (W : Type) [AddCommGroup W] [Module ℂ_[p] W] O' (τ : X.F → End ℂ_[p] W) π (ψ : R →ₗ[ℂ_[p]] W),
      IsInnerPart (ζ ∘ₗ LinearMap.funLeft _ _ q) O' τ π → (∀ y ∈ yO sj gd, ∀ a, ψ (f (lh ρ (lf q U (X.M.j y))) * a) = τ y (ψ a)) → ψ u = π.1 (ψ 1) := by
  subst hJ hν
  set J := (X.M.π.comp q).toMonoidHom.ker
  have := gd.2.1
  have cm : ∀ s, c s ∈ J := fun s => (congrArg X.M.π ((cq _).1.2 ⟨s, rfl⟩)).trans (map_one _)
  let F := (Algebra.lmul ℂ_[p] R).toLinearMap ∘ₗ f
  have fm : ∀ a ∈ A, ∀ b ∈ A, f (a * b) = f a * f b := fun a u b v => (hf (⟨a, u⟩ * ⟨b, v⟩)).trans (by rw [map_mul, ← hf, ← hf])
  have fν : ∀ x ∈ U ⊓ J, f ((lh ρ) (x * c (ofAdd (p ^ k)))) = f ((lh ρ) x) := fun x m => by
    rw [← sub_eq_zero, ← map_sub, map_mul, ← mul_sub_one]; exact (hf (⟨_, mA x m⟩ * ⟨_, νA⟩)).trans (by rw [map_mul, ker, mul_zero])
  have I : ∀ x ∈ U ⊓ J, ∀ y, q x = X.M.j y → f ((lh ρ) (lf q U (X.M.j y))) = f ((lh ρ) x) := fun x m y e => e ▸ eq_of_sub_eq_zero ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
    rw [map_sub, (invariant_mul_and_lf_of_invariant gd (Φ := fun x => l (f ((lh ρ) x))) ((l ∘ₗ f ∘ₗ toLin'.toLinearMap).continuous_of_finiteDimensional.comp (cρ.matrix_map (continuous_algebraMap _ _))) cm (fun x m => congrArg l (fν x m)) m).2, sub_self])
  have Y := @lf_mem_ker_and_section_of_mem_yO _ _ _ _ _ _ _ _ _ _ _ _ _ sj gd
  exact innerPart_on_quotient_algebra_is_element pk xc o (((k1 p N).2.2.2 _ q.toMonoidHom q.continuous).2.1 ζ z) cf (O := yO sj gd) (σ := fun y => f ((lh ρ) (lf q U (X.M.j y)))) α
    ⟨xa_am sj cq gd cρ F fun x m => congrArg (Algebra.lmul ℂ_[p] R) (fν x m), by rw [Function.comp, I 1 (one_mem _) 1 (by simp), map_one (lh ρ), show f 1 = 1 from (hf 1).trans (map_one π), map_one], fun x a y b => by
      simp only [Function.comp]
      rw [I _ (mul_mem (Y a).1 (Y b).1) _ (by rw [map_mul, map_mul, (Y a).2, (Y b).2]), map_mul (lh ρ), fm _ (mA _ (Y a).1) _ (mA _ (Y b).1), map_mul]⟩ sα
    (fun l y a => (congrArg (l ∘ Algebra.lmul ℂ_[p] R) (hα _ (mA _ (Y a).1))).trans ((ad (l ∘ₗ F) _).symm.trans (congrArg ζ (funext fun x => congrArg (l ∘ Algebra.lmul ℂ_[p] R)
      ((congrArg f (by rw [map_mul (lh ρ), map_mul (lh ρ)])).trans (I _ (Subgroup.Normal.conj_mem inferInstance _ (Y a).1 x) _ (by rw [j_kernelConj, map_mul, map_mul, (Y a).2, map_inv]; rfl)).symm)))))
    (fun O' _ => top_le_iff.1 (hπ.forall.2 fun a _ => by
      obtain ⟨S, s, e⟩ := (X.M.j.continuous.isClosedEmbedding X.M.inj).isInducing.isOpen_iff.1 O'.isOpen
      rw [← hf a]
      refine st _ ((s.preimage q.continuous).mem_nhds (by simpa using e.ge O'.one_mem)) (Submodule.comap f (Submodule.span _ _)) (fun x m r => ?_) _ a.2
      obtain ⟨y, t⟩ := (X.M.ex _).1 r.2
      exact Submodule.subset_span ⟨y, e.le (show X.M.j y ∈ S from t ▸ m), I x r y t.symm⟩))
include sj z in
theorem xa_d {ξ} (x : IsSemisimplePoint ξ) {m} {r : X.E → Matrix (Fin m) (Fin m) ℚ_[p]} (E : (ι → ℂ_[p]) ≃ₗ[ℂ_[p]] Fin m → ℂ_[p]) {w w'} (n : ∀ᶠ x in 𝓝 1, li (r (q x)) (E w) = E (li (ρ x) w) ∧ li (r (q x)) (E w') = E (li (ρ x) w'))
    (e' : toLin' (mz (ζ ∘ₗ LinearMap.funLeft _ _ q) r) (E w) = toLin' (mz ξ r) (E w')) (l : Dual ℂ_[p] _) {h} (e : (fun x => l (li (ρ x) w')) =ᶠ[𝓝 1] h ∘ q) : l (toLin' (mz ζ ρ) w) = ξ h := by
  have a : ∀ (θ : (X.E → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) v, (θ fun x => l (E.symm (li (r x) v))) = l (E.symm (toLin' (mz θ r) v)) := fun θ v => (xn_ex r ((l ∘ₗ E.symm.toLinearMap) ∘ₗ LinearMap.applyₗ v)).2
  have b : (ζ fun x => l (li (ρ x) w)) = l (toLin' (mz ζ ρ) w) := (xn_ex ρ (l ∘ₗ LinearMap.applyₗ w)).2
  rw [← b, point_apply_eq_of_eventuallyEq z (h := fun x => l (E.symm (li (r (q x)) (E w)))) (n.mono fun x u => by simp only [u.1, E.symm_apply_apply])]
  refine (a (ζ ∘ₗ LinearMap.funLeft _ _ q) _).trans ?_
  rw [e', ← a]
  refine point_apply_eq_of_eventuallyEq x ?_
  rw [← map_one q, ← (xa_op sj).map_nhds_eq q.continuous.continuousAt]
  exact (n.and e).mono fun x u => (congrArg l (E.symm_apply_eq.2 u.1.2)).trans u.2
end ProPGrothendieck.IR.J2
