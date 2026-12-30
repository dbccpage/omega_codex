import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Cocycles.Unipotent

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Module Multiplicative ProPGrothendieck.CuspidalExtension TrivSqZeroExt
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension Up)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {W : Type} [AddCommGroup W] [Module ℂ_[p] W] {O : OpenSubgroup X.F}
theorem isAdmissibleFunction_affine (k3 : K3) (o : p ≠ 2) {W' : Type} [AddCommGroup W'] [Module ℂ_[p] W'] [Module.Finite ℂ_[p] W'] {c : X.F → W} (h : IsAdmissibleFunction O c) (f : W × ℂ_[p] →ₗ[ℂ_[p]] W') : IsAdmissibleFunction O fun y => f (c y, 1) := by
  have a : IsAdmissibleFunction O fun _ => (1 : ℂ_[p]) := (k3 p g n X O o W W ℂ_[p] c c).1 _ (.inl (.const _))
  simpa using (((k3 p g n X O o _ _ W' _ _).2 a).2.2.2.2 (((k3 p g n X O o _ _ W' _ _).2 h).2.2.2.2 a).1).2 (LinearMap.toSpanSingleton _ _ f)
theorem module_finite_of_isAdmissibleRepresentation {ρ : X.F → End ℂ_[p] W} (h : IsAdmissibleRepresentation₂ O ρ) : Module.Finite ℂ_[p] W := by
  have := h.1.1
  nontriviality W
  obtain ⟨v, n⟩ := exists_ne (0 : W)
  obtain ⟨l, e⟩ := Module.Projective.exists_dual_eq_one ℂ_[p] n
  exact .of_surjective (LinearMap.applyₗ v : End ℂ_[p] W →ₗ[ℂ_[p]] W) fun u => ⟨l.smulRight u, by simp [e]⟩
theorem exists_admissible_derivation_with_cusp_value (k3 : K3) (re : RepresentationsFromValues) (o : p ≠ 2) {A : Type} [Ring A] [Algebra ℂ_[p] A] {σ : X.F → A} (s : IsAdmissibleRepresentation₂ O σ) {k} (S : CuspidalExtension.ProPSurfaceGroup p 0 (k + 2) O) (E : A) :
    ∃ τ, IsAdmissibleFunction O τ ∧ (∀ x ∈ O, ∀ y ∈ O, τ (x * y) = σ x * τ y + τ x * σ y) ∧ τ (S.c 0 (ofAdd 1)) = E * σ (S.c 0 (ofAdd 1)) := by
  have := s.1.1
  let t : O →* (DualNumber A)ˣ := ((inlHom A A).toMonoidHom.comp ⟨⟨fun y : O => σ y, s.2.1⟩, fun x y : O => s.2.2 _ x.2 _ y.2⟩).toHomUnits
  let u : (DualNumber A)ˣ := ⟨⟨1, E⟩, ⟨1, -E⟩, Prod.ext (one_mul _) (show 1 * -E + E * 1 = 0 by simp), Prod.ext (one_mul _) (show 1 * E + -E * 1 = 0 by simp)⟩
  have : Module.Finite ℂ_[p] (DualNumber A) := (inferInstance : Module.Finite ℂ_[p] (A × A))
  let x := fun i => t (S.c i (ofAdd 1))
  obtain ⟨τ, a, b, -, d⟩ := re p g n X O o 0 _ S _ _ (fstHom ℂ_[p] A A) σ 1 1 (Fin.cons (u * x 0) (Fin.cons ((x 0)⁻¹ * u⁻¹ * x 0 * x 1) fun i => x i.succ.succ))
    ⟨2, by rw [Submodule.pow_succ, Submodule.pow_one]; exact le_bot_iff.1 (Ideal.mul_le.2 fun a (i : a.fst = 0) b (j : b.fst = 0) => TrivSqZeroExt.ext (by simp [i]) (by simp [i, j]))⟩ s (by
      have := congrArg t S.one
      simpa [CuspidalExtension.rel, x, List.ofFn_succ, map_list_prod, mul_assoc, Function.comp_def] using this) (fun i => i.elim0) (by
      refine Fin.cases (one_mul _) (Fin.cases ?_ fun i => rfl)
      have : fstHom ℂ_[p] A A (u⁻¹).1 = 1 := rfl
      simp only [Fin.cons_succ, Fin.cons_zero, Units.val_mul, map_mul, this, mul_one]
      rw [← map_mul, Units.inv_mul, map_one, one_mul]; rfl)
  replace b : ∀ y ∈ O, (τ y).fst = σ y := b
  let f : DualNumber A →ₗ[ℂ_[p]] A := LinearMap.snd ℂ_[p] A A
  exact ⟨fun y => (τ y).snd, isAdmissibleFunction_affine k3 o a.1 (f ∘ₗ LinearMap.fst _ _ _), fun y i y' j => by simp [a.2.2 y i y' j, b y i, b y' j], (congrArg snd (d 0)).trans (show 1 * 0 + E * _ = _ by rw [mul_zero, zero_add]; rfl)⟩
theorem exists_isAdmissibleCocycle_with_cusp_value (k3 : K3) (re : RepresentationsFromValues) (o : p ≠ 2) {ρ : X.F → End ℂ_[p] W} (h : IsAdmissibleRepresentation₂ O ρ) {k} (S : CuspidalExtension.ProPSurfaceGroup p 0 (k + 2) O) (w : W) : ∃ c, IsAdmissibleCocycle O ρ c ∧ c (S.c 0 (ofAdd 1)) = w := by
  have := h.1.1
  have := module_finite_of_isAdmissibleRepresentation h
  let σ : X.F → End ℂ_[p] (W × ℂ_[p]) := fun y => (ρ y).prodMap 1
  have s : IsAdmissibleRepresentation₂ O σ := ⟨isAdmissibleFunction_affine k3 o h.1 (LinearMap.prodMapLinear ℂ_[p] W ℂ_[p] W ℂ_[p] ℂ_[p] ∘ₗ LinearMap.prodMap .id (LinearMap.toSpanSingleton _ _ 1)) |>.imp id fun a => by simpa using a,
    by simp [σ, h.2.1], fun x a y b => by simp [σ, h.2.2 x a y b, LinearMap.prodMap_mul]⟩
  obtain ⟨τ, a, b, d⟩ := exists_admissible_derivation_with_cusp_value k3 re o s S ((LinearMap.snd _ _ _).smulRight (w, 0))
  exact ⟨fun y => (τ y (0, 1)).1, ⟨isAdmissibleFunction_affine k3 o a (LinearMap.fst _ _ _ ∘ₗ LinearMap.applyₗ (0, 1) ∘ₗ LinearMap.fst _ _ _), fun y i y' j => by simp [b y i y' j, σ, add_comm]⟩, by simp [d, σ]⟩
theorem f1_of (cc : MarkedExtensions₂.SurfaceGroupCuspidalElements) (k1 : K1) (k3 : K3) (k4 : K4) (re : RepresentationsFromValues) (x1 : X1) (ai : InnerMapLifting) (hl : FreeFactorsInOpenSubgroups) : F1 := by
  rintro p _ g n X - o U ζ _ ⟨b, i⟩ z h rfl cf
  have := movingCuspNormalizer_profinite cc U
  have z2 := ((k1 p _).2.2.2 _ (MovingCuspNormalizer U).subtype continuous_subtype_val).2.1 ζ z
  obtain ⟨ξ, ⟨-, L⟩, -⟩ := x1 p g _ U.fo ⊤ o _ ℂ_[p] z2 cf
  refine ⟨z2, fun m r gm => ?_⟩
  obtain ⟨O, u, P, -⟩ := L m r gm
  refine ⟨O, u, P, ?_⟩
  obtain ⟨x, rfl⟩ := X.M.surj.comp (movingCuspNormalizer_surjective cc U) b
  let γ := U.A.N.S.c (Fin.last n)
  have cη : Continuous (X.χ.comp (nb U)) := U.fo.ct.comp (U.A.N.π.continuous.comp continuous_subtype_val)
  obtain ⟨k, nil, mem⟩ := ((eventually_unipotent_of_conj_pow (r := r ∘ (MovingCuspNormalizer U).subtype) (η := X.χ.comp (nb U)) (gm.elim fun V v => ⟨V.comap (MovingCuspNormalizer U).subtype continuous_subtype_val, v.1.comp continuous_subtype_val.continuousOn fun _ => id, v.2.1, fun a s b t => v.2.2 _ s _ t⟩)
    ⟨(U.A.N.j.comp γ).toMonoidHom.codRestrict _ (last_cusp_mem_movingCuspNormalizer cc U), (U.A.N.j.comp γ).continuous.subtype_mk _⟩ i fun x s => Subtype.ext ((j_kernelConj _ _ _).symm.trans (congrArg _ ((mem_movingCuspNormalizer_iff cc U).1 x.2 s)))).and (eventually_pow_mul_mem_openSubgroup γ O)).exists
  have y1 : γ (ofAdd (p ^ k)) ≠ 1 := fun e => by
    have : ofAdd ((p : ℤ_[p]) ^ k) ≠ 1 := by simp [(Fact.out : p.Prime).ne_zero]
    exact this ((cc p g _ _ U.A.N.S U.fo.hy).2.2.1 _ (Fin.last n) _ 1 1 this (by simpa using e)).2.1
  obtain ⟨O', le, j, S, e⟩ := (hl p g _ U.fo O o n.succ_ne_zero).1 _ (by simpa using mem 1) y1
  have m' : ∀ s, γ (ofAdd (p ^ k * s)) ∈ O' := fun s => map_ofAdd_eq_ofAdd_mul_of_map_one O'.toSubgroup.subtype continuous_subtype_val (S.c 0) γ _ e s ▸ (S.c 0 _).2
  set ρ := rj (X := U.fo) r
  set y := γ (ofAdd (p ^ k))
  replace nil : IsNilpotent (ρ y - 1) := nil
  have yO : y ∈ O' := by simpa using m' 1
  have R : IsAdmissibleRepresentation₂ O' ρ := ⟨((k3 p g _ U.fo O o _ ℂ_[p] ℂ_[p] ρ 1).2 P.1.1.1).1 _ le, P.1.1.2.1, fun a s b t => P.1.1.2.2 a (le s) b (le t)⟩
  have T : ∀ (d : U.P → _) w, IsAdmissibleFunction (X := U.fo) O' d → (∀ a ∈ O', d (a * y) = d a + ρ a w) → ∀ l : Dual ℂ_[p] _, FunctionalOperator (X := U.fo) (ζ ∘ₗ LinearMap.funLeft _ _ (MovingCuspNormalizer U).subtype) (l ∘ d) y = l (d y) := fun d w a s l => by
    have := point_cocycle_eq_of_unipotent k1 z cη h (a := fun s => ρ (γ (ofAdd (p ^ k * s)))) (d := fun s => d (γ (ofAdd (p ^ k * s)))) (w := w)
      (fun t => by simp only [mul_add, mul_one, ofAdd_add, map_mul]; exact ⟨R.2.2 _ (m' t) _ yO, s _ (m' t)⟩) (by rwa [mul_one]) l
      ((((k3 p g _ U.fo O' o _ ℂ_[p] ℂ_[p] d 1).2 a).2.2.2.1 l).comp_continuous (γ.continuous.comp (continuous_ofAdd.comp (continuous_const_mul _))) m')
    rw [mul_one] at this
    exact .trans (congrArg ζ (funext fun x => congrArg (l ∘ d) (((mem_movingCuspNormalizer_iff cc U).1 x.2 _).trans (by rw [mul_comm]; rfl)))) this
  have cm : Commute u.1 (ρ y) := (Units.mul_inv_eq_iff_eq_mul u).1 (LinearMap.ext fun w => eq_of_sub_eq_zero ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by
    rw [map_sub, sub_eq_zero]
    exact (P.1.2.2 (l ∘ₗ LinearMap.applyₗ w) y (le yO)).trans (T (ρ · w) ((ρ y - 1) w) (isAdmissibleFunction_affine k3 o R.1 (LinearMap.applyₗ w ∘ₗ LinearMap.fst _ _ _)) (fun a s => by simp [R.2.2 a s y yO]) l)))
  have dv : ∀ w, ∃ v, (u.1 - 1) w = (ρ y - 1) v := fun w => by
    obtain ⟨c, s, t⟩ := exists_isAdmissibleCocycle_with_cusp_value k3 re o R S w
    rw [e] at t
    obtain ⟨c', q⟩ := (k4 p g _ U.fo O' o _ _ z2 c s.1).2.1
    obtain ⟨v, f⟩ := P.2 O' le c c' s q
    have : c' y = w := eq_of_sub_eq_zero ((forall_dual_apply_eq_zero_iff ℂ_[p] _).1 fun l => by rw [map_sub, q l y yO, T c _ s.1 (fun a b => s.2 a b y yO), t, sub_self])
    have f := congrArg u.1 (f y yO)
    simp only [this, t, map_sub, ← End.mul_apply, u.val_inv, cm.eq] at f
    exact ⟨-u.1 v, by simpa [sub_eq_neg_add, add_comm] using congrArg Neg.neg f⟩
  obtain ⟨N, nil⟩ := nil
  have : ∀ (j : ℕ) w, ∃ v, ((u.1 - 1) ^ j) w = ((ρ y - 1) ^ j) v := fun j => by induction j with
    | zero => simp
    | succ j s =>
      intro w
      obtain ⟨v, a⟩ := s w
      obtain ⟨v', b⟩ := dv v
      exact ⟨v', by rw [pow_succ', End.mul_apply, a, ← End.mul_apply, (((cm.sub_right (.one_right _)).sub_left (.one_left _)).pow_right j).eq, End.mul_apply, b, pow_succ, End.mul_apply]⟩
  rw [(ai ℂ_[p] _).1 u.1 1 P.1.2.1 End.isSemisimple_id (.one_right _) ⟨N, LinearMap.ext fun w => (this N w).elim fun v a => by rw [a, nil]; rfl⟩, mul_one]
end ProPGrothendieck.IR.J2
