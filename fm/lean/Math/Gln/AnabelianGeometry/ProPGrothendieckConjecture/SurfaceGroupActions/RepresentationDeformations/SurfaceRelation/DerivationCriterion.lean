import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.A
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix TrivSqZeroExt
section
variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
def dualMatrixFst : Matrix n n (DualNumber R) →+* Matrix n n R := (fstHom R R R).toRingHom.mapMatrix
def dualMatrixSnd : Matrix n n (DualNumber R) →+ Matrix n n R := (sndHom R R).toAddMonoidHom.mapMatrix
theorem dualMatrixSnd_mul (x y : Matrix n n (DualNumber R)) : dualMatrixSnd (x * y) = dualMatrixSnd x * dualMatrixFst y + dualMatrixFst x * dualMatrixSnd y := Matrix.ext fun k l => by
  simp [dualMatrixSnd, dualMatrixFst, mul_apply, Finset.sum_add_distrib, add_comm]
theorem dualMatrixSnd_one : dualMatrixSnd (1 : Matrix n n (DualNumber R)) = 0 := by simpa using dualMatrixSnd_mul (1 : Matrix n n (DualNumber R)) 1
theorem dualMatrix_ext {x y : Matrix n n (DualNumber R)} (a : dualMatrixFst x = dualMatrixFst y) (b : dualMatrixSnd x = dualMatrixSnd y) : x = y :=
  Matrix.ext fun k l => TrivSqZeroExt.ext (congrFun₂ a k l) (congrFun₂ b k l)
theorem dualMatrixFst_du {I : Type} (r D : I → Matrix n n R) (i) : dualMatrixFst (du r D i) = r i := rfl
omit [Fintype n] [DecidableEq n] in
theorem dualMatrixSnd_du {I : Type} (r D : I → Matrix n n R) (i) : dualMatrixSnd (du r D i) = D i := rfl
end
variable {p : ℕ} [Fact p.Prime] {σ n : Type} [Fintype n] [DecidableEq n]
variable (p σ n) in
def dualMatrixBoundedSubgroup {δ C : ℝ} (d : 0 ≤ δ) (c : 0 ≤ C) (N m : ℕ) : AddSubgroup (Matrix n n (DualNumber (PS p σ))) where
  carrier := {x | dualMatrixFst x ∈ coeffBoundedMatrices p σ n d m ∧ ∀ k l (I : σ →₀ ℕ), I.degree ≤ N → ‖dualMatrixSnd x k l I‖ ≤ C * δ ^ (m - 1 - I.degree)}
  zero_mem' := ⟨by simp, fun _ _ _ _ => norm_zero.trans_le (by positivity)⟩
  add_mem' a b := ⟨by rw [map_add]; exact add_mem a.1 b.1, fun k l I h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (a.2 k l I h) (b.2 k l I h))⟩
  neg_mem' a := ⟨by rw [map_neg]; exact neg_mem a.1, fun k l I h => (norm_neg _).trans_le (a.2 k l I h)⟩
theorem dualMatrixBoundedSubgroup_filtration {δ C : ℝ} (d : 0 ≤ δ) (c : 0 ≤ C) (N) (d1 : δ ≤ 1) (dp : ‖(p : ℂ_[p])‖ ≤ δ) : PadicRingFiltration p (dualMatrixBoundedSubgroup p σ n d c N) := by
  have w := r1_w (σ := σ) (n := n) d d1 dp
  refine ⟨⟨by rw [map_one]; exact w.one, fun k l I _ => ?_⟩, fun _ _ o _ s => ⟨w.anti o s.1, fun k l I h => (s.2 k l I h).trans ?_⟩,
    fun a b => ⟨by rw [map_mul]; exact w.mul a.1 b.1, fun k l I h => ?_⟩, ⟨by rw [map_natCast]; exact w.pp, fun k l I _ => ?_⟩⟩
  · rw [dualMatrixSnd_one]; exact norm_zero.trans_le (by positivity)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d d1 (by omega)) c
  · rw [dualMatrixSnd_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (r1_mul _ _ k l I (by positivity) fun m J K e => ?_) (r1_mul _ _ k l I (by positivity) fun m J K e => ?_))
    all_goals subst e; rw [map_add] at h ⊢
    · refine (mul_le_mul (a.2 k m J (by omega)) (b.1 m l K) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d d1 (by omega)) c
    · refine (mul_le_mul (a.1 k m J) (b.2 m l K (by omega)) (norm_nonneg _) (by positivity)).trans ?_
      rw [mul_left_comm, ← pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one d d1 (by omega)) c
  · rw [← nsmul_one, map_nsmul, dualMatrixSnd_one, nsmul_zero]; exact norm_zero.trans_le (by positivity)
theorem derivation_map_one {X : Fr p} {ρ : X.Q →* Matrix n n (PS p σ)} {D} (h : De ρ D) : D 1 = 0 := by simpa using h.2 1 1
theorem derivation_with_given_values : ForAllIntegralFamilies fun p _ X σ n _ _ ρ => ∀ ξ : X.I → Matrix n n (PS p σ), (∃! D, De ρ D ∧ D ∘ X.z = ξ) ↔
    ∀ α β : Fin X.g → GL n (DualNumber (PS p σ)), (∀ i, (Sum.elim α β i).1 = du (ρ ∘ X.z) ξ i) → rel α β = 1 := by
  intro p _ X σ n _ _ _ _ ρ u ξ
  constructor
  · rintro ⟨D, ⟨h, rfl⟩, -⟩ α β e
    let t : X.Q →* Matrix n n (DualNumber (PS p σ)) := ⟨⟨du ρ D, dualMatrix_ext (by rw [dualMatrixFst_du, map_one, map_one]) (by rw [dualMatrixSnd_du, dualMatrixSnd_one, derivation_map_one h])⟩,
      fun x y => dualMatrix_ext (by rw [map_mul]; exact map_mul ρ x y) (by rw [dualMatrixSnd_mul]; exact h.2 x y)⟩
    rw [show α = t.toHomUnits ∘ X.a from funext fun i => Units.ext (e (.inl i)), show β = t.toHomUnits ∘ X.b from funext fun i => Units.ext (e (.inr i)),
      ← ProSigmaSurfaceGroups.map_surfaceRel, X.sf.2.1, map_one]
  intro r
  have i1 : ∀ q, ρ q * ρ q⁻¹ = 1 := fun q => by rw [← map_mul, mul_inv_cancel, map_one]
  have i2 : ∀ q, ρ q⁻¹ * ρ q = 1 := fun q => by rw [← map_mul, inv_mul_cancel, map_one]
  let U : X.I → GL n (DualNumber (PS p σ)) := fun i => ⟨du (ρ ∘ X.z) ξ i, du (fun i => ρ (X.z i)⁻¹) (fun i => -(ρ (X.z i)⁻¹ * ξ i * ρ (X.z i)⁻¹)) i,
    dualMatrix_ext (by rw [map_mul, map_one]; exact i1 _) (by simp [dualMatrixSnd_mul, dualMatrixSnd_one, dualMatrixFst_du, dualMatrixSnd_du, ← mul_assoc, i1]),
    dualMatrix_ext (by rw [map_mul, map_one]; exact i2 _) (by simp [dualMatrixSnd_mul, dualMatrixSnd_one, dualMatrixFst_du, dualMatrixSnd_du, mul_assoc, i2])⟩
  have eU : Sum.elim (U ∘ .inl) (U ∘ .inr) = U := Sum.elim_comp_inl_inr U
  replace r := r (U ∘ .inl) (U ∘ .inr) fun i => by rw [eU]
  obtain ⟨δ, d1, dp, dd⟩ : ∃ δ < (1 : ℝ), ‖(p : ℂ_[p])‖ ≤ δ ∧ ∀ i k l, ‖(ρ (X.z i) - 1) k l 0‖ ≤ δ :=
    ⟨max ‖(p : ℂ_[p])‖ ‖fun i k l => (ρ (X.z i) - 1) k l 0‖, max_lt r1_p (by simp only [pi_norm_lt_iff zero_lt_one]; exact fun i k l => ((u k l 0).2 _).2), le_max_left _ _,
      fun i k l => le_max_of_le_right ((norm_le_pi_norm (fun l => (ρ (X.z i) - 1) k l 0) l).trans ((norm_le_pi_norm (fun k l => (ρ (X.z i) - 1) k l 0) k).trans
        (norm_le_pi_norm (fun i k l => (ρ (X.z i) - 1) k l 0) i)))⟩
  have d := (norm_nonneg _).trans dp
  have w := r1_w (σ := σ) (n := n) d d1.le dp
  have u0 : ∀ q, ρ q ∈ coeffBoundedMatrices p σ n d 0 := fun q k l I => by simpa using ((u k l I).2 q).1
  have u1 : ∀ i, ρ (X.z i) - 1 ∈ coeffBoundedMatrices p σ n d 1 := fun i k l I => by
    obtain rfl | e := eq_or_ne I 0
    · simpa using dd i k l
    rw [Nat.sub_eq_zero_of_le (Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff I).1 e))]
    simpa using sub_mem (u0 _) w.one k l I
  have ex : ∀ k l I, ∃ L : X.Q → ℂ_[p], Continuous L ∧ ∀ f, L (FreeGroup.lift X.z f) = dualMatrixSnd (FreeGroup.lift U f).1 k l I := fun k l I => by
    obtain ⟨C, c⟩ := ((Set.finite_univ (α := X.I × n × n)).image2 (fun m K => max ‖dualMatrixSnd (U m.1).1 m.2.1 m.2.2 K‖ ‖dualMatrixSnd (U m.1)⁻¹.1 m.2.1 m.2.2 K‖)
      (Finsupp.finite_of_degree_le I.degree)).bddAbove
    have := (r1_core (dualMatrixBoundedSubgroup_filtration d (abs_nonneg C) I.degree d1.le dp) X.sf _ _ r fun i => ?_).2 ⟨⟨fun x => dualMatrixSnd x k l I, rfl⟩, fun _ _ => rfl⟩ (fun m => |C| * δ ^ (m - (1 + I.degree)))
      (by simpa using (r1_lim d d1 _).const_mul |C|) fun m x s => Nat.sub_sub .. ▸ s.2 k l I le_rfl
    · rw [eU] at this; exact this
    rw [eU]
    refine ⟨⟨by rw [map_sub, map_one]; exact u1 i, fun k l K h => ?_⟩, u0 _, fun k l K h => ?_⟩
    · simpa [dualMatrixSnd_one] using ((le_max_left _ _).trans (c ⟨(i, k, l), trivial, K, h, rfl⟩)).trans (le_abs_self C)
    · simpa only [Nat.zero_sub, pow_zero, mul_one] using ((le_max_right _ _).trans (c ⟨(i, k, l), trivial, K, h, rfl⟩)).trans (le_abs_self C)
  choose L L1 L2 using ex
  let D : X.Q → Matrix n n (PS p σ) := fun q => of fun k l I => L k l I q
  have D2 : ∀ f, D (FreeGroup.lift X.z f) = dualMatrixSnd (FreeGroup.lift U f).1 := fun f => Matrix.ext fun k l => funext fun I => L2 k l I f
  have D3 : ∀ f, ρ (FreeGroup.lift X.z f) = dualMatrixFst (FreeGroup.lift U f).1 := fun f => DFunLike.congr_fun (FreeGroup.ext_hom (ρ.comp (FreeGroup.lift X.z))
    (dualMatrixFst.toMonoidHom.comp ((Units.coeHom _).comp (FreeGroup.lift U))) fun i => by simp [U, dualMatrixFst_du]) f
  refine existsUnique_of_exists_of_unique ⟨D, ⟨L1, (denseRange_freeGroup_lift_of_isProPSurfaceGroup X.pro X.sf).induction_on₂ (p := fun x y => D (x * y) = D x * ρ y + ρ x * D y)
    (r1_cl (fun k l I => (L1 k l I).comp continuous_mul) fun k l I => (r1_cm (fun k l I => (L1 k l I).comp _root_.continuous_fst) (fun k l I => (u k l I).1.comp _root_.continuous_snd) k l I).add
      (r1_cm (fun k l I => (u k l I).1.comp _root_.continuous_fst) (fun k l I => (L1 k l I).comp _root_.continuous_snd) k l I)) fun f f' => ?_⟩, funext fun i => ?_⟩ fun x y s t => ?_
  · show D (FreeGroup.lift X.z f * FreeGroup.lift X.z f') = D (FreeGroup.lift X.z f) * ρ (FreeGroup.lift X.z f') + ρ (FreeGroup.lift X.z f) * D (FreeGroup.lift X.z f')
    rw [← map_mul, D2, D2, D2, D3, D3, map_mul, Units.val_mul, dualMatrixSnd_mul]
  · simpa [U, dualMatrixSnd_du] using D2 (.of i)
  exact funext (M.mk_ind X.pro X.sf ⟨⟨{q | x q = y q}, fun {a b} (e : _ = _) (e' : _ = _) => show _ = _ by rw [s.1.2, t.1.2, e, e']⟩, (derivation_map_one s.1).trans (derivation_map_one t.1).symm⟩
    (r1_cl s.1.1 t.1.1) fun i => congrFun (s.2.trans t.2.symm) i)
end ProPGrothendieck.SurfaceGroupOuterActions.A
