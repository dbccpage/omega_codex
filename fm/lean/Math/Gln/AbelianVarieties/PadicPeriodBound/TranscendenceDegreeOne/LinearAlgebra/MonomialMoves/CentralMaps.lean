import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.Sizes

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem MvPolynomial MumfordTateTateForms.LU
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable {c : Cx A Φ K l k δ Ax} {ι κ ν : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {v : Win c.F} {m m' : SignedMove} {j : ℕ} {s s' D : ℕ → ℕ} {a : ℕ → Fin c.gens.κ → ℕ}
theorem mul_mul_mul_mul_cancel_of_eq_one {S : Type} [CommRing S] {u r u' r' : S} (h : u * r = 1) (h' : u' * r' = 1) (x : S) : u * (r' * (u' * (r * x))) = x := by
  linear_combination (u' * r' * x) * h + x * h'
theorem rank_sum_le {A T ι κ : Type} [Fintype T] [Fintype ι] [Fintype κ] (B : Finset A) (U : A → Matrix κ T K) (W : A → Matrix T ι K) :
    (∑ x ∈ B, U x * W x).rank ≤ B.card * card T := by
  rw [show ∑ x ∈ B, U x * W x = (of fun y (p : B × T) => U p.1 y p.2) * of fun p y => W p.1 p.2 y from by
    ext y z; simp only [Matrix.sum_apply, Matrix.mul_apply, sum_prod_type, of_apply]; exact congrArg _ (Finset.sum_coe_sort B fun x => ∑ t, U x y t * W x t z).symm]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (by simp))
theorem hat_lev (o : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j)) (W : ℕ → ℕ) {ν : Type} [Fintype ν] [DecidableEq ν] (ψ : c.cov.S j →+* Matrix ν ν K)
    (u : IsUnit (ψ (∏ x, if num' (W j) (a j) j x 0 = 0 then 1 else card (Fin (g + g) → c.Zn j) * num' (W j) (a j) j x 0))) :
    ∃ t, IsUnit t ∧ (t - via ψ (moveMonomialMatrix v m W a j)).rank * card (Fin (g + g) → c.Zn j) ≤
      (Finset.univ.filter fun x => num' (W j) (a j) j x 0 = 0).card * card ((FrameProductIndex v).ι j × ν) := by
  have := c.dom j
  have z := isPrimitiveRoot_zeta_level.map_of_injective (c.embedHom_injective j)
  have p := nat_unit (c := c) (j := j) (card_ne_zero (α := Fin (g + g) → c.Zn j))
  have h := moveBlocks_completeOrthogonalIdempotents o i z p
  have q := TT_one (v := v) (B := StandardIntegerMatrix g) o i (-StandardIntegerMatrix g)
  let F : _ → MvPowerSeries (Fin (g + g)) (c.cov.S j) := fun x d => c.oK j ((∏ i, (d i).factorial : ℕ) : K)⁻¹ * (card (Fin (g + g) → c.Zn j) * num' (W j) (a j) j x d)
  let F' := fun x => if num' (W j) (a j) j x 0 = 0 then 1 else F x
  have f : moveMonomialMatrix v m W a j = blkH h (q.hs _) F := (moveMonomialMatrix_eq_sum_kronecker W a).trans (Finset.sum_congr rfl fun x _ => by
    rw [smul_kronecker, ← kronecker_smul]
    refine congrArg _ (Matrix.ext fun y y' => ?_)
    rw [Matrix.smul_apply, q.hs_apply, map_apply, map_apply, coeffSum_eq_sum_support, coeffSum_eq_sum_support, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_comm]
    refine congrArg _ (Eq.symm ?_)
    exact mul_mul_mul_mul_cancel_of_eq_one p (nat_unit (Finset.prod_ne_zero_iff.2 fun _ _ => Nat.factorial_ne_zero _)) _)
  refine ⟨_, blk_unit ψ h q (totalDegree_movePolynomial_le_weight _) F' (by
    convert u using 3 with x
    rw [apply_ite MvPowerSeries.constantCoeff, map_one]
    exact if_congr .rfl rfl (show F x 0 = _ by simp [F])), ?_⟩
  obtain ⟨T, _, b, d⟩ := moveBlock_factors_through_orbits (c := c) o i
  choose U Cc d using d _ _ z.1
  have w : via ψ (blkH h (q.hs _) F') - via ψ (moveMonomialMatrix v m W a j) = ∑ x ∈ Finset.univ.filter fun x => num' (W j) (a j) j x 0 = 0,
      via ψ ((c.oK j (card (Fin (g + g) → c.Zn j) : K)⁻¹ • U x) ⊗ₖ q.hs _ (1 - F x)) * via ψ (Cc x ⊗ₖ (1 : Matrix ((P v).ι j) ((P v).ι j) _)) := by
    simp only [← via_mul, ← mul_kronecker_mul, Matrix.smul_mul, ← d, mul_one]
    rw [f]
    refine (map_sub (blockMatrixHom ψ _) _ _).symm.trans ((congrArg _ ?_).trans (map_sum (blockMatrixHom ψ _) _ _))
    rw [← map_sub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Pi.sub_apply, F']
    split_ifs <;> simp
  rw [w]
  refine (Nat.mul_le_mul_right _ (rank_sum_le _ _ _)).trans_eq ?_
  simp only [card_prod, ← b]; ring
theorem hat_gi (o : m.IsAdmissibleMove δ) (h : ∀ᶠ j in c.UU, 1 ≤ D j) (b : ∀ j i, a j i ≤ D j) : IsNearlyInvertibleOffDivisor (moveMonomialMatrix v m (c.τ * D) a) := by
  have := c.dom
  refine ⟨fun j => ∏ x, if num' ((c.τ * D) j) (a j) j x 0 = 0 then 1 else card (Fin (g + g) → c.Zn j) * num' ((c.τ * D) j) (a j) j x 0,
    fun j => Finset.prod_ne_zero_iff.2 fun x _ => ?_, fun ν Ψ u => ?_⟩
  · split_ifs with z; exacts [one_ne_zero, mul_ne_zero (nat_ne card_ne_zero) z]
  obtain ⟨t, w⟩ := Filter.skolem.1 ((mv_in o).mono fun j i => hat_lev (v := v) o i (c.τ * D) (Ψ.ψ j) (u j))
  refine (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (θ := t) (.refl ((FrameProductIndex v).mul ν)) (w.mono fun j x => x.1.exists_left_inv)).nr (ExponentialSizeIndexSets.Lil.iff.2 fun ε p => ?_)
  obtain ⟨z, hz⟩ := c.Z_finite_nonempty_le.2.1
  obtain ⟨C, r⟩ := c.num_rep
  filter_upwards [w, r, h, c.tendsto_level_pow_atTop₂.eventually (few_bad_torsion_points c.std.2.1 c.gens hz ε p)] with j w r h q
  obtain ⟨N₀, n, r⟩ := r _ (Nat.one_le_iff_ne_zero.1 h)
  have f : ((Finset.univ.filter fun x => num' ((c.τ * D) j) (a j) j x 0 = 0).card : ℝ) ≤ ε * card (Fin (g + g) → c.Zn j) := by
    refine (le_trans (Nat.cast_le.2 ?_) q).trans_eq (by rw [card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow _ (g + g)])
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun x y => ?_) (Set.toFinite _)
    obtain ⟨f, -, f₁, -, f₂, -⟩ := r (a j) 0 x (b j) (by simp)
    obtain rfl : f = 0 := c.embedHom_injective j (f₂.symm.trans ((congrArg _ (Finset.mem_filter.1 y).2).trans ((mul_zero _).trans (map_zero _).symm)))
    have := (mul_eq_zero.1 (f₁ z).symm).resolve_left (Nat.cast_ne_zero.2 n)
    rw [nF, hat, MumfordTateTateForms.taylorCoeff_zero₄, mulVec_zero, add_zero, mul_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff] at this
    exact this.imp (fun t => t.elim eq_zero_of_pow_eq_zero (by simp)) fun ⟨i, _, t⟩ => ⟨i, eq_zero_of_pow_eq_zero t⟩
  refine (abs_of_nonneg (c.S.rk_nn _)).trans_le (le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 (card_pos (α := Fin (g + g) → c.Zn j))))
  have := (Nat.cast_le (α := ℝ)).2 w.2
  rw [Nat.cast_mul, Nat.cast_mul] at this
  exact this.trans ((mul_le_mul_of_nonneg_right f (Nat.cast_nonneg _)).trans_eq (mul_right_comm _ _ _))
theorem Le'.nat {i : ℕ} {f f' : ℕ → ℕ} (h : Le' (c := c) i (f ·) (f' ·)) : ∀ᶠ j in c.UU, f j * c.τ j ^ i ≤ f' j ∧ f j ≤ f' j := (h.and c.τ_pos).mono fun j a =>
  have : f j * c.τ j ^ i ≤ f' j := by have := a.1; beta_reduce at this; exact_mod_cast this
  ⟨this, (Nat.le_mul_of_pos_right _ (pow_pos a.2 _)).trans this⟩
variable (i : c.WindowInRange v) (T : Thin v e s) (o : m.IsAdmissibleMove δ) (d₀ : Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·)) (d₄ : Le' (c := c) 4 (D ·) (s ·))
include i T o d₀ d₄
theorem hat_rep (b : ∀ j i, a j i ≤ D j) : ∃ θ, ∀ e' s', Thin v e' s' → (∀ᶠ j in c.UU, s j ≤ s' j) → c.cov.Good e' ∧ Rep e' (moveMonomialMatrix v m (c.τ * D) a) θ ∧
    ∀ y, Fam e' y → (mv e' (moveMonomialMatrix v m (c.τ * D) a) y ∈ Lo s' e' ↔ y ∈ Lo s' e') := by
  have p : ∀ᶠ j in c.UU, 1 ≤ D j := by
    filter_upwards [i.wt, (c.sc_top (show 2 < 8 by omega)).eventually_gt_atTop 0, d₀.nat] with j a b d
    exact le_trans (a.1 ▸ Nat.mul_pos (pow_pos (v j).p.2.pos _) b) d.2
  have q : Le' (c := c) c.C (s ·) fun j => (c.Q j ^ (2 * k) : ℕ) := T.2.2.mono fun j a => a.trans_eq (Nat.cast_pow _ _).symm
  obtain ⟨θ, h⟩ := (hat_sz (v := v) m (p.and (d₀.nat.and (d₄.nat.and q.nat)) |>.mono fun j a => ⟨a.1, a.2.1.2, a.2.2.1.2.trans a.2.2.2.2⟩) b).rep (hat_gi o p b)
  refine ⟨θ, fun e' s' T' w => ?_⟩
  obtain ⟨G, r, h⟩ := h e' ((d₄.nat.and (w.and T'.1)).mono fun j a u => (le_of_eq (by ring)).trans ((a.1.1.trans a.2.1).trans_eq (a.2.2 (Sum.inl u)).symm))
  refine ⟨G, r, fun y f => and_congr (r.fam G) ?_⟩
  rw [r.mv_eq f]
  exact h _ ((d₄.nat.and w).mono fun j a => (mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (a.1.2.trans a.2))) y
theorem hat_eq {f} (h : f ∈ Hat v e m D) : ∃ a, (∀ j i, a j i ≤ D j) ∧ ∀ y, mv e (moveMonomialMatrix v m (c.τ * D) 0) (f y) = mv e (moveMonomialMatrix v m (c.τ * D) a) y := by
  obtain ⟨a, b, rfl⟩ := h
  obtain ⟨_, r⟩ := hat_rep (a := 0) i T o d₀ d₄ fun _ _ => Nat.zero_le _
  exact ⟨a, b, fun y => @Function.invFun_eq _ _ ⟨0⟩ _ _ ((r e s T (.of_forall fun _ => le_rfl)).2.1.iso.2 _)⟩
theorem hat_fix {y} : (∀ f ∈ Hat v e m D, f y = y) ↔ ∀ a, (∀ j i, a j i ≤ D j) → mv e (moveMonomialMatrix v m (c.τ * D) a) y = mv e (moveMonomialMatrix v m (c.τ * D) 0) y := by
  obtain ⟨_, r⟩ := hat_rep (a := 0) i T o d₀ d₄ fun _ _ => Nat.zero_le _
  have r := (r e s T (.of_forall fun _ => le_rfl)).2.1.iso
  refine ⟨fun h a b => ?_, fun h f w => let ⟨_, b, q⟩ := hat_eq i T o d₀ d₄ w; r.1.1.injective ((q y).trans (h _ b))⟩
  exact (@Function.invFun_eq _ _ ⟨0⟩ _ _ (r.2 _)).symm.trans (congrArg _ (h _ ⟨a, b, rfl⟩))
theorem hat_bij {f} (h : f ∈ Hat v e m D) : Iso f ∧ Set.BijOn f {y | Fam e y} {y | Fam e y} ∧ Set.BijOn f (Lo s e) (Lo s e) := by
  obtain ⟨a, b, q⟩ := hat_eq i T o d₀ d₄ h
  obtain ⟨_, r₀⟩ := hat_rep (a := 0) i T o d₀ d₄ fun _ _ => Nat.zero_le _
  obtain ⟨_, r⟩ := hat_rep i T o d₀ d₄ b
  obtain ⟨G, r₀, l₀⟩ := r₀ e s T (.of_forall fun _ => le_rfl)
  obtain ⟨-, r, l₁⟩ := r e s T (.of_forall fun _ => le_rfl)
  have n := r₀.iso.1.1.injective
  have I : Iso f := ⟨Isometry.of_dist_eq fun y y' => by rw [← r₀.iso.1.dist_eq, q, q, r.iso.1.dist_eq], fun x y => n (by rw [q, r.iso.1.smul, r₀.iso.1.smul, q]),
    fun x y => n (by rw [q, r.iso.1.box, r₀.iso.1.box, q, q])⟩
  have u : ∀ y, Fam e (f y) ↔ Fam e y := fun y => by rw [← r₀.fam G, q, r.fam G]
  have w : ∀ y, f y ∈ Lo s e ↔ y ∈ Lo s e := fun y => by
    by_cases z : Fam e y
    · rw [← l₀ _ ((u y).2 z), q, l₁ y z]
    · exact iff_of_false (fun t => z ((u y).1 t.1)) fun t => z t.1
  have B : ∀ S : Set _, (∀ y, f y ∈ S ↔ y ∈ S) → Set.BijOn f S S := fun S t => ⟨fun y => (t y).2, I.1.injective.injOn, fun y z =>
    let ⟨x, p⟩ := r.iso.2 (mv e _ y); have p := n ((q x).trans p); ⟨x, (t x).1 (p ▸ z), p⟩⟩
  exact ⟨I, B _ u, B _ w⟩
theorem move_bijOn_and_commute : (∀ a, (∀ j i, a j i ≤ D j) → ∃ θ, Rep e (moveMonomialMatrix v m (c.τ * D) a) θ) ∧
    ∀ f ∈ Hat v e m D, Iso f ∧ Set.BijOn f {y | Fam e y} {y | Fam e y} ∧ Set.BijOn f (Lo s e) (Lo s e) ∧
      ∀ m' : SignedMove, (m ++ m').IsAdmissibleMove δ → m' ≠ [] → ∀ f' ∈ Hat v e m' D, ∀ y, Fam e y → f (f' y) = f' (f y) := by
  have R := fun m (o : SignedMove.IsAdmissibleMove δ m) a b => (hat_rep (a := a) i T o d₀ d₄ b).imp fun _ r => (r e s T (.of_forall fun _ => le_rfl)).2.1
  refine ⟨R m o, fun f h => have B := hat_bij i T o d₀ d₄ h; ⟨B.1, B.2.1, B.2.2, fun m' p n f' h' y F => ?_⟩⟩
  have o' := p.right n
  have B' := hat_bij i T o' d₀ d₄ h'
  obtain ⟨a, b, q⟩ := hat_eq i T o d₀ d₄ h
  obtain ⟨a', b', q'⟩ := hat_eq i T o' d₀ d₄ h'
  have w : ∀ a a' y, (∀ j i, a j i ≤ D j) → (∀ j i, a' j i ≤ D j) → Fam e y → mv e (moveMonomialMatrix v m (c.τ * D) a) (mv e (moveMonomialMatrix v m' (c.τ * D) a') y) =
      mv e (moveMonomialMatrix v m' (c.τ * D) a') (mv e (moveMonomialMatrix v m (c.τ * D) a) y) := fun a a' y b b' F => by
    obtain ⟨_, r⟩ := R m o a b
    obtain ⟨_, r'⟩ := R m' o' a' b'
    rw [← r.mv_mul r' F, ← r'.mv_mul r F]
    exact (r.mul r').mv_congr (((mv_in o).and (mv_in o')).mono fun j t => (hat_comm t.1 t.2 (fun x y => (p.2.2 x y).2.2.2.1) o _ _ _ _).eq) F
  have z : ∀ j i, (0 : ℕ → Fin c.gens.κ → ℕ) j i ≤ D j := fun _ _ => Nat.zero_le _
  obtain ⟨_, r⟩ := R m o 0 z
  obtain ⟨_, r'⟩ := R m' o' 0 z
  refine r.iso.1.1.injective (r'.iso.1.1.injective ?_)
  rw [q, ← w a 0 _ b z (B'.2.1.1 F), q', ← w 0 0 _ z z (B'.2.1.1 (B.2.1.1 F)), q', w 0 a' _ z b' (B.2.1.1 F), q, w a a' y b b' F]
theorem centralMaps_of_thin_of_le {y y'} (T' : Thin v e' s') (p : Le' (c := c) 0 (s ·) (s' ·)) (u : Up (ι := FrameProductIndex v) (e := e) (e' := e') y y') :
    (∀ f ∈ Hat v e m D, f y = y) ↔ ∀ f ∈ Hat v e' m D, f y' = y' := by
  rw [hat_fix i T o d₀ d₄, hat_fix i T' o d₀ ((d₄.and p.nat).mono fun _ a => a.1.trans (Nat.cast_le.2 a.2.2))]
  obtain ⟨f, r, q, rfl⟩ := u
  have w := fun a b => (hat_rep (a := a) i T o d₀ d₄ b).elim fun _ h => have h' := h e' s' T' (p.nat.mono fun _ a => a.2)
    (h e s T (.of_forall fun _ => le_rfl)).2.1.up h'.2.1 h'.1 f q
  refine forall₂_congr fun a b => ?_
  rw [w a b, w 0 fun _ _ => Nat.zero_le _, (c.lw.op_iso _ q).1.1.injective.eq_iff, (c.lw.cp_iso 1).1.injective.eq_iff]
omit i T o d₀ d₄
theorem both_unit {h : c.IntegralMapPair} (u : ∀ t, IsUnit (h t j)) : IsUnit (both v K h j) :=
  (isUnit_permutationMatrix _).kronecker (isUnit_affineActionMatrix (((u false).map (Int.castRingHom K).mapMatrix).map Aff.lin))
theorem central_action_intertwines_move {h : c.IntegralMapPair} (u : IntegralMapPairCondition h) (m m' : SignedMove) (W a y) (f : Fam e y) (p : ∀ᶠ j in c.UU, ∀ B μ t, m.nil B μ * h t j = h t j * m'.nil B μ)
    (r : ∃ θ, Rep e (moveMonomialMatrix v m W a) θ) : o₂ c.S e (both v K h) (mv e (moveMonomialMatrix v m W a) y) = mv e (moveMonomialMatrix v m' W a) (o₂ c.S e (both v K h) y) := by
  obtain ⟨_, r⟩ := r
  have b := u.mono fun j t => mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (both_unit (v := v) fun i => (t i).1))
  obtain ⟨_, r₁, q⟩ := rep_cst (e := e) (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (θ := both v K h) (.refl _) (b.mono fun j t => ⟨_, mul_eq_one_comm.1 t⟩))
  obtain ⟨_, r₂, -⟩ := rep_cst (e := e) (UltrafilterModuleSystem.AsymptoticMatrixCondition.left (θ := fun j => (both v K h j)⁻¹) (.refl (FrameProductIndex v)) (b.mono fun j t => ⟨_, t⟩))
  have w := (u.and p).mono fun j t => hat_conj (v := v) (c.oK j) (t.1 true).1 t.2 W a
  have r' := ((r₁.mul r).mul r₂).congr (t' := moveMonomialMatrix v m' W a) ((w.and b).mono fun j t => by
    rw [t.1, Matrix.mul_assoc, ← Matrix.map_mul, t.2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one])
  rw [← q, ← r₁.mv_eq f, ← r₁.mv_eq ((r.fam f.1).2 f), ← r₁.mv_mul r f, ← r'.mv_mul r₁ f]
  exact (r₁.mul r).mv_congr w f
end Cx

end TranscendenceDegreeOne.E
