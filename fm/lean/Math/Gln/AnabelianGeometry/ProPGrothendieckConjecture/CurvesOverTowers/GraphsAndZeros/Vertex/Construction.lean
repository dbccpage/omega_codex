import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Graphs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.LocalExpansion.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.VertexFamily
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open scoped Pointwise
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {η : ℕ → Qb p} {e : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]} {d : SheetWithZero l X} {g s : X.Au}
variable (A η e f d) in
def IsVertexZeroSheetForClasses : Prop := (∀ m ≠ 0, ∀ n, d.τ (n * m) ^ m = d.τ n) ∧ d.τ 0 = 1 ∧ A.Lo (d.τ 1) d.V d.ρ d.b e d.c d.φ ∧ A.IsKummerClassOnSheet (d.τ 1) d.V d.ρ d.b η f d.cl (fun _ _ w => ‖w - 1‖ < 1) ∧ ‖d.z‖ ≤ ‖d.ρ‖ ∧ d.z ≠ 0 ∧ d.c = 0
theorem root_pow_eq_and_ne_zero₂ (o : IsVertexZeroSheetForClasses A η e f d) {n : ℕ} (n0 : n ≠ 0) : d.τ n ^ n = d.τ 1 ∧ d.τ n ≠ 0 :=
  have e : d.τ n ^ n = d.τ 1 := by simpa using o.1 n n0 1
  ⟨e, fun z => o.2.2.1.2.1.1 (by rw [← e, z, zero_pow n0]; exact isAlgebraic_zero)⟩
theorem exists_geometric_inv_mul_fix_sheet (o : IsVertexZeroSheetForClasses A η e f d) (v : g • d.V = d.V) (t : g (d.τ 1) = d.τ 1) : ∃ u ∈ A.J, d.FixesPlaceAndRoots (u⁻¹ * g) := by
  obtain ⟨ht, -, v0, sh, -⟩ := o.2.2.1.2.1
  have := isGalois_adjoin_transcendental ht
  let C (N : ℕ) : Set (X.Ω ≃ₐ[(Qb p)⟮d.τ 1⟯] X.Ω) := {σ | σ • d.V = d.V} ∩ {σ | σ (d.τ N.factorial) = g (d.τ N.factorial)}
  have ne N : (C N).Nonempty := by
    obtain ⟨μ, a, c⟩ := sl_mu N.factorial_ne_zero (root_pow_eq_and_ne_zero₂ o N.factorial_ne_zero).2 (s := g) ((root_pow_eq_and_ne_zero₂ o N.factorial_ne_zero).1.symm ▸ t)
    obtain ⟨s, k, q, r⟩ := l1_gen ht ⟨sh.2.1.1.1, sh.2.1.1.2.1, v0⟩ N.factorial_ne_zero (root_pow_eq_and_ne_zero₂ o N.factorial_ne_zero).1 a
    obtain ⟨σ, hσ⟩ := mem_pointwiseFixer_iff_exists_algEquiv.1 k
    refine ⟨σ, SetLike.ext fun x => ?_, (hσ _).trans (r.trans c.symm)⟩
    obtain ⟨x, rfl⟩ := σ.surjective x
    exact ValuationSubring.smul_mem_pointwise_smul_iff.trans (hσ x ▸ (smul_valuationSubring_eq_iff₂.1 q x).symm)
  have cl N : IsClosed (C N) := (isClosed_stabilizer_valuationSubring _).inter (by
    obtain ⟨σ, -, h⟩ := ne N
    convert (isClosed_setOf_fixes {d.τ N.factorial}).preimage (continuous_const_mul σ⁻¹) using 1
    ext x; simp [← show _ = _ from h, AlgEquiv.symm_apply_eq])
  have dv {σ : X.Ω ≃ₐ[(Qb p)⟮d.τ 1⟯] X.Ω} {n m} (m0 : m ≠ 0) (h : σ (d.τ (n * m)) = g (d.τ (n * m))) : σ (d.τ n) = g (d.τ n) := by rw [← o.1 m m0 n, map_pow, map_pow, h]
  obtain ⟨σ, h⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun N σ h => ⟨h.1, dv N.succ_ne_zero (mul_comm (N + 1) _ ▸ h.2)⟩) ne (cl 0).isCompact cl
  replace h := Set.mem_iInter.1 h
  obtain ⟨u, k, q⟩ := exists_mem_pointwiseFixer_eq_algEquiv σ
  have w : u • d.V = d.V := smul_valuationSubring_eq_iff₂.2 fun x => by
    rw [q]; nth_rw 1 [← show σ • d.V = d.V from (h 0).1]; exact ValuationSubring.smul_mem_pointwise_smul_iff
  refine ⟨u, sh.2.2.2.2 u k _ sh.2.1 (w.symm ▸ sh.2.1), by rw [mul_smul, v, inv_smul_eq_iff, w], fun n => u.symm_apply_eq.2 ?_⟩
  cases n with
  | zero => simp [o.2.1]
  | succ n => exact (dv n.factorial_ne_zero (h (n + 1)).2).symm.trans (q _).symm
theorem res_smul_coeff_eq_of_isInertiaFixingClasses₂ (hp : p ≠ 2) (o : IsVertexZeroSheetForClasses A η e f d) (h : IsInertiaFixingClasses A e f g) (v : g • d.V = d.V) (t : g (d.τ 1) = d.τ 1) (k : ℕ) : X.res g • d.φ k = d.φ k := by
  have := l2_nat hp o.2.2.1 h.1
  rw [v, t, h.2.2.2.1, chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, h.2.2.1], Units.val_one, one_smul] at this
  exact congrFun (localForm_unique hp this o.2.2.1).2 k
theorem eq_zero_and_eq_zero_of_mem (z : IsCompatibleRootsOfUnity₃ l η) (o : IsVertexZeroSheetForClasses A η e f d) (j : s ∈ A.J) (h : d.FixesPlaceAndRoots s) : e s = 0 ∧ f s = 0 := by
  have k {r} [Fact r.Prime] (ζ : ℕ → Qb p) m y (q : y ^ r ^ m = d.τ 1) : s y = X.c (ζ m) ^ (0 : ℤ_[r]).appr m * y := by
    have a := root_pow_eq_and_ne_zero₂ o (NeZero.ne (r ^ m))
    have u : (y / d.τ (r ^ m)) ^ r ^ m = 1 := by rw [div_pow, q, ← a.1, div_self (pow_ne_zero _ a.2)]
    have := mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 j) _ (isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (NeZero.pos _) (u ▸ isAlgebraic_one)))
    rw [map_div₀, h.2, div_left_inj' a.2] at this
    simp [this, l1_ap]
  exact ⟨((l1_z X.ep o.2.2.1.2).2 s j 0 h.1 (k _)).trans (mul_zero _), ((l1_z z o.2.2.2.1).2 s j 0 h.1 (k _)).trans (mul_zero _)⟩
theorem Vl_mul_add_and_unique (hp : p ≠ 2) (lp : l ≠ p) (z : IsCompatibleRootsOfUnity₃ l η) (o : IsVertexZeroSheetForClasses A η e f d) : (HyperbolicCurves.HoldsNearIdentity₃ X fun g => IsInertiaFixingClasses A e f g → (∀ k, X.res g • d.φ k = d.φ k) ∧ (X.res g • d.z = d.z → ∃ x y, HasValuesAtZero A η e f d g x y)) ∧
    ∀ g g' x y x' y', IsInertiaFixingClasses A e f g → IsInertiaFixingClasses A e f g' → HasValuesAtZero A η e f d g x y → HasValuesAtZero A η e f d g' x' y' → HasValuesAtZero A η e f d (g * g') (x + x') (y + y') ∧ (g = g' → x = x' ∧ y = y') := by
  have he := o.2.2.1.2.2.1
  have hf := o.2.2.2.1.2.1
  have K := (kummerExponentsExist_holds p hp p).2 X.ζ X.ep
  have K' := (kummerExponentsExist_holds p hp l).2 η z
  have et {g} (h : IsInertiaFixingClasses A e f g) m := inertia_fixes_root_of_unity_of_not_dvd h.2.1 (prime_not_dvd_prime_pow_of_ne lp m) (z m).1.pow_eq_one
  constructor
  · obtain ⟨S, fS, hS⟩ := ((levelsRanksParameters_holds p X hp A).2.2.2.1 d.V o.2.2.1.2.1.2.2.2.1.2.1.1.1).2
    refine ⟨_, fS.insert (d.τ 1), fun g m h => ?_⟩
    obtain ⟨t, m⟩ := mem_Fx_insert_iff.1 m
    obtain ⟨s, j, v⟩ := hS g m
    have t' : (s * g) (d.τ 1) = d.τ 1 := (congrArg s t).trans (mem_Fx_singleton_iff.1 (o.2.2.1.2.1.2.1 j))
    have φ := res_smul_coeff_eq_of_isInertiaFixingClasses₂ hp o (Iw_mul_left he hf j h) v t'
    rw [map_mul, res_eq_one_of_mem_J j, one_mul] at φ
    refine ⟨φ, fun q => ?_⟩
    obtain ⟨u, k, b⟩ := exists_geometric_inv_mul_fix_sheet o v t'
    have n := norm_ser_le_inv_of_bound o.2.2.1.1 o.2.2.2.2.1
    obtain ⟨a, ha, -⟩ := (K _ _).1 h.2.2.1 o.2.2.2.2.2.1 q
    obtain ⟨a', ha', -⟩ := (K _ _).1 h.2.2.1 (exp_unit ex_holds₂ hp norm_one.le n).ne_zero ((act_exp ex_holds₂ hp norm_one.le norm_padicAbsGalois_smul _ n).trans (congrArg exp ((l2_act _ o.2.2.1.1 o.2.2.2.2.1).trans (by rw [q, funext φ]))))
    obtain ⟨a'', ha'', -⟩ := (K' _ _).1 (et h) o.2.2.2.2.2.1 q
    exact ⟨_, _, s⁻¹ * u, mul_mem (inv_mem j) k, a, a', a'', by simpa [mul_assoc] using b, ha, ha', ha'', rfl, rfl⟩
  · rintro g g' _ _ _ _ h h' ⟨u, j, a, a', a'', b, k, k', k'', rfl, rfl⟩ ⟨w, i, c, c', c'', b', m, m', m'', rfl, rfl⟩
    have q := (h.1.1 w).2 i
    have cg {M : Type} [AddCommGroup M] {y : X.Au → M} (e : cj M g y = y) : y (g * w * g⁻¹) = y w := (congrFun e _).symm.trans (congrArg y (by group))
    refine ⟨⟨g * w * g⁻¹ * u, mul_mem q j, _, _, _, ?_, map_mul X.res g g' ▸ ((K _ _).2 _ _ k).2.1 _ m, map_mul X.res g g' ▸ ((K _ _).2 _ _ k').2.1 _ m', map_mul X.res g g' ▸ ((K' _ _).2 _ _ k'').2.1 _ m'',
      by rw [he.1 _ q _ j, cg h.2.2.2.1]; ring, by rw [hf.1 _ q _ j, cg h.2.2.2.2]; ring⟩, ?_⟩
    · rw [show (g * w * g⁻¹ * u)⁻¹ * (g * g') = u⁻¹ * g * (w⁻¹ * g') by group]
      exact ⟨by rw [mul_smul, b'.1, b.1], fun n => by rw [AlgEquiv.mul_apply, b'.2, b.2]⟩
    · rintro rfl
      have := eq_zero_and_eq_zero_of_mem z o (mul_mem (inv_mem i) j) (by
        rw [show w⁻¹ * u = w⁻¹ * g * (u⁻¹ * g)⁻¹ by group]
        exact ⟨by rw [mul_smul, inv_smul_eq_iff.2 b.1.symm, b'.1], fun n => (congrArg (w⁻¹ * g) ((u⁻¹ * g).symm_apply_eq.2 (b.2 n).symm)).trans (b'.2 n)⟩)
      rw [he.1 _ (inv_mem i) _ j, hf.1 _ (inv_mem i) _ j, vertexHom_map_inv he i, vertexHom_map_inv hf i, neg_add_eq_zero, neg_add_eq_zero] at this
      rw [this.1, this.2, ((K _ _).1 h.2.2.1 k.1 (smul_eq_self_of_Ka X.ep k).1).unique k m, ((K _ _).1 h.2.2.1 k'.1 (smul_eq_self_of_Ka X.ep k').1).unique k' m', ((K' _ _).1 (et h) k''.1 (smul_eq_self_of_Ka z k'').1).unique k'' m'']
      exact ⟨rfl, rfl⟩
end ProPGrothendieck.CurvesOverTowers.VertexFamily
end

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.VertexFamily
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Res
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t b : X.Ω} {J : Subgroup X.Au} {V W : X.ValuationRings} {ρ : Qb p} {A : CurveWithCusps X} {B : Set (Qb p)}
theorem exists_vertex_sheet_norm_bounds_at_zero {ν : ℕ} (hp : p ≠ 2) (ht : Transcendental (Qb p) t) (hJ : A.J ≤ X.PointwiseFixingSubgroup {t}) (h : IsSheetOverDisc X t ∅ A.J V ρ b) {x w : X.Ω} {n n' : ℕ} (n0 : n ≠ 0) (d : p ∣ n) (d' : ¬ p ∣ n') (xo : X.ev V x = 1) (wo : X.ev V w = 1)
    (fj : ∀ s ∈ A.J, s ((x ^ p) ^ n) = (x ^ p) ^ n ∧ s (w ^ n') = w ^ n') (m : ∀ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b, W ∉ A.C ∧ x ∈ W ∧ w ∈ W ∧ ‖X.ev W w ^ n' - 1‖ < 1 ∧
      ‖(X.ev W x ^ p) ^ n - 1 - n * (X.ζ 1 - 1) ^ p * ((X.ev W t - X.ev V t) / ρ) ^ ν‖ < ‖n * (X.ζ 1 - 1) ^ p‖) {N : ℕ} {χ : X.Au → ZMod N}
    (c : ∀ s ∈ A.J, (p • χ s = 0 ↔ s w = w ∧ s (x ^ p) = x ^ p) ∧ (p • χ s = 0 → (χ s = 0 ↔ s x = x))) : ∃ b', IsArtinSchreierVertexOfOrder A ν ⟨t, b', (x - 1) / X.c (X.ζ 1 - 1), V, ρ⟩ χ ∧
      ∀ W, (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ‖X.ev W w - 1‖ < 1 ∧ ‖X.ev W x ^ p - 1‖ * p ≤ 1) ∧ (W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' → ‖(X.ev W x - 1) / (X.ζ 1 - 1)‖ ≤ 1) := by
  obtain ⟨zp, z1, z0⟩ := isPrimitiveRoot_zeta_one X
  obtain ⟨a1, a2, a3, -⟩ := norm_root_of_unity_sub_one_bounds hp z1 z0
  have le := l1_le hJ
  have p0 := one_pos.trans (one_lt_prime_real₃ (p := p))
  have S1 W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b) : ‖((X.ev W t - X.ev V t) / ρ) ^ ν‖ ≤ 1 := (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (norm_ev_sub_div_le_one h k.1))
  obtain ⟨g1, b1, h1, i1⟩ := root_splits_covering_sheet hp ht le (l1_cs A).2 h (n := n') (fun z => d' (z ▸ dvd_zero p)) (fun s j => (fj s j).2) wo fun W k => ⟨(m W k).2.2.1, .inr ⟨d', (m W k).2.2.2.1⟩⟩
  obtain ⟨g2, b', h2, i2⟩ := root_splits_covering_sheet hp ht (inf_le_left.trans le) g1 h1 n0 (fun s j => (fj s j.1).1) (by rw [place_ev_pow h.2.1.1.1 (m V h.2.1).2.1, xo, one_pow]) fun W k => by
    have k := ((i1 W).1 k).1
    have := norm_add_le_of_norm_le_ultrametric₂ (m W k).2.2.2.2.le ((congrArg norm (mul_comm _ _)).trans_le (norm_mul_le_of_norm_le_one (S1 W k)))
    rw [sub_add_cancel, norm_mul, norm_pow, a3, ← place_ev_pow k.1.1 (m W k).2.1] at this
    refine ⟨pow_mem (m W k).2.1 _, .inl ((le_div_iff₀ p0).1 (this.trans ?_))⟩
    rw [div_eq_mul_inv, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) a1.le
  have i W : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b' ↔ W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b ∧ ‖X.ev W w - 1‖ < 1 ∧ ‖X.ev W x ^ p - 1‖ * p ≤ 1 := by
    rw [i2, i1, and_assoc]
    refine and_congr_right fun k => and_congr ⟨fun a => a.elim lt_one_of_mul_prime_le_one (·.2), fun a => .inr ⟨d', a⟩⟩ ?_
    rw [place_ev_pow k.1.1 (m W k).2.1]
    exact or_iff_left fun a => a.1 d
  have y W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') := ev_sub_one_div_const k.1.1 (m W ((i W).1 k).1).2.1 z0
  have as W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') := have k' := (i W).1 k; artin_schreier_reduction_of_root hp z1 z0 (S1 W k'.1) (norm_pow (X.ζ 1 - 1) p ▸ norm_sub_one_sub_mul_lt_of_pow hp n0 k'.2.2 (pow_ne_zero p z0) (S1 W k'.1) (m W k'.1).2.2.2.2)
  have H s : s ∈ A.J ⊓ X.PointwiseFixingSubgroup {w} ⊓ X.PointwiseFixingSubgroup {x ^ p} ↔ s ∈ A.J ∧ p • χ s = 0 := by
    rw [Subgroup.mem_inf, Subgroup.mem_inf, and_assoc, mem_Fx_singleton_iff, mem_Fx_singleton_iff]
    exact and_congr_right fun j => (c s j).1.symm
  have fy s (j : s ∈ A.J) (e : s x = x) : s ((x - 1) / X.c (X.ζ 1 - 1)) = (x - 1) / X.c (X.ζ 1 - 1) := by rw [map_div₀, map_sub s, e, map_one, (mem_Fx_insert_Cs_iff.1 (le j)).2]
  refine ⟨b', ⟨ht, hJ, Set.ext H ▸ h2, fun W k => ⟨(m W ((i W).1 k).1).1, (y W k).1, (y W k).2 ▸ (as W k).2⟩, by_contra fun ne => ?_, fun s j a => ⟨fun e => fy s j (((c s j).2 a).1 e), fun e => ?_⟩⟩, fun W => ⟨i W, fun k => (as W k).1⟩⟩
  · have fx s (j : s ∈ A.J ⊓ X.PointwiseFixingSubgroup {w} ⊓ X.PointwiseFixingSubgroup {x ^ p}) := fy s j.1.1 (((c s j.1.1).2 ((H s).1 j).2).1 (by_contra fun q => ne ⟨s, j.1.1, ((H s).1 j).2, q⟩))
    have le2 := (inf_le_left (b := X.PointwiseFixingSubgroup {x ^ p})).trans ((inf_le_left (b := X.PointwiseFixingSubgroup {w})).trans le)
    have y0 : X.ev V ((x - 1) / X.c (X.ζ 1 - 1)) = 0 := by rw [(y V h2.2.1).2, xo, sub_self, zero_div]
    have as' W k := (y W k).2 ▸ as W k
    have y' W k := (y W k).1
    generalize (x - 1) / X.c (X.ζ 1 - 1) = Y at fx y0 as' y'
    have sz := norm_ev_le_mul_of_ev_centre_eq_zero hp ht le2 g2 h2 fx (M := 1) (fun W k => ⟨y' W k, (as' W k).1⟩) y0
    have ev W (k : W ∈ PadicSimpsonCocycles.SheetPlacesOverDisc X t V ρ b') : X.ev W (1 - Y) = 1 - X.ev W Y := by rw [place_ev_sub k.1.1 (one_mem _) (y' W k), placeValue_one k.1.1]
    obtain ⟨δ, δ1, u⟩ := exists_lt_one_norm_ev_sub_one_le_on_sheet hp ht le2 h2 (f := 1 - Y) (fun s j => by rw [map_sub, map_one, fx s j]) (fun W k => (valuation_eq_one_iff_mem_and_ev_ne_zero k.1.1).2 ⟨sub_mem (one_mem _) (y' W k), fun z => by
      have q1 := sz W k
      have q2 := (as' W k).2
      rw [← sub_eq_zero.1 ((ev W k).symm.trans z)] at q1 q2
      rw [one_pow, sub_self, zero_sub, norm_neg, norm_pow] at q2
      rw [norm_one, one_mul] at q1
      exact q2.not_ge (one_le_pow₀ q1)⟩) (by rw [ev V h2.2.1, y0, sub_zero])
    obtain ⟨W, k, e⟩ := exists_mem_sheet_ev_sub_div_eq h2 (z := 1) norm_one.le
    have q1 := (u W k).trans_lt δ1
    have q2 := (as' W k).2
    rw [ev W k, sub_sub_cancel_left, norm_neg] at q1
    rw [e, one_pow] at q2
    exact (norm_eq_one_of_norm_sub_one_lt₂ q2).not_lt (ultrametric_norm_sub_lt₂ ((norm_pow _ _).trans_lt (pow_lt_one₀ (norm_nonneg _) q1 (NeZero.ne p))) q1)
  · obtain ⟨μ, u, r⟩ := sl_mu (NeZero.ne p) (w := x) (fun z => by simp [z, place_ev_zero h.2.1.1.1] at xo) ((c s j).1.1 a).2
    obtain ⟨k, lt, ek⟩ := zp.eq_pow_of_pow_eq_one (ξ := μ⁻¹) (by rw [inv_pow, u, inv_one])
    have μ0 : μ ≠ 0 := fun z => by simp [z, NeZero.ne] at u
    refine ⟨k, fun q => e (((c s j).2 a).2 ?_), fun W w => ?_⟩
    · rw [Nat.eq_zero_of_dvd_of_lt q lt, pow_zero, eq_comm, inv_eq_one] at ek
      rw [r, ek, map_one, one_mul]
    have xm := (m W ((i W).1 w).1).2.1
    have v := Pl_smul_valuationSubring w.1.1 s
    have ex : x = X.c μ⁻¹ * s x := by rw [r, ← mul_assoc, ← map_mul, inv_mul_cancel₀ μ0, map_one, one_mul]
    have q := place_ev_c_mul v μ⁻¹ (apply_mem_smul_valuationSubring_iff.2 xm)
    rw [← ex, ev_smul_apply_of_fixes_c w.1.1 (mem_Fx_insert_Cs_iff.1 (le j)).2 xm, ← ek] at q
    dsimp only
    rw [(ev_sub_one_div_const v (ex ▸ mul_mem (c_mem_valuationSubring v _) (apply_mem_smul_valuationSubring_iff.2 xm)) z0).2, (y W w).2, q]
    have G1 : ‖∑ i ∈ Finset.range k, (X.ζ 1 ^ i - 1)‖ < 1 := (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => norm_pow_sub_one_le_of_lt_one a1 i).trans_lt a1
    have := ultrametric_norm_add_lt₃ G1 ((norm_mul_le_of_norm_le_one (as W w).1).trans_lt ((norm_pow_sub_one_le_of_lt_one a1 k).trans_lt a1))
    refine (congrArg norm ?_).trans_lt this
    rw [Finset.sum_sub_distrib, geom_sum_eq (sub_ne_zero.1 z0)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_one]
    field_simp
    ring
end ProPGrothendieck.CurvesOverTowers.VertexFamily
