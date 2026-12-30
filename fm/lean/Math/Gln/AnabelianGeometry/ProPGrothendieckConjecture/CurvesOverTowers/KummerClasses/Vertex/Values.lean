import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.LocalForms.SmallSheets

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.HyperbolicCurves Metric Topology NormedSpace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open scoped Pointwise
variable {p l : ℕ} [Fact p.Prime] [Fact l.Prime] {X : ClosedCurveField p} {A : CurveWithCusps X} {η : ℕ → Qb p} {e : X.Au → ℤ_[p]} {f : X.Au → ℤ_[l]} {d : SheetWithZero l X} {g s : X.Au}
theorem cj_mul₂ {M : Type} [AddCommGroup M] (g g' : X.Au) (h : X.Au → M) : cj M (g * g') h = cj M g (cj M g' h) := funext fun s => congrArg h (by group)
theorem map_one_eq_zero_of_hom {M : Type} [AddCommGroup M] {F} {h : X.Au → M} (k : A.IsHomExtendedByZero F h) : h 1 = 0 := by simpa using k.1 1 (one_mem _) 1 (one_mem _)
theorem vertexHom_map_inv {M : Type} [AddCommGroup M] {F} {h : X.Au → M} (k : A.IsHomExtendedByZero F h) (j : s ∈ A.J) : h s⁻¹ = -h s := eq_neg_of_add_eq_zero_left (by rw [← k.1 _ (inv_mem j) _ j, inv_mul_cancel, map_one_eq_zero_of_hom k])
theorem cj_eq_self_of_mem_J {M : Type} [AddCommGroup M] {F} {h : X.Au → M} (k : A.IsHomExtendedByZero F h) (j : s ∈ A.J) : cj M s h = h := funext fun u => by
  show h (s⁻¹ * u * s) = _
  by_cases m : u ∈ A.J
  · rw [k.1 _ (mul_mem (inv_mem j) m) _ j, k.1 _ (inv_mem j) _ m, vertexHom_map_inv k j]; abel
  · rw [k.2.1 u m, k.2.1 _ (by rwa [mul_mem_cancel_right j, mul_mem_cancel_left (inv_mem j)])]
theorem res_eq_one_of_mem_J (j : s ∈ A.J) : X.res s = 1 := res_eq_one_iff_fixes_Cs.2 ((l1_cs A).1 j)
theorem Iw_mul_left (he : A.IsPadicClass p e) (hf : A.IsPadicClass l f) (j : s ∈ A.J) (h : IsInertiaFixingClasses A e f g) : IsInertiaFixingClasses A e f (s * g) := by
  have : X.res (s * g) = X.res g := by rw [map_mul, res_eq_one_of_mem_J j, one_mul]
  exact ⟨normalizes_mul₂ (normalizes_of_mem_group j) h.1, this ▸ h.2.1, this ▸ h.2.2.1, by rw [cj_mul₂, h.2.2.2.1, cj_eq_self_of_mem_J he j], by rw [cj_mul₂, h.2.2.2.2, cj_eq_self_of_mem_J hf j]⟩
theorem inertia_fixes_root_of_unity_of_not_dvd {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) {n : ℕ} (nd : ¬ p ∣ n) {a : Qb p} (u : a ^ n = 1) : σ a = a :=
  padicInertiaSubgroup_fix_K0 ⟨σ, h⟩ a (subset_adjoin _ _ ⟨n, Nat.pos_of_ne_zero fun z => nd (z ▸ dvd_zero p), nd, u⟩)
theorem prime_not_dvd_prime_pow_of_ne (h : l ≠ p) (m : ℕ) : ¬ p ∣ l ^ m := fun d => h ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((Fact.out : p.Prime).dvd_of_dvd_pow d)).symm
theorem root_pow_eq_and_ne_zero (o : IsZeroSheetForClasses A η e f d) {n : ℕ} (n0 : n ≠ 0) : d.τ n ^ n = d.τ 1 ∧ d.τ n ≠ 0 :=
  have e : d.τ n ^ n = d.τ 1 := by simpa using o.1 n n0 1
  ⟨e, fun z => o.2.2.1.2.1.1 (by rw [← e, z, zero_pow n0]; exact isAlgebraic_zero)⟩
theorem exists_fixesPlaceAndRoots_inv_mul (o : IsZeroSheetForClasses A η e f d) (v : g • d.V = d.V) (t : g (d.τ 1) = d.τ 1) : ∃ u ∈ A.J, d.FixesPlaceAndRoots (u⁻¹ * g) := by
  obtain ⟨ht, -, v0, sh, -⟩ := o.2.2.1.2.1
  have := isGalois_adjoin_transcendental ht
  let C (N : ℕ) : Set (X.Ω ≃ₐ[(Qb p)⟮d.τ 1⟯] X.Ω) := {σ | σ • d.V = d.V} ∩ {σ | σ (d.τ N.factorial) = g (d.τ N.factorial)}
  have ne N : (C N).Nonempty := by
    obtain ⟨μ, a, c⟩ := sl_mu N.factorial_ne_zero (root_pow_eq_and_ne_zero o N.factorial_ne_zero).2 (s := g) ((root_pow_eq_and_ne_zero o N.factorial_ne_zero).1.symm ▸ t)
    obtain ⟨s, k, q, r⟩ := l1_gen ht ⟨sh.2.1.1.1, sh.2.1.1.2.1, v0⟩ N.factorial_ne_zero (root_pow_eq_and_ne_zero o N.factorial_ne_zero).1 a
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
theorem res_smul_coeff_eq_of_isInertiaFixingClasses (hp : p ≠ 2) (o : IsZeroSheetForClasses A η e f d) (h : IsInertiaFixingClasses A e f g) (v : g • d.V = d.V) (t : g (d.τ 1) = d.τ 1) (k : ℕ) : X.res g • d.φ k = d.φ k := by
  have := l2_nat hp o.2.2.1 h.1
  rw [v, t, h.2.2.2.1, chi_eq_one_iff_fixes_zeta.2 fun m => by rw [← c_res_eq_apply_c, h.2.2.1], Units.val_one, one_smul] at this
  exact congrFun (localForm_unique hp this o.2.2.1).2 k
theorem eq_zero_and_eq_zero_of_mem (z : IsCompatibleRootsOfUnity₃ l η) (o : IsZeroSheetForClasses A η e f d) (j : s ∈ A.J) (h : d.FixesPlaceAndRoots s) : e s = 0 ∧ f s = 0 := by
  have k {r} [Fact r.Prime] (ζ : ℕ → Qb p) m y (q : y ^ r ^ m = d.τ 1) : s y = X.c (ζ m) ^ (0 : ℤ_[r]).appr m * y := by
    have a := root_pow_eq_and_ne_zero o (NeZero.ne (r ^ m))
    have u : (y / d.τ (r ^ m)) ^ r ^ m = 1 := by rw [div_pow, q, ← a.1, div_self (pow_ne_zero _ a.2)]
    have := mem_Fx_iff_forall_apply_eq.1 ((l1_cs A).1 j) _ (isAlgebraic_Qb_iff_mem_Cs.1 (IsAlgebraic.of_pow (NeZero.pos _) (u ▸ isAlgebraic_one)))
    rw [map_div₀, h.2, div_left_inj' a.2] at this
    simp [this, l1_ap]
  exact ⟨((l1_z X.ep o.2.2.1.2).2 s j 0 h.1 (k _)).trans (mul_zero _), ((l1_z z o.2.2.2.1).2 s j 0 h.1 (k _)).trans (mul_zero _)⟩
theorem kummer_vertex_values_of_lemma (lv : LevelsRanksParameters) : VH := by
  intro p _ X hp A l _ η e f d lp z o
  have he := o.2.2.1.2.2.1
  have hf := o.2.2.2.1.2.1
  have K := (kummerExponentsExist_holds p hp p).2 X.ζ X.ep
  have K' := (kummerExponentsExist_holds p hp l).2 η z
  have et {g} (h : IsInertiaFixingClasses A e f g) m := inertia_fixes_root_of_unity_of_not_dvd h.2.1 (prime_not_dvd_prime_pow_of_ne lp m) (z m).1.pow_eq_one
  constructor
  · obtain ⟨S, fS, hS⟩ := ((lv p X hp A).2.2.2.1 d.V o.2.2.1.2.1.2.2.2.1.2.1.1.1).2
    refine ⟨_, fS.insert (d.τ 1), fun g m h => ?_⟩
    obtain ⟨t, m⟩ := mem_Fx_insert_iff.1 m
    obtain ⟨s, j, v⟩ := hS g m
    have t' : (s * g) (d.τ 1) = d.τ 1 := (congrArg s t).trans (mem_Fx_singleton_iff.1 (o.2.2.1.2.1.2.1 j))
    have φ := res_smul_coeff_eq_of_isInertiaFixingClasses hp o (Iw_mul_left he hf j h) v t'
    rw [map_mul, res_eq_one_of_mem_J j, one_mul] at φ
    refine ⟨φ, fun q => ?_⟩
    obtain ⟨u, k, b⟩ := exists_fixesPlaceAndRoots_inv_mul o v t'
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
end ProPGrothendieck.CurvesOverTowers
