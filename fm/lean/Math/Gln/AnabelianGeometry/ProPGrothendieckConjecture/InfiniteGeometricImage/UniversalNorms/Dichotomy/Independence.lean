import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting

noncomputable section
namespace ProPGrothendieck.SO.U
open Polynomial ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p}
section
variable {V : Subgroup Y.Q} {u : MulAut Y.Q}
theorem exists_pullback_sub_one_pow_eq_aeval {m M : ℕ} (z : EqOnHomology V ((pb u - 1) ^ m) 0) (M0 : M ≠ 0) (j : ℕ) : ∃ a : ℂ_[p][X], ∀ l, IsZeroExtendedHom V l → ((pb u - 1) ^ j) l = ((pb (u ^ M) - 1) ^ j) (aeval (pb u) a l) := by
  obtain ⟨b, a, e⟩ := ((irreducible_X_sub_C (1 : ℂ_[p])).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 (show ¬ (∑ i ∈ Finset.range M, X ^ i : ℂ_[p][X]).IsRoot 1 by simpa [eval_finsetSum] using M0))).pow (m := m) (n := j)
  refine ⟨a, fun l h => ?_⟩
  have := congrArg (fun P => aeval (pb u) P l) (show (X - 1) ^ j = (X ^ M - 1) ^ j * a + (X - 1) ^ j * b * (X - 1) ^ m by
    rw [← geom_sum_mul, mul_pow]; rw [C_1] at e; linear_combination (-(X - 1) ^ j) * e)
  simpa only [map_add, map_mul, map_pow, map_sub, aeval_X, map_one, pb_pow₂, LinearMap.add_apply, Module.End.mul_apply, z l h, LinearMap.zero_apply, map_zero, add_zero] using this
theorem u2_sq {l} (z : ((pb u - 1) ^ (2 : ℕ) :) l = 0) (i : ℕ) : (pb (u ^ i) - 1) l = (i : ℂ_[p]) • (pb u - 1) l := by
  rw [← pb_pow₂]
  induction i with
  | zero => simp
  | succ i q =>
    rw [sq, Module.End.mul_apply, LinearMap.sub_apply, sub_eq_zero] at z
    rw [LinearMap.sub_apply, sub_eq_iff_eq_add] at q
    rw [LinearMap.sub_apply, pow_succ', Module.End.mul_apply, q, map_add, map_smul, z, Nat.cast_succ, add_smul, one_smul, add_sub_assoc]; rfl
theorem u2_ho (c : Continuous u) (e : IsOpenInvariant u V) (j : ℕ) {l} (h : IsZeroExtendedHom V l) : IsZeroExtendedHom V (((pb u - 1) ^ j) l) := by
  have := Ho_aeval_pb c e ((X - 1) ^ j) h
  rwa [map_pow, map_sub, aeval_X, map_one] at this
end
theorem form_fixed_of_mem_logarithmCommonKernel {D : Set (MulAut Y.Q)} {V : Subgroup Y.Q} {k u : MulAut Y.Q} {q : Y.Q} {n : ℕ} {N} (mk : k ∈ D) (c : Continuous k) (e : u = k ^ n * MulAut.conj q) (ke : IsOpenInvariant u V) (lg : IsUnipotentLogarithm V u N) {r} (m : r ∈ LogarithmCommonKernel D V)
    (l : Y.Q → ℂ_[p]) (h : IsZeroExtendedHom V l) : l (u r) = l r := by
  have cu : Continuous u := e ▸ (continuous_coe_pow c n).comp (hasMultiplier_conj_one q).1
  have hu := isForm_comp_of_isOpenInvariant h cu ke
  have iv : ∀ {l : Y.Q → ℂ_[p]}, IsZeroExtendedHom V l → ∀ y ∈ V, l y⁻¹ = l 1 - l y := fun h y a => eq_sub_of_add_eq (by rw [← h.2.2 _ (inv_mem a) _ a, inv_mul_cancel])
  unfold LogarithmCommonKernel at m
  refine And.right (Subgroup.closure_induction (p := fun y _ => y ∈ V ∧ l (u y) = l y) (fun r b => ⟨b.1, ?_⟩) ⟨one_mem V, by rw [map_one]⟩
    (fun x y _ _ a b => ⟨mul_mem a.1 b.1, (hu.2.2 x a.1 y b.1).trans ((congrArg₂ _ a.2 b.2).trans (h.2.2 x a.1 y b.1).symm)⟩)
    (fun x _ a => ⟨inv_mem a.1, (iv hu x a.1).trans ((congrArg₂ _ (congrArg l (map_one u)) a.2).trans (iv h x a.1).symm)⟩) m)
  obtain ⟨s, s0, s1, s2⟩ := b.2 k mk
  have ks : IsOpenInvariant (k ^ s) V := ⟨ke.1, fun y => ⟨fun o => (s1.ge o).elim fun z w => (k ^ s).injective w.2 ▸ w.1, fun o => s1.le ⟨y, o, rfl⟩⟩⟩
  have s3 : ∀ i (l : Y.Q → ℂ_[p]), IsZeroExtendedHom V l → l (((k ^ s) ^ i) r) = l r := fun i => i.rec (fun _ _ => rfl) fun i w l h => by
    rw [pow_succ']; exact (w _ (isForm_comp_of_isOpenInvariant h (continuous_coe_pow c s) ks)).trans (s2 l h)
  obtain ⟨W, cW, le⟩ := exists_Cr_subset_of_isOpen Y ke.1 (one_mem V)
  have := W.quotient_finite_of_isOpen cW.1
  let f : ℕ → Y.Q := fun i => i.rec 1 fun _ y => (k ^ n)⁻¹ y * q
  have f1 : ∀ i, u ^ i = (k ^ n) ^ i * MulAut.conj (f i) := fun i => i.rec (by simp [f]) fun i w => by
    rw [pow_succ, w, e, pow_succ]
    exact MulEquiv.ext fun y => by simp [f, mul_assoc]
  have f2 : ∀ d i, (f i)⁻¹ * f (d + i) ∈ W → f d ∈ W := fun d i => i.rec (fun o => by simpa [f] using o) fun i w o => w (by
    simpa [show f (d + (i + 1)) = (k ^ n)⁻¹ (f (d + i)) * q from rfl, show f (i + 1) = (k ^ n)⁻¹ (f i) * q from rfl, mul_assoc] using cW.2 _ (continuous_coe_pow c n) _ ((normal_of_Cr cW).conj_mem _ o q))
  obtain ⟨d, d0, f3⟩ : ∃ d ≠ 0, f (s * d) ∈ W := by
    obtain ⟨i, j, o, w⟩ := Finite.exists_ne_map_eq_of_infinite fun i => (f (s * i) : Y.Q ⧸ W)
    wlog t : i < j generalizing i j
    · exact this j i o.symm w.symm (o.lt_or_gt.resolve_left t)
    exact ⟨j - i, by omega, f2 _ (s * i) (by rw [← mul_add, Nat.sub_add_cancel t.le]; exact QuotientGroup.eq.1 w)⟩
  obtain ⟨j, z, -⟩ := lg
  obtain ⟨g, w⟩ := exists_pullback_sub_one_pow_eq_aeval z (mul_ne_zero s0 d0) 1
  have w := congrFun (w l h) r
  have o := Ho_aeval_pb cu ke g h
  rw [pow_one, pow_one, f1, ← pow_mul, mul_left_comm, pow_mul] at w
  exact sub_eq_zero.1 (w.trans (sub_eq_zero.2 ((congrFun (form_comp_conj (isForm_comp_of_isOpenInvariant o (continuous_coe_pow (continuous_coe_pow c s) _) (ks.pow _)) (le f3)) r).trans (s3 _ _ o))))
theorem u2_w2 {W O : Subgroup Y.Q} (cW : IsOpenCharacteristicSubgroup W) (cO : IsOpenCharacteristicSubgroup O) (le : O ≤ W) {k k' : MulAut Y.Q} (c : Continuous k) (c' : Continuous k') {n m m' : ℕ} {N N'} (g : IsUnipotentLogarithm W (k ^ n) N) (g' : IsUnipotentLogarithm W (k' ^ n) N')
    (i : ∀ a b : ℂ_[p], EqOnHomology W (a • N + b • N') 0 → a = 0 ∧ b = 0) (m0 : m ≠ 0) (m0' : m' ≠ 0) (s : EqOnHomology O ((pb (k ^ m) - 1) ^ 2) 0) (s' : EqOnHomology O ((pb (k' ^ m') - 1) ^ 2) 0) {a b : ℂ_[p]}
    (h : EqOnHomology O (a • (pb (k ^ m) - 1) + b • (pb (k' ^ m') - 1)) 0) : a = 0 ∧ b = 0 := by
  let I : Module.End ℂ_[p] (Y.Q → ℂ_[p]) := LinearMap.mulLeft _ (Set.indicator O 1)
  have I1 : ∀ l, I l = Set.indicator O l := fun l => funext fun y => by by_cases o : y ∈ O <;> simp [I, o]
  have cm : ∀ {u : MulAut Y.Q}, Continuous u → Commute I (pb u - 1) := fun {u} c => Commute.sub_right (LinearMap.ext fun l => funext fun y => by
    have := (Ke_of_Cr cO c).2 y
    by_cases o : y ∈ O <;> simp [I, o, this, Set.indicator, LinearMap.funLeft_apply]) (Commute.one_right _)
  have rs : ∀ B, Commute I B → EqOnHomology O B 0 → ∀ l, IsZeroExtendedHom W l → IsZeroExtendedHom W (B l) → B l = 0 := fun B e z l u v => (Ho_indicator_and_eq_zero_of_restrict v cO.1 le).2 fun y o => by
    have := congrFun ((LinearMap.congr_fun e.eq l).trans (z _ (I1 l ▸ (Ho_indicator_and_eq_zero_of_restrict u cO.1 le).1))) y
    rwa [Module.End.mul_apply, I1, Set.indicator_of_mem o] at this
  have ho : ∀ {u : MulAut Y.Q}, Continuous u → ∀ l, IsZeroExtendedHom W l → IsZeroExtendedHom W ((pb u - 1) l) := fun c l u => by simpa only [pow_one] using u2_ho c (Ke_of_Cr cW c) 1 u
  have key : ∀ {k : MulAut Y.Q} {m : ℕ} {N}, Continuous k → IsUnipotentLogarithm W (k ^ n) N → m ≠ 0 → EqOnHomology O ((pb (k ^ m) - 1) ^ 2) 0 → ∀ l, IsZeroExtendedHom W l → (m : ℂ_[p]) • N l = (n : ℂ_[p]) • (pb (k ^ m) - 1) l := fun {k m N} c ⟨j, z, e⟩ m0 s l u => by
    have d := continuous_coe_pow c m
    have s : ∀ l, IsZeroExtendedHom W l → ((pb (k ^ m) - 1) ^ (2 : ℕ) :) l = 0 := fun l u => rs _ ((cm d).pow_right 2) s l u (u2_ho d (Ke_of_Cr cW d) 2 u)
    obtain ⟨g, w⟩ := exists_pullback_sub_one_pow_eq_aeval z m0 2
    have o := Ho_aeval_pb (continuous_coe_pow c n) (Ke_of_Cr cW (continuous_coe_pow c n)) g u
    have E : ((pb (k ^ n) - 1) ^ (2 : ℕ) :) l = 0 := by
      rw [w l u, pow_right_comm, sq, Module.End.mul_apply, u2_sq (s _ o), map_smul, u2_sq (s _ (ho d _ o)), ← Module.End.mul_apply, ← sq, s _ o, smul_zero, smul_zero]
    rw [← u2_sq (s l u), pow_right_comm, u2_sq E, e]
    cases j with
    | zero => rw [show l = 0 from z l u, map_zero, map_zero]
    | succ j =>
      rw [Finset.sum_range_succ', LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, add_assoc i, pow_add (pb (k ^ n) - 1), Module.End.mul_apply, E, map_zero, smul_zero]]
      simp
  refine (i (a * m) (b * m') fun l u => ?_).imp (fun o => (mul_eq_zero.1 o).resolve_right (Nat.cast_ne_zero.2 m0)) fun o => (mul_eq_zero.1 o).resolve_right (Nat.cast_ne_zero.2 m0')
  have := rs _ (((cm (continuous_coe_pow c m)).smul_right a).add_right ((cm (continuous_coe_pow c' m')).smul_right b)) h l u (Ho_of_mem_span (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (ho (continuous_coe_pow c m) l u))) (Submodule.smul_mem _ _ (Submodule.subset_span (ho (continuous_coe_pow c' m') l u)))))
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply] at this ⊢
  rw [mul_smul, mul_smul, key c g m0 s l u, key c' g' m0' s' l u, smul_comm a, smul_comm b, ← smul_add, this, smul_zero]; rfl
end ProPGrothendieck.SO.U
