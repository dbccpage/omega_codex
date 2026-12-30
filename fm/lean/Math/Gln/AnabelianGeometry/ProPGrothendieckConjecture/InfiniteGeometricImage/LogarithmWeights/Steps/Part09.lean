import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InnerMapStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.InvariantForms.FiniteIndex

noncomputable section
namespace ProPGrothendieck.SO.P
open Filter Matrix Module ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [hp : Fact p.Prime]
theorem tendsto_inv_pow_mul_choose (n i : ℕ) : Tendsto (fun j : ℕ => ((p : ℂ_[p]) ^ j)⁻¹ * (n * p ^ j).choose (i + 1)) atTop (nhds (n * ((-1) ^ i / (i + 1)))) := by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  induction i with
  | zero => exact tendsto_const_nhds.congr fun j => by simp; field_simp
  | succ i ih =>
    have a := Nat.cast_add_one_ne_zero (R := ℂ_[p]) i
    have b := Nat.cast_add_one_ne_zero (R := ℂ_[p]) (i + 1)
    have := (ih.mul (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one norm_p_padicComplex.2.1).const_mul (n : ℂ_[p])).sub_const (i + 1))).div_const ((i + 1 : ℕ) + 1)
    convert this using 2 with j
    · rw [eq_div_iff b, mul_assoc, mul_assoc, ← Nat.cast_add_one, ← Nat.cast_mul, Nat.choose_succ_right_eq]
      rcases le_or_gt (i + 1) (n * p ^ j) with l | l
      · push_cast [l]; rfl
      · simp [Nat.choose_eq_zero_of_lt l]
    · field_simp; ring
theorem log_pow_form_eq_smul {Y : ClosedProPSurfaceGroup p} {O} {k : MulAut Y.Q} {N} (h : IsUnipotentLogarithm O k N) (n : ℕ) {l} (o : IsZeroExtendedHom O l) : lg (k ^ n) l = n • N l := funext fun y => by
  obtain ⟨m, z, rfl⟩ := h
  have e : ∀ t : ℕ, l ((k ^ t) y) - l y = ∑ i ∈ Finset.range m, (t.choose (i + 1) : ℂ_[p]) * ((pb k - 1) ^ (i + 1)) l y := fun t => by
    have f : ∀ s, (∀ i ≥ s, (t.choose (i + 1) : ℂ_[p]) * ((pb k - 1) ^ (i + 1)) l y = 0) → s ≤ t + m → ∑ i ∈ Finset.range s, _ = ∑ i ∈ Finset.range (t + m), _ := fun s a b =>
      Finset.sum_subset (Finset.range_mono b) fun i _ c => a i (by simpa using c)
    rw [f m (fun i a => by rw [← Nat.sub_add_cancel (show m ≤ i + 1 by omega), pow_add, End.mul_apply, z l o]; simp) (by omega), ← f t (fun i a => by simp [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le a)]) (by omega)]
    have : pb (k ^ t) = (pb k - 1 + 1) ^ t := by
      rw [sub_add_cancel]
      exact t.rec rfl fun t q => by rw [pow_succ, pow_succ', ← q]; rfl
    rw [(Commute.one_right _).add_pow, Finset.sum_range_succ'] at this
    simp only [one_pow, mul_one, ← nsmul_eq_mul'] at this
    simpa [sub_eq_iff_eq_add] using congrFun (DFunLike.congr_fun this l) y
  refine Tendsto.limUnder_eq ?_
  simp only [← pow_mul, e, Finset.mul_sum, ← mul_assoc]
  convert tendsto_finsetSum (Finset.range m) fun i _ => (tendsto_inv_pow_mul_choose (p := p) n i).mul_const (((pb k - 1) ^ (i + 1)) l y) using 2
  simp [Finset.mul_sum, mul_assoc]
variable {I : Type} [Fintype I] [DecidableEq I]
theorem isNilpotent_sub_one_of_isNilpotent_pow_sub_one (n : ℕ) : n ≠ 0 → ∀ A : Matrix I I ℤ_[p], (PadicInt.toZModPow 2).mapMatrix A = 1 → IsNilpotent (A ^ n - 1) → IsNilpotent (A - 1) := by
  induction n using induction_on_primes with
  | zero => exact fun h => (h rfl).elim
  | one => simp
  | prime_mul q a pq ih =>
    intro h A e z
    obtain ⟨m, z⟩ := ih (right_ne_zero_of_mul h) (A ^ q) (by rw [map_pow, e, one_pow]) (pow_mul A q a ▸ z)
    rw [← geom_sum_mul, ((Commute.sum_left _ _ _ fun i _ => Commute.pow_self A i).sub_right (Commute.one_right _)).mul_pow] at z
    have s : ∀ i j, ∃ c, (∑ i ∈ Finset.range q, A ^ i - q : Matrix I I ℤ_[p]) i j = p ^ 2 * c := fun i j => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow 2).le
      (congrFun (congrFun (show (PadicInt.toZModPow 2).mapMatrix (∑ i ∈ Finset.range q, A ^ i - q : Matrix I I ℤ_[p]) = 0 by simp only [map_sub, map_sum, map_pow, e, map_natCast]; simp) i) j))
    choose c s using s
    have u : ∀ (t : ℕ) (B : Matrix I I ℤ_[p]), (t : ZMod p) ≠ 0 → (t + p • B).det ≠ 0 := fun t B o w => by
      have := congrArg PadicInt.toZMod w
      rw [RingHom.map_det, map_add, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul, add_zero, map_natCast, ← diagonal_natCast, det_diagonal, map_zero] at this
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => o) this
    refine ⟨m, ((isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero ?_).left).pow m).left (z.trans (mul_zero _).symm)⟩
    rw [show ∑ i ∈ Finset.range q, A ^ i = q + p • p • of c from eq_add_of_sub_eq' (Matrix.ext fun i j => (s i j).trans (show _ = p • p • c i j by rw [nsmul_eq_mul, nsmul_eq_mul]; ring))]
    by_cases w : p = q
    · rw [← w, ← nsmul_one p, ← smul_add, ← Nat.cast_smul_eq_nsmul ℤ_[p], det_smul]
      exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.1.ne_zero)) (by simpa using u 1 (of c) (by simp))
    · exact u q _ fun o => w ((Nat.prime_dvd_prime_iff_eq hp.1 pq).1 ((ZMod.natCast_eq_zero_iff _ _).1 o))
set_option maxHeartbeats 400000 in
theorem nu_of (_ : VirtuallySolubleAction.LogarithmsOnPolynomialFunctions) (cg : CompactAutomorphismGroups) : UnipotentLogsNilpotent := by
  classical
  rintro p hp Y D O ⟨-, E, _, _, _, _, κ, kc, hD⟩ vu cr
  have ct : ∀ k ∈ D, Continuous k := by rintro k m; obtain ⟨e, rfl⟩ := hD.le m; exact kc.comp (.prodMk_right e)
  refine ⟨fun k m => ?_, fun N m => ⟨?_, ?_⟩⟩
  · obtain ⟨u, h⟩ := H.exists_actsOnSecondHomologyBy (ct k m)
    replace h : HasMultiplier₂ k u := ⟨ct k m, (SurfaceActionWeightCriterion.h2_action_iff_forall_om_comp_eq_mul _ _ _ _).1 h⟩
    refine ⟨u, h, ?_⟩
    have top : MarkedSurfaceGroups.IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
    obtain ⟨n, n0, -, r, z, -⟩ := vu k m ⊤ top
    obtain ⟨J, hJ⟩ := C.intersection_numbers_exist p Y
    obtain ⟨j1, j2, j3, -⟩ := hJ ⊤ top.1
    have j4 : ∀ (t : ℕ) y w, J ⊤ ((k ^ t) y) ((k ^ t) w) = u ^ t * J ⊤ y w := fun t => t.rec (by simp) fun t q y w => by
      rw [pow_succ', MulAut.mul_apply, MulAut.mul_apply, j3 k u h (Ke_of_Cr top h.1), q, pow_succ', mul_assoc]
    let F : Y.Q × Y.Q → ℂ_[p] := fun y => zC p (J ⊤ y.1 y.2)
    have k0 : ∀ (g : Y.Q × Y.Q → Y.Q × Y.Q) (j : Y.Q → Y.Q × Y.Q), g ∘ j = j ∘ ⇑(k ^ n) → IsZeroExtendedHom ⊤ (F ∘ j) → ∀ y, ((LinearMap.funLeft ℂ_[p] ℂ_[p] g - 1) ^ r : End _ _) F (j y) = 0 := fun g j e o =>
      congrFun ((DFunLike.congr_fun (Module.End.commute_pow_left_of_commute (f := LinearMap.funLeft ℂ_[p] ℂ_[p] j) (g₂ := pb (k ^ n) - 1) (LinearMap.ext fun f => congrArg (f ∘ · - f ∘ j) e.symm) r) F).symm.trans (z _ o))
    obtain ⟨A, hA⟩ : ∃ A : End ℂ_[p] _, A = LinearMap.funLeft ℂ_[p] ℂ_[p] (Prod.map ⇑(k ^ n) id : Y.Q × Y.Q → Y.Q × Y.Q) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ A : End ℂ_[p] _, A = LinearMap.funLeft ℂ_[p] ℂ_[p] (Prod.map id ⇑(k ^ n) : Y.Q × Y.Q → Y.Q × Y.Q) := ⟨_, rfl⟩
    have ho := fun y => isForm_padicComplex_comp ((j1 _).2 ⟨y, trivial, rfl⟩)
    have zb : ((B - 1) ^ r) F = 0 := funext fun y => hB ▸ k0 _ (y.1, ·) rfl (ho _) y.2
    have za : ((A - 1) ^ r) F = 0 := funext fun y => hA ▸ k0 _ (·, y.2) rfl (by
      rw [show F ∘ (·, y.2) = -(zC p ∘ J ⊤ y.2) from funext fun w => (congrArg (zC p) (j2 w y.2)).trans (map_neg ..)]
      exact Ho_of_mem_span (neg_mem (Submodule.subset_span (ho y.2)))) y.1
    have c : Commute A B := by rw [hA, hB]; rfl
    have c1 : Commute A (B - 1) := c.sub_right (Commute.one_right _)
    have c2 : Commute (A * (B - 1)) (A - 1) := ((Commute.refl A).mul_left c1.symm).sub_right (Commute.one_right _)
    have e1 : ((A * (B - 1) + (A - 1)) ^ (r + r)) F = 0 := by
      rw [c2.add_pow', LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun i o => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at o
      rcases le_total r i.2 with l | l
      · rw [← Nat.sub_add_cancel l, pow_add]; simp [za]
      · rw [(c2.pow_pow _ _).eq, c1.mul_pow, ← Nat.sub_add_cancel (show r ≤ i.1 by omega), pow_add (B - 1)]; simp [zb]
    obtain ⟨g, x, l, s, b⟩ := exists_surface_generators_dual_basis Y top.1
    let i : Fin g ⊕ Fin g := .inl ⟨0, by have := s.1; omega⟩
    obtain ⟨y, -, hy⟩ := (j1 _).1 (b.1 i).1
    have e2 : (A * (B - 1) + (A - 1)) F = (zC p (u ^ n) - 1) • F := by
      rw [mul_sub, mul_one, sub_add_sub_cancel, hA, hB, sub_smul, one_smul]
      exact congrArg (· - F) (funext fun w => (congrArg (zC p) (j4 n w.1 w.2)).trans (map_mul ..))
    have f0 : F ≠ 0 := fun o => by
      have := congrFun o (y, (Subtype.val ∘ x) i)
      simp only [F, hy, (b.1 i).2.2 i] at this
      simp at this
    rw [End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 e2, f0⟩, smul_eq_zero_iff_left f0] at e1
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, Nat.pos_of_ne_zero n0, Units.ext (zC_injective ((sub_eq_zero.1 (eq_zero_of_pow_eq_zero e1)).trans (map_one _).symm))⟩
  · obtain ⟨g, x, l, -, b⟩ := exists_surface_generators_dual_basis Y cr.1
    generalize Subtype.val ∘ x = x at b
    let e := Fintype.linearCombination ℂ_[p] fun i => zC p ∘ l i
    have e1 : ∀ m, IsZeroExtendedHom O m → e (m ∘ x) = m := fun m o => funext fun y => by simp [e, Fintype.linearCombination_apply, b.2 m o y, mul_comm]
    have e2 : ∀ v, e v ∘ x = v := fun v => funext fun j => by simp [-Fintype.sum_sum_type, e, Fintype.linearCombination_apply, fun i => (b.1 i).2.2 j]
    have e3 : ∀ v, IsZeroExtendedHom O (e v) := fun v => Ho_of_mem_span (by
      rw [Fintype.linearCombination_apply]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_padicComplex_comp (b.1 i).1)))
    let ψ : Matrix _ _ ℤ_[p] →+* End ℂ_[p] (Fin g ⊕ Fin g → ℂ_[p]) := toLinAlgEquiv'.toRingHom.comp (zC p).mapMatrix
    have r1 : ∀ k ∈ D, ∀ t : ℕ, ((pb k - 1) ^ t) ∘ₗ e = e ∘ₗ ((ψ (mx l x k)ᵀ - 1) ^ t) := fun k m => Module.End.commute_pow_left_of_commute (LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
      refine congrArg (· - e v) ((e1 _ (isForm_comp_of_isOpenInvariant (e3 v) (ct k m) (Ke_of_Cr cr (ct k m)))).symm.trans (congrArg e (funext fun j => ?_)))
      simp [e, ψ, mx, Fintype.linearCombination_apply, mulVec, dotProduct, mul_comm])
    let φ : D →* Matrix _ _ (ZMod (p ^ 2)) := (PadicInt.toZModPow 2).mapMatrix.toMonoidHom.comp ⟨⟨fun k => mx l x k, b.one⟩, fun k s => b.mul (ct _ k.2) (Ke_of_Cr cr (ct _ k.2)) s⟩
    have un : ∀ k ∈ φ.ker, IsNilpotent (ψ (mx l x k)ᵀ - 1) := fun k m => by
      obtain ⟨n, n0, -, r, z, -⟩ := vu k k.2 O cr
      simpa using (isNilpotent_sub_one_of_isNilpotent_pow_sub_one n n0 (mx l x k)ᵀ ((congrArg transpose m).trans transpose_one) ⟨r, (toLinAlgEquiv'.injective.comp (Matrix.map_injective zC_injective) : Function.Injective ψ) (show ψ _ = ψ _ by
        rw [map_pow, map_sub, map_one, map_zero, ← transpose_pow, ← b.pow (ct _ k.2) (Ke_of_Cr cr (ct _ k.2))]
        exact LinearMap.ext fun v => (e2 _).symm.trans (congrArg (· ∘ x) ((DFunLike.congr_fun (r1 _ (pow_mem k.2 n) r) v).symm.trans (z _ (e3 v)))))⟩).map ψ
    let J := Submodule.span ℂ_[p] (Set.range fun k : φ.ker => ψ (mx l x k)ᵀ - 1)
    have jm : J * J ≤ J := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
      convert J.sub_mem (J.sub_mem (Submodule.subset_span ⟨s * k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)) (Submodule.subset_span ⟨s, rfl⟩) using 1
      simp only [Subgroup.coe_mul, b.mul (ct _ s.1.2) (Ke_of_Cr cr (ct _ s.1.2)), transpose_mul, map_mul]
      noncomm_ring
      rfl
    have jp : ∀ B ∈ J, ∀ t, B ^ (t + 1) ∈ J := fun B m t => t.rec (by simpa) fun t q => pow_succ B (t + 1) ▸ jm (Submodule.mul_mem_mul q m)
    obtain ⟨B, mB, hB⟩ : ∃ B ∈ J, N ∘ₗ e = e ∘ₗ B := by
      induction m using Submodule.span_induction with
      | zero => exact ⟨0, zero_mem _, by simp⟩
      | add _ _ _ _ s t => exact s.elim fun B s => t.elim fun B' t => ⟨_, add_mem s.1 t.1, by rw [LinearMap.add_comp, LinearMap.comp_add, s.2, t.2]⟩
      | smul c _ _ s => exact s.elim fun B s => ⟨_, J.smul_mem c s.1, by rw [LinearMap.smul_comp, LinearMap.comp_smul, s.2]⟩
      | mem N m =>
        obtain ⟨k, m, h⟩ := m
        obtain ⟨n, n0, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_of_finite (φ.toHomUnits ⟨k, m⟩))
        obtain ⟨s, hs⟩ : ∃ s : φ.ker, s.1.1 = k ^ n := ⟨⟨(⟨k, m⟩ : D) ^ n, MonoidHom.mem_ker.2 (by rw [map_pow, ← φ.coe_toHomUnits, ← Units.val_pow_eq_pow_val, hn, Units.val_one])⟩, D.coe_pow ⟨k, m⟩ n⟩
        obtain ⟨r, z⟩ : IsNilpotent (ψ (mx l x (k ^ n))ᵀ - 1) := by rw [← hs]; exact un s.1 s.2
        have js : ψ (mx l x (k ^ n))ᵀ - 1 ∈ J := by rw [← hs]; exact Submodule.subset_span ⟨s, rfl⟩
        refine ⟨_, J.smul_mem (n : ℂ_[p])⁻¹ (sum_mem fun i (_ : i ∈ Finset.range r) => J.smul_mem ((-1) ^ i / (i + 1)) (jp _ js i)), LinearMap.ext fun v => ?_⟩
        have eo : EqOnHomology O ((pb (k ^ n) - 1) ^ r) 0 := fun f o => by rw [← e1 f o, ← LinearMap.comp_apply, r1 _ (pow_mem m n), z, LinearMap.comp_zero]; rfl
        have := log_pow_form_eq_smul ⟨r, eo, rfl⟩ 1 (e3 v)
        rw [pow_one, log_pow_form_eq_smul h n (e3 v), one_smul, ← Nat.cast_smul_eq_nsmul ℂ_[p]] at this
        have q : ∀ t : ℕ, ((pb (k ^ n) - 1) ^ t) (e v) = e (((ψ (mx l x (k ^ n))ᵀ - 1) ^ t) v) := fun t => DFunLike.congr_fun (r1 _ (pow_mem m n) t) v
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_smul, eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 n0.ne'), this, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, q]
    obtain ⟨t, z⟩ := VirtuallySolubleAction.isNilpotent_of_trace_pow_succ_eq_zero (x := B) fun t => (Submodule.span_le (p := LinearMap.ker (LinearMap.trace _ _))).2 (by
      rintro _ ⟨k, rfl⟩; exact (LinearMap.isNilpotent_trace_of_isNilpotent (un _ k.2)).eq_zero) (jp B mB t)
    exact ⟨t, fun f o => by rw [← e1 f o]; exact (DFunLike.congr_fun (Module.End.commute_pow_left_of_commute hB t) _).trans (by simp [z])⟩
  induction m using Submodule.span_induction with
  | zero => exact ⟨0, by simp, fun _ _ => rfl⟩
  | add _ _ _ _ s t => exact s.elim fun d s => t.elim fun d' t => ⟨d + d', fun k o => (Finset.mem_union.1 (Finsupp.support_add o)).elim (s.1 k) (t.1 k), fun l o => by
      rw [LinearMap.add_apply, ← s.2 l o, ← t.2 l o]; exact Finsupp.sum_add_index' (by simp) (by simp [add_smul])⟩
  | smul c _ _ s => exact s.elim fun d s => ⟨c • d, fun k o => s.1 k (Finsupp.support_smul o), fun l o => by
      rw [LinearMap.smul_apply, ← s.2 l o, lw, lw, Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]; simp only [smul_assoc]⟩
  | mem N m =>
    obtain ⟨k, m, h⟩ := m
    obtain ⟨n, n0, s⟩ := ((cg p Y).2.1 k).2 (ct k m)
    refine ⟨.single (k ^ n) (n : ℂ_[p])⁻¹, fun t o => Finset.mem_singleton.1 (Finsupp.support_single_subset o) ▸ ⟨pow_mem m n, s⟩, fun l o => ?_⟩
    rw [lw, Finsupp.sum_single_index (by simp), log_pow_form_eq_smul h n o, ← Nat.cast_smul_eq_nsmul ℂ_[p], inv_smul_smul₀ (Nat.cast_ne_zero.2 n0)]
end ProPGrothendieck.SO.P
