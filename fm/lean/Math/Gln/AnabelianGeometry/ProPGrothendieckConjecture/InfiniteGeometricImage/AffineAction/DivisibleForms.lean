import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.EigenvalueLogarithm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part03

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology Module Polynomial ProPGrothendieck.IR ProPGrothendieck.SO.C ProPGrothendieck.SO.F
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} {s : MulAut Y.Q}
variable (U) in
def divisibleFormsSubgroup (n : ℕ) : Subgroup Y.Q where
  carrier := {y | y ∈ U ∧ ∀ l : Y.Q → ℤ_[p], IsZeroExtendedHom U l → (p : ℤ_[p]) ^ n ∣ l y}
  mul_mem' a b := ⟨U.mul_mem a.1 b.1, fun l o => o.2.2 _ a.1 _ b.1 ▸ (a.2 l o).add (b.2 l o)⟩
  one_mem' := ⟨U.one_mem, fun l o => by rw [show l 1 = 0 by simpa using o.2.2 1 U.one_mem 1 U.one_mem]; exact dvd_zero _⟩
  inv_mem' {y} a := ⟨U.inv_mem a.1, fun l o => by
    rw [eq_neg_of_add_eq_zero_left ((o.2.2 _ (U.inv_mem a.1) _ a.1).symm.trans ((congrArg l (inv_mul_cancel y)).trans (by simpa using o.2.2 1 U.one_mem 1 U.one_mem)))]
    exact (a.2 l o).neg_right⟩
theorem Cr_divisibleFormsSubgroup_and_index (cr : IsOpenCharacteristicSubgroup U) (n : ℕ) : IsOpenCharacteristicSubgroup (divisibleFormsSubgroup U n) ∧ ∃ h, U.index < h + h ∧ (p ^ n) ^ (h + h) ∣ (divisibleFormsSubgroup U n).index := by
  classical
  obtain ⟨h, x, l, sf, b⟩ := exists_surface_generators_dual_basis Y cr.1
  have kz (a : ℤ_[p]) : PadicInt.toZModPow n a = 0 ↔ (p : ℤ_[p]) ^ n ∣ a := by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
  have mem y : y ∈ divisibleFormsSubgroup U n ↔ y ∈ U ∧ ∀ i, PadicInt.toZModPow n (l i y) = 0 := ⟨fun m => ⟨m.1, fun i => (kz _).2 (m.2 _ (b.1 i).1)⟩, fun m => ⟨m.1, fun f hf => by
    rw [b.z hf y]; exact Finset.dvd_sum fun i _ => ((kz _).1 (m.2 i)).mul_right _⟩⟩
  refine ⟨⟨?_, fun k ck y m => ⟨cr.2 k ck y m.1, fun f o => m.2 (f ∘ k) (isForm_comp_of_isOpenInvariant o ck (Ke_of_Cr cr ck))⟩⟩, h, ?_, ?_⟩
  · rw [show (divisibleFormsSubgroup U n : Set Y.Q) = (U : Set Y.Q) ∩ ⋂ i, (fun y => PadicInt.toZModPow n (l i y)) ⁻¹' {0} from Set.ext fun y => (mem y).trans (by simp)]
    exact cr.1.inter (isOpen_iInter_of_finite fun i => (isOpen_discrete {0}).preimage ((ProPGrothendieck.SurfaceGroupOuterActions.A.continuous_toZModPow_reduction (p := p) n).comp (b.1 i).1.1))
  · have r := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).2 h _ ⟨cr.1, x, fun _ => rfl, sf⟩).1
    have g2 := Y.sf.1
    have : U.index ≤ U.index * (Y.g - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.1.ne_zero⟩
    let t : U →* Multiplicative (Fin h ⊕ Fin h → ZMod (p ^ n)) := .mk' (fun y => .ofAdd fun i => PadicInt.toZModPow n (l i y)) fun u v =>
      congrArg Multiplicative.ofAdd (funext fun i => by rw [Subgroup.coe_mul, (b.1 i).1.2.2 _ u.2 _ v.2, map_add]; rfl)
    have kt : t.ker = (divisibleFormsSubgroup U n).subgroupOf U := Subgroup.ext fun y => ⟨fun m => (mem y).2 ⟨y.2, congrFun m⟩, fun m => funext ((mem y).1 m).2⟩
    have st : Function.Surjective t := fun v => by
      obtain ⟨y, m, e⟩ := exists_mem_values_eq_of_Bs cr.1 b fun i => ((v.toAdd i).val : ℤ_[p])
      exact ⟨⟨y, m⟩, congrArg Multiplicative.ofAdd (funext fun i => by simp [e]; rfl)⟩
    rw [← Subgroup.relIndex_mul_index (show divisibleFormsSubgroup U n ≤ U from fun y m => m.1), Subgroup.relIndex, ← kt, Subgroup.index_ker, MonoidHom.range_eq_top.2 st]
    exact Dvd.intro _ (congrArg (· * _) (by simp))
theorem norm_index_lower_bound (sm : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s) {u} (hm : HasMultiplier₂ s u) {S : List ℂ_[p]} (o : IsOpenCharacteristicSubgroup O) (H : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → S.foldr (fun β f => lg s f - β • f) l = 0) (m : ℕ) (u1 : ∀ y, y⁻¹ * (s ^ p ^ m) y ∈ O)
    (u2 : ∀ f : Y.Q → ZMod p, IsZeroExtendedHom O f → f ∘ ⇑(s ^ p ^ m) = f) {δ : ℝ} (d0 : 0 ≤ δ) (d1 : δ ≤ (p : ℝ)⁻¹) (d2 : ∀ β ∈ S, δ ≤ ‖β‖) (d3 : lm p (zC p u) ≠ 0 → δ ≤ ‖lm p (zC p u)‖) :
    ‖(2 : ℂ_[p])‖ * ((p : ℝ)⁻¹ ^ m * δ) ^ (S.toFinset.card + 1) ≤ ‖(O.index : ℂ_[p])‖ := by
  classical
  have h2 := Y.odd
  have := normal_of_Cr o
  have cN := continuous_coe_pow sm.1 (p ^ m)
  have ke := Ke_of_Cr o cN
  have N0 : p ^ m ≠ 0 := pow_ne_zero _ hp.1.ne_zero
  have nN : ‖((p ^ m : ℕ) : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ m := by rw [Nat.cast_pow, norm_pow, norm_prime_padicComplex₁₁]
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  have p0 : 0 ≤ (p : ℝ)⁻¹ ^ m := by positivity
  have pm : (p : ℝ)⁻¹ ^ m ≤ 1 := pow_le_one₀ (by positivity) p1.le
  have ρ0 : 0 ≤ (p : ℝ)⁻¹ ^ m * δ := mul_nonneg p0 d0
  have ρ1 : (p : ℝ)⁻¹ ^ m * δ ≤ 1 := mul_le_one₀ pm d0 (d1.trans p1.le)
  have hk := hasMultiplier_pow hm (p ^ m)
  set k := s ^ p ^ m with dk
  let T : End ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}) := (LinearMap.funLeft _ _ k).restrict fun l a => Submodule.subset_span (isForm_comp_of_isOpenInvariant (Ho_of_mem_span a) cN ke)
  have Tp (j : ℕ) l : ((T ^ j) l).1 = l.1 ∘ ⇑(k ^ j) := j.rec rfl fun j q => by rw [pow_succ', pow_succ]; exact congrArg (· ∘ k) q
  obtain ⟨h', x', l', -, b'⟩ := exists_surface_generators_dual_basis Y o.1
  have : FiniteDimensional ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}) := .of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val ∘ x')).domRestrict _) ((injective_iff_map_eq_zero _).2 fun l z => Subtype.ext (funext fun y => by
    rw [b'.2 _ (Ho_of_mem_span l.2) y]; exact Finset.sum_eq_zero fun i _ => by rw [show l.1 ((Subtype.val ∘ x') i) = 0 from congrFun z i, mul_zero]))
  have up (j : ℕ) y : y⁻¹ * (k ^ j) y ∈ O := by
    induction j with
    | zero => simp
    | succ j ih => simpa [pow_succ', mul_assoc] using O.mul_mem ih (u1 ((k ^ j) y))
  set w := zC p u ^ p ^ m with dw
  have L (j : ℕ) : ‖1 + w ^ j - LinearMap.trace ℂ_[p] _ (T ^ j)‖ ≤ ‖(O.index : ℂ_[p])‖ := by
    obtain ⟨c, hc⟩ := lefschetz_number_eq_index_mul (hasMultiplier_pow hk j) (ke.pow j) (up j)
    rw [trace_eq_trace_of_comp (Tp j)] at hc
    rw [show w ^ j = zC p ((u ^ p ^ m) ^ j : ℤ_[p]ˣ) by simp [dw], hc, norm_mul, norm_zC]
    exact mul_le_of_le_one_right (norm_nonneg _) c.norm_le_one
  let G (β z : ℂ_[p]) : Prop := T.HasEigenvalue z ∧ Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (z ^ p ^ i - 1)) atTop (𝓝 ((p ^ m : ℕ) * β))
  have E z (ev : T.HasEigenvalue z) : ‖z - 1‖ ≤ (p : ℝ)⁻¹ ∧ ∃ β ∈ S, G β z := by
    obtain ⟨v, v1, v0⟩ := ev.exists_hasEigenvector
    have e : v.1 ∘ ⇑k = z • v.1 := congrArg Subtype.val (End.mem_eigenspace_iff.1 v1)
    have n0 : v.1 ≠ 0 := fun q => v0 (Subtype.ext q)
    exact ⟨norm_eigenvalue_sub_one_le_inv (Ho_of_mem_span v.2) n0 e u2, (log_eigenvalue_pow_mem_weights sm o H N0 (Ho_of_mem_span v.2) n0 e).imp fun β a => ⟨a.1, ev, a.2⟩⟩
  let ζ (β : ℂ_[p]) : ℂ_[p] := if h : ∃ z, G β z then h.choose else 0
  have Z β (mβ : β ∈ S) : ‖ζ β‖ ≤ 1 ∧ (p : ℝ)⁻¹ ^ m * δ ≤ ‖1 - ζ β‖ := by
    by_cases h : ∃ z, G β z
    · have g := h.choose_spec
      simp only [ζ, dif_pos h]
      have a := (E _ g.1).1
      refine ⟨(norm_eq_one_of_norm_sub_one_le a).le, ?_⟩
      rw [norm_sub_rev, norm_sub_one_eq_norm_log h2 a g.2, norm_mul, nN]
      exact mul_le_mul_of_nonneg_left (d2 β mβ) p0
    · simp only [ζ, dif_neg h]; simpa using ρ1
  let w' := if w = 1 then 0 else w
  have W : ‖w'‖ ≤ 1 ∧ (p : ℝ)⁻¹ ^ m * δ ≤ ‖1 - w'‖ := by
    by_cases h : w = 1
    · simp only [w', if_pos h]; simpa using ρ1
    · simp only [w', if_neg h]
      refine ⟨by rw [dw, ← map_pow, norm_zC]; exact PadicInt.norm_le_one _, ?_⟩
      rw [norm_sub_rev]
      by_cases a : ‖w - 1‖ ≤ (p : ℝ)⁻¹
      · have t : Tendsto (fun i : ℕ => ((p : ℂ_[p]) ^ i)⁻¹ * (w ^ p ^ i - 1)) atTop (𝓝 ((p : ℂ_[p]) ^ m * lm p (zC p u))) := by
          refine (((tendsto_add_atTop_iff_nat m).2 (tendsto_prime_pow_quotient_log_unit sm hm)).const_mul ((p : ℂ_[p]) ^ m)).congr fun i => ?_
          have pz : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
          rw [dw, smul_eq_mul, ← pow_mul, ← pow_add, add_comm m i, pow_add (p : ℂ_[p]) i m]
          field_simp
        have e := norm_sub_one_eq_norm_log h2 a t
        have l0 : lm p (zC p u) ≠ 0 := fun q => h (sub_eq_zero.1 (norm_eq_zero.1 (by rw [e, q, mul_zero, norm_zero])))
        rw [e, norm_mul, norm_pow, norm_prime_padicComplex₁₁]
        exact mul_le_mul_of_nonneg_left (d3 l0) p0
      · exact (mul_le_of_le_one_left d0 pm).trans (d1.trans (not_le.1 a).le)
  let R : ℂ_[p][X] := (X - C w') * ∏ β ∈ S.toFinset, (X - C (ζ β))
  have R0 z (ev : T.HasEigenvalue z) : R.eval z = 0 := by
    obtain ⟨a, β, mβ, t⟩ := E z ev
    have h : ∃ z, G β z := ⟨z, t⟩
    have : ζ β = z := by simp only [ζ, dif_pos h]; exact log_injective_near_one h2 (E _ h.choose_spec.1).1 a h.choose_spec.2 t.2
    rw [eval_mul, eval_prod, Finset.prod_eq_zero (List.mem_toFinset.2 mβ) (by simp [this]), mul_zero]
  have RI : ctI R := (integral_X_sub_C_of_norm_le_one W.1).mul (Finset.prod_induction _ ctI (fun _ _ => ctI.mul) (fun j => by rw [coeff_one]; split_ifs <;> simp) fun β mβ => integral_X_sub_C_of_norm_le_one (Z β (List.mem_toFinset.1 mβ)).1)
  have B := norm_eval_sub_trace_aeval_le T (norm_nonneg _) L RI
  rw [trace_aeval_eq_zero_of_eigenvalue T R0, sub_zero] at B
  have R1 : ((p : ℝ)⁻¹ ^ m * δ) ^ (S.toFinset.card + 1) ≤ ‖R.eval 1‖ := by
    rw [eval_mul, eval_prod, norm_mul, norm_prod, pow_succ', ← Finset.prod_const]
    simp only [eval_sub, eval_X, eval_C]
    exact mul_le_mul W.2 (Finset.prod_le_prod₀ (fun _ _ => ρ0) fun β mβ => (Z β (List.mem_toFinset.1 mβ)).2) (Finset.prod_nonneg fun _ _ => ρ0) (norm_nonneg _)
  by_cases h : w = 1
  · rw [h, ← two_mul, norm_mul] at B
    exact (mul_le_mul_of_nonneg_left R1 (norm_nonneg _)).trans B
  · rw [show R.eval w = 0 by simp [R, w', h], add_zero] at B
    exact (mul_le_of_le_one_left (pow_nonneg ρ0 _) (by exact_mod_cast IsUltrametricDist.norm_natCast_le_one ℂ_[p] 2)).trans (R1.trans B)
theorem weightCountingStatement_holds : WeightCountingStatement := by
  intro p hp Y s u S sm hm H
  by_contra n0
  generalize hr : S.toFinset.card + 1 = r
  have tc : IsOpenCharacteristicSubgroup (⊤ : Subgroup Y.Q) := ⟨isOpen_univ, fun _ _ _ _ => trivial⟩
  obtain ⟨cU, h0, a0, b0⟩ := Cr_divisibleFormsSubgroup_and_index tc r
  obtain ⟨c, dp⟩ := dp_of p Y.Q (divisibleFormsSubgroup ⊤ r) (proP_surfaceGroup Y) finite_forms_zmod cU
  obtain ⟨δ, d0, dd⟩ := exists_pos_le_norm_of_zero_notMem ((p : ℂ_[p]) :: (if lm p (zC p u) = 0 then 1 else lm p (zC p u)) :: S) (by
    simp only [List.mem_cons, not_or]
    exact ⟨(Nat.cast_ne_zero.2 hp.1.ne_zero).symm, by split_ifs with q <;> [exact zero_ne_one; exact Ne.symm q], n0⟩)
  have iU : r ≤ (divisibleFormsSubgroup (⊤ : Subgroup Y.Q) r).index := by
    have i0 : (divisibleFormsSubgroup (⊤ : Subgroup Y.Q) r).index ≠ 0 := fun z => index_cast_padicInt_ne_zero cU.1 (by rw [z, Nat.cast_zero])
    rw [Subgroup.index_top] at a0
    exact (Nat.lt_pow_self hp.1.one_lt).le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero i0) ((dvd_pow_self _ (by omega)).trans b0))
  have p1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hp.1.one_lt)
  have p0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hp.1.pos)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (mul_pos (norm_pos_iff.2 (two_ne_zero : (2 : ℂ_[p]) ≠ 0)) (pow_pos (mul_pos (pow_pos p0 c) d0) r)) p1
  obtain ⟨cO, h, a1, e, he⟩ := Cr_divisibleFormsSubgroup_and_index cU n
  obtain ⟨u1, u2⟩ := dp s (P.automorphism_condition_top_iff.1 sm) n (divisibleFormsSubgroup (divisibleFormsSubgroup ⊤ r) n) fun y => Iff.rfl
  have key := norm_index_lower_bound sm hm cO (H _ cO) (n + c) u1 u2 d0.le (by simpa [norm_prime_padicComplex₁₁] using dd p (by simp)) (fun β m => dd β (by simp [m])) fun q => by simpa [q] using dd (if lm p (zC p u) = 0 then 1 else lm p (zC p u)) (by simp)
  rw [hr, he, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, norm_mul, norm_pow, norm_pow, norm_prime_padicComplex₁₁, show ‖(2 : ℂ_[p])‖ * ((p : ℝ)⁻¹ ^ (n + c) * δ) ^ r = ((p : ℝ)⁻¹ ^ n) ^ r * (‖(2 : ℂ_[p])‖ * ((p : ℝ)⁻¹ ^ c * δ) ^ r) by rw [pow_add]; ring] at key
  have k2 : ((p : ℝ)⁻¹ ^ n) ^ (h + h) * ‖(e : ℂ_[p])‖ ≤ ((p : ℝ)⁻¹ ^ n) ^ r * (p : ℝ)⁻¹ ^ n :=
    (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ _)).trans ((pow_le_pow_of_le_one (by positivity) (pow_le_one₀ p0.le p1.le) (by omega : r + 1 ≤ h + h)).trans (pow_succ _ _).le)
  exact hn.not_ge (le_of_mul_le_mul_left (key.trans k2) (by positivity))
theorem one_hasMultiplier_one_and_log_eq_zero (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (1 : MulAut Y.Q) ∧ HasMultiplier₂ (1 : MulAut Y.Q) 1 ∧ ∀ V, IsOpenCharacteristicSubgroup V → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → [(0 : ℂ_[p])].foldr (fun β f => lg (1 : MulAut Y.Q) f - β • f) l = 0 :=
  ⟨P.automorphism_condition_top_iff.2 ⟨continuous_id, fun _ _ => rfl⟩, by simpa using hasMultiplier_conj_one (1 : Y.Q), fun V _ l _ => funext fun y => by
    simp only [List.foldr_cons, List.foldr_nil, zero_smul, sub_zero]
    exact Tendsto.limUnder_eq (by simp)⟩
end ProPGrothendieck.SO.A
