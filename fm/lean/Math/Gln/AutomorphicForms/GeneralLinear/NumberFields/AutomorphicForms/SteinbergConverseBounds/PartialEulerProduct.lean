import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.ContourShift
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumPart01
import Gln.GaussianModel.AllRanks.CuspForms.Dual

noncomputable section
namespace GeneralLinearForms.Steinberg.SupA
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Topology Grand.Cusp
open MeasureTheory hiding integral
open RamanujanBound.Change hiding act
open Filter hiding ker
open Grand.Edge (Mat power)
open Grand.Jacquet (RealMat realMat cellTest)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}
open ActionOperators KernelSupportBounds SecondSupremumBound
open ZetaIntegralContinuation (IsFormInClass Tame)
variable {S : Finset (Place E)} {o : GA r E →* GA r E} {α : Place E → Fin r → ℂ} {β : Place E → Multiset ℂ} {γ : Place E → ℂ → ℂ}
  {c : Place E → ℂ} {a : ℕ → Place E → ℂ} {f : GA r E → ℂ} {φ : RealMat r r E → ℂ} {s : ℂ}

section
open MatrixEulerProduct CuspClassStability

theorem ker_glob (z : ℂ) : ker c φ z 0 = glob φ (truncatedLocalMatrixCharacter · 0) c z := funext fun x => by
  rw [ker, ZetaIntegralContinuation.ker_eq, glob]
  simp [archMatrixCharacterTwist]

theorem f_off (ho : IsOff S o) (hf : IsFormInClass α S f) {L : List (Place E)} (hn : L.Nodup) (hL : ∀ v ∈ S, v ∉ L) {x : GA r E}
    (hx : x ∈ unitsOff r L.toFinset) (g : GA r E) : f (g * o x) = f (g * prj L x) := by
  obtain ⟨⟨-, m, hm, h⟩, hT⟩ := hf
  have := Grand.Jacquet.of_principal (S := S) (P := fun κ => f (g * prj L x * κ) = f (g * prj L x)) hm (y := 1)
    (fun κ hκ => by rw [map_one, one_mul, h κ hκ]) (fun v hv y k hk e => by rw [← mul_assoc, (hT.2 v hv).1 k hk, e])
    (g := (prj L x)⁻¹ * o x) (mem_unitsOff.2 fun v hv => by
      have := mem_unitsOff.1 (rest_mem hn hx).2.2 v (by simp)
      rwa [map_mul, ho.fin, ite_eq_right hv, ← map_mul])
    (by rw [map_mul, map_inv, arch_prj, ho.arch, inv_mul_cancel]) (fun v hv => by
      rw [map_mul, map_inv, ho.fin, ite_eq_left hv, comp_prj_not x L (hL v hv), inv_one, one_mul, map_one]; exact one_mem _)
  rwa [mul_assoc, mul_inv_cancel_left] at this

theorem euler_off (hr : 1 ≤ r) (ho : IsOff S o) (hL : ∀ v, IsLocal v α (β v) (γ v)) (hc : ∀ v, ‖c v‖ ≤ 1) (h0 : ∀ v ∈ S, c v = 0)
    (hφ : Bump φ) (hs : r < s.re) (hf : IsFormInClass α S f) (x₀ : GA r E) :
    ∫ y, ker c φ (s + (r - 1) / 2) 0 y * f (x₀ * o y) ∂.haar = eulerTw c β s * zInf φ s f x₀ := by
  have := countable_place (E := E)
  set z : ℂ := s + (r - 1) / 2 with hz
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hz' : r < z.re := by simp [hz]; linarith
  set Y := fun v => yl (β v) (truncatedLocalMatrixCharacter (r := r) v 0) (c v * placeNormNegPow v s)
  set p := fun v => (pol (β v) (c v * placeNormNegPow v s))⁻¹
  set B := zInf φ s f x₀
  let k := fun v => localZetaIntegrand₂ (truncatedLocalMatrixCharacter (r := r) v 0) (c v) z
  have st (v : Place E) := ZetaIntegralContinuation.step_truncatedLocalMatrixCharacter (r := r) v 0
  have hI := hf.2.1.integrable (int_ker hr hφ hz' hc 0) (h := fun y => x₀ * o y) (continuous_const.mul ho.cont).measurable
  have h1 := tendsto_setIntegral_of_monotone (s := fun S : Finset (Place E) => ((unitsOff r S : Subgroup (GA r E)) : Set (GA r E)))
    (fun _ => isOpen_unitsOff.measurableSet) (fun _ _ h => unitsOff_mono h) hI.integrableOn
  rw [Set.iUnion_eq_univ_iff.2 fun x => (eventually_unitsOff x).exists, Measure.restrict_univ] at h1
  have H : ∀ v h, InClass α h → InClass α (Y v h) ∧ opv k h v = p v • Y v h := fun v h hh =>
    local_step hr (hL v) (st v) hh (hc v) (.inr fun x hx => by_contra fun e => hx (by rw [truncatedLocalMatrixCharacter_zero₂, ite_eq_right e])) hs.le
  generalize ∫ y, ker c φ z 0 y * f (x₀ * o y) ∂.haar = A at h1
  have h2 : Tendsto (fun S : Finset (Place E) => (∏ v ∈ S, p v) * B) atTop (𝓝 A) := by
    refine h1.congr fun T => ?_
    have hn := (T \ S).nodup_toList
    have hF := (T \ S).toList_toFinset
    have h3 := unfold (k := k) (W := archimedeanZetaIntegrand φ z) (fun v => continuous_kloc (st v)) (fun v => integrable_kloc (st v) (hc v) hz'.le)
      (continuous_archimedeanZetaIntegrand hφ) (by rw [kerS_empty, integrable_indicator_iff isOpen_unitsOff.measurableSet]; exact integrable_inf hφ z) x₀ _ f hn hf.2.1
    rw [foldl_eq H _ f hf.1, ← List.prod_toFinset p hn, foldl_fix (T \ S).toList, kerS_empty] at h3
    · simp only [kerS, int_ind, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (∏ v ∈ _, p v), integral_const_mul] at h3
      rw [hF] at h3
      rw [← Finset.prod_subset (Finset.sdiff_subset (s := T) (t := S)) fun v hv hv' => by
        simp [p, h0 v (by simpa [hv] using hv'), pol]]
      refine Eq.trans ?_ h3
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_unitsOff.measurableSet (unitsOff_mono (Finset.sdiff_subset (s := T) (t := S)))]
      · refine setIntegral_congr_fun isOpen_unitsOff.measurableSet fun x hx => ?_
        rw [ker_glob, glob_eq (T := ∅) (fun _ _ => rfl) (Finset.empty_subset _) hx, f_off ho hf hn (by simp +contextual) (hF.symm ▸ hx)]
      · refine fun x hx => by_contra fun e => hx.2 (mem_unitsOff.2 fun v hv => ?_)
        by_cases d : v ∈ S
        exacts [ker_K (h0 v d) (left_ne_zero_of_mul e), mem_unitsOff.1 hx.1 v (by simpa [d] using hv)]
    · exact fun v hv => (hL v).unit f _ _ hf.1 (hf.2.2 v (Finset.mem_sdiff.1 (Finset.mem_toList.1 hv)).2)
  change A = (∏' v, p v) * B
  by_cases hB : B = 0
  · simp only [hB, mul_zero] at h2 ⊢
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · have h3 : HasProd p (A / B) := by
      have := h2.div_const B
      simp only [mul_div_cancel_right₀ _ hB] at this
      exact this
    rw [h3.tprod_eq, div_mul_cancel₀ _ hB]
end

theorem cl_z (hφ : Bump φ) (hf : IsFormInClass α S f) : ∀ n, IsFormInClass α S ((zInf φ s)^[n] f)
  | 0 => hf
  | n + 1 => by
    have h := cl_z hφ hf n
    rw [Function.iterate_succ_apply']
    exact ⟨(s_class.inf r α φ s _ hφ h.1).1, (s_class.inf r α φ s _ hφ h.1).2 S h.2⟩

theorem tame_z (hφ : Bump φ) (hf : IsFormInClass α S f) : ∀ n, Tame fun s => (zInf φ s)^[n] f
  | 0 => ⟨fun _ => differentiable_const _, fun _ => hf.2.1.2.imp fun _ h _ _ => h⟩
  | n + 1 => by
    simp only [Function.iterate_succ_apply']
    exact ZetaIntegralContinuation.tame_zInf hφ (fun s => (cl_z hφ hf n).continuous) (tame_z hφ hf n)

theorem le_z (hφ : Bump φ) (n : ℕ) : ∃ C, ∀ (s : ℂ) f, s.re = 2 → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy ((zInf φ s)^[n] f) C := by
  induction n with
  | zero => exact ⟨1, fun _ _ _ h => h⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨_, fun s f hs hf g => by
      rw [Function.iterate_succ_apply']
      exact norm_integral_le_of_norm_le ((CuspClassStability.integrable_inf hφ (2 + (r - 1) / 2)).norm.mul_const C) (.of_forall fun x => by
        rw [norm_mul]
        refine mul_le_mul (le_of_eq ?_) (hC s f hs hf _) (norm_nonneg _) (norm_nonneg _)
        simp [Grand.Edge.norm_power, hs])⟩

section
variable (hr : 1 ≤ r) (ho : IsOff S o) (hL : ∀ v, IsLocal v α (β v) (γ v)) (ha : Bdd a) (h0 : ∀ i, ∀ v ∈ S, a i v = 0) (hφ : Bump φ) (hs : r < s.re)
include hr ho hL ha h0 hφ hs

theorem ops_off (g : GA r E) (n : ℕ) : ∀ f, IsFormInClass α S f →
    ops a φ (s + (r - 1) / 2) 0 n (fun y => f (g * o y)) 1 = (∏ i ∈ Finset.range n, eulerTw (a i) β s) * (zInf φ s)^[n] f g := by
  induction n with
  | zero => simp [ops]
  | succ n ih =>
    intro f hf
    have : act (ker (a n) φ (s + (r - 1) / 2) 0) (fun y => f (g * o y)) = eulerTw (a n) β s • fun y => zInf φ s f (g * o y) := funext fun h => by
      simp only [act, map_mul, ← mul_assoc]
      exact euler_off hr ho hL (ha n) (h0 n) hφ hs hf _
    rw [ops, Pi.zero_apply, this, ZetaIntegralContinuation.ops_smul, Pi.smul_apply, ih (zInf φ s f) (cl_z hφ hf 1), Finset.prod_range_succ, Function.iterate_succ_apply, smul_eq_mul]
    ring

omit hr ho hL ha h0 hs in
theorem bump_tr : Bump fun x : RealMat r r E => φ (x ∘ Prod.swap) := by
  let e : RealMat r r E ≃ₜ RealMat r r E := ⟨⟨(· ∘ Prod.swap), (· ∘ Prod.swap), fun _ => rfl, fun _ => rfl⟩,
    continuous_pi fun _ => continuous_apply _, continuous_pi fun _ => continuous_apply _⟩
  refine ⟨hφ.1.comp (contDiff_pi.2 fun p => contDiff_apply ℝ _ p.swap), hφ.2.1.comp_homeomorph e, fun x hx => ?_⟩
  have := hφ.2.2 _ (tsupport_comp_subset_preimage φ e.continuous hx)
  exact (isUnit_transpose _).1 this

omit hr ho hL ha h0 hs hφ in
theorem ker_tr (w : ℂ) (y : GA r E) : ker c φ w 0 (dual y⁻¹) = ker c (fun x => φ (x ∘ Prod.swap)) w 0 y := by
  have e : (dual y⁻¹).1 = y.1ᵀ := by rw [coe_dual, inv_inv]
  simp only [ker, chi, power, detPos_dual, detPos_inv, neg_neg, e, det_transpose, zero_mul, KernelSupportBounds.cell_eq]
  congr 3
  exact if_congr forall_comm rfl rfl

theorem ops_tr (hf : IsFormInClass α S f) (n : ℕ) : ∀ g : GA r E, ops a φ (s + (r - 1) / 2) 0 n (fun y => f (g * o (dual y⁻¹))) 1 =
    (∏ i ∈ Finset.range n, eulerTw (a i) β s) * (zInf (fun x => φ (x ∘ Prod.swap)) s)^[n] f g := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hz : r < (s + (r - 1) / 2).re := by simp; linarith
  have := isInvInvariant_haar (n := r) (E := E)
  have ct : Continuous fun y : GA r E => o (dual y⁻¹) := ho.cont.comp (continuous_dual.comp continuous_inv)
  obtain ⟨C, hC⟩ := hf.2.1.2
  induction n with
  | zero => simp [ops]
  | succ n ih =>
    intro g
    have e := (ops_swap (a := a) (ξ := 0) (fun i => int_ker hr hφ hz (ha i) _) (Γ := fun y h => f (g * o (dual y⁻¹) * o (dual h⁻¹)))
      (hf.continuous.comp ((continuous_const.mul (ct.comp continuous_fst)).mul (ct.comp continuous_snd))) (fun _ _ => hC _) n).2 _
      (int_ker hr hφ hz (ha n) 0)
    simp only [ih, mul_left_comm (ker _ _ _ _ _), integral_const_mul] at e
    rw [← integral_inv_eq_self, ← integral_dual] at e
    simp only [inv_inv, dual_dual, ← map_inv, ker_tr] at e
    rw [euler_off hr ho hL (ha n) (h0 n) (bump_tr hφ) hs (cl_z (bump_tr hφ) hf n)] at e
    rw [ops, Finset.prod_range_succ, Function.iterate_succ_apply', mul_assoc, ← e]
    congr 1; funext h
    simp only [act, _root_.mul_inv_rev, map_mul, mul_assoc, Pi.zero_apply]
end

theorem bound (hr : 1 ≤ r) (hn : 1 ≤ n) (ha : Bdd a) (hφ : Bump φ) {ψ : RealMat r r E → ℂ} (hψ : Bump ψ) {η : ℝ → ℂ} (hη : ContDiff ℝ ∞ η)
    (hs : HasCompactSupport η) : ∃ C : ℝ, ∀ (x : ℝ) (S α β) (γ : Place E → ℂ → ℂ) (f g) (u : GA r E → ℂ),
    (∀ v, IsLocal v α (β v) (γ v)) → IsFormInClass α S f → IsUniformlyBoundedBy f 1 → Bc u →
    (∀ s : ℂ, r < s.re → ops a φ (s + (r - 1) / 2) 0 n u 1 = (∏ i ∈ Finset.range n, eulerTw (a i) β s) * (zInf ψ s)^[n] f g) →
    ‖ops a φ (r + 1) 0 n (fun y => η (detPos y - x) * u y) 1‖ ≤ C * Real.exp ((1 - r) / 2 * x) := by
  obtain ⟨Ck, hker⟩ := s_ker (E := E) r hr n hn φ (r + 1) hφ (by linarith)
  obtain ⟨-, κ, hκ, hops⟩ := hker a 0 ha
  obtain ⟨Cη, hCη⟩ := hη.continuous.bounded_above_of_compact_support hs
  obtain ⟨Ce, he⟩ := euler_bd E r
  obtain ⟨Cz, hz⟩ := le_z hψ n
  set d : ℝ := (r - 1) / 2 - (r + 1) with hd
  refine ⟨Ce ^ n * Cz * ((2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖VerticalLineIntegral.lap η ((2 + d : ℝ) + t * Complex.I)‖), fun x S α β γ f g u hL hf h1 hu hJ => ?_⟩
  have hF : Bc fun y => η (detPos y - x) * u y := by
    obtain ⟨c, B, hB⟩ := hu
    refine ⟨(hη.continuous.comp (continuous_detPos.sub continuous_const)).mul c, Cη * B, fun y => ?_⟩
    rw [norm_mul]; exact mul_le_mul (hCη _) (hB _) (norm_nonneg _) ((norm_nonneg _).trans (hCη 0))
  have e0 : ops a φ (r + 1) 0 n (fun y => η (detPos y - x) * u y) 1 = ∫ y, η (detPos y - x) * (κ y * u y) ∂.haar := by
    have := hops _ hF 0 le_rfl
    rw [add_zero] at this
    push_cast at this
    rw [this, act]
    congr 1; ext y
    rw [Grand.Jacquet.power_zero, one_mul, one_mul]; ring
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hb2 : 0 ≤ (r + 2 : ℝ) + d := by linarith
  have he' (s : ℂ) (h : 2 ≤ s.re) (i) := he (a i) β (ha i) (fun v => (hL v).roots) s (by linarith)
  have hp (s : ℂ) (h : 2 ≤ s.re) {M : ℝ} (hM : ‖(zInf ψ s)^[n] f g‖ ≤ M) :
      ‖(∏ i ∈ Finset.range n, eulerTw (a i) β s) * (zInf ψ s)^[n] f g‖ ≤ Ce ^ n * M := by
    rw [norm_mul, norm_prod]
    refine mul_le_mul ((Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (he' s h i).2).trans (by simp)) hM (norm_nonneg _)
      (pow_nonneg ((norm_nonneg _).trans (he' s h 0).2) _)
  obtain ⟨M, hM⟩ := (tame_z hψ hf n).2 (r + 2)
  have key := main' hη hs (μ := Measure.haar) (l := detPos) continuous_detPos.measurable (u := fun y => κ y * u y)
    (a := 2) (b := r + 2) (d := d) (by linarith) (by
      have := int_mul (good_power hκ (w := (r + 2 + d : ℝ)) (by rwa [Complex.ofReal_re])) hu 1
      simpa only [power, mul_assoc, one_mul] using this)
    (J := fun s => (∏ i ∈ Finset.range n, eulerTw (a i) β s) * (zInf ψ s)^[n] f g)
    (fun s h h' => ⟨(DifferentiableAt.fun_finsetProd fun i _ => (he' s h i).1).mul ((tame_z hψ hf n).1 g s),
      hp s h (hM s (abs_le.2 ⟨by linarith, h'⟩) g)⟩) (fun s h => by
      have e : s + ((r : ℂ) - 1) / 2 = (r + 1 : ℝ) + (s + d) := by rw [hd]; push_cast; ring
      rw [← hJ s (by linarith), e, hops u hu _ (by rwa [Complex.add_re, Complex.ofReal_re, h]), act]
      simp only [power, mul_assoc, one_mul]) (fun s h => hp s h.ge (hz s f h h1 g)) x
  rw [e0, mul_right_comm, show (1 - r : ℝ) / 2 = 2 + d by rw [hd]; ring]
  exact key

end GeneralLinearForms.Steinberg.SupA
