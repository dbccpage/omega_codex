import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.PieriRule

noncomputable section
namespace GeneralLinearForms.Arcs.DeepLevelComparison
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

open RecursiveChain PieriHermiteIntegrals
variable {v : Place E} {ψ : AddChar (Loc v) ℂ}

def off (v : Place E) (x : GA r E) : GA r E := x * (matrixAt v (comp v x))⁻¹

lemma comp_off (x : GA r E) : comp v (off v x) = 1 := by simp [off, comp_matrixAt]
lemma off_mul (x : GA r E) : off v x * matrixAt v (comp v x) = x := by simp [off]

theorem factor_step (hh : St_haar E) {p : GL (Fin r) (Loc v) → ℂ} (w : IntegralSphericalWhittaker ψ p) {c : ℂ} {b V V' k : GA r E → ℂ}
    (hV : ∀ g, comp v g = 1 → ∀ h, V (g * matrixAt v h) = p h * V' g)
    (hb : ∀ g, comp v g = 1 → ∀ h, p h ≠ 0 → b (g * matrixAt v h) = b g)
    (hk : ∀ x, comp v x = 1 → ∀ m, k (x * matrixAt v m) = (if ∀ j l, ‖m j l‖ ≤ 1 then c ^ (ordAt m.1.det).toNat else 0) * k x)
    (m : ∀ g, AEStronglyMeasurable (fun x => b (g * x⁻¹) * V (g * x⁻¹) * k x) .haar) :
    ∃ U : GA r E → ℂ, ∀ g, comp v g = 1 → ∀ h,
      ∫ x, b (g * matrixAt v h * x⁻¹) * V (g * matrixAt v h * x⁻¹) * k x ∂.haar = step c p h * U g := by
  obtain ⟨h1, h2, h3, h4⟩ := hh.haar r v
  refine ⟨fun g => ∫ x in comp v ⁻¹' maximalCompact r v, b (g * (off v x)⁻¹) * V' (g * (off v x)⁻¹) * k (off v x) ∂.haar, fun g hg h => ?_⟩
  have sp := hh.split r v
  have := integral_map sp.measurable.aemeasurable (sp.map_eq.symm ▸ m (g * matrixAt v h))
  rw [sp.map_eq] at this
  rw [this, PieriHermiteIntegrals.step, hh.int, mul_comm, ← integral_prod_mul]
  refine integral_congr_ae ?_
  have ae : ∀ᵐ z ∂((Measure.haar.restrict (comp v ⁻¹' maximalCompact r v)).prod (muAt r v)), comp v (z.1 : GA r E) ∈ maximalCompact r v :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (Bounded.isOpen_maximalCompact.preimage continuous_comp).measurableSet)
  filter_upwards [ae] with ⟨x, y⟩ hx
  dsimp only at hx ⊢
  have c1 : comp v (g * (off v x)⁻¹) = 1 := by rw [map_mul, map_inv, hg, comp_off, inv_one, mul_one]
  have e1 : x * matrixAt v y = off v x * matrixAt v (comp v x * y) := by rw [map_mul, ← mul_assoc, off_mul]
  have e2 : g * matrixAt v h * (off v x * matrixAt v (comp v x * y))⁻¹ = g * (off v x)⁻¹ * matrixAt v (h * (comp v x * y)⁻¹) := by
    rw [mul_assoc g (off v x)⁻¹, (commute_matrixAt (comp_off x) _).inv_left.eq, map_mul (matrixAt v) h, map_inv]; group
  rw [e1, e2, hV _ c1, hk _ (comp_off x), ← pieriIntegrand_maximalCompact_mul w c h _ hx y, pieriIntegrand]
  by_cases z : p (h * (comp v x * y)⁻¹) = 0
  · simp only [z, mul_zero, zero_mul, ite_self]
  · rw [hb _ c1 _ z]
    split_ifs <;> ring

lemma arch_mul (x : GA r E) (m : GL (Fin r) (Loc v)) (i j : Fin r) : arch ((x * matrixAt v m).1 i j) = arch (x.1 i j) := by
  rw [← compArch_apply, map_mul, compArch_matrixAt, mul_one, compArch_apply]

lemma comp_ne {w : Place E} (ne : w ≠ v) (x : GA r E) (m : GL (Fin r) (Loc v)) : comp w (x * matrixAt v m) = comp w x := by
  rw [map_mul, comp_matrixAt_ne ne, mul_one]

lemma comp_eq {x : GA r E} (hx : comp v x = 1) (m : GL (Fin r) (Loc v)) : comp v (x * matrixAt v m) = m := by
  rw [map_mul, comp_matrixAt, hx, one_mul]

lemma ker_factor (c : Place E → ℂ) (φ : RealMat r r E → ℂ) (R : ℂ) (x : GA r E) (hx : comp v x = 1) (m : GL (Fin r) (Loc v)) :
    ker c φ R 0 (x * matrixAt v m) = (if ∀ j l, ‖m j l‖ ≤ 1 then (c v * placeNormNegPow v R) ^ (ordAt m.1.det).toNat else 0) * ker c φ R 0 x := by
  have i : (∀ i j, (x * matrixAt v m).1 i j ∈ integral E) ↔ (∀ j l, ‖m j l‖ ≤ 1) ∧ ∀ i j, x.1 i j ∈ integral E := by
    simp only [mem_integral, ← RamanujanBound.Cusp.comp_apply]
    refine ⟨fun h => ⟨fun i j => by simpa only [comp_eq hx] using h i j v, fun i j w => ?_⟩, fun ⟨a, b⟩ i j w => ?_⟩ <;> by_cases e : w = v
    · subst e; rw [hx]; exact (mem_max.1 (one_mem _)).1 i j
    · simpa only [comp_ne e] using h i j w
    · subst e; rw [comp_eq hx]; exact a i j
    · rw [comp_ne e]; exact b i j w
  have re : realMat (x * matrixAt v m).1 = realMat x.1 := funext fun p => arch_mul x m _ _
  have ch : chi c (x * matrixAt v m) = c v ^ (ordAt m.1.det).toNat * chi c x := by
    obtain ⟨S, hS⟩ := (eventually_unitsOff x).exists
    have f : (fun w => c w ^ (ordAt (ev w x.1.det)).toNat).HasFiniteMulSupport := S.finite_toSet.subset fun w e => by
      by_contra n
      exact e (by simp [ord_unit (Grand.Jacquet.mem_compact_iff.1 (mem_unitsOff.1 hS w n)).2])
    have e0 : c v ^ (ordAt m.1.det).toNat = ∏ᶠ w, if w = v then c v ^ (ordAt m.1.det).toNat else 1 := by
      rw [finprod_eq_single _ v fun w e => ite_eq_right e, ite_eq_left rfl]
    rw [e0, chi, chi, ← finprod_mul_distrib (f := fun w => if w = v then c v ^ (ordAt m.1.det).toNat else 1) ((Set.finite_singleton v).subset fun w e => (ite_ne_right_iff.1 e).1) f]
    refine finprod_congr fun w => ?_
    rw [ev_det, ev_det]
    split_ifs with e
    · subst e; rw [comp_eq hx, hx, ord_unit (mem_max.1 (one_mem _)).2]; simp
    · rw [comp_ne e, one_mul]
  simp only [ker_zero, i, re, ch, Grand.Jacquet.power_mul]
  by_cases a : ∀ j l, ‖m j l‖ ≤ 1
  swap
  · simp only [a, false_and, ite_false, zero_mul]
  have d0 : m.1.det ≠ 0 := m.det_ne_zero
  have pw : power R (matrixAt v m) = placeNormNegPow v R ^ (ordAt m.1.det).toNat := by
    have := log_detNorm (matrixAt v m)
    rw [Grand.Jacquet.detNorm_matrixAt, norm_ord d0, Real.log_zpow] at this
    obtain ⟨o, ho⟩ := Int.eq_ofNat_of_zero_le (ord_nonneg d0 (int_det a))
    have q : (pnorm v : ℂ) ≠ 0 := by exact_mod_cast (pnorm_pos v).ne'
    rw [power, neg_eq_iff_eq_neg.1 this.symm, placeNormNegPow, Complex.cpow_def_of_ne_zero q, ← Complex.exp_nat_mul, ho, ← Complex.natCast_log]
    congr 1
    push_cast
    simp only [Int.toNat_natCast]
    ring
  rw [ite_eq_left a, pw, mul_pow]
  simp only [eq_true a, true_and]
  split_ifs <;> ring

def base (ψ : AddChar (Loc v) ℂ) (g : GL (Fin r) (Loc v)) : ℂ :=
  if h : ∃ y, ∃ κ ∈ maximalCompact r v, g = upper y * κ then ψ (simple h.choose) else 0

lemma base_supp (g : GL (Fin r) (Loc v)) (h : base ψ g ≠ 0) : ∃ y, ∃ κ ∈ maximalCompact r v, g = upper y * κ := by
  by_contra e
  exact h (dif_neg e)

lemma base_eq (s : SelfDual ψ) (y : Above r → Loc v) : ∀ κ ∈ maximalCompact r v, base ψ (upper y * κ) = ψ (simple y) := fun κ m => by
  have h : ∃ y', ∃ κ' ∈ maximalCompact r v, upper y * κ = upper y' * κ' := ⟨y, κ, m, rfl⟩
  rw [base, dif_pos h]
  obtain ⟨κ', m', e⟩ := h.choose_spec
  generalize h.choose = z at e
  have : upper (umul (uinv z) y) ∈ maximalCompact r v := by
    rw [upper_unipotentMul, upper_unipotentInv, eq_mul_inv_of_mul_eq e, mul_assoc, inv_mul_cancel_left]
    exact mul_mem m' (inv_mem m)
  have n1 : ‖simple (umul (uinv z) y)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => by simpa only [Pi.zero_apply, zpow_zero] using (upper_mem _).1 this p
  have := psi_int s n1
  rw [simple_unipotentMul, simple_unipotentInv] at this
  rw [← mul_one (ψ (simple z)), ← this, ← AddChar.map_add_eq_mul, add_neg_cancel_left]

def loc (ψ : AddChar (Loc v) ℂ) (c : ℕ → ℂ) : ℕ → GL (Fin r) (Loc v) → ℂ
  | 0 => base ψ
  | i + 1 => step (c i) (loc ψ c i)

lemma matrixAt_upper (y : Above r → Loc v) : matrixAt v (upper y) = upper fun p => adeleAt v (y p) := by
  refine GA.ext ?_ fun w => ?_
  · rw [compArch_matrixAt, ← upper_zero]
    refine Eq.trans ?_ (map_upper arch _).symm
    simp only [arch_adeleAt]; rfl
  · refine Eq.trans ?_ (map_upper (ev w) _).symm
    by_cases e : w = v
    · subst e; simp only [comp_matrixAt, ev_adeleAt]
    · simp only [comp_matrixAt_ne e, ev_adeleAt_ne e]; exact upper_zero.symm

theorem factor_base (s : SelfDual (localAdditiveCharacter₂ 1 v)) {V : GA r E → ℂ} (l : ∀ y g, V (upper y * g) = adeleClassCharacter 1 (simple y) * V g) (u : IsUnramified v V)
    (h : ∀ g, V g ≠ 0 → ∃ y, comp v (upper y * g) ∈ maximalCompact r v) (g : GA r E) (hg : comp v g = 1) (m : GL (Fin r) (Loc v)) :
    V (g * matrixAt v m) = base (localAdditiveCharacter₂ 1 v) m * V g := by
  by_cases e : ∃ y, ∃ κ ∈ maximalCompact r v, m = upper y * κ
  · obtain ⟨y, κ, k, rfl⟩ := e
    rw [base_eq s _ _ k, map_mul, ← mul_assoc, u _ k, (commute_matrixAt hg _).eq, matrixAt_upper, l, waveAt_apply]
    simp only [simple, map_sum]
  · rw [base, dif_neg e, zero_mul]
    by_contra n
    obtain ⟨y, k⟩ := h _ n
    rw [map_mul, comp_eq hg, show comp v (upper y) = _ from map_upper (ev v) y] at k
    exact e ⟨uinv _, _, k, by rw [upper_unipotentInv, inv_mul_cancel_left]⟩

variable {D : Data E n} {a : ℕ → Place E → ℂ}

lemma kap_unr : IsUnramified v (kap D) := fun κ m g => by
  have k : matrixAt v κ ∈ unitsOff (n + 1) ∅ := mem_unitsOff.2 fun w _ => by
    by_cases e : w = v
    · subst e; rwa [comp_matrixAt]
    · rw [comp_matrixAt_ne e]; exact one_mem _
  have re : realMat (g * matrixAt v κ).1 = realMat g.1 := funext fun p => arch_mul g κ _ _
  simp only [kap, Set.indicator, SetLike.mem_coe, Subgroup.mul_mem_cancel_right _ k, re]

lemma factor (hk : St_ker E) (hh : St_haar E) (ha : Bdd a) (h : Chain D a) (s : SelfDual (localAdditiveCharacter₂ 1 v)) (i : ℕ) :
    ∃ U : GA (n + 1) E → ℂ, ∀ g, comp v g = 1 → ∀ m, W D a i (g * matrixAt v m) = loc (localAdditiveCharacter₂ 1 v) (fun i => a i v * placeNormNegPow v (n + 2)) i m * U g := by
  induction i with
  | zero =>
    refine ⟨_, factor_base s (W_upper hk ha h 0) ?_ fun g e => ?_⟩
    · rw [W_zero hk]; exact unramified_seed kap_unr
    · obtain ⟨y, m⟩ := W_zero_support hk e
      exact ⟨y, mem_unitsOff.1 m v (by simp)⟩
  | succ i ih =>
    obtain ⟨U, hU⟩ := ih
    have w := wh hh (p := loc (r := n + 1) (localAdditiveCharacter₂ 1 v) fun i => a i v * placeNormNegPow v (n + 2)) (base_eq s) base_supp (fun _ => rfl) i
    simp only [W_succ hk ha h]
    refine factor_step hh w (b := fun g => D.cut (g.1 (.last n))) hU (fun g hg m e => ?_) (ker_factor _ _ _)
      fun g => (step_cont hk ha h i g).aestronglyMeasurable
    obtain ⟨y, b⟩ := w.supp m e
    refine cut_congr D (fun j => arch_mul _ _ _ _) fun j => mem_integral.2 fun u => ?_
    rw [map_sub, ← RamanujanBound.Cusp.comp_apply, ← RamanujanBound.Cusp.comp_apply]
    by_cases e : u = v
    · subst e
      rw [comp_eq hg, hg]
      refine (GaussianFoundations.Ideles.norm_sub_le_max _ _).trans (max_le ?_ ((mem_max.1 (one_mem _)).1 _ _))
      rw [← last_upper y]; exact b _ _
    · rw [comp_ne e, sub_self, norm_zero]; exact zero_le_one

lemma deep_eq (k : ℕ) : (deep v k : GA r E) = matrixAt v (tt v fun j => if j.1 < r then k else 0) := by
  have e : ∀ i j, (deep v k : GA r E).1 i j = if i = j then ((primeIdele v : Idele E) : Adele E) ^ k else 0 := fun i j => by
    simp [deep, Spectrum.centre, diagonal_pow, diagonal_apply]
  refine GA.ext ?_ fun w => ?_
  · rw [compArch_matrixAt]
    ext i j : 2
    rw [compArch_apply, e, Units.val_one, one_apply]
    split_ifs <;> simp [arch_primeIdele]
  · by_cases h : w = v
    · subst h
      rw [comp_matrixAt]
      ext i j
      rw [RamanujanBound.Cusp.comp_apply, e, tt, RamanujanBound.Lat.torus_val, diagonal_apply]
      split_ifs with a b
      · simp [fin_eq_ev]
      · exact absurd i.2 b
      · simp
    · rw [comp_matrixAt_ne h]
      ext i j
      rw [RamanujanBound.Cusp.comp_apply, e, Units.val_one, one_apply]
      split_ifs <;> simp [ev_primeIdele_ne h]

theorem main (hk : St_ker E) (hh : St_haar E) (hc : St_chain E) : St_deep E := by
  intro n D a v k g ha s m
  obtain ⟨U, hU⟩ := factor hk hh ha (hc n D a ha).1 s (n + 1)
  have w := wh hh (p := loc (r := n + 1) (localAdditiveCharacter₂ 1 v) fun i => a i v * placeNormNegPow v (n + 2)) (base_eq s) base_supp (fun _ => rfl) (n + 1)
  have val := value hh s (p := loc (r := n + 1) (localAdditiveCharacter₂ 1 v) fun i => a i v * placeNormNegPow v (n + 2)) (base_eq s) base_supp (fun _ => rfl) (n + 1) le_rfl
  have key : ∀ k, W D a (n + 1) (deep v k * g) = (∏ j ∈ Finset.range (n + 1), (pnorm v : ℂ) ^ j * (a j v * placeNormNegPow v (n + 2))) ^ k * U (off v g) := fun k => by
    rw [← val, ← w.right _ _ m, ← hU _ (comp_off g), map_mul, ← mul_assoc, (commute_matrixAt (comp_off g) _).eq, mul_assoc, off_mul, deep_eq]
  have k0 := key 0
  rw [deep, pow_zero, map_one, one_mul, pow_zero, one_mul] at k0
  have q : placeNormNegPow v (n + 2) = ((pnorm v : ℂ) ^ (n + 2))⁻¹ := by
    rw [placeNormNegPow, Complex.cpow_neg, ← Complex.cpow_natCast]; push_cast; rfl
  rw [rows_zero, rows_zero, key, k0, q]
  simp only [div_eq_mul_inv, mul_assoc]

end GeneralLinearForms.Arcs.DeepLevelComparison

theorem GeneralLinearForms.Arcs.s_deep {E : Type} [Field E] [NumberField E] (hk : GeneralLinearForms.Arcs.St_ker E) (hh : GeneralLinearForms.Arcs.St_haar E) (hc : GeneralLinearForms.Arcs.St_chain E) :
    GeneralLinearForms.Arcs.St_deep E := DeepLevelComparison.main hk hh hc
