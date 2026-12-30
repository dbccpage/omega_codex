import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.LaurentPolynomials
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.GoodPlaceRelation
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.SphericalSections
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.Admissibility
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.FunctionBounds
section
open Filter LocalFactorsTheory Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
namespace CocharacterExponentBound
variable {q : ℝ}
def E (q : ℝ) (p : ℤ →₀ ℂ) (t : ℂ) : ℂ := p.sum fun m c => c * (q : ℂ) ^ ((m : ℂ) * t)
theorem E_lin (p : ℤ →₀ ℂ) (t : ℂ) :
    E q p t = Finsupp.linearCombination ℂ (fun m : ℤ => (q : ℂ) ^ ((m : ℂ) * t)) p := by
  simp [E, Finsupp.linearCombination_apply]
theorem exp_sum {κ : Type} (T : Finset κ) (C : κ → ℂ) (w : κ → ℤ) :
    ∃ p : ℤ →₀ ℂ, ∀ t, E q p t = ∑ m ∈ T, C m * (q : ℂ) ^ ((w m : ℂ) * t) :=
  ⟨∑ m ∈ T, Finsupp.single (w m) (C m), fun t => by simp [E_lin, map_sum]⟩
theorem ofReal_ne_zero_of_one_lt (hq : 1 < q) : (q : ℂ) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans hq).ne'
theorem zpow_finset_sum₅ {κ : Type} {r : ℂ} (h : r ≠ 0) (T : Finset κ) (f : κ → ℤ) : r ^ (∑ i ∈ T, f i) = ∏ i ∈ T, r ^ f i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ h, ih]
theorem line {σ : Type} [Fintype σ] (hq : 1 < q) (e : σ → ℤ) {a : (σ → ℂ) → ℂ} (ha : Laurent q a) (z : σ → ℂ) :
    ∃ p : ℤ →₀ ℂ, ∀ t, a (fun j => z j + e j * t) = E q p t := by
  classical
  obtain ⟨P, N, hP⟩ := ha
  have c0 := ofReal_ne_zero_of_one_lt hq
  obtain ⟨p, hp⟩ := exp_sum (q := q) P.support
    (fun m => P.coeff m * (∏ i, ((q : ℂ) ^ z i) ^ m i) * ((∏ i, (q : ℂ) ^ z i) ^ N)⁻¹)
    (fun m => ∑ i, ((m i : ℤ) - N) * e i)
  refine ⟨p, fun t => ?_⟩
  rw [hp]
  set r := (q : ℂ) ^ t with hr
  have r0 : r ≠ 0 := by simp [hr, Complex.cpow_eq_zero_iff, c0]
  have hx : ∀ i, (q : ℂ) ^ ((e i : ℂ) * t) = r ^ e i := fun i => Complex.cpow_int_mul _ _ _
  have h1 : ∀ i, powerPoint q (fun j => z j + e j * t) i = (q : ℂ) ^ z i * r ^ e i := fun i => by
    simp only [powerPoint]; rw [Complex.cpow_add _ _ c0, hx]
  have hU : (∏ i, (q : ℂ) ^ z i) ^ N ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => by simp [Complex.cpow_eq_zero_iff, c0])
  have hX : (∏ i, r ^ e i) ^ N ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ r0)
  have key : ∀ m : σ →₀ ℕ, (q : ℂ) ^ (((∑ i, ((m i : ℤ) - N) * e i : ℤ) : ℂ) * t) * (∏ i, r ^ e i) ^ N
      = ∏ i, (r ^ e i) ^ m i := fun m => by
    rw [Complex.cpow_int_mul, zpow_finset_sum₅ r0, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm ((m i : ℤ) - N), zpow_mul, ← zpow_natCast (r ^ e i) N, ← zpow_add₀ (zpow_ne_zero _ r0),
      ← zpow_natCast (r ^ e i) (m i)]
    congr 1; ring
  refine mul_right_cancel₀ (mul_ne_zero hU hX) ?_
  have h2 := hP fun j => z j + e j * t
  simp only [h1, Finset.prod_mul_distrib, mul_pow] at h2
  rw [h2, MvPolynomial.eval_eq', Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [h1, mul_pow, Finset.prod_mul_distrib]
  rw [← key m]
  field_simp
theorem lim_neg (hq : 1 < q) {j : ℤ} (hj : j < 0) :
    Tendsto (fun t : ℝ => (q : ℂ) ^ ((j : ℂ) * (t : ℂ))) atTop (𝓝 0) := by
  have q0 : 0 < q := zero_lt_one.trans hq
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have : (fun t : ℝ => ‖(q : ℂ) ^ ((j : ℂ) * (t : ℂ))‖) = fun t : ℝ => Real.exp ((Real.log q * j) * t) := by
    funext t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0, Real.rpow_def_of_pos q0]
    simp [mul_assoc]
  rw [this]
  refine Real.tendsto_exp_atBot.comp ?_
  exact (tendsto_const_mul_atBot_of_neg (mul_neg_of_pos_of_neg (Real.log_pos hq) (by exact_mod_cast hj))).2 tendsto_id
theorem top (hq : 1 < q) {p : ℤ →₀ ℂ} (h0 : p ≠ 0) : ∃ (d : ℤ) (l : ℂ), l ≠ 0 ∧ ∀ y : ℂ,
    Tendsto (fun t : ℝ => (q : ℂ) ^ (-((d : ℂ) * t)) * E q p (t + y)) atTop (𝓝 (l * (q : ℂ) ^ ((d : ℂ) * y))) := by
  classical
  have c0 := ofReal_ne_zero_of_one_lt hq
  have hn : p.support.Nonempty := Finsupp.support_nonempty_iff.2 h0
  refine ⟨p.support.max' hn, p (p.support.max' hn), Finsupp.mem_support_iff.1 (Finset.max'_mem _ hn), fun y => ?_⟩
  set d := p.support.max' hn with hd
  have e1 : (fun t : ℝ => (q : ℂ) ^ (-((d : ℂ) * t)) * E q p (t + y)) = fun t : ℝ =>
      ∑ m ∈ p.support, p m * (q : ℂ) ^ ((m : ℂ) * y) * (q : ℂ) ^ (((m - d : ℤ) : ℂ) * (t : ℂ)) := by
    funext t
    rw [E, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have : (m : ℂ) * (t + y) + -((d : ℂ) * t) = (m : ℂ) * y + ((m - d : ℤ) : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [mul_assoc, ← Complex.cpow_add _ _ c0, mul_left_comm, ← Complex.cpow_add _ _ c0, add_comm (-_), this]
  rw [e1]
  have e2 : p d * (q : ℂ) ^ ((d : ℂ) * y) =
      ∑ m ∈ p.support, p m * (q : ℂ) ^ ((m : ℂ) * y) * (if m = d then 1 else 0) := by
    simp [Finset.sum_ite_eq', hd, Finset.max'_mem]
  rw [e2]
  refine tendsto_finsetSum _ fun m hm => Tendsto.const_mul _ ?_
  by_cases h : m = d
  · simp [h]
  · rw [if_neg h]
    exact lim_neg hq (sub_neg.2 (lt_of_le_of_ne (Finset.le_max' _ _ hm) h))
end CocharacterExponentBound
open CocharacterExponentBound in
theorem monoShift {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) (e : σ → ℤ) {a b : (σ → ℂ) → ℂ} (ha : Laurent q a)
    (hb : Laurent q b) (a0 : a ≠ 0) (b0 : b ≠ 0) : ∃ k : ℤ, ∀ y c : ℂ,
      (∀ z, a (fun j => z j + e j * y) * b z = c * a z * b (fun j => z j + e j * y)) → c = (q : ℂ) ^ (-(k * y)) := by
  have c0 := ofReal_ne_zero_of_one_lt hq
  obtain ⟨z0, hz⟩ := Function.ne_iff.1 (SymplecticTransfer.LocalZetaIntegrals.lne hq ha hb a0 b0)
  have hz : a z0 * b z0 ≠ 0 := hz
  obtain ⟨pa, hpa⟩ := line hq e ha z0
  obtain ⟨pb, hpb⟩ := line hq e hb z0
  have pa0 : pa ≠ 0 := fun h => left_ne_zero_of_mul hz (by
    have := hpa 0; simpa [h, E] using this)
  have pb0 : pb ≠ 0 := fun h => right_ne_zero_of_mul hz (by
    have := hpb 0; simpa [h, E] using this)
  obtain ⟨dA, la, la0, LA⟩ := top hq pa0
  obtain ⟨dB, lb, lb0, LB⟩ := top hq pb0
  refine ⟨dB - dA, fun y c h => ?_⟩
  have e1 : ∀ t : ℂ, E q pa (t + y) * E q pb t = c * E q pa t * E q pb (t + y) := fun t => by
    have := h fun j => z0 j + e j * t
    have f : (fun j => z0 j + e j * t + e j * y) = fun j => z0 j + e j * (t + y) := by funext j; ring
    simp only [f] at this
    rwa [hpa, hpb, hpa, hpb] at this
  have L1 := (LA y).mul (LB 0)
  have L2 := ((LA 0).mul (LB y)).const_mul c
  have e2 : (fun t : ℝ => (q : ℂ) ^ (-((dA : ℂ) * t)) * E q pa (t + y) * ((q : ℂ) ^ (-((dB : ℂ) * t)) * E q pb (t + 0)))
      = fun t : ℝ => c * ((q : ℂ) ^ (-((dA : ℂ) * t)) * E q pa (t + 0) * ((q : ℂ) ^ (-((dB : ℂ) * t)) * E q pb (t + y))) := by
    funext t
    simp only [add_zero]
    linear_combination (q : ℂ) ^ (-((dA : ℂ) * t)) * (q : ℂ) ^ (-((dB : ℂ) * t)) * e1 t
  rw [e2] at L1
  have e3 := tendsto_nhds_unique L1 L2
  simp only [mul_zero, Complex.cpow_zero, mul_one] at e3
  have hB : (q : ℂ) ^ ((dB : ℂ) * y) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, c0]
  have e4 : (q : ℂ) ^ (-(((dB - dA : ℤ) : ℂ) * y)) * (q : ℂ) ^ ((dB : ℂ) * y) = (q : ℂ) ^ ((dA : ℂ) * y) := by
    rw [← Complex.cpow_add _ _ c0]; congr 1; push_cast; ring
  refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero la0 lb0) hB) ?_
  linear_combination -e3 - la * lb * e4
end UnitaryLift
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem lgN (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) : Laurent (residueCardAbove v) (gN 𝔉 ℓ) := (laurent_epsilon_shift 𝔉 ℓ).mul (liL 𝔉 ℓ)
theorem cpow_small {q : ℝ} (hq : 1 < q) : ‖(q : ℂ) ^ (-(3 / 2 : ℂ))‖ < q ^ (-1 / 2 : ℝ) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq)]
  refine Real.rpow_lt_rpow_of_exponent_lt hq ?_
  norm_num
theorem gammaNumerator_ne_zero (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (h : ∀ j : FamilyBlockIndex 𝔉, (lf 𝔉 ℓ j).c ≠ 0 ∧
    ∀ x, (lf 𝔉 ℓ j).P.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖) : gN 𝔉 ℓ ≠ 0 := fun h0 => by
  have := congrFun h0 fun _ => 1
  simp only [gN, eps, iL, Pi.zero_apply, mul_eq_zero, Finset.prod_eq_zero_iff] at this
  rcases this with ⟨j, -, hj⟩ | ⟨j, -, hj⟩
  · rcases hj with e | e
    · exact (h j).1 e
    · have c0 : (qv j.1.1 : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ _
      simp [Complex.cpow_eq_zero_iff, c0] at e
  · have e : (1 + 1 / 2 : ℂ) = 3 / 2 := by norm_num
    rw [e] at hj
    exact absurd ((h j).2 _ hj) (not_le.2 (cpow_small (one_lt_residueCard₇ _)))
theorem gammaDenominator_ne_zero (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (h : ∀ j : FamilyBlockIndex 𝔉,
    ∀ x, (lf 𝔉 ℓ j).Pd.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖) : gD 𝔉 ℓ ≠ 0 := fun h0 => by
  have := congrFun h0 fun _ => -1
  simp only [gD, iLd, Pi.zero_apply, Finset.prod_eq_zero_iff] at this
  obtain ⟨j, -, hj⟩ := this
  have e : (1 / 2 - -1 : ℂ) = 3 / 2 := by norm_num
  rw [e] at hj
  exact absurd (h j _ hj) (not_le.2 (cpow_small (one_lt_residueCard₇ _)))
theorem shift_key {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) (d : σ → ℂ) (c : ℂ) {a b a' b' N D : (σ → ℂ) → ℂ}
    (la' : Laurent q a') (lb' : Laurent q b') (lb : Laurent q b) (b0 : b ≠ 0) (lN : Laurent q N) (lD : Laurent q D)
    (h1 : ∀ x, a x * N (fun j => x j + d j) * (b' x * D x) =
      c * (a' x * N x) * (b x * D fun j => x j + d j))
    (h2 : ∀ x, a x * b' (fun j => x j + d j) = a' (fun j => x j + d j) * b x) (z : σ → ℂ) :
    (a' (fun j => z j + d j) * N fun j => z j + d j) * (b' z * D z) =
      c * (a' z * N z) * (b' (fun j => z j + d j) * D fun j => z j + d j) := by
  have cs : Continuous fun x : σ → ℂ => fun j => x j + d j :=
    continuous_pi fun j => (continuous_apply j).add continuous_const
  have ca' := la'.cont hq
  have cb' := lb'.cont hq
  have cN := lN.cont hq
  have cD := lD.cont hq
  refine cancel hq lb b0 isOpen_univ (F := fun z => (a' (fun j => z j + d j) * N fun j => z j + d j) * (b' z * D z))
    (G := fun z => c * (a' z * N z) * (b' (fun j => z j + d j) * D fun j => z j + d j))
    (Continuous.continuousOn (by
      exact ((ca'.comp cs).mul (cN.comp cs)).mul (cb'.mul cD)))
    (Continuous.continuousOn (by
      exact (continuous_const.mul (ca'.mul cN)).mul ((cb'.comp cs).mul (cD.comp cs))))
    (fun x _ => ?_) z trivial
  have e1 := h1 x
  have e2 := h2 x
  linear_combination (b' fun j => x j + d j) * e1 - ((N fun j => x j + d j) * (b' x * D x)) * e2
open Classical in
theorem exists_int_const_eq_qv_cpow (hNV : NonvanishingStatement) {κ : ℝ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} (hn : 1 ≤ n)
    (hU : Unr E) (hL : Lift m σ0 ℒ) (hOK : UnramifiedAdditiveDatumAll) (h24 : ExistsGammaFactorAll) (hTw : TTw) {σ' 𝒲' z'} (hT' : InT m σ0 σ' 𝒲' z')
    {w : Pl E} (hw : w ∈ σ0.S1) : ∃ k : ℤ, ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ c, IsGammaProportionalityConstant m σ0 ℒ σ 𝒲 σ' 𝒲' c →
      c (orb w) = (qv w : ℂ) ^ (-((k : ℂ) * (z w - z' w))) := by
  obtain ⟨𝔉, Λ, a', b', hJ, hG', ha'⟩ := hNV E n κ ψ m σ0 ℒ hU hn hL σ' 𝒲' z' hT' (orb w)
  have q1 := one_lt_placeResidueCard (orb w)
  have la' := hG'.1
  have lb' := hG'.2.1
  have b'0 : b' ≠ 0 := ne_zero_of_nonzeroOnDiagonalLines hG'.2.2.1
  have hb := hL.basic σ' 𝒲' z' hT'
  have lN := lgN 𝔉 (ℒ.at σ' (orb w))
  have lD := lgD 𝔉 (ℒ.at σ' (orb w))
  have N0 : gN 𝔉 (ℒ.at σ' (orb w)) ≠ 0 := gammaNumerator_ne_zero 𝔉 _ fun j => by
    have := hb j.1.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
    exact ⟨this.1, (this.2 _ (Set.mem_insert _ _)).2.2⟩
  have D0 : gD 𝔉 (ℒ.at σ' (orb w)) ≠ 0 := gammaDenominator_ne_zero 𝔉 _ fun j => by
    have := hb j.1.1 (𝔉 j.1).β j.2 ((𝔉 j.1).δ j.2)
    exact (this.2 _ (Set.mem_insert_of_mem _ rfl)).2.2
  obtain ⟨k, hk⟩ := monoShift q1 (fun j : FamilyBlockIndex 𝔉 => if j.1 = atO w then (1 : ℤ) else -1) (la'.mul lN) (lb'.mul lD)
    (lne q1 la' lN ha' N0) (lne q1 lb' lD b'0 D0)
  refine ⟨k, fun σ 𝒲 z hT c hc => ?_⟩
  have hsh : ∀ (u : ℂ) (x : ZZ 𝔉), (fun j : FamilyBlockIndex 𝔉 => x j + (((if j.1 = atO w then (1 : ℤ) else -1 : ℤ)) : ℂ) * u) =
      shift 𝔉 (atO w) u x := fun u x => by
    funext j
    by_cases h : j.1 = atO w <;> simp [shift, h]
  obtain ⟨θ, hθ, hE⟩ := hL.exp σ 𝒲 z hT (orb w)
  have hW := hT.2.2.1.1 (orb w)
  have hW' := hT'.2.2.1.1 (orb w)
  have ok := hOK E ψ hU (orb w)
  obtain ⟨a, b, hG⟩ := h24 E n (orb w) (ψ.at (orb w)) hn ok 𝔉 (𝒲 (orb w)) θ hθ hW hE Λ hJ
  have h1 := hc.2 (orb w) 𝔉 Λ a b a' b' hJ hG hG'
  have hne : cP (atO w).1 ≠ (atO w).1 := fun h => σ0.sp w hw (by
    have : cP w = w := h
    rwa [this])
  have h2 := hTw E n (orb w) (ψ.at (orb w)) hn ok 𝔉 (𝒲 (orb w)) (atO w) (σ0.τ0 w) (z w) (z' w) (𝒲' (orb w)) Λ a b a' b'
    hne (σ0.sc w hw) hW hW' (hT.2.2.2.2 w hw) (hT'.2.2.2.2 w hw) hJ hG hG'
  have tw := hL.tw σ 𝒲 z σ' 𝒲' z' hT hT' w hw 𝔉
  have key := shift_key q1 (fun j : FamilyBlockIndex 𝔉 => (((if j.1 = atO w then (1 : ℤ) else -1 : ℤ)) : ℂ) * (z w - z' w)) (c (orb w))
    la' lb' hG.2.1 (ne_zero_of_nonzeroOnDiagonalLines hG.2.2.1) lN lD (a := a) (fun x => by
      have := h1 x
      rw [(tw x).1, (tw x).2] at this
      rw [hsh]; exact this) (fun x => by rw [hsh]; exact h2 x)
  have := hk (z w - z' w) (c (orb w)) key
  rw [this, ← qv_placeOver_eq_qE (atO w)]
  rfl
theorem constantsFromUnramifiedTwist_of_TNV (hNV : NonvanishingStatement) : ConstantsFromUnramifiedTwist := by
  intro E _ _ _ n κ ψ m σ0 ℒ hn hU hL hOK hFl h24 hTw σ' 𝒲' z' hT'
  have key := fun w (hw : w ∈ σ0.S1) => exists_int_const_eq_qv_cpow hNV hn hU hL hOK h24 hTw hT' hw
  choose! k hk using key
  refine ⟨k, fun σ 𝒲 z hT c hc => ?_⟩
  rw [monomialTwistFactor, monomialTwistFactor, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have c0 : (qv w : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ _
  rw [hk w hw σ 𝒲 z hT c hc, ← Complex.cpow_neg, ← Complex.cpow_add _ _ c0]
  congr 1
  ring
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
open scoped Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem fix_flat (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ false) {y : ZZ 𝔉} {U : FnL n v} (hU : U ∈ WhittakerModelOverPlaces 𝔉 ψ false y)
    (hK : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k U = U) :
    ∃ F ∈ flatWhittakerFamilies 𝔉 Λ false, (∀ z, ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (F z) = F z) ∧ F y = U := by
  obtain ⟨F, hFm, hFy⟩ := hF.surj y U hU
  obtain ⟨ι, i1, i2, t, ht, h⟩ := Sec.avg_fam hF (SemilocalIntegralGL (Fin n) v) le_rfl (fun _ : Fin 1 => F) fun _ => hFm
  have h1 := h 0
  refine ⟨(Fintype.card ι : ℂ)⁻¹ • ∑ i, Sec.rtF (t i) F,
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => hF.compact_stable _ hFm _ (ht i)), fun z k hk => ?_, ?_⟩
  · have e := congrFun (h1 k hk) z
    simp only [Pi.smul_apply, rightTranslate_smul]
    exact congrArg _ e
  · simp only [Pi.smul_apply, Finset.sum_apply, Sec.rtF, hFy, hK _ (ht _), Finset.sum_const, Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]
def restrictToPlaceFactor (w : Ov v) : FnL n v →ₗ[ℂ] Fl.LocalGLFunctions n w where
  toFun U := fun x => U (Fl.ins w x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem tensor_apply_single_place (W : ∀ w : Ov v, Fl.LocalGLFunctions n w) (w : Ov v) (x) :
    tensorOverPlaces W (Fl.ins w x) = W w x * ∏ u ∈ Finset.univ.erase w, W u 1 := by
  classical
  rw [Fl.tensorOverPlaces_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ w), Fl.placeComponent_placeInsertion_self]
  congr 1
  exact Finset.prod_congr rfl fun u hu => by rw [Fl.placeComponent_placeInsertion_of_ne (Finset.ne_of_mem_erase hu)]
theorem restrict_mem_of_mem_placeTensorSpan {P : ∀ w : Ov v, Submodule ℂ (Fl.LocalGLFunctions n w)} {U : FnL n v} (hU : U ∈ PlaceTensorSpan P) (w : Ov v) :
    (fun x => U (Fl.ins w x)) ∈ P w := by
  have : PlaceTensorSpan P ≤ (P w).comap (restrictToPlaceFactor w) := Submodule.span_le.2 (by
    rintro _ ⟨X, hX, rfl⟩
    have e : restrictToPlaceFactor w (tensorOverPlaces X) = (∏ u ∈ Finset.univ.erase w, X u 1) • X w := funext fun x => by
      show tensorOverPlaces X (Fl.ins w x) = _
      rw [tensor_apply_single_place, Pi.smul_apply, smul_eq_mul, mul_comm]
    show restrictToPlaceFactor w (tensorOverPlaces X) ∈ P w
    rw [e]; exact Submodule.smul_mem _ _ (hX w))
  exact this hU
theorem sph_pack {y : ZZ 𝔉} {W' : ∀ w : Ov v, Fl.LocalGLFunctions n w} (one : ∀ w, W' w 1 = 1)
    (kf : ∀ w : Ov v, ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), rt k (W' w) = W' w) (hm : tensorOverPlaces W' ∈ WhittakerModelOverPlaces 𝔉 ψ false y)
    (hfix : ∀ U ∈ WhittakerModelOverPlaces 𝔉 ψ false y, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k U = U) → ∃ c : ℂ, U = c • tensorOverPlaces W') (w : Ov v) :
    IsNormalizedSphericalGL (W' w) ∧ W' w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w) ∧
      ∀ W ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w), IsNormalizedSphericalGL W → W = W' w := by
  classical
  have e1 : ∀ (X : ∀ w : Ov v, Fl.LocalGLFunctions n w) (w : Ov v), (∀ u, u ≠ w → X u 1 = 1) → ∀ x, tensorOverPlaces X (Fl.ins w x) = X w x :=
    fun X w h x => by
      rw [tensor_apply_single_place, Finset.prod_eq_one fun u hu => h u (Finset.ne_of_mem_erase hu), mul_one]
  have m : ∀ w, W' w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w) := fun w => by
    have := restrict_mem_of_mem_placeTensorSpan hm w
    convert this using 1
    funext x; exact (e1 W' w (fun u _ => one u) x).symm
  refine ⟨⟨one w, kf w⟩, m w, fun W hW hs => ?_⟩
  have hU : tensorOverPlaces (Function.update W' w W) ∈ WhittakerModelOverPlaces 𝔉 ψ false y := Fl.tensorOverPlaces_mem (P := fun w => (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) fun u => by
    by_cases h : u = w
    · subst h; simpa using hW
    · simpa [Function.update_of_ne h] using m u
  obtain ⟨c, hc⟩ := hfix _ hU fun k hk => by
    rw [Fl.rt_tensorOverPlaces₃]; congr 1; funext u
    by_cases h : u = w
    · subst h; simpa using hs.2 _ (mem_semilocalIntegralGL_iff.1 hk u)
    · simpa [Function.update_of_ne h] using kf u _ (mem_semilocalIntegralGL_iff.1 hk u)
  have o1 : ∀ u, Function.update W' w W u 1 = 1 := fun u => by
    by_cases h : u = w
    · subst h; simpa using hs.1
    · simpa [Function.update_of_ne h] using one u
  have c1 : c = 1 := by
    have := congrFun hc 1
    simp only [Pi.smul_apply, smul_eq_mul, Fl.tensorOverPlaces_one, o1, one, Finset.prod_const_one, mul_one] at this
    exact this.symm
  subst c1
  funext x
  have := congrFun hc (Fl.ins w x)
  rw [one_smul, e1 _ w (fun u _ => o1 u), e1 W' w (fun u _ => one u)] at this
  simpa using this
theorem one_sub_ne {x : ℂ} (h : ‖x‖ < 1) : 1 - x ≠ 0 := fun e => by
  have : x = 1 := (sub_eq_zero.1 e).symm
  rw [this] at h; simp at h
theorem iAs_ne {y : Ov v → Fin n → ℂ} (h : ∀ w i, ‖y w i‖ < residueCardAbove v ^ (1 / 2 : ℝ)) : invAsaiLValueAtOne y ≠ 0 := by
  have q := q1 v
  have q0 : 0 < residueCardAbove v := by linarith
  set r := residueCardAbove v ^ (1 / 2 : ℝ) with hr
  have r0 : 0 < r := Real.rpow_pos_of_pos q0 _
  have rr : r * r = residueCardAbove v := by rw [hr, ← Real.rpow_add q0]; norm_num
  have two : ∀ w i w' j, ‖y w i * y w' j / residueCardAbove v‖ < 1 := fun w i w' j => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg q0.le, div_lt_one q0, ← rr]
    exact mul_lt_mul'' (h _ _) (h _ _) (norm_nonneg _) (norm_nonneg _)
  have one : ∀ w i, ‖y w i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)‖ < 1 := fun w i => by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos q0]
    have : ((-1 / 2 : ℂ)).re = -(1 / 2) := by norm_num
    rw [this, Real.rpow_neg q0.le, ← hr, ← div_eq_mul_inv, div_lt_one r0]
    exact h _ _
  unfold invAsaiLValueAtOne
  split_ifs with hs
  · exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne (two _ _ _ _)
  · exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => one_sub_ne (one _ _))
      (Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => one_sub_ne (two _ _ _ _))
theorem nz_tube {χ : ZZ 𝔉} (hn : ∀ j, ‖χ j‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ) {z : ZZ 𝔉} (hz : z ∈ shiftedOrthantTubeDomain _ θ) :
    invAsaiLValueAtOne (yV 𝔉 χ z) ≠ 0 := iAs_ne fun w i => by
  rw [SphericalSections.norm_familySatakeParameter hn]
  have := hz ⟨w, (𝔉 w).β.blk i⟩
  exact Real.rpow_lt_rpow_of_exponent_lt (q1 v) (by linarith)
theorem invAsaiLValueAtOne_ne_zero_of_mem_neg_tube {χ : ZZ 𝔉} (hn : ∀ j, ‖χ j‖ = 1) {θ : ℝ} (h0 : 0 ≤ θ) {z : ZZ 𝔉} (hz : z ∈ -shiftedOrthantTubeDomain _ θ) :
    invAsaiLValueAtOne (yD (yV 𝔉 χ z)) ≠ 0 := iAs_ne fun w i => by
  have q0 : 0 < residueCardAbove v := by linarith [q1 v]
  simp only [yD]
  rw [norm_inv, SphericalSections.norm_familySatakeParameter hn, ← Real.rpow_neg q0.le]
  have : -1 / 2 + θ < (-(z ⟨cO w, (𝔉 (cO w)).β.blk i⟩)).re := hz _
  rw [Complex.neg_re] at this
  exact Real.rpow_lt_rpow_of_exponent_lt (q1 v) (by linarith)
structure UnramifiedFamilyData (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (χ : ZZ 𝔉) (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ)
    (f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) : Prop where
  c1 : ∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (W z)
  c2 : ∀ z, IsTensorCasselmanShalika ψ (yD (yV 𝔉 χ z)) (dualWhittakerFunction₂ (W z))
  dd : ∀ z, dualWhittakerFunction₂ (dualWhittakerFunction₂ (W z)) = W z
  l1 : Laurent (residueCardAbove v) lam
  l0 : lam ≠ 0
  sf : ∀ z, IsSph (W z) (f z)
  sf' : ∀ z, IsSph (dualWhittakerFunction₂ (W z)) (f' z)
  ff : FlatSec 𝔉 Λ false fun z => lam z • f z
  ff' : FlatSec 𝔉 Λ true fun z => lam z • f' z
  ln : ∀ z (s : ℂ), lam (fun j => z j + s) = lam z
theorem exD (hI : IwasawaProperties n v) (hC : CasselmanShalikaFamilies ψ 𝔉) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ)
    {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ) (hn : ∀ j, ‖χ j‖ = 1) {y : ZZ 𝔉} (ha : ∀ w, Antitone fun i => (zc y w i).re) :
    ∃ (W : ZZ 𝔉 → FnL n v) (lam : ZZ 𝔉 → ℂ) (f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), UnramifiedFamilyData ψ 𝔉 Λ χ W lam f f' ∧ lam y ≠ 0 ∧
      W y ∈ WhittakerModelOverPlaces 𝔉 ψ false y ∧ Submodule.span ℂ (Set.range fun a => rt a (W y)) = WhittakerModelOverPlaces 𝔉 ψ false y ∧
      ∀ U ∈ WhittakerModelOverPlaces 𝔉 ψ false y, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k U = U) → ∃ c : ℂ, U = c • W y := by
  obtain ⟨W, lam, h1, -, -, l1, l0, hfl, hfix, hanti⟩ := ((hC ho).2 hu).2 χ Λ hχ hJ
  have s1 := fun z => (hC ho).1 _ _ (SphericalSections.y_ne hn z) (h1 z)
  have s2 := fun z => (hC ho).1 _ _ (SphericalSections.yD_ne_zero (SphericalSections.y_ne hn z)) (s1 z).2.2.2.1
  choose f hf using fun z => ((hA false).2.sph (W z) (s1 z).2.2.1).exists
  choose f' hf' using fun z => ((hA true).2.sph (dualWhittakerFunction₂ (W z)) (s2 z).2.2.1).exists
  have hF := (hA false).1
  have fx : ∀ U ∈ WhittakerModelOverPlaces 𝔉 ψ false y, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k U = U) → ∃ c : ℂ, U = (c * lam y) • W y := fun U hU hK => by
    obtain ⟨F, hFm, hFK, rfl⟩ := fix_flat hF hU hK
    obtain ⟨c, rfl⟩ := hfix F hFm hFK
    exact ⟨c, rfl⟩
  obtain ⟨hm, hsp⟩ := hanti y ha
  have ly : lam y ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := fx (W y) hm (s1 y).2.2.1
    have := congrFun hc 1
    simp [e, (s1 y).1] at this
  refine ⟨W, lam, f, f', ⟨h1, fun z => (s1 z).2.2.2.1, fun z => (s1 z).2.2.2.2.1, l1, l0, hf, hf',
    SphericalSections.sph_flat hI hf hfl, SphericalSections.sph_flat hI hf' ((hA false).1.dual _ hfl), fun z s => ?_⟩, ly, hm, hsp,
    fun U hU hK => ?_⟩
  · have := hF.line _ hfl z s 1
    simpa [(s1 _).1, absDet_one₄] using this
  · obtain ⟨c, hc⟩ := fx U hU hK
    exact ⟨_, hc⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem transQ (Q : Submodule ℂ (LocalOddUnitary n v → ℂ) → Prop) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {rA : ιA → ZZ 𝔉 → ℂ} {fl : ιA → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    {rB : ιB → ZZ 𝔉 → ℂ} {fr : ιB → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hA' : ∀ l, Laurent (residueCardAbove v) (rA l) ∧ FlatSec 𝔉 Λ false (fl l))
    (hB' : ∀ l, Laurent (residueCardAbove v) (rB l) ∧ FlatSec 𝔉 Λ true (fr l)) {KN KD : ZZ 𝔉 → ℂ} {ℓA ℓB : ℂ → ℂ}
    (hFE : ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → Q 𝒲 → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R)
    {P : ℂ → ℂ} {ξ : FnL n v} (hv : ∀ s : ℂ, b0 + 1 < s.re → holomorphicSectionCombination 𝔉 false y rA fl s 1 = P s • ξ) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (P s * (abA a : ℂ) ^ s) • rt a ξ) ∧
      (∀ s x, fB s x ≠ 0 → holomorphicSectionCombination 𝔉 true y rB fr s (x * mH a) ≠ 0) ∧
      ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → Q 𝒲 → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R := by
  set κ : ℂ := (abA a : ℂ) ^ (-((n : ℂ) / 2))
  set x := mH a
  obtain ⟨mA, rA', fA', hA'', eA⟩ := exists_rt_cmb_eq_cmb hI (hA false).2 (fun l => (hA' l).1) (fun l => (hA' l).2) x
  obtain ⟨mB, rB', fB', hB'', eB⟩ := exists_rt_cmb_eq_cmb hI (hA true).2 (fun l => (hB' l).1) (fun l => (hB' l).2) x
  have hlA := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rA' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy
    (fun l => (Laurent.const κ).mul (hA'' l).1) fun l => (hA'' l).2
  have hlB := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rB' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy
    (fun l => (Laurent.const κ).mul (hB'' l).1) fun l => (hB'' l).2
  have fA_eq : ∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s = κ • rt x (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s => by
    rw [eA, smul_cmb]
  have fB_eq : ∀ s, holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s = κ • rt x (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s => by
    rw [eB, smul_cmb]
  refine ⟨_, _, hlA, hlB, fun s hs => ?_, fun s x' hx => ?_, ?_⟩
  · have hsec := (holomorphicSectionCombination_isHolomorphic (r := rA) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun l => (hA' l).1)
      fun l => (hA' l).2).1 s (by simpa [boolSignInt] using hs)
    have := hsec.2.1 a 0 1
    rw [siegelUnipotent_semilocal_zero, mul_one, mul_one, hv s hs] at this
    rw [fA_eq, Pi.smul_apply, rightTranslate_apply₂, one_mul, this, smul_smul, rightTranslate_smul, smul_smul, intCast_boolSignInt]
    congr 1
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    rw [show κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2) * P s = P s * (κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2)) by ring, ht_half]
  · rw [fB_eq] at hx
    intro h; apply hx; simp [rightTranslate_apply₂, h]
  · rintro 𝒲 ℓ c hF hQ W hW
    obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ := id hF
    set W' := rt (emb x)⁻¹ W
    have hW' : W' ∈ 𝒲 := hWM.1.1 _ W hW
    have e' : rt (emb x) W' = W := by simp [W']
    obtain ⟨R, lR, h1, h2⟩ := hFE 𝒲 ℓ c hF hQ W' hW'
    have sm := hWM.1.2.2.1 W' hW'
    have wh := hWM.2.1 W' hW'
    refine ⟨fun s => κ * R s, laurent1_const_mul κ lR, fun s hs => ?_, fun s hs => ?_⟩
    · have hn : ∀ l, zetaIntegrandNorm W' (fl l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hWM hE Λ hJ hA false W' hW' (fl l) (hA' l).2).1 _ fun j => (tube_of_pos hθ hy hs j).2
      rw [fA_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA false).1 (hA false).2 sm wh (fun l => (hA' l).2) s hn]
      show _ = κ * R s
      rw [← h1 s hs]; ring
    · have hn : ∀ l, zetaIntegrandNorm W' (fr l fun j => y j + s) < ⊤ := fun l => by
        refine (h22 θ hθ0 hWM hE Λ hJ hA true W' hW' (fr l) (hB' l).2).1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [sgn] using this
      rw [fB_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA true).1 (hA true).2 sm wh (fun l => (hB' l).2) s hn]
      have := h2 s hs
      linear_combination κ * this

variable {χ : ZZ 𝔉} {W : ZZ 𝔉 → FnL n v} {lam : ZZ 𝔉 → ℂ} {f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {mn md : ZZ 𝔉 → ℂ}
theorem isIntertwiningExpansion_spherical_dual (S : UnramifiedFamilyData ψ 𝔉 Λ χ W lam f f') (hM : IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md) :
    IsIntertwiningExpansion₂ 𝔉 Λ true (fun z => lam z • f' z) md (fun _ : Fin 1 => mn) (fun _ z => lam z • f z) := by
  refine ⟨hM.2.1, hM.2.2.2.1, fun _ => ⟨hM.1, S.ff⟩, fun B => ?_⟩
  obtain ⟨X, hX⟩ := hM.2.2.2.2 B
  refine ⟨X, fun z₀ hB s hs x a => ?_⟩
  have h := hX z₀ hB s hs (dualWhittakerFunction₂ (W fun j => z₀ j + s)) (f' fun j => z₀ j + s) (f fun j => z₀ j + s)
    (by simpa [yS] using S.c2 _) (S.sf' _) (by rw [S.dd]; exact S.sf _) x a
  refine ⟨h.1.const_mul (lam fun j => z₀ j + s), ?_⟩
  rw [SphericalSections.Mint_smul_eq_mul, Fin.sum_univ_one]
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination (lam fun j => z₀ j + s) * h.2
theorem functionalEquation_spherical (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hn : ∀ j, ‖χ j‖ = 1)
    (S : UnramifiedFamilyData ψ 𝔉 Λ χ W lam f f') (hM : IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md) {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
    (hF : FunctionalEquationHypothesis ψ 𝔉 Λ (fun z => mn z * invAsaiLValueAtOne (yV 𝔉 χ z)) (fun z => md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) 𝒲 ℓ c)
    (h22c : ZetaIntegralSphericalSection ψ 𝔉 𝒲) {U : LocalOddUnitary n v → ℂ} (hU : U ∈ 𝒲) :
    ∃ G, Laurent (residueCardAbove v) G ∧
      (∀ z : ZZ 𝔉, (∀ i, 1 / 2 < (z i).re) → (invAsaiLValueAtOne (yV 𝔉 χ z))⁻¹ * EvenUnitaryZetaIntegral U (f z) * iL 𝔉 ℓ (fun j => z j + 1 / 2) = G z) ∧
      ∀ z : ZZ 𝔉, (∀ i, (z i).re < -1 / 2) → (invAsaiLValueAtOne (yD (yV 𝔉 χ z)))⁻¹ * EvenUnitaryZetaIntegral U (f' z) * gD 𝔉 ℓ z =
        c⁻¹ * eps 𝔉 ℓ (fun j => z j + 1 / 2) * G z := by
  obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, hc, heps, a, b, hG, hR⟩ := hF
  obtain ⟨la, lb, nzb, η, hη, HG⟩ := hG
  have q := q1 v
  have c1 := h22c θ hθ0 ho hWM hE hu χ hn false W f (fun z => ⟨by simpa [yS] using S.c1 z, S.sf z⟩) U hU
  have c2 := h22c θ hθ0 ho hWM hE hu χ hn true (fun z => dualWhittakerFunction₂ (W z)) f'
    (fun z => ⟨by simpa [yS] using S.c2 z, S.sf' z⟩) U hU
  have cA : ContinuousOn (fun z => EvenUnitaryZetaIntegral U (f z)) (shiftedOrthantTubeDomain _ θ) := by simpa [sgn] using c1.2
  have cB : ContinuousOn (fun z => EvenUnitaryZetaIntegral U (f' z)) (-shiftedOrthantTubeDomain _ θ) := by
    have := c2.2.comp (s := -shiftedOrthantTubeDomain _ θ) continuous_neg.continuousOn (fun z hz => hz)
    simpa [sgn, Function.comp_def] using this
  have r1 : RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral U (lam z • f z) := by
    simpa [sgn] using zetaIntegral_rational_continuous_on_tube hθ0 h22 hWM hE hJ hA hU S.ff
  have r2 : RC (residueCardAbove v) (-shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral U (lam z • f' z) := by
    simpa [sgn] using RC.neg q (zetaIntegral_rational_continuous_on_tube hθ0 h22 hWM hE hJ hA hU S.ff')
  have rA := RC.div q S.l1 S.l0 cA r1 fun z _ => (evenUnitaryZetaIntegral_smul U (lam z) (f z)).symm
  have rB := RC.div q S.l1 S.l0 cB r2 fun z _ => (evenUnitaryZetaIntegral_smul U (lam z) (f' z)).symm
  have liN : Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (yV 𝔉 χ z) := SphericalSections.laurent_iAs (SphericalSections.lyV χ)
  have liD : Laurent (residueCardAbove v) fun z => invAsaiLValueAtOne (yD (yV 𝔉 χ z)) := SphericalSections.laurent_iAs (SphericalSections.lyD χ hn)
  have m0 : (0 : ZZ 𝔉) ∈ shiftedOrthantTubeDomain _ θ := fun i => by simp; linarith
  have m0' : (0 : ZZ 𝔉) ∈ -shiftedOrthantTubeDomain _ θ := fun i => by simp; linarith
  have nN : (fun z => invAsaiLValueAtOne (yV 𝔉 χ z)) ≠ 0 := fun h => nz_tube hn hθ0 m0 (congrFun h 0)
  have nD : (fun z => invAsaiLValueAtOne (yD (yV 𝔉 χ z))) ≠ 0 := fun h => invAsaiLValueAtOne_ne_zero_of_mem_neg_tube hn hθ0 m0' (congrFun h 0)
  have iA := (RC.inv (U := shiftedOrthantTubeDomain _ θ) q liN nN fun z hz => nz_tube hn hθ0 hz).mul rA
  have iB := (RC.inv (U := -shiftedOrthantTubeDomain _ θ) q liD nD fun z hz => invAsaiLValueAtOne_ne_zero_of_mem_neg_tube hn hθ0 hz).mul rB
  set η' := min η (1 / 2 - θ) with hη'
  have p' : 0 < η' := lt_min hη (by linarith)
  have sub : strip (FamilyBlockIndex 𝔉) η' ⊆ shiftedOrthantTubeDomain _ θ ∩ -shiftedOrthantTubeDomain _ θ := by
    rw [← strip_eq]; exact strip_mono (min_le_right _ _)
  have rel : ∀ z ∈ strip (FamilyBlockIndex 𝔉) η', b z * (mn z * EvenUnitaryZetaIntegral U (f z)) = a z * (md z * EvenUnitaryZetaIntegral U (f' z)) :=
    cancel q S.l1 S.l0 (strip_open η')
      ((lb.cont q).continuousOn.mul ((hM.1.cont q).continuousOn.mul (cA.mono fun z hz => (sub hz).1)))
      ((la.cont q).continuousOn.mul ((hM.2.1.cont q).continuousOn.mul (cB.mono fun z hz => (sub hz).2)))
      fun z hz => by
        have := HG U hU _ md 1 (fun _ => mn) (fun _ z => lam z • f z) S.ff' (isIntertwiningExpansion_spherical_dual S hM) z
          (fun j => (hz j).trans_le (min_le_left _ _))
        rw [Fin.sum_univ_one, evenUnitaryZetaIntegral_smul, evenUnitaryZetaIntegral_smul] at this
        linear_combination this
  obtain ⟨G, lG, hp, hm⟩ := functionalEquation_of_strip_relation (ZA := fun z => (invAsaiLValueAtOne (yV 𝔉 χ z))⁻¹ * EvenUnitaryZetaIntegral U (f z))
    (ZB := fun z => (invAsaiLValueAtOne (yD (yV 𝔉 χ z)))⁻¹ * EvenUnitaryZetaIntegral U (f' z)) (a := fun z => a z * (md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))))
    (b := fun z => b z * (mn z * invAsaiLValueAtOne (yV 𝔉 χ z))) (KN := fun _ => 1) (KD := fun _ => 1) (D := fun _ => 1) (u := fun _ => 1)
    (iL := fun z => iL 𝔉 ℓ fun j => z j + 1 / 2) (gD := gD 𝔉 ℓ) (eps := fun z => eps 𝔉 ℓ fun j => z j + 1 / 2)
    q hθ p' hc iA iB (la.mul (hM.2.1.mul liD)) (lb.mul (hM.1.mul liN)) (Laurent.const 1) (Laurent.const 1)
    (Laurent.const 1) (Laurent.const 1) (liL 𝔉 ℓ) (lgD 𝔉 ℓ) (laurent_epsilon_shift 𝔉 ℓ)
    (lne q lb (hM.1.mul liN) (ne_zero_of_nonzeroOnDiagonalLines nzb) (lne q hM.1 liN hM.2.2.1 nN)) (fun z => heps _)
    (fun z hz => by
      have h1 := nz_tube hn hθ0 (sub hz).1
      have h2 := invAsaiLValueAtOne_ne_zero_of_mem_neg_tube hn hθ0 (sub hz).2
      have := rel z hz
      field_simp
      linear_combination this)
    (fun z => by
      have := hR z
      simp only [gN] at this
      linear_combination this)
  exact ⟨G, lG, fun z hz => by simpa using hp z hz, fun z hz => by simpa using hm z hz⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉} {χ : ZZ 𝔉} {W : ZZ 𝔉 → FnL n v} {lam : ZZ 𝔉 → ℂ} {f f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {mn md : ZZ 𝔉 → ℂ}
  {y : ZZ 𝔉} {b0 : ℝ}
theorem cmb_inv_smul_apply_one (hI : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) {g : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf : FlatSec 𝔉 Λ du fun z => lam z • g z) (ln : ∀ z (s : ℂ), lam (fun j => z j + s) = lam z) (h0 : lam y ≠ 0)
    (s : ℂ) (h : LocalEvenUnitary n v) : holomorphicSectionCombination 𝔉 du y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) (fun _ z => lam z • g z) s h 1 =
      g (fun j => y j + s) h 1 := by
  rw [cmb_apply_one_eq_sum hI hS fun _ => hf, Fin.sum_univ_one]
  simp [ln, h0]
theorem sectionCombination_normalized_of_mem_maximalCompact (hI : IwasawaProperties n v) {du} {g : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (h0 : lam y ≠ 0) (s : ℂ) {k : LocalEvenUnitary n v}
    (hk : k ∈ EvenUnitaryIntegralPoints n v) : holomorphicSectionCombination 𝔉 du y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) (fun _ z => lam z • g z) s k = g y k := by
  rw [sectionCombination_of_mem_maximalCompact hI hk, Fin.sum_univ_one, Pi.smul_apply, smul_smul, inv_mul_cancel₀ h0, one_smul]
theorem zetaIdentity_spherical (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hn : ∀ j, ‖χ j‖ = 1)
    (S : UnramifiedFamilyData ψ 𝔉 Λ χ W lam f f') (hM : IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md) (h0 : lam y ≠ 0) (hy : ∀ j, |(y j).re| ≤ b0)
    {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {ℓ : LTv n v} {c : ℂ}
    (hF : FunctionalEquationHypothesis ψ 𝔉 Λ (fun z => mn z * invAsaiLValueAtOne (yV 𝔉 χ z)) (fun z => md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) 𝒲 ℓ c)
    (h22c : ZetaIntegralSphericalSection ψ 𝔉 𝒲) {U : LocalOddUnitary n v → ℂ} (hU : U ∈ 𝒲) : ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ (fun s => (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹) (fun s => (invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹)
        (holomorphicSectionCombination 𝔉 false y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) fun _ z => lam z • f z)
        (holomorphicSectionCombination 𝔉 true y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) fun _ z => lam z • f' z) U R := by
  obtain ⟨G, lG, hp, hm⟩ := functionalEquation_spherical hJ hA ho hu hn S hM hF h22c hU
  refine ⟨fun s => G fun j => y j + s, LF.line (q1 v) lG y, fun s hs => ?_, fun s hs => ?_⟩
  · have e : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
    rw [evenUnitaryZetaIntegral_congr (cmb_inv_smul_apply_one hI (hA false).2 S.ff S.ln h0 s), e]
    exact hp _ fun i => (tube_of_pos (θ := 0) (by norm_num) hy hs i).1
  · have e1 : (fun j => 1 / 2 - s - y j) = fun j => 1 / 2 - (fun j => y j + s) j := by funext j; ring
    have e2 : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
    rw [evenUnitaryZetaIntegral_congr (cmb_inv_smul_apply_one hI (hA true).2 S.ff' S.ln h0 s), e1, e2]
    exact hm _ fun i => (tube_of_neg (θ := 0) (by norm_num) hy hs i).1
theorem r_one (h23 : UnramifiedZetaComputation n ψ) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hn : ∀ j, ‖χ j‖ = 1)
    (S : UnramifiedFamilyData ψ 𝔉 Λ χ W lam f f') (hy : ∀ j, |(y j).re| ≤ b0) {ℓ : LTv n v} {t} {U : LocalOddUnitary n v → ℂ} {R : ℂ → ℂ}
    (lR : IsLaurentPolynomialInPower (residueCardAbove v) R) (hs : IsNormalizedSphericalOddUnitary U) (hw : IsUnitaryWhittakerFunction ψ U) (hc : UnitaryCasselmanShalikaFormula t U) (hL : IsUnramifiedLocalFactor ℓ t)
    (ht : ∀ w i, ‖t w i‖ ≤ residueCardAbove v ^ (1 / 2 : ℝ))
    (h : ∀ s : ℂ, b0 + 1 < s.re → (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹ * EvenUnitaryZetaIntegral U (f fun j => y j + s) *
      iL 𝔉 ℓ (fun j => s + 1 / 2 + y j) = R s) : R = 1 := by
  have q := q1 v
  have q0 : 0 < residueCardAbove v := by linarith
  refine LF.eq_of_half (LF.l1_ent q lR).1 (differentiable_const 1) 1 (b0 + 1) one_ne_zero fun s hs' => ?_
  rw [one_mul] at hs'
  have zr : ∀ j, 1 < ((fun j => y j + s) j).re := fun j => by
    have := (abs_le.1 (hy j)).1
    simp only [Complex.add_re]; linarith
  have lt1 : ∀ j, residueCardAbove v ^ (-((fun j => y j + s) j).re) < 1 := fun j =>
    Real.rpow_lt_one_of_one_lt_of_neg q (by linarith [zr j])
  have Q0 : 0 < residueCardAbove v ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos q0 _
  have e := h23 ho U t (yV 𝔉 χ fun j => y j + s) (W fun j => y j + s) (f fun j => y j + s) hs hw hc (S.c1 _)
    (SphericalSections.y_ne hn _) (S.sf _) fun w a i => by
      rw [norm_mul, SphericalSections.norm_familySatakeParameter hn, qv_placeOver_eq_qE]
      calc _ ≤ residueCardAbove v ^ (1 / 2 : ℝ) * residueCardAbove v ^ (-((fun j => y j + s) ⟨w, (𝔉 w).β.blk i⟩).re) :=
            mul_le_mul_of_nonneg_right (ht w a) (Real.rpow_nonneg q0.le _)
        _ < residueCardAbove v ^ (1 / 2 : ℝ) * 1 := mul_lt_mul_of_pos_left (lt1 _) Q0
        _ = _ := mul_one _
  have H := hL 𝔉 χ hu hχ
  have e1 : eps 𝔉 ℓ (fun j => (fun j => y j + s) j + 1 / 2) = 1 := Finset.prod_eq_one fun j _ => by
    simp [(H j).1, (H j).2.1]
  have g := SphericalSections.gN_eq_Apr hu hL hχ (fun j => y j + s)
  rw [gN, e1, one_mul] at g
  have e2 : (fun j => s + 1 / 2 + y j) = fun j => y j + s + 1 / 2 := by funext j; ring
  have n0 : invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s) ≠ 0 := nz_tube hn (θ := 0) le_rfl fun j => by
    have := zr j
    show -1 / 2 + (0 : ℝ) < ((fun j => y j + s) j).re
    linarith
  have := h s hs'
  rw [e2, g] at this
  have e3 : EvenUnitaryZetaIntegral U (f fun j => y j + s) * SphericalSections.Apr t (yV 𝔉 χ fun j => y j + s) = invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s) := e.2
  rw [← this, mul_assoc, e3, inv_mul_cancel₀ n0]
  rfl
theorem pkGood : GoodPlaceSphericalSections := by
  intro E _ _ _ n v ψ 𝔉 Λ χ mn md b0 y hn1 hok ho hu hχ hn hI hJ hA hC h23 hM hb0 hy hant
  obtain ⟨W, lam, f, f', S, h0, hm, hsp, hfix⟩ := exD hI hC ho hu hA hJ hχ hn hant
  obtain ⟨W', hcs, e⟩ := S.c1 y
  have one : ∀ w, W' w 1 = 1 := fun w => RankinSelbergTheory.cs_one (hcs w)
  have kf : ∀ w : Ov v, ∀ k ∈ IntegralGLSubgroup w.1 (Fin n), rt k (W' w) = W' w := fun w k hk => RankinSelbergTheory.isCasselmanShalika_rightTranslate (hcs w) hk
  have q0 : 0 < residueCardAbove v := by linarith [q1 v]
  have bd : ∀ w i, ‖yV 𝔉 χ y w i‖ ≤ residueCardAbove v ^ b0 ∧ ‖yV 𝔉 χ y w i‖⁻¹ ≤ residueCardAbove v ^ b0 := fun w i => by
    have h := abs_le.1 (hy ⟨w, (𝔉 w).β.blk i⟩)
    rw [SphericalSections.norm_familySatakeParameter hn, ← Real.rpow_neg q0.le, neg_neg]
    exact ⟨Real.rpow_le_rpow_of_exponent_le (q1 v).le (by linarith),
      Real.rpow_le_rpow_of_exponent_le (q1 v).le h.2⟩
  have s1 := (hC ho).1 _ _ (SphericalSections.y_ne hn y) (S.c1 y)
  have s2 := (hC ho).1 _ _ (SphericalSections.yD_ne_zero (SphericalSections.y_ne hn y)) (S.c2 y)
  have wb1 : SemilocalWhittakerBound b0 1 0 (n * (n - 1)) (W y) := s1.2.2.2.2.2 b0 fun w i => by
    rw [qv_placeOver_eq_qE]; exact bd w i
  have wb2 : SemilocalWhittakerBound b0 1 0 (n * (n - 1)) (dualWhittakerFunction₂ (W y)) := s2.2.2.2.2.2 b0 fun w i => by
    rw [qv_placeOver_eq_qE]
    simp only [yD, norm_inv, inv_inv]
    exact ⟨(bd _ _).2, (bd _ _).1⟩
  refine ⟨W', fun w => sph_pack one kf (e ▸ hm) (fun U hU hK => e ▸ hfix U hU hK) w, by rw [← e]; exact hsp.ge, fun a => ?_⟩
  have HA : HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 (holomorphicSectionCombination 𝔉 false y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) fun _ z => lam z • f z) :=
    holomorphicSectionCombination_isHolomorphic hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun _ => Laurent.const _) fun _ => S.ff
  have HB : HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) (holomorphicSectionCombination 𝔉 true y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) fun _ z => lam z • f' z) :=
    holomorphicSectionCombination_isHolomorphic hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy (fun _ => Laurent.const _) fun _ => S.ff'
  have v1 : ∀ s : ℂ, holomorphicSectionCombination 𝔉 false y (fun _ : Fin 1 => fun _ => (lam y)⁻¹) (fun _ z => lam z • f z) s 1 = tensorOverPlaces W' := fun s => by
    rw [sectionCombination_normalized_of_mem_maximalCompact hI h0 s (one_mem _), (S.sf y).2 1 (one_mem _), e]
  by_cases h1 : a = 1
  · subst h1
    refine ⟨_, _, HA, HB, fun s _ => ?_, fun _ => ⟨⟨W y, s1.1, s1.2.2.1, wb1, fun s _ k hk => ?_⟩,
      ⟨dualWhittakerFunction₂ (W y), s2.1, s2.2.2.1, wb2, fun s _ k hk => ?_⟩⟩, fun 𝒲 ℓ c hF h22 U hU => ?_⟩
    · rw [v1, absDet_one₄, rightTranslate_one₃]; simp
    · rw [sectionCombination_normalized_of_mem_maximalCompact hI h0 s hk]; exact (S.sf y).2 k hk
    · rw [sectionCombination_normalized_of_mem_maximalCompact hI h0 s hk]; exact (S.sf' y).2 k hk
    · obtain ⟨R, lR, hz⟩ := zetaIdentity_spherical hI hJ hA ho hu hn S hM h0 hy hF h22 hU
      refine ⟨R, lR, hz, fun _ _ hs t hct hl ht => ?_⟩
      refine r_one h23 ho hu hχ hn S hy lR hs (hF.1.2.1 U hU) hct hl ht fun s hs' => ?_
      have := hz.1 s hs'
      rwa [evenUnitaryZetaIntegral_congr (cmb_inv_smul_apply_one hI (hA false).2 S.ff S.ln h0 s)] at this
  · obtain ⟨fA, fB, hA', hB', hv, -, hfe⟩ := transQ (ZetaIntegralSphericalSection ψ 𝔉) hI hJ hA hy (rA := fun _ : Fin 1 => fun _ => (lam y)⁻¹)
      (fl := fun _ z => lam z • f z) (rB := fun _ : Fin 1 => fun _ => (lam y)⁻¹) (fr := fun _ z => lam z • f' z)
      (fun _ => ⟨Laurent.const _, S.ff⟩) (fun _ => ⟨Laurent.const _, S.ff'⟩)
      (fun 𝒲 ℓ c hF h22 U hU => zetaIdentity_spherical hI hJ hA ho hu hn S hM h0 hy hF h22 hU) (P := fun _ => 1) (ξ := tensorOverPlaces W')
      (fun s _ => by rw [v1, one_smul]) a
    refine ⟨fA, fB, hA', hB', fun s hs => by simpa using hv s hs, fun h => absurd h h1, fun 𝒲 ℓ c hF h22 U hU => ?_⟩
    obtain ⟨R, lR, hz⟩ := hfe 𝒲 ℓ c hF h22 U hU
    exact ⟨R, lR, hz, fun h => absurd h h1⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
def IsLocalZetaDatum (ψ : Psi v) (𝔉 : FamilyOverPlaces n v) (Λ : FunctionalsOverPlaces 𝔉) (y : ZZ 𝔉) (b0 : ℝ) (KN KD : ZZ 𝔉 → ℂ) (good sup : Prop)
    (ℓA ℓB p : ℂ → ℂ) (gen : Set (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ))
    (X : (ℂ → LocalEvenUnitary n v → FnL n v) → (ℂ → LocalEvenUnitary n v → FnL n v) → Prop := fun _ _ => True) : Prop :=
  (∀ g ∈ gen, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
  WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ gen, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
  (good → ∃ W0, gen = {W0} ∧ ∀ w, IsNormalizedSphericalGL (W0 w) ∧ ∀ W ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w), IsNormalizedSphericalGL W → W = W0 w) ∧
  ∀ g ∈ gen, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, X fA fB ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
    HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
    (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
    (sup → ∃ R : ℝ, ∀ s x, fB s x ≠ 0 → ∃ a b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ R) ∧
      x = mH a * nH b * wH n _ * nH β) ∧
    (good → a = 1 → SphSec b0 1 fA ∧ SphSec b0 (-1) fB) ∧
    ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ZetaIntegralSphericalSection ψ 𝔉 𝒲 → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R ∧
      (good → a = 1 → c = 1 → IsNormalizedSphericalOddUnitary W → ∀ t, UnitaryCasselmanShalikaFormula t W → IsUnramifiedLocalFactor ℓ t → (∀ w i, ‖t w i‖ ≤ residueCardAbove v ^ (1 / 2 : ℝ)) → R = 1)
theorem IsLocalZetaDatum.mono {y : ZZ 𝔉} {b0 : ℝ} {KN KD : ZZ 𝔉 → ℂ} {good sup : Prop} {ℓA ℓB p : ℂ → ℂ}
    {gen : Set (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ)} {X X' : (ℂ → LocalEvenUnitary n v → FnL n v) → (ℂ → LocalEvenUnitary n v → FnL n v) → Prop}
    (h : IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD good sup ℓA ℓB p gen X) (hX : ∀ fA fB, X fA fB → X' fA fB) :
    IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD good sup ℓA ℓB p gen X' := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun g hg a => ?_⟩
  obtain ⟨fA, fB, h0, hr⟩ := h.2.2.2 g hg a
  exact ⟨fA, fB, hX fA fB h0, hr⟩
theorem loc_bad (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN) (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ gen, ∀ sup, IsLocalZetaDatum ψ 𝔉 Λ y b0 KN KD False sup 1 1 p gen := by
  obtain ⟨p, lp, p0, G, hG, hsp, H⟩ := badPack hI hJ hA hRat hy lN lK nK
  refine ⟨p, lp, p0, ↑G, fun sup => ⟨hG, hsp, fun h => h.elim, fun g hg a => ?_⟩⟩
  obtain ⟨fA, fB, h1, h2, h3, h4, h5⟩ := H g hg a
  exact ⟨fA, fB, trivial, h1, h2, h3, fun _ => h4, fun h => h.elim, fun 𝒲 ℓ c hF _ W hW => by
    obtain ⟨R, lR, hR⟩ := h5 𝒲 ℓ c hF W hW; exact ⟨R, lR, hR, fun h => h.elim⟩⟩
theorem loc_good (n1 : 1 ≤ n) (hok : IsUnramifiedAdditiveDatum ψ) (ho : Odd ψ) (hu : IsUnramifiedFamily 𝔉) {χ : ZZ 𝔉} (hχ : IsSat 𝔉 χ)
    (hn : ∀ j, ‖χ j‖ = 1) (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hC : CasselmanShalikaFamilies ψ 𝔉) (h23 : UnramifiedZetaComputation n ψ)
    {mn md : ZZ 𝔉 → ℂ} (hM : IntertwinerSphericalSectionFormula ψ 𝔉 χ true mn md) {b0 : ℝ} (hb0 : 0 ≤ b0) {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    (hl : ∀ w, Antitone fun i => (zc y w i).re) :
    ∃ gen, IsLocalZetaDatum ψ 𝔉 Λ y b0 (fun z => mn z * invAsaiLValueAtOne (yV 𝔉 χ z)) (fun z => md z * invAsaiLValueAtOne (yD (yV 𝔉 χ z))) True False
      (fun s => (invAsaiLValueAtOne (yV 𝔉 χ fun j => y j + s))⁻¹) (fun s => (invAsaiLValueAtOne (yD (yV 𝔉 χ fun j => y j + s)))⁻¹) 1 gen := by
  obtain ⟨W0, hW0, hsp, H⟩ := pkGood E n v ψ 𝔉 Λ χ mn md b0 y n1 hok ho hu hχ hn hI hJ hA hC h23 hM hb0 hy hl
  refine ⟨{W0}, ?_, ?_, fun _ => ⟨W0, rfl, fun w => ⟨(hW0 w).1, (hW0 w).2.2⟩⟩, ?_⟩
  · rintro g rfl w; exact (hW0 w).2.1
  · refine hsp.trans (Submodule.span_mono ?_)
    rintro _ ⟨a, rfl⟩; exact ⟨W0, rfl, a, rfl⟩
  · rintro g rfl a
    obtain ⟨fA, fB, h1, h2, h3, h4, h5⟩ := H a
    refine ⟨fA, fB, trivial, h1, h2, fun s hs => by rw [h3 s hs, rt_tensorOverPlaces₂, Pi.one_apply, one_mul], fun h => h.elim,
      fun _ => h4, fun 𝒲 ℓ c hF h22c W hW => ?_⟩
    obtain ⟨R, lR, hR, h1⟩ := h5 𝒲 ℓ c hF h22c W hW
    exact ⟨R, lR, hR, fun _ => h1⟩
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
theorem zetaIdentity_smul {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {𝔉 : FamilyOverPlaces n v}
    {ℓ : LTv n v} {y : ZZ 𝔉} {b0 : ℝ} {c : ℂ} {ℓA ℓB : ℂ → ℂ} {fA fB : ℂ → LocalEvenUnitary n v → FnL n v}
    {W : LocalOddUnitary n v → ℂ} {R : ℂ → ℂ} (h : ZId 𝔉 ℓ y b0 c ℓA ℓB fA fB W R) (κ : ℂ) :
    ZId 𝔉 ℓ y b0 (c * κ) ℓA ℓB fA (fun s => κ • fB s) W R :=
  ⟨h.1, fun s hs => by rw [evenUnitaryZetaIntegral_smul]; have := h.2 s hs; linear_combination κ * this⟩
theorem core_gen {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ b0 : ℝ} {ψ : UnramifiedTraceCharacter E}
    {m : BorelRadicalQuotientMeasure E n} {σ0 : Sigma0 ψ n κ} {ℒ : LT E n} (φ : Datum σ0.S n b0) (n1 : 1 ≤ n) (hb0 : 0 ≤ b0)
    (hS : ∀ w ∈ σ0.S, cP w ∈ σ0.S) (T : Finset (RealSubfieldPlacesOutside σ0.S)) (v2 : RealSubfieldPlacesOutside σ0.S) (hv2T : v2 ∈ T)
    (Λ : ∀ v : RealSubfieldPlacesOutside σ0.S, FunctionalsOverPlaces (φ.F v)) (KN KD : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ)
    (χ : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v)) (mn md : ∀ v : RealSubfieldPlacesOutside σ0.S, ZZ (φ.F v) → ℂ)
    (hloc : ∀ v, IsUnramifiedAdditiveDatum (ψ.at v.1) ∧ IwasawaProperties n v.1 ∧ IsJacquetFunctionalOverPlaces (φ.F v) (ψ.at v.1) (Λ v) ∧ FlatFamilyAndSectionProperties (ψ.at v.1) (φ.F v) (Λ v) ∧
      StRat (ψ.at v.1) (φ.F v) ∧ CasselmanShalikaFamilies (ψ.at v.1) (φ.F v) ∧ UnramifiedZetaComputation n (ψ.at v.1))
    (X : ∀ v : RealSubfieldPlacesOutside σ0.S, (ℂ → ℂ) → (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → (ℂ → LocalEvenUnitary n v.1 → FnL n v.1) → Prop)
    (hbadL : ∀ v ∈ T, ∃ p gen, IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧
      IsLocalZetaDatum (ψ.at v.1) (φ.F v) (Λ v) (φ.Z v) b0 (KN v) (KD v) False (v = v2) 1 1 p gen (X v p))
    (hgood : ∀ v ∉ T, Odd (ψ.at v.1) ∧ IsUnramifiedFamily (φ.F v) ∧ IsSat (φ.F v) (χ v) ∧ (∀ j, ‖χ v j‖ = 1) ∧
      IntertwinerSphericalSectionFormula (ψ.at v.1) (φ.F v) (χ v) true (mn v) (md v) ∧
      KN v = (fun z => mn v z * invAsaiLValueAtOne (yV (φ.F v) (χ v) z)) ∧ KD v = (fun z => md v z * invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) z))))
    (c31 : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ) (k : Pl E → ℤ) (κ0 : ℂ) (hκ0 : κ0 ≠ 0)
    (hFE : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ v, FunctionalEquationHypothesis (ψ.at v.1) (φ.F v) (Λ v) (KN v) (KD v) (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v) ∧
      ZetaIntegralSphericalSection (ψ.at v.1) (φ.F v) (𝒲 v.1))
    (hone : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → ∀ᶠ v : RealSubfieldPlacesOutside σ0.S in cofinite, c31 σ v = 1 ∧ IsGoodUnramifiedPlace ℒ ψ σ 𝒲 v.1 ∧
      (∀ W ∈ 𝒲 v.1, ∀ W' ∈ 𝒲 v.1, IsNormalizedSphericalOddUnitary W → IsNormalizedSphericalOddUnitary W' → W = W') ∧
      ∀ t, IsUnramifiedLocalFactor (ℒ.at σ v.1) t → ∀ w i, ‖t w i‖ ≤ residueCardAbove v.1 ^ (1 / 2 : ℝ))
    (hprod : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → (∏ᶠ v, (c31 σ v)⁻¹) * κ0 = monomialTwistFactor σ0 k z) :
    ∃ pk : LocalPack m σ0 φ, pk.T = T ∧ pk.v2 = v2 ∧
      (∀ v ∉ T, pk.ℓA v = fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
      ∀ ξ ∈ pk.𝔛, ∃ d : pk.AdmissibleSectionData ℒ ξ, ∀ v ∈ T, pk.ℓA v = 1 ∧ pk.ℓB v = 1 ∧ ∃ κ : ℂ, κ ≠ 0 ∧
        ∃ fB : ℂ → LocalEvenUnitary n v.1 → FnL n v.1, d.fB v = (fun s => κ • fB s) ∧ X v (pk.p v) (d.fA v) fB ∧
          ∀ σ, pk.c σ v = (c31 σ v)⁻¹ * κ := by
  classical
  have ne2 : ∀ v, v ∉ T → v ≠ v2 := fun v hv e => hv (e ▸ hv2T)
  have L : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ (ℓA ℓB p : ℂ → ℂ) (gen : Set (∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ)),
      IsLocalZetaDatum (ψ.at v.1) (φ.F v) (Λ v) (φ.Z v) b0 (KN v) (KD v) (v ∉ T) (v = v2) ℓA ℓB p gen
        (fun fA fB => v ∈ T → X v p fA fB) ∧ IsLaurentPolynomialInPower (residueCardAbove v.1) p ∧ p ≠ 0 ∧
      (v ∈ T → ℓA = 1 ∧ ℓB = 1) ∧ (v ∉ T → p = 1 ∧ ℓA = (fun s => (invAsaiLValueAtOne (yV (φ.F v) (χ v) fun j => φ.Z v j + s))⁻¹) ∧
        ℓB = fun s => (invAsaiLValueAtOne (yD (yV (φ.F v) (χ v) fun j => φ.Z v j + s)))⁻¹) := by
    intro v
    obtain ⟨ok, hI, hJ, hA, hR, hC, h23⟩ := hloc v
    have hy : ∀ j, |(φ.Z v j).re| ≤ b0 := fun j => φ.bd _ _
    by_cases hv : v ∈ T
    · obtain ⟨p, gen, lp, p0, hL⟩ := hbadL v hv
      refine ⟨1, 1, p, gen, ?_, lp, p0, fun _ => ⟨rfl, rfl⟩, fun h => (h hv).elim⟩
      rw [eq_false (not_not.2 hv)]; exact hL.mono fun _ _ h _ => h
    · obtain ⟨ho, hu, hχ, hn, hM, e1, e2⟩ := hgood v hv
      obtain ⟨gen, hL⟩ := loc_good n1 ok ho hu hχ hn hI hJ hA hC h23 hM hb0 hy fun w => φ.lang _
      refine ⟨_, _, 1, gen, ?_, ⟨Polynomial.C 1, 0, fun s => by simp⟩, one_ne_zero, fun h => (hv h).elim,
        fun _ => ⟨rfl, rfl, rfl⟩⟩
      rw [eq_true hv, eq_false (ne2 v hv), e1, e2]; exact hL.mono fun _ _ _ h => (hv h).elim
  choose ℓA ℓB p gen hL lp p0 hT1 hT2 using L
  have hW : ∀ v : RealSubfieldPlacesOutside σ0.S, ∃ W0 : ∀ w : Ov v.1, GL (Fin n) (Fv E w.1) → ℂ, v ∉ T → gen v = {W0} ∧
      ∀ w, IsNormalizedSphericalGL (W0 w) ∧ ∀ W ∈ φ.P ψ (v.pf w), IsNormalizedSphericalGL W → W = W0 w := fun v => by
    by_cases hv : v ∈ T
    · exact ⟨fun _ _ => 0, fun h => (h hv).elim⟩
    · obtain ⟨W0, e, h⟩ := (hL v).2.2.1 hv
      exact ⟨W0, fun _ => ⟨e, h⟩⟩
  choose W0 hW0 using hW
  obtain ⟨span, pure⟩ := pkSpan E σ0.S n b0 φ ψ T gen W0 hS (fun v g hg w => (hL v).1 g hg w)
    (fun v => (hL v).2.1) fun v hv => ⟨(hW0 v hv).1, (hW0 v hv).2⟩
  obtain ⟨C, hC⟩ := goodPlaceLFactorBounds_holds n
  have hAf : SymFac T b0 1 ℓA := by
    refine ⟨fun v hv => (hT1 v hv).1, fun v => ?_, max C 0, fun v s hs => ?_⟩
    · by_cases hv : v ∈ T
      · rw [(hT1 v hv).1]; exact differentiableOn_const 1
      · obtain ⟨ho, hu, hχ, hn, -⟩ := hgood v hv
        rw [(hT2 v hv).2.1]
        simpa using (hC E v.1 (φ.F v) (χ v) (φ.Z v) b0 hb0 hu hχ hn fun j => φ.bd _ _).1.1
    · by_cases hv : v ∈ T
      · rw [(hT1 v hv).1]; simp only [Pi.one_apply, sub_self, norm_zero, ne_eq, one_ne_zero, not_false_eq_true,
          true_and]
        exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (residueCardAbove_pos₂ v.1).le _)
      · obtain ⟨ho, hu, hχ, hn, -⟩ := hgood v hv
        rw [(hT2 v hv).2.1]
        have := (hC E v.1 (φ.F v) (χ v) (φ.Z v) b0 hb0 hu hχ hn fun j => φ.bd _ _).1.2 s (by simpa using hs)
        exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (residueCardAbove_pos₂ v.1).le _))⟩
  have hBf : SymFac T b0 (-1) ℓB := by
    refine ⟨fun v hv => (hT1 v hv).2, fun v => ?_, max C 0, fun v s hs => ?_⟩
    · by_cases hv : v ∈ T
      · rw [(hT1 v hv).2]; exact differentiableOn_const 1
      · obtain ⟨ho, hu, hχ, hn, -⟩ := hgood v hv
        rw [(hT2 v hv).2.2]
        simpa using (hC E v.1 (φ.F v) (χ v) (φ.Z v) b0 hb0 hu hχ hn fun j => φ.bd _ _).2.1
    · by_cases hv : v ∈ T
      · rw [(hT1 v hv).2]; simp only [Pi.one_apply, sub_self, norm_zero, ne_eq, one_ne_zero, not_false_eq_true,
          true_and]
        exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (residueCardAbove_pos₂ v.1).le _)
      · obtain ⟨ho, hu, hχ, hn, -⟩ := hgood v hv
        rw [(hT2 v hv).2.2]
        have := (hC E v.1 (φ.F v) (χ v) (φ.Z v) b0 hb0 hu hχ hn fun j => φ.bd _ _).2.2 s (by simpa using hs)
        exact ⟨this.1, this.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (residueCardAbove_pos₂ v.1).le _))⟩
  set c : Rep E n → RealSubfieldPlacesOutside σ0.S → ℂ := fun σ v => (c31 σ v)⁻¹ * if v = v2 then κ0 else 1 with hcdef
  have hc : ∀ σ 𝒲 z, InT m σ0 σ 𝒲 z → (∀ᶠ v in cofinite, c σ v = 1) ∧ ∏ᶠ v, c σ v = monomialTwistFactor σ0 k z := by
    intro σ 𝒲 z h
    have h1 : ∀ᶠ v in cofinite, c σ v = 1 := by
      filter_upwards [hone σ 𝒲 z h, ({v2} : Finset (RealSubfieldPlacesOutside σ0.S)).eventually_cofinite_notMem] with v hv hv2
      simp [c, hv.1, show v ≠ v2 by simpa using hv2]
    refine ⟨h1, ?_⟩
    have f1 : (Function.mulSupport fun v => (c31 σ v)⁻¹).Finite := by
      refine (eventually_cofinite.1 (hone σ 𝒲 z h)).subset fun v hv => ?_
      simp only [Function.mem_mulSupport] at hv
      exact fun e => hv (by rw [e.1, inv_one])
    have f2 : (Function.mulSupport fun v : RealSubfieldPlacesOutside σ0.S => if v = v2 then κ0 else 1).Finite :=
      (Set.finite_singleton v2).subset fun v hv => by
        simp only [Function.mem_mulSupport] at hv
        by_contra e; exact hv (if_neg e)
    rw [finprod_mul_distrib f1 f2, finprod_eq_single _ v2 fun v hv => if_neg hv, if_pos rfl, hprod σ 𝒲 z h]
  refine ⟨⟨T, v2, ℓA, ℓB, hAf, hBf, p, fun v => ⟨lp v, p0 v, fun hv => (hT2 v hv).1⟩, c, k, hc, _, pure, span⟩,
    rfl, rfl, fun v hv => (hT2 v hv).2.1, fun ξ hξ => ?_⟩
  obtain ⟨g, a, hg, ha, hξv⟩ := hξ
  have S := fun v => (hL v).2.2.2 (g v) (hg v) (a v)
  choose fA fB hXv h1 h2 h3 h4 h5 h6 using S
  set T' := T ∪ (eventually_cofinite.1 ha).toFinset
  have hT' : ∀ v ∉ T', v ∉ T ∧ a v = 1 := fun v hv => by simpa [T'] using hv
  refine ⟨⟨fA, fun v => if v = v2 then fun s => κ0 • fB v s else fB v, T', fun v => abA (a v),
    Finset.subset_union_left, fun v => absDet_pos₄ _, fun v => ⟨h1 v, ?_⟩, fun v hv => ?_, fun v s hs => ?_, ?_, ?_⟩,
    fun v hv => ⟨(hT1 v hv).1, (hT1 v hv).2, ?_⟩⟩
  · split_ifs
    exacts [hol_smul (h2 v) hκ0, h2 v]
  · obtain ⟨hvT, hva⟩ := hT' v hv
    simp only [if_neg (ne2 v hvT)]
    exact ⟨by rw [hva, absDet_one₄], (hgood v hvT).1, h5 v hvT hva⟩
  · rw [h3 v s hs]
    congr 2
    funext w; exact (hξv v w).symm
  · obtain ⟨R, hR⟩ := h4 v2 rfl
    refine ⟨R, fun s x _ hx => hR s x fun e => hx ?_⟩
    simp [e]
  · intro σ 𝒲 z h
    refine ⟨fun v W hW => ?_, ?_⟩
    · obtain ⟨FE1, FE2⟩ := hFE σ 𝒲 z h v
      obtain ⟨R, lR, hZ, -⟩ := h6 v (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v) FE1 FE2 W hW
      refine ⟨R, lR, ?_⟩
      by_cases hv : v = v2
      · subst hv; simp only [c, if_pos rfl]; exact zetaIdentity_smul hZ κ0
      · simp only [c, if_neg hv, mul_one]; exact hZ
    · filter_upwards [hone σ 𝒲 z h, T'.eventually_cofinite_notMem] with v ⟨hc1, hG, hU, hB⟩ hvT' W hW hsph
      obtain ⟨hvT, hva⟩ := hT' v hvT'
      obtain ⟨-, W', hW', t, hsph', hcs, hlu⟩ := hG
      obtain rfl := hU W hW W' hW' hsph hsph'
      obtain ⟨FE1, FE2⟩ := hFE σ 𝒲 z h v
      obtain ⟨R, lR, hZ, hR1⟩ := h6 v (𝒲 v.1) (ℒ.at σ v.1) (c31 σ v) FE1 FE2 W hW
      have := hR1 hvT hva hc1 hsph t hcs hlu (hB t hlu)
      subst this
      simp only [c, if_neg (ne2 v hvT), hc1, inv_one, mul_one]
      rw [hc1, inv_one] at hZ; exact hZ
  · by_cases hv2 : v = v2
    · subst hv2
      exact ⟨κ0, hκ0, fB v, by simp, hXv v hv, fun σ => by simp [c]⟩
    · refine ⟨1, one_ne_zero, fB v, ?_, hXv v hv, fun σ => by simp [c, hv2]⟩
      funext s; simp [hv2]
end UnitaryLift.Pk
end
end
