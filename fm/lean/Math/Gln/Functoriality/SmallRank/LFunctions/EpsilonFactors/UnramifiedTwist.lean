import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.LocalValuations
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open scoped Classical Matrix WithZeroTopology
open Finset CharactersWithLocalConditions AutomorphyLiftingStatement MeasureTheory WithZero
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.E
variable {x y : Pt}
theorem isEps (h : DeligneEpsilonExistsUnique₂) : IsEps deligneEpsilon := Classical.epsilon_spec h.1
def om (x : Pt) (s : ℂ) : x.Kˣ →* ℂˣ where
  toFun a := Units.mk0 ((x.q : ℂ) ^ (-(F.od a : ℂ) * s)) fun e => q_ne weil x ((Complex.cpow_eq_zero_iff _ _).1 e).1
  map_one' := by ext; simp [F.od]
  map_mul' a b := by
    ext; simp only [F.ord_units_mul₂, Units.val_mk0, Units.val_mul]
    rw [← Complex.cpow_add _ _ (q_ne weil x)]; congr 1; push_cast; ring
theorem coe_normQuasicharacter (s a) : (om x s a : ℂ) = (x.q : ℂ) ^ (-(F.od a : ℂ) * s) := rfl
theorem normQuasicharacter_eq_one_of_valued_eq_one (s) {a : x.Kˣ} (h : Valued.v (a : x.K) = 1) : om x s a = 1 := by
  ext; simp [coe_normQuasicharacter, F.mem_localUnits_iff_ord.1 (F.mem_localUnits_iff_valued.2 h)]
theorem continuous_normQuasicharacter (s) : Continuous (om x s) :=
  continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr (by
    filter_upwards [(F.isOpen_localUnits x.v).mem_nhds (one_mem _)] with a ha
    rw [normQuasicharacter_eq_one_of_valued_eq_one s (F.mem_localUnits_iff_valued.1 ha)]))
theorem character_mul_normQuasicharacter (hR : T.Rec) (χ : x.Kˣ →* ℂˣ) (s) : chQ x (χ * om x s) = chQ x χ * nrm x.k x.P s := by
  funext g
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    have : F.od (weilReciprocityMap x g) = -deg x.k x.P g := F.ord_eq_iff_valued_eq.2 (by rw [hR.val, neg_neg])
    simp [chQ, coe_normQuasicharacter, this, nrm]
  · simp [chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem conductor_mul_normQuasicharacter (χ : x.Kˣ →* ℂˣ) (s) : cond x (χ * om x s) = cond x χ := by
  unfold cond
  congr 1; ext m
  exact forall_congr' fun u => forall_congr' fun h => by simp [normQuasicharacter_eq_one_of_valued_eq_one s h]
theorem tate_mul_normQuasicharacter (χ : x.Kˣ →* ℂˣ) (ψ dx s) : tate x (χ * om x s) ψ dx =
    tate x χ ψ dx * (((x.q : ℝ) ^ (-(cond x χ + nPsi x ψ : ℤ)) : ℝ) : ℂ) ^ s := by
  have hq : ∀ m : ℤ, (((x.q : ℝ) ^ m : ℝ) : ℂ) ^ s = (x.q : ℂ) ^ (m * s) := fun m => by
    rw [← Real.rpow_intCast, ← Complex.ofReal_natCast, ← Complex.ofReal_intCast,
      Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg _)]
  rw [hq]
  unfold tate
  rw [conductor_mul_normQuasicharacter]
  split_ifs with h
  · have : F.od (Classical.epsilon fun π : x.Kˣ => x.Unif π) = 1 := F.ord_eq_iff_valued_eq.2
      (Classical.epsilon_spec (p := fun π : x.Kˣ => x.Unif π)
        ((F.ex_pi x.v).imp fun π h => F.ord_eq_iff_valued_eq.1 h))
    rw [MonoidHom.mul_apply, Units.val_mul, coe_normQuasicharacter, this, h, mul_right_comm _ _ (x.q : ℂ), mul_zpow,
      ← Complex.cpow_int_mul]
    rw [mul_right_comm]; congr 2; push_cast; ring
  · have : BorelSpace x.K := ⟨rfl⟩
    rw [← integral_mul_const]
    refine setIntegral_congr_fun (isClosed_eq (F.cont_val x.v) continuous_const).measurableSet fun z hz => ?_
    have h0 : z ≠ 0 := by rintro rfl; exact exp_ne_zero (hz.symm.trans (map_zero _))
    have : F.od (Units.mk0 z h0) = -(cond x χ + nPsi x ψ : ℤ) := F.ord_eq_iff_valued_eq.2 (by rw [neg_neg]; exact hz)
    simp only [dif_neg h0, MonoidHom.mul_apply, mul_inv, Units.val_mul, Units.val_inv_eq_inv_val, coe_normQuasicharacter, this]
    rw [← Complex.cpow_neg, mul_right_comm]; congr 2; push_cast; ring

variable (hD : DeligneEpsilonExistsUnique₂) (hR : T.Rec) (hP : T.Psi) (hT : T.TrGood) {ψ : AddChar x.K Circle} {dx : Measure x.K}
def Ch (x : Pt) (θ : G → ℂ) : Prop := ∃ n, IsCh x.k x.P n θ
def Sh (x : Pt) (ψ : AddChar x.K Circle) (dx : Measure x.K) (θ : G → ℂ) : Prop := Ch x θ ∧
  ∃ A : ℝ, 0 < A ∧ ∀ s : ℂ, deligneEpsilon x ψ dx (θ * nrm x.k x.P s) = deligneEpsilon x ψ dx θ * (A : ℂ) ^ s
theorem Ch.add {θ θ'} : Ch x θ → Ch x θ' → Ch x (θ + θ') := fun ⟨_, a⟩ ⟨_, b⟩ =>
  ⟨_, ((isWeilCharacter_iff.1 a).add (isWeilCharacter_iff.1 b)).isWeilCharacter₂⟩
theorem Ch.mul {θ θ'} : Ch x θ → Ch x θ' → Ch x (θ * θ') := fun ⟨_, a⟩ ⟨_, b⟩ =>
  ⟨_, ((isWeilCharacter_iff.1 a).mul (isWeilCharacter_iff.1 b)).isWeilCharacter₂⟩
theorem Ch.tw {θ} (s) : Ch x θ → Ch x (θ * nrm x.k x.P s) := fun ⟨_, a⟩ =>
  ⟨_, ((isWeilCharacter_iff.1 a).tw weil False.elim).isWeilCharacter₂⟩
theorem Ch.zero : Ch x 0 := ⟨_, (IsSmoothCharacterBounded.zero (b := False)).isWeilCharacter₂⟩
theorem Ch.sum {ι : Type} (s : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ s, Ch x (θ i)) : Ch x (∑ i ∈ s, θ i) :=
  sum_induction _ _ (fun _ _ => Ch.add) Ch.zero h
theorem ch_of_irreducible (a : BoundedIrreducibleWeilCharacter x.k x.P) : Ch x a.1 := let ⟨_, _, h⟩ := a.isB (b := False); ⟨_, h.isWeilCharacter₂⟩
include hD
section
variable (g1 : GoodPsi x ψ) (g2 : dx.IsAddHaarMeasure)
include g1 g2
theorem e_ne {θ} (h : Ch x θ) : deligneEpsilon x ψ dx θ ≠ 0 := let ⟨_, a⟩ := h; (isEps hD).ne x ψ dx _ θ g1 g2 a
theorem e_add {θ θ'} (h : Ch x θ) (h' : Ch x θ') : deligneEpsilon x ψ dx (θ + θ') = deligneEpsilon x ψ dx θ * deligneEpsilon x ψ dx θ' :=
  let ⟨_, a⟩ := h; let ⟨_, b⟩ := h'; (isEps hD).add x ψ dx _ _ θ θ' g1 g2 a b
theorem e_zero : deligneEpsilon x ψ dx 0 = 1 := by
  have := e_add hD g1 g2 Ch.zero Ch.zero
  rw [add_zero] at this
  exact (mul_eq_left₀ (e_ne hD g1 g2 Ch.zero)).1 this.symm
theorem e_sum {ι : Type} (s : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ s, Ch x (θ i)) :
    deligneEpsilon x ψ dx (∑ i ∈ s, θ i) = ∏ i ∈ s, deligneEpsilon x ψ dx (θ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using e_zero hD g1 g2
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha, e_add hD g1 g2 (h a (by simp)) (Ch.sum s fun i hi => h i (by simp [hi])),
      ih fun i hi => h i (by simp [hi])]
theorem eps0_multiset_sum {ι : Type} (M : Multiset ι) {θ : ι → G → ℂ} (h : ∀ i, Ch x (θ i)) :
    Ch x (M.map θ).sum ∧ deligneEpsilon x ψ dx (M.map θ).sum = (M.map fun i => deligneEpsilon x ψ dx (θ i)).prod := by
  induction M using Multiset.induction_on with
  | empty => simpa using ⟨Ch.zero, e_zero hD g1 g2⟩
  | cons a M ih => simp [(h a).add ih.1, e_add hD g1 g2 (h a) ih.1, ih.2]
theorem Sh.add {θ θ'} : Sh x ψ dx θ → Sh x ψ dx θ' → Sh x ψ dx (θ + θ') :=
  fun ⟨a, A, a1, a2⟩ ⟨b, B, b1, b2⟩ => ⟨a.add b, A * B, mul_pos a1 b1, fun s => by
    rw [add_mul, e_add hD g1 g2 (a.tw s) (b.tw s), e_add hD g1 g2 a b, a2, b2, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg a1.le b1.le]; ring⟩
theorem Sh.zero : Sh x ψ dx 0 := ⟨Ch.zero, 1, one_pos, fun s => by simp⟩
theorem Sh.sum {ι : Type} (s : Finset ι) {θ : ι → G → ℂ} (h : ∀ i ∈ s, Sh x ψ dx (θ i)) :
    Sh x ψ dx (∑ i ∈ s, θ i) := sum_induction _ _ (fun _ _ => Sh.add hD g1 g2) (Sh.zero hD g1 g2) h
theorem Sh.nsmul {θ} (h : Sh x ψ dx θ) (n : ℕ) : Sh x ψ dx (n • θ) := by
  simpa using Sh.sum hD g1 g2 (range n) (θ := fun _ => θ) fun _ _ => h
theorem Sh.cancel {θ η} (h : Ch x θ) : Sh x ψ dx η → Sh x ψ dx (θ + η) → Sh x ψ dx θ :=
  fun ⟨a, A, a1, a2⟩ ⟨_, B, b1, b2⟩ => ⟨h, B * A⁻¹, by positivity, fun s => by
    have := b2 s
    rw [add_mul, e_add hD g1 g2 (h.tw s) (a.tw s), e_add hD g1 g2 h a, a2] at this
    have hA : (A : ℂ) ^ s ≠ 0 := fun e => a1.ne' (by exact_mod_cast ((Complex.cpow_eq_zero_iff _ _).1 e).1)
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg b1.le (inv_pos.2 a1).le, Complex.ofReal_inv,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg a1.le]; exact Real.pi_ne_zero.symm)]
    have h2 := e_ne hD g1 g2 a
    field_simp
    exact mul_right_cancel₀ h2 (by linear_combination this)⟩
theorem Sh.tw {θ} (z) : Sh x ψ dx θ → Sh x ψ dx (θ * nrm x.k x.P z) := fun ⟨a, A, a1, a2⟩ =>
  ⟨a.tw z, A, a1, fun s => by
    rw [mul_assoc, ← nrm_add weil, a2, a2, Complex.cpow_add _ _ (by exact_mod_cast a1.ne'), mul_assoc]⟩
include hR in
theorem sh_one {θ} (h : IsCh x.k x.P 1 θ) : Sh x ψ dx θ := by
  obtain ⟨χ, h1, rfl⟩ := (hR.ch1 x θ).1 h
  have : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; positivity
  refine ⟨⟨1, h⟩, _, zpow_pos this (-(cond x χ + nPsi x ψ : ℤ)), fun s => ?_⟩
  rw [← character_mul_normQuasicharacter hR, (isEps hD).one x ψ dx _ g1 g2 (h1.mul (continuous_normQuasicharacter s)), (isEps hD).one x ψ dx _ g1 g2 h1, tate_mul_normQuasicharacter]
end
omit hD in
theorem liesOver_one_of_le₂ (h : x.IsLocalExtension y) : Ov x y 1 := ⟨h.1, one_mem _, by simp [h.2]⟩
omit hD in
theorem induceCharacter_mul_norm (h : x.IsLocalExtension y) {n θ} (hθ : IsCh y.k y.P n θ) (s) :
    induceCharacter x.W y.W (θ * nrm y.k y.P s) = induceCharacter x.W y.W θ * nrm x.k x.P s := by
  funext g
  by_cases hg : g ∈ x.W
  swap; · simp [induceCharacter, subgroupExtendByZero_of_not_mem _ hg]
  simp only [induceCharacter, subgroupExtendByZero_of_mem₂ _ hg, Pi.mul_apply]
  have := (weil.sub x y h).2.choose_spec.2.2.2.1
  have : Fintype (x.W ⧸ y.W.subgroupOf x.W) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases h2 : ((t.out⁻¹ * ⟨g, hg⟩ * t.out : x.W) : G) ∈ y.W
  · rw [(liesOver_one_of_le₂ h).nrm weil s h2]
    simp [nrm_conj weil s ((weil.le x).2 t.out.2)]
  · rw [(isWeilCharacter_iff.1 hθ).not_mem h2]; simp
omit hD in
theorem isCh_one_triv (y : Pt) : IsCh y.k y.P 1 (triv y.W) :=
  (IsUnramifiedIrreducible.isB (a := trivialIrreducibleWeilCharacter y.k y.P) fun _ hg => trivialIrreducibleWeilCharacter_apply ((weil.le y).1 hg)).isWeilCharacter₂
include hR hP hT in
theorem sh_ind (g1 : GoodPsi x ψ) (g2 : dx.IsAddHaarMeasure) (h : x.IsLocalExtension y) {θ} (hθ : IsCh y.k y.P 1 θ) :
    Sh x ψ dx (induceCharacter x.W y.W θ) := by
  obtain ⟨ψ', k1, k2⟩ := hT x y h ψ g1
  have k3 := (hP.sd y ψ' k1).1
  obtain ⟨-, A, a1, a2⟩ := sh_one hD hR k1 k3 hθ
  refine ⟨⟨_, ((isWeilCharacter_iff.1 hθ).ind weil h).isWeilCharacter₂⟩, A, a1, fun s => ?_⟩
  have e1 := (isEps hD).ind x y ψ ψ' dx _ 1 _ _ h g1 k2 g2 k3 ((isWeilCharacter_iff.1 hθ).tw weil (z := s) False.elim).isWeilCharacter₂ hθ
  rw [induceCharacter_mul_norm h hθ, a2] at e1
  exact mul_right_cancel₀ (e_ne hD k1 k3 ⟨1, hθ⟩) (by linear_combination e1)
end WeilDeligneTheory.E
