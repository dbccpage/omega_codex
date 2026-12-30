import Gln.ForMathlib.WittJet.Expansion
import Gln.GaussianModel.AbcAndZeta.Vojta.AuxiliaryPolynomial.SiegelLemma
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittVector JetCount Valuation Function

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {m b c r M : ℕ} {a : ℤ}
  {e : ι → ℤ} {n : ι → ℕ} {d : ι →₀ ℕ} {i : ι} {F : JetRing K fun _ : ι ↦ m + 1}

variable (p n) in
def scalePullback : JetRing K (fun _ : ι ↦ m + 1) →ₐ[K] JetRing K fun _ : Option ι ↦ m + 1 :=
  pullback (p := p) _ _ fun l ↦ X none ^ n l * X (some l)

theorem scalePullback_mem {c : ℤ} (hF : F ∈ weightLE K (coordWeight p _ fun l ↦ (n l + 1 : ℤ)) c) :
    scalePullback p n F ∈ weightLE K (coordWeight p _ (1 : Option ι → ℤ)) c :=
  pullback_mem_weightLE (fun l ↦ mul_mem_weightLE
    (by simpa [X_pow_eq_monomial, Finsupp.weight_single] using
      monomial_mem_weightLE (w := (1 : Option ι → ℤ)) (.single none (n l)) 1) (X_mem_weightLE _)) hF

variable (p F e a) in
structure ClearsPole (R : JetRing K fun _ : Option ι ↦ m + 1) : Prop where
  eq : ∀ ⦃S : Type⦄ [CommRing S] [Algebra K S] [CharP S p] (u : (WittVector p S)ˣ)
    (w : ι → WittVector p S),
    firstCoordPow (m + 1) (u ^ a).val * eval K _ (fun l ↦ (u ^ e l).val * w l) F =
      eval K _ (Option.elim · u.val w) R
  degree : ∀ c : ℤ, F ∈ weightLE K (coordWeight p _ (e · + 1)) c →
    R ∈ weightLE K (coordWeight p _ (1 : Option ι → ℤ)) (a * p ^ m + c)
  level : ∀ c, F ∈ weightLE K (levelWeight p _) c → R ∈ weightLE K (levelWeight p _) c

variable (p F e a) in
def HasPoleOrderLE : Prop := ∃ R, ClearsPole p a e F R

theorem ClearsPole.mem_totalWeightLE {R} (clears : ClearsPole p a e F R)
    (he : ∀ l, (e l).natAbs ≤ r) (hF : F ∈ totalWeightLE p K _ (M * p ^ m))
    (hb : a + (r + 1) * M ≤ b) : R ∈ totalWeightLE p K _ (b * p ^ m) := by
  have le (l) : e l + 1 ≤ (r + 1 : ℤ) := by grind [he l]
  have mem : F ∈ weightLE K (coordWeight p _ (e · + 1)) ((M * p ^ m) • (r + 1 : ℤ)) :=
    weightLE_le_weightLE_map (multiplesHom ℤ (r + 1)) (nsmul_left_monotone (by positivity))
      (fun v ↦ by simpa [coordWeight] using nsmul_le_nsmul_right (le v.1) (p ^ (v.2 : ℕ))) hF
  refine mem_weightLE.2 fun α hα ↦ Int.ofNat_le.1 ?_
  calc _ = α.weight (coordWeight p _ (1 : Option ι → ℤ)) := by
        simpa using! (coordWeight_const (1 : ℤ) α).symm
    _ ≤ a * p ^ m + (M * p ^ m) • (r + 1 : ℤ) := clears.degree _ mem hα
    _ = (a + (r + 1) * M) * p ^ m := by
        push_cast [nsmul_eq_mul]
        ring
    _ ≤ _ := by grw [hb, Nat.cast_mul, Nat.cast_pow]

section Unit

variable {S : Type} [CommRing S] [Algebra K S] (u : (WittVector p S)ˣ) (w : ι → WittVector p S)

theorem eval_scalePullback : eval K _ (Option.elim · u.val w) (scalePullback p n F) =
    eval K _ (fun l ↦ u.val ^ n l * w l) F := by
  simp [scalePullback, eval_pullback]

variable {u} in
theorem firstCoordPow_zpow_mul_mem_ball_iff [CharP S p] {v : Valuation S NNReal} [v.IsTrivialOn K]
    {y : S} {β : ℝ} : firstCoordPow (m + 1) (u ^ a).val * y ∈ v.ball K β ↔
      y ∈ v.ball K (β - a * Real.log (v (u.val.coeff 0)) * p ^ m) where
  mp mem := by
    simpa [← mul_assoc, ← map_mul, neg_add_eq_sub] using
      mul_mem_ball (firstCoordPow_zpow_mem_ball (m := m) u (-a)) mem
  mpr mem := by simpa using mul_mem_ball (firstCoordPow_zpow_mem_ball (m := m) u a) mem

variable (K) in
structure _root_.Valuation.SizeLEUpToDerivatives (v : Valuation S NNReal) [v.IsTrivialOn K] (n : ℕ)
    (s t : ℝ) (z : WittVector p S) : Prop where
  first : v.WittSizeLE K 1 s z
  deriv : v.WittSizeLE K n (s + t) z

variable {u w} in
theorem HasPoleOrderLE.eval_mem_ball (pole : HasPoleOrderLE p a e F) (he : ∀ l, (e l).natAbs ≤ r)
    (hF : F ∈ totalWeightLE p K _ (M * p ^ m)) (hb : a + (r + 1) * M ≤ b)
    (level : F ∈ weightLE K (levelWeight p _) (c * p ^ m)) [CharP S p] {v : Valuation S NNReal}
    [v.IsTrivialOn K] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (size : ∀ o : Option ι, v.SizeLEUpToDerivatives K (m + 1) s t (o.elim u.val w)) :
    eval K _ (fun l ↦ (u ^ e l).val * w l) F ∈
      v.ball K ((b * s + c * t - a * Real.log (v (u.val.coeff 0))) * p ^ m) := by
  obtain ⟨R, clears⟩ := pole
  have degree_le := clears.mem_totalWeightLE he hF hb
  let ω (i : WittIndex fun _ : Option ι ↦ m + 1) := s * coordWeight p _ 1 i + t * levelWeight p _ i
  have coeff_mem : ∀ i, (i.1.elim u.val w).coeff i.2 ∈ v.ball K (ω i)
    | ⟨o, 0⟩ => by simpa [ω, coordWeight, levelWeight] using (size o).first 0 one_pos
    | ⟨o, ⟨j + 1, lt⟩⟩ => ball_mono
      (by simpa [ω, coordWeight, levelWeight, mul_add, mul_comm] using by positivity)
      ((size o).deriv _ lt)
  have weight_le : R ∈ weightLE K ω ((b * s + c * t) * p ^ m) := mem_weightLE.2 fun α hα ↦
    calc _ = s * monomialWeight p α + t * α.weight (levelWeight p _) := by
          simp [ω, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Finset.sum_add_distrib,
            coordWeight, mul_left_comm]
      _ ≤ _ := by
          grw [show monomialWeight p α ≤ _ from degree_le hα,
            mem_weightLE.1 (clears.level _ level) α hα]
          exact le_of_eq (by push_cast; ring)
  have R_mem : eval K _ (Option.elim · u.val w) R ∈ v.ball K ((b * s + c * t) * p ^ m) :=
    aeval_mem_of_mem_weightLE _ ball_mono coeff_mem weight_le
  rw [← clears.eq, firstCoordPow_zpow_mul_mem_ball_iff] at R_mem
  exact ball_mono (le_of_eq (by ring)) R_mem

end Unit

theorem _root_.MvPolynomial.weight_le_of_X_pow_mul_eq {σ Γ : Type}
    [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {ω : σ → Γ} {c : Γ} {P R : MvPolynomial σ K} {v : σ} {j k : ℕ}
    (eq : X v ^ j * P = X v ^ k * R) (mem : P ∈ weightLE K ω c) {α} (hα : α ∈ R.support) :
    k • ω v + α.weight ω ≤ j • ω v + c := by
  have product_mem := mul_mem_weightLE (monomial_mem_weightLE (.single v j) 1) mem
  rw [← X_pow_eq_monomial, eq, X_pow_eq_monomial] at product_mem
  simpa [Finsupp.weight_single] using
    mem_weightLE.1 product_mem (.single v k + α) (by simpa using hα)

theorem ClearsPole.hasPoleOrderLE_of_dvd {N : ℕ} {P} (clears : ClearsPole p N e F P)
    (dvd : X ⟨none, 0⟩ ^ (p ^ m * (N - a).toNat) ∣ P) : HasPoleOrderLE p a e F := by
  let j := (a - N).toNat
  set k := (N - a).toNat
  have difference : N + j = a + k := by omega
  obtain ⟨R, hR⟩ := dvd.mul_left (X ⟨none, 0⟩ ^ (p ^ m * j))
  refine ⟨R, fun S _ _ _ u w ↦ ?value, fun c degree α hα ↦ ?degree, fun c level α hα ↦ ?level⟩
  case degree =>
    have le : p ^ m * k + α.weight (coordWeight p _ 1) ≤ p ^ m * j + (N * p ^ m + c) := by
      simpa [coordWeight] using weight_le_of_X_pow_mul_eq hR (clears.degree c degree) hα
    show α.weight _ ≤ a * p ^ m + c
    linear_combination le + p ^ m * difference
  case level =>
    simpa [levelWeight] using! weight_le_of_X_pow_mul_eq hR (clears.level c level) hα
  case value =>
    have value : firstCoordPow (m + 1) (u ^ (j : ℤ)).val * eval K _ (Option.elim · u.val w) P =
        firstCoordPow (m + 1) (u ^ (k : ℤ)).val * eval K _ (Option.elim · u.val w) R := by
      simpa [pow_mul] using! congr(eval K _ (Option.elim · u.val w) $hR)
    rw [show a = -k + (j + N) by omega]
    simp only [zpow_add, Units.val_mul, map_mul, mul_assoc, clears.eq u w, value]
    simp [← mul_assoc, ← map_mul, -zpow_natCast]

theorem hasPoleOrderLE_zero [CharP K p] : HasPoleOrderLE p 0 0 F :=
  ⟨scalePullback p 0
    F, by simp [eval_scalePullback], fun _ ↦ by simpa using scalePullback_mem (n := 0),
    fun _ ↦ pullback_mem_weightLE_levelWeight _⟩

variable (p d) in
abbrev multidegreeComponent : Module.End K (JetRing K fun _ : ι ↦ m + 1) :=
  weightedHomogeneousComponent (coordWeight p _ (Finsupp.single · 1)) d

theorem HasPoleOrderLE.of_multidegreeComponent
    (pole : ∀ α ∈ F.support, HasPoleOrderLE p a e (multidegreeComponent p (multidegree p α) F)) :
    HasPoleOrderLE p a e F := by
  classical
  let s := F.support.image (multidegree p)
  have sum_eq : F = ∑ d ∈ s, multidegreeComponent p d F :=
    (sum_weightedHomogeneousComponent _ F).symm.trans <| finsum_eq_sum_of_support_subset _
      fun d hd ↦ not_not.1 (mt (weightedHomogeneousComponent_eq_zero_of_notMem _ F d) hd)
  have each : ∀ d ∈ s, HasPoleOrderLE p a e (multidegreeComponent p d F) :=
    Finset.forall_mem_image.2 pole
  choose! R clears using each
  refine ⟨∑ d ∈ s, R d, fun S _ _ _ u w ↦ ?_,
    fun c hF ↦ sum_mem fun d hd ↦
      (clears d hd).degree c (weightedHomogeneousComponent_mem_restrictSupport hF ..),
    fun c hF ↦ sum_mem fun d hd ↦
      (clears d hd).level c (weightedHomogeneousComponent_mem_restrictSupport hF ..)⟩
  rw [sum_eq, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d hd ↦ (clears d hd).eq u w

variable (n i) in
def sliceExponent (l : ι) : ι →₀ ℕ := .single i (n l) + .erase i (.single l 1)

variable (p n i) in
def slicePullback : JetRing K (fun _ : ι ↦ m + 1) →ₐ[K] JetRing K fun _ : ι ↦ m + 1 :=
  pullback (p := p) _ _ fun l ↦ monomial (sliceExponent n i l) 1

section Form

variable (hF : ∀ α ∈ F.support, multidegree p α = d)
include hF

theorem multidegree_of_mem_support_slicePullback {α} (hα : α ∈ (slicePullback p n i F).support) :
    multidegree p α = d.weight (sliceExponent n i) := by
  have weight_eq (γ) (hγ : γ ∈ F.support) :
      γ.weight (coordWeight p _ (sliceExponent n i)) = d.weight (sliceExponent n i) := by
    rw [← weight_multidegree, hF γ hγ]
  apply le_antisymm
  · refine pullback_mem_weightLE (fun l ↦ ?_) (mem_weightLE.2 fun γ hγ ↦ (weight_eq γ hγ).le) hα
    simp [weightLE, Finsupp.weight_apply]
  · refine pullback_mem_weightGE (fun l ↦ ?_) (mem_weightGE.2 fun γ hγ ↦ (weight_eq γ hγ).ge) hα
    simp [weightGE, Finsupp.weight_apply]

theorem eval_pow_mul {S : Type} [CommRing S] [Algebra K S] [CharP S p] (t : WittVector p S)
    (s : ι → ℕ) (z : ι → WittVector p S) : eval K _ (fun l ↦ t ^ (p ^ m * s l) * z l) F =
      firstCoordPow (m + 1) t ^ d.weight s * eval K _ z F := by
  let c := firstCoordPow (m + 1) t
  calc _ = eval K _ (fun l ↦ teichmuller p (c ^ s l) * z l) F := by
        refine congr($(eval_eq_of_truncate_eq fun l ↦ ?_) F)
        simp only [pow_mul, map_mul, map_pow _ _ (s l), truncate_pow_prime_pow_eq_teichmuller]
        rfl
    _ = c ^ d.weight s * eval K _ z F := by
        rw [F.as_sum, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [eval_teichmuller_mul_monomial, ← weight_multidegree, hF α hα]

variable [CharP K p] [Fintype ι]

theorem clearsPole_scalePullback (hn : ∀ l, (n l : ℤ) = p ^ m + e l) :
    ClearsPole p d.degree e F (scalePullback p n F) where
  eq S _ _ _ u w := by
    have power_eq (l) : u.val ^ n l = u.val ^ (p ^ m * 1) * (u ^ e l).val := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, hn, zpow_add, mul_one]
      norm_cast
    simp only [eval_scalePullback, power_eq, mul_assoc, eval_pow_mul hF]
    simp [Finsupp.degree_eq_weight_one]
  degree c mem := scalePullback_mem <| mem_weightLE.2 fun α hα ↦
    calc _ = d.degree * p ^ m + α.weight (coordWeight p _ (e · + 1)) := by
          simp [weight_eq_sum_multidegree_smul, hF α hα, hn, Finsupp.degree_eq_sum, mul_add,
            Finset.sum_add_distrib, Finset.sum_mul, add_assoc]
      _ ≤ _ := by grw [mem_weightLE.1 mem α hα]
  level _ := pullback_mem_weightLE_levelWeight _

variable [DecidableEq ι]

theorem exists_eval_slicePullback_eq (not_dvd : ¬ p ∣ n i) :
    ∃ (z : ι → WittVector p _) (g : ℕ), X ⟨none, 0⟩ ∣ (z i).coeff 0 ∧
      eval K _ z (slicePullback p n i F) = X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
  have hp : p.Prime := Fact.out
  obtain ⟨f, t, inverse⟩ : ∃ f t, f * n i = t * p ^ m + 1 := by
    obtain ⟨f, -, hf⟩ := Nat.exists_mul_mod_eq_one_of_coprime
      (hp.coprime_pow_of_not_dvd (m := m + 1) not_dvd) (Nat.one_lt_pow m.succ_ne_zero hp.one_lt)
    exact ⟨f, p * (n i * f / p ^ (m + 1)), by grind [Nat.div_add_mod]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, p ^ m = q + 1 := Nat.exists_eq_add_one.2 (NeZero.pos _)
  let ξ := genericWittPoint p K fun _ : Option ι ↦ m + 1
  let u := ξ none
  let w := ξ ∘ some
  let z := update (fun l ↦ w l * w i ^ (f * n l * q)) i (u * w i ^ f)
  let s := update (fun l ↦ f * n l) i t
  have point_eq (l) : (sliceExponent n i l).prod (z · ^ ·) =
      w i ^ (p ^ m * s l) * (u ^ n l * w l) := by
    obtain rfl | ne := eq_or_ne l i
    ·
      simp [sliceExponent, z, s, mul_pow, ← pow_mul, inverse]
      ring
    ·
      simp [sliceExponent, Finsupp.prod_add_index', pow_add, z, s, ne, ne.symm, hq]
      ring
  refine ⟨z, p ^ m * d.weight s, by simp [z, mul_coeff_zero, u, ξ, genericWittPoint], ?_⟩
  calc _ = eval K _ (fun l ↦ w i ^ (p ^ m * s l) * (u ^ n l * w l)) F := by
        simp [slicePullback, eval_pullback, ← point_eq]
    _ = firstCoordPow (m + 1) (w i) ^ d.weight s * scalePullback p n F := by
        simp [eval_pow_mul hF, u, w, ξ, scalePullback, pullback]
    _ = _ := by simp [w, ξ, firstCoordPow_apply, genericWittPoint, pow_mul]

theorem X_pow_dvd_scalePullback (not_dvd : ¬ p ∣ n i) {N : ℕ}
    (high : ∀ α ∈ (slicePullback p n i F).support, N ≤ α ⟨i, 0⟩) :
    X ⟨none, 0⟩ ^ N ∣ scalePullback p n F := by
  have dvd : X ⟨i, 0⟩ ^ N ∣ slicePullback p n i F := by
    rw [(slicePullback p n i F).as_sum]
    exact Finset.dvd_sum fun α hα ↦ by simp [X_pow_eq_monomial, monomial_dvd_monomial, high α hα]
  obtain ⟨z, g, head_dvd, value_eq⟩ := exists_eval_slicePullback_eq hF not_dvd
  have dvd_mul : (z i).coeff 0 ^ N ∣ X ⟨some i, 0⟩ ^ g * scalePullback p n F := by
    simpa [value_eq] using map_dvd (eval K _ z) dvd
  refine prime_X.pow_dvd_of_dvd_mul_left N (fun dvd_pow ↦ ?_)
    ((pow_dvd_pow_of_dvd head_dvd N).trans dvd_mul)
  simpa using prime_X.dvd_of_dvd_pow dvd_pow

theorem hasPoleOrderLE_of_slicePullback (hm : m ≠ 0) (hr : r < p) (he : ∀ l, (e l).natAbs ≤ r)
    (ne : e i ≠ 0) (hn : ∀ l, (n l : ℤ) = p ^ m + e l)
    (low : ∀ α ∈ (slicePullback p n i F).support,
      multidegree p α i ≤ α ⟨i, 0⟩ + (a * p ^ m + d.weight e)) :
    HasPoleOrderLE p a e F := by
  have high (α) (hα : α ∈ (slicePullback p n i F).support) : p ^ m * (d.degree - a) ≤ α ⟨i, 0⟩ := by
    have weight_eq : multidegree p α i = p ^ m * d.degree + d.weight e := by
      simp [multidegree_of_mem_support_slicePullback hF hα, Finsupp.weight_eq_sum, hn, add_mul,
        Finsupp.degree_eq_sum, sliceExponent, Finset.sum_add_distrib, Finset.mul_sum,
        mul_comm (d _ : ℤ)]
    linarith [low α hα]
  have not_dvd : ¬ p ∣ n i := by
    rw [← Int.natCast_dvd_natCast, hn, dvd_add_right (dvd_pow_self _ hm)]
    exact fun dvd ↦ ne (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd ((he i).trans_lt hr))
  have dvd : X ⟨none, 0⟩ ^ (p ^ m * (d.degree - a).toNat) ∣ scalePullback p n F :=
    X_pow_dvd_scalePullback hF not_dvd fun α hα ↦ by
      zify
      simpa [mul_max_of_nonneg] using high α hα
  exact (clearsPole_scalePullback hF hn).hasPoleOrderLE_of_dvd dvd

end Form

variable [Fintype ι] [DecidableEq ι]

theorem cost_few_conditions_forall_le_exponent (hm : m ≠ 0) {β : ℝ} (hβ : 0 < β) (N : ℤ) :
    ExpectedConditionCountLECost (levelWeight p _) β (fun F : JetRing K fun _ : ι ↦ m + 1 ↦
      ∀ α ∈ F.support, multidegree p α = d → N ≤ α ⟨i, 0⟩)
      (.ofReal (m * Real.exp (-β * (d i - N : ℤ)))) := by
  have hp := (Fact.out : p.Prime).two_le
  let c := d i - N
  let Bad (l : ι) (h total : ℕ) := total = d l ∧ (l = i → h < N)
  have count (l) (g : ℕ) :
      ({h | Bad l h (h + g)}.encard : ENNReal) ≤ if l = i → c ≤ g then 1 else 0 := by
    split_ifs with holds
    · exact mod_cast Set.encard_le_one_iff.2 fun h h' bad bad' ↦
        Nat.add_right_cancel (bad.1.trans bad'.1.symm)
    ·
      have allowed (h) : ¬ Bad l h (h + g) := by grind
      simp [allowed]
  let forbidden :=
    {α : WittIndex (fun _ : ι ↦ m + 1) →₀ ℕ | ∀ l, Bad l (α ⟨l, 0⟩) (multidegree p α l)}
  refine (cost_few_conditions_support_notMem forbidden).mono
    (fun F allowed α hα eq ↦ by simpa [forbidden, Bad, eq] using allowed α hα) ?_
  calc expectedCard (levelWeight p _) β forbidden
    _ ≤ ∏ l, gibbsMean p m β fun g ↦ if l = i → c ≤ g then 1 else 0 := by
        grw [expectedCard_forall Bad, count]
    _ = gibbsMean p m β fun g ↦ if c ≤ g then 1 else 0 :=
        (Fintype.prod_eq_single i (by simp +contextual [gibbsMean_const hp hβ])).trans (by simp)
    _ ≤ _ := gibbsMean_tail_le_mul_exp_neg hp hβ (by omega) c

theorem cost_few_conditions_hasPoleOrderLE [CharP K p] (hm : m ≠ 0) (hr : r < p) (he : ∀ l, (e l).natAbs ≤ r)
    (ne : e i ≠ 0) {β : ℝ} (hβ : 0 < β) :
    ExpectedConditionCountLECost (levelWeight p _) β (fun F : JetRing K fun _ : ι ↦ m + 1 ↦
      HasPoleOrderLE p a e (multidegreeComponent p d F))
      (.ofReal (m * Real.exp (-β * (a * p ^ m + d.weight e : ℤ)))) := by
  let n (l) := (p ^ m + e l).toNat
  let d' := d.weight (sliceExponent n i)
  let N : ℤ := d' i - (a * p ^ m + d.weight e)
  have level (s) : weightLE K (levelWeight p fun _ ↦ m + 1) s ∈
      Module.End.invtSubmodule ((slicePullback p n i).toLinearMap ∘ₗ multidegreeComponent p d) := by
    intro F hF
    rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    exact pullback_mem_weightLE_levelWeight _
      (weightedHomogeneousComponent_mem_restrictSupport hF ..)
  refine ((cost_few_conditions_forall_le_exponent (i := i) (d := d') hm hβ N).comp level).mono
    (fun F allowed ↦ ?_) (by simp [N])
  have form (α) (hα : α ∈ (multidegreeComponent p d F).support) : multidegree p α = d :=
    weightedHomogeneousComponent_isWeightedHomogeneous d F (mem_support_iff.1 hα)
  refine hasPoleOrderLE_of_slicePullback form hm hr he ne (n := n)
    (fun l ↦ Int.toNat_of_nonneg (by have := Nat.le_self_pow hm p; have := he l; rw [← Nat.cast_pow]; omega)) fun α hα ↦ ?_
  have eq : multidegree p α = d' := multidegree_of_mem_support_slicePullback form hα
  exact eq ▸ sub_le_iff_le_add.1 (allowed α hα eq)

end WittJet
