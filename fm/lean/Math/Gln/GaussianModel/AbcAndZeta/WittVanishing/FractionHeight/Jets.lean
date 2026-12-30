import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.SaturatingWeights
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.FarFibre
import Gln.GaussianModel.AbcAndZeta.WittVanishing.FractionHeight.TaylorCoefficients
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Discrete CatZeroCone EuclideanCone DigitHeight DigitHeight.DigitWeight
  WittVanishing Finset Function Matrix ParabolicBundle Subring FractionHeight FiltrationCone ModP
  SpectralMeasure
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F ι γ : Type} [Field F] [NumberField F] {n d j k : ℕ} {S : HeightScales F n} [Fintype ι]
  [LinearOrder ι] [Fintype γ] [DecidableEq γ] {c : ℝ≥0}

theorem lipschitzHeight_point_le {E : S.DigitUniformTuple γ} {A} (hA : S.IsModerate A)
    (hc : c ∈ Set.Icc (1 : ℝ≥0) (S.U ^ 14))
    (small : ∀ α, A α ≠ 0 → ∀ ω, E ω α ∈ logHouseBall ⊥ (S.U ^ 3)) :
    lipschitzHeight (c * S.Λ) 0 (E.point A) ≤ S.θ := by
  have J_pos := S.J_pos
  grw [lipschitzHeight_mul_le hc.1,
    show lipschitzHeight _ _ _ ≤ _ from ht_point_le_of_small hA small,
    hc.2]
  exact S.scales.le_monomial (x := S.U ^ 14 * _)

variable {t : ι → 𝓞 F} {q m : ι → ℕ} {Ψ : γ → BoxExponent ι d → ℤ} {κ : γ → ℝ≥0}
  {T : S.DigitUniformTuple (LowExponent ι d k ⊕ γ)}

def flagWeight (κ : γ → ℝ≥0) (x : LowExponent ι d k ⊕ γ) : DigitWeight n :=
  x.elim (fun e => (degree e.1 : ℝ≥0)) κ • low n n

variable (j) in
def jetWeight : LowExponent ι d k ⊕ γ → DigitWeight n := Sum.elim (low n <| j - degree ·.1) 0

variable (γ j c) in
abbrev risingWeight : LowExponent ι d k → DigitWeight n :=
  (jetWeight (γ := γ) j + c • flagWeight 0) ∘ .inl

omit [LinearOrder ι] [Fintype γ] [DecidableEq γ] in
theorem monotone_risingWeight (one_le : 1 ≤ c) :
    Monotone (risingWeight γ j c : LowExponent ι d k → DigitWeight n) := by
  intro e e' le
  change low n _ + c • (degree e.1 : ℝ≥0) • _ ≤ low n _ + c • (degree e'.1 : ℝ≥0) • _
  obtain eq | lt := (degree_mono le).eq_or_lt
  · rw [eq]
  · grw [← lt.nat_succ_le, low_le_smul one_le, ← zero_le (a := low n (j - _))]
    simp [add_smul, add_comm]

variable (Ψ m κ T) in
structure IsSmallSystem : Prop where
  order_le : k ≤ n
  monomialCountLe : (Fintype.card ι + 2) ^ n ≤ S.W
  degree_le : d ≤ S.W ^ 3
  card_le : Fintype.card γ ≤ S.W ^ 2
  abs_le β e : |(Ψ β e : ℝ)| ≤ Real.exp (S.U ^ 2)
  mem ω x : T ω x ∈ logHouseBall ⊥ (S.U / 2)
  factor_mem i : m i ∈ Set.Ioc 0 (S.W ^ 3)
  weight_mem β : κ β ∈ Set.Icc (k : ℝ≥0) (S.W ^ 2)
  le_weight i β e : Ψ β e ≠ 0 → (e i : ℕ) + m i * k ≤ m i * κ β

variable (chain : S.IsFarChain t q)

include chain in
theorem IsFarChain.log_le (i) : Real.log (q i) ≤ S.W ^ 2 * S.J :=
  (single_le_sum (f := fun l => Real.log (q l)) (fun _ _ => by positivity) (mem_univ i)).trans
    chain.sum_log_le

local notation "K" => HeightScales.U S ^ 38 + 1

variable (Ψ T) in
abbrev IsFarChain.lowJets (g : ι → 𝓞 F) : S.DigitUniformTuple (LowExponent ι d k ⊕ γ) :=
  T.map _ (det_lowJets_ne_zero q Ψ g (chain.far · |>.pos))

local notation "E" => IsFarChain.lowJets Ψ T chain

omit [DecidableEq γ] in
theorem IsFarChain.point_lowJets {z : γ → 𝓞 F} {D : 𝓞 F} (hD : D ≠ 0)
    (presents : ∀ β, Interpolates k (fun i => (t i / q i : F)) (Ψ β) (z β / D))
    {W : S.DigitUniformTuple (LowExponent ι d k)} {o : LowExponent ι d k} (ho : o.1 = 0)
    (eq : ∀ ω, W ω = (fun e => D * T ω (.inl e)) + Pi.single o (∑ β, z β * T ω (.inr β)))
    {A} (zero : ∀ β, A (.inr β) = 0) (mono : Monotone (A ∘ .inl)) :
    (E t).point A = W.point (A ∘ .inl) := by
  let c (e : BoxExponent ι d) := ∏ i, (q i : 𝓞 F) ^ ((e i).rev : ℕ)
  have value (β) (e : LowExponent ι d k) :
      D * ∑ e', taylorMatrix t e.1 e' * (c e' * Ψ β e') = if e = o then c e * z β else 0 := by
    have scaled := taylorMatrix_mul_mulVec ((↑) ∘ q) (fun i => (t i / q i : F)) (Ψ β ·) e
    rw [presents β _ e.2] at scaled
    apply RingOfIntegers.coe_injective
    simpa [c, mulVec, dotProduct, taylorMatrix, mul_div_cancel₀, (chain.far _).pos.ne', hD,
      Subtype.ext_iff, ho, apply_ite (algebraMap _ F), mul_left_comm (algebraMap _ F D)] using
      congr(D * $scaled)
  let i : LowExponent ι d k ↪ _ := .subtype _
  let M := ((taylorMatrix t).submatrix i i).toLin'
  have reads : DependsOnHeavier M (A ∘ .inl) (A ∘ .inl) := fun e e' ne =>
    mono (le_of_taylorMatrix_ne_zero t (by simpa [M, i] using ne))
  have constant (e : LowExponent ι d k) : taylorMatrix t e.1 o.1 = if e = o then 1 else 0 := by
    split_ifs with eq
    · simp [eq]
    · exact of_not_not fun ne => eq <| Subtype.ext <|
        (le_of_taylorMatrix_ne_zero t ne).antisymm (ho.trans_le bot_le)
  rw [← W.point_mul (c ·) (by simp [c, prod_eq_zero_iff, (chain.far _).pos.ne']),
    ← DigitUniformTuple.point_map _ (det := by simp [M, det_submatrix_taylorMatrix]) reads,
    ← DigitUniformTuple.point_restrict_comp _ .inl (Sum.rec (by simp) fun β _ => zero β),
    ← DigitUniformTuple.point_mul _ _ fun _ => hD]
  congr 1
  ext ω e : 3
  calc D * jets q Ψ t (T ω) e
    _ = ∑ x, (D * ∑ e', taylorMatrix t e.1 e' * (c e' * generators Ψ x e')) * T ω x := by
        simp only [jets_apply, mulVec, dotProduct, mul_sum, sum_mul, mul_assoc]
        exact sum_comm
    _ = ∑ e' : LowExponent ι d k, taylorMatrix t e.1 e'.1 * (c e' * W ω e') := by
        simp only [Fintype.sum_sum_type, Sum.elim_inr, value]
        by_cases h : e = o <;> simp [Pi.single_apply, mul_add, sum_add_distrib, mul_left_comm D,
          mul_sum, mul_assoc, h, eq, constant]

omit [DecidableEq γ] in
theorem point_flagWeight_zero {D : 𝓞 F} (hD : D ≠ 0) {W : S.DigitUniformTuple (LowExponent ι d k)}
    {o : LowExponent ι d k} (ho : o.1 = 0) {Y : SampleSpace → 𝓞 F}
    (eq : ∀ x, W x = (fun e => D * T x (.inl e)) + Pi.single o (Y x)) :
    W.point (flagWeight (0 : γ → _) ∘ .inl) = T.point (flagWeight 0) := by
  rw [← T.point_restrict_comp .inl (Sum.rec (by simp) (by simp [flagWeight])),
    ← (T.restrict .inl).point_mul _ fun _ => hD]
  refine DigitUniformTuple.point_congr fun e pos x => ?_
  have ne : e ≠ o := fun eq => pos (by simp [eq, flagWeight, ho, degree])
  simp [eq, ne, DigitUniformTuple.mul, DigitUniformTuple.restrict]

namespace IsSmallSystem

local notation "A" => (jetWeight j : LowExponent ι d k ⊕ γ → DigitWeight n)
local notation "C" => (flagWeight κ : LowExponent ι d k ⊕ γ → DigitWeight n)
local notation "ω" => DigitUniformTuple.point T C
local notation "𝐪" I:max => ∏ i ∈ I, q i ^ m i
local notation "𝐜" I:max => (∑ i ∈ I, m i / K : ℝ≥0)
local notation "𝐱" I:max g:max => DigitUniformTuple.point (E g) (A + 𝐜 I • C)

variable (h : IsSmallSystem m Ψ κ T)
include h

section

omit [DecidableEq γ]

theorem card_le_W : Fintype.card ι ≤ S.W :=
  le_self_add.trans ((Nat.le_self_pow S.depth_pos.ne' _).trans h.monomialCountLe)

theorem card_le_U : Fintype.card (LowExponent ι d k ⊕ γ) ≤ S.U := by
  grw [Fintype.card_sum, card_lowExponent_le, h.order_le, h.monomialCountLe, h.card_le]
  rify
  exact S.scales.le_monomial

theorem isModerate_add (le : c ≤ S.W ^ 3) : S.IsModerate (A + c • C) := by
  have jet : ∀ x, A x ≤ (1 : ℝ≥0) • low n n
    | .inl _ => low_le_smul le_rfl
    | .inr _ => zero_le
  have flag : ∀ x, C x ≤ (S.W ^ 2 : ℝ≥0) • low n n
    | .inl e => smul_mono (calc (degree e.1 : ℝ≥0)
        _ ≤ n := mod_cast e.2.le.trans h.order_le
        _ ≤ S.W ^ 2 := S.scales.le_monomial (x := n) (y := S.W ^ 2)) le_rfl
    | .inr β => smul_mono (h.weight_mem β).2 le_rfl
  refine ⟨h.card_le_U, fun x => ?_⟩
  calc A x + c • C x
    _ ≤ (1 : ℝ≥0) • low n n + (S.W ^ 3 : ℝ≥0) • (S.W ^ 2 : ℝ≥0) • low n n :=
        add_le_add (jet x) (smul_mono le (flag x))
    _ = (1 + S.W ^ 3 * S.W ^ 2 : ℝ≥0) • low n n := by rw [smul_smul, add_smul]
    _ ≤ (S.U : ℝ≥0) • low n n :=
        smul_mono (S.scales.le_monomial (x := 1 + S.W ^ 3 * S.W ^ 2) (y := S.U)) le_rfl

theorem isModerate_smul (le : c ≤ S.W ^ 3) : S.IsModerate (c • C) :=
  ⟨h.card_le_U, fun x => (le_add_of_nonneg_left zero_le).trans
    ((h.isModerate_add (j := 0) le).le x)⟩

theorem mem_ball (x o) : T o x ∈ logHouseBall ⊥ (S.U ^ 3) :=
  logHouseBall_mono _ S.scales.le_monomial (h.mem o x)

theorem sum_div_le (I : Finset ι) : (𝐜 I : ℝ) ≤ S.W ^ 4 / S.U ^ 38 := by
  have U_pos : (0 : ℝ) < S.U := S.scales.pos_of_isMonomial
  push_cast
  grw [(h.factor_mem _).2, sum_const, nsmul_eq_mul, card_le_univ, h.card_le_W, ← zero_le_one]
  exact le_of_eq (by push_cast; ring)

theorem isModerate_add_sum (I : Finset ι) : S.IsModerate (A + 𝐜 I • C) :=
  h.isModerate_add ((h.sum_div_le I).trans (S.scales.le_monomial (y := S.W ^ 3)))

theorem isModerate_jetWeight : S.IsModerate A := by simpa using h.isModerate_add_sum ∅

theorem isModerate_flagWeight : S.IsModerate C := by
  simpa using h.isModerate_smul (c := 1) (S.scales.le_monomial (x := 1) (y := S.W ^ 3))

include chain in
theorem log_prod_le (I : Finset ι) : Real.log (𝐪 I : ℕ) ≤ S.W ^ 5 * S.J := by
  rw [Nat.cast_prod, Real.log_prod (by simp [(chain.far _).pos.ne'])]
  simp only [Nat.cast_pow, Real.log_pow]
  grw [(h.factor_mem _).2, ← mul_sum, sum_le_univ_sum_of_nonneg fun _ => by positivity,
    chain.sum_log_le]
  exact le_of_eq (by push_cast; ring)

theorem norm_le : ‖ω‖ ≤ S.U ^ 2 := T.norm_point_le h.isModerate_flagWeight

end

theorem ht_le : S.ht ω ≤ S.J / S.U ^ 24 :=
  ht_point_le_of_small h.isModerate_flagWeight fun x _ => h.mem_ball x

omit h [NumberField F] in
theorem dependsOnHeavier_jets (g : ι → 𝓞 F) {w : BoxExponent ι d → ℕ} (mono : Monotone w)
    (le : ∀ e, w e ≤ c * degree e) (le' : ∀ β e, Ψ β e ≠ 0 → w e ≤ c * κ β) :
    DependsOnHeavier (jets q Ψ g) (fun e => (w e : ℝ≥0) • low n n) (c • C) := by
  intro e x ne
  obtain ⟨e', above, term⟩ := exists_le_of_jets_ne_zero q Ψ g ne
  refine (smul_mono ((Nat.cast_le.2 (mono above)).trans ?_) le_rfl).trans_eq (mul_smul ..)
  obtain ⟨e'', _⟩ | β := x
  · obtain rfl : e' = e'' := by simpa [Pi.single_apply] using term
    exact le e'
  · exact le' β e' term

theorem point_flagWeight (g) : (E g).point C = ω := by
  have reads : DependsOnHeavier (jets q Ψ g) _ ((1 : ℝ≥0) • C) :=
    dependsOnHeavier_jets g (degree_mono.min (monotone_const (c := k))) (by simp)
      (by simp [(h.weight_mem _).1])
  exact T.point_map <| Sum.rec (fun e => by simpa [e.2.le] using! reads e) <| by
    simp +contextual [FractionHeight.lowJets, Pi.single_apply, ← eq_comm]

theorem point_add_smul (g B) : (E g).point (B + c • C) = (E g).point B ∔ c • ω := by
  rw [DigitUniformTuple.point_add, DigitUniformTuple.point_smul, h.point_flagWeight]

theorem inner_point (g B) : ⟪(E g).point B, ω⟫ = profileInner (B ·) (C ·) := by
  rw [← (E g).inner_point, h.point_flagWeight]

theorem dist_point_le (g I) :
    dist (𝐱 I g) ((E g).point A) ≤ S.W ^ 4 / S.U ^ 38 * S.U ^ 2 := by
  grw [h.point_add_smul, dist_comm, dist_self_coneAdd, EuclideanCone.norm_smul, h.sum_div_le,
    h.norm_le]
  exact norm_nonneg _

theorem lipschitzHeight_jets_mul_le {N : ι → 𝓞 F} (hN : ∀ i, N i ∈ logHouseBall ⊥ S.U)
    (hc : c ∈ Set.Icc (1 : ℝ≥0) (S.U ^ 14)) :
    lipschitzHeight (c * S.Λ) 0 ((E ((↑) ∘ q * N)).point A) ≤ S.θ := by
  let E' := T.map _ (det_lowJets_ne_zero 1 Ψ N fun _ => one_pos)
  have scaled : E ((↑) ∘ q * N) = E'.mul (Sum.elim (fun e => ∏ i, q i ^ ((e.1 i).rev : ℕ)) 1)
      (by simp [prod_eq_zero_iff, (chain.far _).pos.ne']) := by
    ext o (e | β) : 3
    · simpa [E', DigitUniformTuple.map, DigitUniformTuple.mul,
        FractionHeight.lowJets, jets_apply] using
        taylorMatrix_mul_mulVec ((↑) ∘ q) N (fun e => ∑ x, generators Ψ x e * T o x) e
    · exact (one_mul _).symm
  rw [scaled, E'.point_mul]
  refine lipschitzHeight_point_le h.isModerate_jetWeight hc
    (Sum.rec (fun e _ o => ?_) fun β _ => h.mem_ball _)
  have expand : E' o (.inl e) = ∑ e', taylorMatrix N e.1 e' * ∑ x, generators Ψ x e' * T o x := by
    simp [E', DigitUniformTuple.map, FractionHeight.lowJets, jets_apply, mulVec, dotProduct,
      -Fintype.sum_sum_type]
  have coeff (x e') : (generators (n := k) Ψ x e' : 𝓞 F) ∈ logHouseBall ⊥ (S.U ^ 2) := by
    refine intCast_mem_logHouseBall_of_le_exp (x.rec (fun _ => ?_) (h.abs_le · e')) (by positivity)
    grw [← Real.one_le_exp (by positivity)]
    simp [Pi.single_apply, apply_ite abs, ite_le_one]
  have entry (e') : taylorMatrix N e.1 e' ∈ logHouseBall ⊥ (∑ _ : ι, (d + d * S.U)) := by
    refine prod_mem_logHouseBall fun i => mul_mem_logHouseBall _
      (logHouseBall_mono _ (mod_cast (e' i).is_le) (choose_mem_logHouseBall ..))
      (logHouseBall_mono _ ?_ (pow_mem_logHouseBall (hN i) _))
    grw [Nat.sub_le, (e' i).is_le]
  have few_terms : (Fintype.card (BoxExponent ι d) : ℝ) ≤ Real.exp (Fintype.card ι * d) := by
    grw [Real.exp_nat_mul, ← Real.add_one_le_exp]
    simp
  have coeffs (e') : ∑ x, generators Ψ x e' * T o x ∈ logHouseBall ⊥ (S.U ^ 2 + S.U / 2 + S.U) :=
    sum_mem_logHouseBall (fun x => mul_mem_logHouseBall _ (coeff x e') (h.mem o x))
      (by grw [h.card_le_U, ← Real.add_one_le_exp, ← zero_le_one, add_zero])
  have total : ∑ _ : ι, (d + d * S.U : ℝ) + (S.U ^ 2 + S.U / 2 + S.U) + Fintype.card ι * d ≤
      S.U ^ 3 := by
    grw [sum_const, card_univ, nsmul_eq_mul, h.card_le_W, h.degree_le, Nat.cast_pow]
    exact S.scales.le_monomial
  rw [expand]
  exact logHouseBall_mono _ total <|
    sum_mem_logHouseBall (fun e' => mul_mem_logHouseBall _ (entry e') (coeffs e')) few_terms

variable (hj : j ≤ k)
include hj

theorem farFibre_jets (g i) : letI ξ (s) := (E (update g i s)).point A
    farFibre (t i) (q i) ((m i : ℝ≥0) • ω) (fun v => ξ (-((v : ℕ) + 1) * q i)) =
      (m i : ℝ≥0) • ω ∔ (K : ℝ≥0) • ξ (t i) := by
  let P := coordsAt d i
  let W := jets q Ψ (update g i 0) ∘ T
  let a (e : BoxExponent ι d) := low n (j - degree e)
  let b (e : BoxExponent ι d) := ((min (m i * degree e) (e i + m i * k) : ℕ) : ℝ≥0) • low n n
  have pos := (h.factor_mem i).1
  have step (x) : degree (P.upper x) = degree (P.lower x) + 1 := degree_upper i x
  have interlaced : P.IsInterlaced (a ·) := isInterlaced_low (by grind) (by grind)
  have saturated : P.IsSaturatedBy (a ·) (b ·) := by
    refine isSaturatedBy_smul_low (fun e => le_min ?_ le_self_add) fun x => ?_
    · exact (single_le_sum (f := (e · : ι → ℕ)) (by simp) (mem_univ i)).trans
        (Nat.le_mul_of_pos_left _ pos)
    · rw [step, show (P.upper x i : ℕ) = P.lower x i + 1 from P.order_upper x, mul_add_one]
      omega
  have reads : DependsOnHeavier (jets q Ψ (update g i 0)) b ((m i : ℝ≥0) • C) :=
    dependsOnHeavier_jets _ (fun _ _ le => by grw [degree_mono le, Fin.le_def.1 (le i)]) (by simp)
      fun β e term => by simp [h.le_weight i β e term]
  have zero (e) (off : e ∉ Set.range (Embedding.subtype (degree · < k))) : (a e).1 = 0 := by
    simp [a, hj.trans (show k ≤ degree e by simpa using off)]
  have product {c} {B : LowExponent ι d k ⊕ γ → _} (eq : ∀ e, B (.inl e) = c e.1) :
      profileInner (a ·) c = profileInner (A ·) B := by
    simpa [profileInner, jetWeight, logInner, eq] using! (Fintype.sum_of_injective _
      Subtype.val_injective _ _ (fun e off => by simp [zero e off]) fun _ => rfl).symm
  let ζ (s : 𝓞 F) := S.digitPoint (a ·) (P.randomTaylorCoeffs W s)
  have member (s) : ζ s = (E (update g i s)).point A := by
    have moved : P.randomTaylorCoeffs W s = jets q Ψ (update g i s) ∘ T := funext fun o => by
      simpa only [W, Function.comp_apply, jets_apply] using! chart_taylorMatrix_mulVec g i s _
    unfold ζ
    rw [moved, ← S.digitPoint_comp _ (T.isLocal.comp _) zero,
      ← DigitUniformTuple.point_restrict_comp _ .inl (Sum.rec (by simp) fun _ _ => rfl)]
    rfl
  have norm_sq (s) : ‖ζ s‖ ^ 2 = profileInner (a ·) (a ·) := by
    rw [member, DigitUniformTuple.norm_point_sq, ← product (c := (a ·)) fun _ => rfl]
  have full (s : 𝓞 F) : S.HasFullNorm (a ·) (P.randomTaylorCoeffs W s) :=
    (hasFullNorm_and_reduce_eq (isCompactlySupported <| a ·) ((T.isLocal.comp _).comp _)
      (norm_sq s).ge).1
  have gram : ⟪ζ (t i), T.point ((m i : ℝ≥0) • C)⟫ = profileInner (a ·) (b ·) := by
    rw [member, T.point_smul, ← h.point_flagWeight chain, ← DigitUniformTuple.point_smul,
      DigitUniformTuple.inner_point, product fun e => ?_]
    simp [b, flagWeight, (Nat.mul_le_mul_left _ e.2.le).trans le_add_self, smul_smul, -Nat.cast_min]
  have fibre : farFibre (t i) (q i) (T.point ((m i : ℝ≥0) • C))
      (fun v => ζ (-((v : ℕ) + 1) * q i)) = T.point ((m i : ℝ≥0) • C) ∔ (K : ℝ≥0) • ζ (t i) :=
    farFibre_eq_coneAdd (W := W) (chain.far i) (T.isLocal.comp _) full interlaced saturated
      (isCompactlySupported <| b ·) (T.absorbsTranslation reads) gram.le
  simpa only [member, T.point_smul] using fibre

theorem farFibre_jets_add (g i) : letI ξ (s c) := (E (update g i s)).point (A + c • C)
    farFibre (t i) (q i) ((m i : ℝ≥0) • ω) (fun v => ξ (-((v : ℕ) + 1) * q i) c) =
      (K : ℝ≥0) • ξ (t i) (m i / K + c) := by
  let ξ (s) := (E (update g i s)).point A
  let p (v : Option (Fin K)) := v.elim ((m i : ℝ≥0) • ω) fun v => ξ (-((v : ℕ) + 1) * q i)
  let τ (v : Option (Fin K)) := v.elim 0 fun _ => c
  let hn (p : Option (Fin K) → S.Cone) :=
    harderNarasimhanFibre ⟨farMarkedPoint F, farMarkedPoint_injective⟩ p ((t i : F) / q i : F)
  have fibre : hn p = (K : ℝ≥0) • ξ (t i) ∔ (m i : ℝ≥0) • ω :=
    (h.farFibre_jets chain hj g i).trans (coneAdd_comm ..)
  have same (s) : ⟪ξ s, ω⟫ = profileInner (A ·) (C ·) := h.inner_point ..
  have tight := calc ⟪hn p, ω⟫
    _ = K * profileInner (A ·) (C ·) + m i * ‖ω‖ ^ 2 := by
        simp [fibre, inner_coneAdd_smul_self, EuclideanCone.inner_smul_left, same]
    _ = ∑ v, ⟪p v, ω⟫ := by simp [p, EuclideanCone.inner_smul_left, inner_self, same, add_comm]
  calc _ = hn fun v => p v ∔ τ v • ω := congrArg _ <| funext fun
        | none => by simp [p, τ, EuclideanCone.zero_smul]
        | some _ => h.point_add_smul ..
    _ = hn p ∔ (∑ v, τ v) • ω := harderNarasimhanFibre_coneAdd_smul_of_inner_le _ _ tight.le τ
    _ = (K : ℝ≥0) • ξ (t i) ∔ (m i + K * c : ℝ≥0) • ω := by
        simp [fibre, τ, coneAdd_smul_coneAdd_smul]
    _ = (K : ℝ≥0) • (ξ (t i) ∔ (m i / K + c : ℝ≥0) • ω) := by
        rw [smul_coneAdd, smul_smul, mul_add (K : ℝ≥0), mul_div_cancel₀ _ (by positivity)]
    _ = _ := congrArg _ (h.point_add_smul ..).symm

variable {I : Finset ι} {g : ι → 𝓞 F}

theorem htSubExcess_insert_le {i} (least : ∀ l ∈ I, i < l)
    (hc : c ∈ Set.Icc (1 : ℝ≥0) (S.U ^ 13)) {r}
    (nodes : ∀ v : Fin K, letI g' := update g i (-((v : ℕ) + 1) * q i)
      htSubExcess (c + S.U ^ 11) (𝐪 I) ω (𝐱 I g') ≤ r) :
    letI x := 𝐱 (insert i I) (update g i (t i))
    htSubExcess c (𝐪 (insert i I)) ω x +
      (S.divisorPairing (t i + q i)).defect x (𝐱 I (update g i (-q i))) ≤ r + S.θ := by
  have notMem : i ∉ I := fun mem => (least i mem).false
  set x := 𝐱 (insert i I) (update g i (t i))
  let z (v : Fin K) := 𝐱 I (update g i (-((v : ℕ) + 1) * q i))
  let ξ := 𝐱 I (update g i (t i))
  have fibre : farFibre (t i) (q i) ((m i : ℝ≥0) • ω) z = (K : ℝ≥0) • x := by
    simpa only [x, sum_insert notMem] using h.farFibre_jets_add chain hj g i
  have x_eq : x = ξ ∔ (m i / K : ℝ≥0) • ω := by
    unfold x ξ
    rw [sum_insert notMem, ← h.point_add_smul, add_assoc, ← add_smul, add_comm (𝐜 I)]
  have pos : 0 < 𝐪 I := prod_pos fun l _ => pow_pos (chain.far l).pos _
  have log_le : Real.log (𝐪 I : ℕ) + Real.log (q i) ≤ S.U * S.J := by
    grw [h.log_prod_le chain, chain.log_le]
    exact S.scales.le_monomial
  have apart (v : Fin K) : IsCoprime ((𝐪 I : ℕ) : 𝓞 F) (t i + (v + 1 : ℕ) * q i) :=
    mod_cast IsCoprime.prod_left fun l hl => (chain.isCoprime _ _ (least l hl) v).pow_left
  have moderate (I : Finset ι) : S.IsModerate (A + 𝐜 I • C) := h.isModerate_add_sum I
  have flag : S.IsModerate ((m i : ℝ≥0) • C) := h.isModerate_smul (mod_cast (h.factor_mem i).2)
  have x_le : ‖x‖ ≤ S.U ^ 2 := (E _).norm_point_le (moderate _)
  have tame : ∀ v : Option (Fin K), letI p := v.elim ((m i : ℝ≥0) • ω) z
      ‖p‖ ≤ S.U ^ 2 ∧ dist p (p.truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U)
    | none => T.point_smul _ ▸ ⟨T.norm_point_le flag, T.dist_point_truncate_le flag⟩
    | some _ => ⟨(E _).norm_point_le (moderate I), (E _).dist_point_truncate_le (moderate I)⟩
  have infty : lipschitzHeight ((c + S.U ^ 11) * S.Λ) 0 ((m i : ℝ≥0) • ω) ≤ S.θ := by
    have le : c + S.U ^ 11 ≤ S.U ^ 14 := by
      grw [hc.2]
      exact S.scales.le_monomial (x := S.U ^ 13 + S.U ^ 11) (y := S.U ^ 14)
    rw [← T.point_smul]
    exact lipschitzHeight_point_le flag ⟨hc.1.trans le_self_add, le⟩ fun x _ => h.mem_ball x
  have norm_eq (v) : ‖z v‖ ^ 2 = ‖ξ‖ ^ 2 := by simp only [z, ξ, DigitUniformTuple.norm_point_sq]
  have inner_eq (v) : ⟪z v, ω⟫ = ⟪ξ, ω⟫ := by simp only [z, ξ, h.inner_point]
  have z_zero : 𝐱 I (update g i (-q i)) = z 0 := by simp [z]
  rw [z_zero, prod_insert notMem, mul_comm (q i ^ _)]
  exact htSubExcess_le_of_farFibre_eq (chain.far i) pos (h.factor_mem i).1 apart log_le x_eq x_le
    fibre norm_eq inner_eq tame hc.2 infty nodes

omit h hj [Fintype ι] in
theorem exists_update_eq_mul {i}
    (near : ∀ l ∉ insert i I, ∃ N ∈ logHouseBall ⊥ S.U, g l = (q l : 𝓞 F) * N) (v : Fin K) :
    ∀ l ∉ I, ∃ N ∈ logHouseBall ⊥ S.U, update g i (-(v + 1) * q i) l = (q l : 𝓞 F) * N := by
  intro l hl
  obtain rfl | ne := eq_or_ne l i
  · refine ⟨_, neg_mem_logHouseBall (natCast_mem_logHouseBall (k := v + 1) ?_), by simp [mul_comm]⟩
    grw [v.is_le, Nat.cast_succ, Nat.cast_pow]
    exact (S.sq_le_exp S.scales.le_monomial).trans' S.scales.le_monomial
  · simpa [ne] using near l (by simp [hl, ne])

theorem htSubExcess_jets_le (far : ∀ i ∈ I, g i = t i)
    (near : ∀ i ∉ I, ∃ N ∈ logHouseBall ⊥ S.U, g i = (q i : 𝓞 F) * N) (one_le : 1 ≤ c)
    (le : c + #I * S.U ^ 11 ≤ S.U ^ 13) : htSubExcess c (𝐪 I) ω (𝐱 I g) ≤ (#I + 1) * S.θ := by
  induction I using Finset.induction_on_min generalizing g c with
  | empty =>
    choose N hN eq using fun i => near i (by simp)
    simpa [funext eq, htSubExcess_one] using! h.lipschitzHeight_jets_mul_le chain hN ⟨one_le,
      (le_self_add.trans le).trans (S.scales.le_monomial (x := S.U ^ 13) (y := S.U ^ 14))⟩
  | insert i I least ih =>
    have notMem : i ∉ I := fun mem => (least i mem).false
    have kept (s l) (hl : l ∈ I) : update g i s l = t l := by
      rw [update_of_ne (least l hl).ne', far l (by simp [hl])]
    rw [card_insert_of_notMem notMem, Nat.cast_succ] at le ⊢
    have step := h.htSubExcess_insert_le chain hj least ⟨one_le, le_self_add.trans le⟩ fun v =>
      ih (kept _) (exists_update_eq_mul near v) (one_le.trans le_self_add) (le.trans_eq' (by ring))
    grw [← BusemannPairing.defect_nonneg, ← far i (by simp), update_eq_self] at step
    linear_combination step

theorem defect_le {i}
    (near : ∀ l ∉ insert i (∅ : Finset ι), ∃ N ∈ logHouseBall ⊥ S.U, g l = (q l : 𝓞 F) * N) :
    letI ξ (s) := (E (update g i s)).point A
    (S.divisorPairing (t i + q i)).defect (ξ (t i)) (ξ (-q i)) ≤ S.J / S.U ^ 7 := by
  set y := (E (update g i (t i))).point A
  set z := (E (update g i (-q i))).point A
  set P := S.divisorPairing (t i + q i)
  let x := 𝐱 (insert i ∅) (update g i (t i))
  have nodes (v : Fin K) : htSubExcess (1 + S.U ^ 11) (𝐪 ∅) ω
      (𝐱 ∅ (update g i (-((v : ℕ) + 1) * q i))) ≤ S.θ := by
    refine (h.htSubExcess_jets_le chain hj (by simp) (exists_update_eq_mul near v) le_self_add
      ?_).trans_eq (by simp)
    simpa using! S.scales.le_monomial (x := 1 + S.U ^ 11) (y := S.U ^ 13)
  have step : htSubExcess 1 (𝐪 (insert i ∅)) ω x + P.defect x z ≤ S.θ + S.θ := by
    rw [show z = 𝐱 ∅ (update g i (-q i)) by simp [z]]
    exact h.htSubExcess_insert_le chain hj (by simp)
      ⟨le_rfl, S.scales.le_monomial (x := 1) (y := S.U ^ 13)⟩ nodes
  have general : -htSubExcess 1 (𝐪 (insert i ∅)) ω x ≤ S.J / S.U ^ 11 * ‖x‖ :=
    neg_htSubExcess_le ((h.log_prod_le chain _).trans S.scales.le_monomial) h.ht_le h.norm_le x
  let ν := meanLogAbs ((t i + q i : 𝓞 F) : F)
  have longer : ν * ‖y‖ ^ 2 ≤ ν * ‖x‖ ^ 2 := by
    simp only [x, y, DigitUniformTuple.norm_point_sq]
    exact mul_le_mul_of_nonneg_left (profileInner_mono (fun _ => isCompactlySupported _)
      (by simp [Pi.le_def]) (by simp [Pi.le_def])) P.weight_nonneg
  have moved : P.pair x z - P.pair y z ≤ ν * ‖z‖ * dist x y := P.pair_sub_pair_le_mul_dist_left ..
  have errors : 2 * S.θ + S.J / S.U ^ 11 * ‖x‖ + ν * ‖z‖ * dist x y ≤ S.J / S.U ^ 7 := by
    have ν_le : ν ≤ S.W ^ 2 * S.J + 1 := by
      grw [← chain.log_le i]
      simpa [ν, add_comm] using le_of_abs_le
        ((chain.far i).abs_meanLogAbs_evalLocalParameter_sub_le («K» := 1) (some 0))
    have J_pos := S.J_pos
    grw [h.dist_point_le, ν_le, (E _).norm_point_le (h.isModerate_add_sum _),
      (E _).norm_point_le h.isModerate_jetWeight]
    · exact S.scales.le_monomial
    all_goals positivity [norm_nonneg z, P.weight_nonneg]
  calc P.defect y z
    _ ≤ P.defect x z + ν * ‖z‖ * dist x y := by
        unfold BusemannPairing.defect
        linear_combination moved + longer / 2
    _ ≤ 2 * S.θ + S.J / S.U ^ 11 * ‖x‖ + ν * ‖z‖ * dist x y := by linear_combination step + general
    _ ≤ S.J / S.U ^ 7 := errors

include chain in
theorem lipschitzHeight_le_excess {z : γ → 𝓞 F} {D : 𝓞 F} (hD : D ≠ 0)
    (presents : ∀ β, Interpolates k (fun i => (t i / q i : F)) (Ψ β) (z β / D))
    {W : S.DigitUniformTuple (LowExponent ι d k)} {o : LowExponent ι d k} (ho : o.1 = 0)
    (eq : ∀ x, W x = (fun e => D * T x (.inl e)) + Pi.single o (∑ β, z β * T x (.inr β)))
    (hc : c ∈ Set.Icc (1 : ℝ≥0) (S.W ^ 3)) : letI s := W.point (risingWeight γ j c)
    lipschitzHeight (3 * S.Λ) 0 s ≤ (S.divisorPairing (𝐪 univ : ℕ)).excess s ω + S.J / S.U ^ 2 := by
  let y := (E t).point A
  let z := (E t).point (c • flagWeight 0)
  have split := calc W.point (risingWeight γ j c)
    _ = (E t).point (A + c • flagWeight 0) := (chain.point_lowJets hD presents ho eq
        (by simp [flagWeight, jetWeight]) (monotone_risingWeight hc.1)).symm
    _ = y ∔ z := DigitUniformTuple.point_add ..
  have z_eq := calc z
    _ = c • (E t).point (flagWeight 0) := DigitUniformTuple.point_smul ..
    _ = c • W.point (flagWeight (0 : γ → _) ∘ .inl) := by
        rw [chain.point_lowJets hD presents ho eq (by simp [flagWeight])
          fun _ _ le => smul_mono (Nat.cast_le.2 (degree_mono le)) le_rfl]
    _ = T.point (c • flagWeight 0) := by rw [point_flagWeight_zero hD ho eq, T.point_smul]
  have low : lipschitzHeight (5 * S.Λ) 0 z ≤ S.θ := by
    have le (x) : flagWeight 0 x ≤ C x := smul_mono (by cases x <;> simp) le_rfl
    have moderate : S.IsModerate (c • flagWeight 0 : LowExponent ι d k ⊕ γ → _) :=
      ⟨h.card_le_U, fun x => (smul_mono le_rfl (le x)).trans ((h.isModerate_smul hc.2).le x)⟩
    rw [z_eq]
    exact lipschitzHeight_point_le moderate
      ⟨by norm_num, S.scales.le_monomial (x := 5) (y := S.U ^ 14)⟩ fun x _ => h.mem_ball x
  have product : ⟪y ∔ z, ω⟫ = ⟪y, ω⟫ + ⟪z, ω⟫ := by
    rw [← DigitUniformTuple.point_add, h.inner_point, h.inner_point, h.inner_point,
      ← profileInner_add_left fun x => isCompactlySupported (_ + _)]
    rfl
  set P := S.divisorPairing (𝐪 univ : ℕ)
  let ν := meanLogAbs (((𝐪 univ : ℕ) : 𝓞 F) : F)
  let x := 𝐱 univ t
  have grows : ⟪y, ω⟫ ≤ ⟪x, ω⟫ := by
    rw [show x = _ from h.point_add_smul .., inner_coneAdd_smul_self]
    exact le_add_of_nonneg_right (by positivity)
  have at_x : htSubExcess 5 (𝐪 univ) ω x ≤ (Fintype.card ι + 1) * S.θ := by
    refine h.htSubExcess_jets_le chain hj (by simp) (by simp) (by norm_num) ?_
    grw [card_univ, h.card_le_W]
    exact S.scales.le_monomial (x := 5 + S.W * S.U ^ 11) (y := S.U ^ 13)
  have moved : IsLocalSum S.Λ (P.pair · ω) := isLocalSum_divisorPairing <| show ν * _ ≤ _ by
    grw [h.norm_le, show ν ≤ _ from (meanLogAbs_natCast _).trans_le (h.log_prod_le chain _)]
    exacts [S.scales.le_monomial, P.weight_nonneg]
  let H := lipschitzHeight (3 * S.Λ + S.Λ) (P.pair · ω)
  have back (w) : H w ≤ lipschitzHeight (5 * S.Λ) 0 w - P.pair w ω :=
    moved.lipschitzHeight_le_sub (le_of_eq (by ring))
  have at_y := calc H y
    _ ≤ H x + (3 * S.Λ + S.Λ) * dist y x := lipschitzHeight_le_add_dist
    _ ≤ (Fintype.card ι + 1) * S.θ - ν * ⟪x, ω⟫ + 4 * S.Λ * dist y x := by
        unfold htSubExcess BusemannPairing.excess at at_x
        linear_combination back x + at_x
    _ ≤ (Fintype.card ι + 1) * S.θ - ν * ⟪y, ω⟫ + 4 * S.Λ * dist y x := by
        linear_combination mul_le_mul_of_nonneg_left grows P.weight_nonneg
  have at_z := calc H z
    _ ≤ lipschitzHeight (5 * S.Λ) 0 z - P.pair z ω := back z
    _ ≤ S.θ - ν * ⟪z, ω⟫ := by grw [low, ← P.inner_le z]
  have errors : (Fintype.card ι + 2) * S.θ + 4 * S.Λ * dist y x ≤ S.J / S.U ^ 2 := by
    have θ_pos := S.θ_pos
    grw [dist_comm, h.dist_point_le, h.card_le_W]
    exact S.scales.le_monomial
  rw [split]
  calc lipschitzHeight (3 * S.Λ) 0 (y ∔ z)
    _ ≤ P.pair (y ∔ z) ω + H (y ∔ z) := sub_le_iff_le_add'.1 moved.lipschitzHeight_sub_le
    _ ≤ P.pair (y ∔ z) ω + (H y + H z) := add_le_add_right lipschitzHeight_coneAdd_le _
    _ ≤ P.pair (y ∔ z) ω - ν * (⟪y, ω⟫ + ⟪z, ω⟫) + S.J / S.U ^ 2 := by
        linear_combination at_y + at_z + errors
    _ = P.excess (y ∔ z) ω + S.J / S.U ^ 2 := by rw [BusemannPairing.excess, product]

end IsSmallSystem

end DigitHeight.HeightScales
