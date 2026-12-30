import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Interpolation
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Pairing
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial MetricLattice WittJet ValuedModule RankModule Set
open WittVector (ofPadicInt)

noncomputable section

namespace LocalComparison.DistributionModel

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] [IsPrimeFieldClosure K p] {M : RankModule K} {S : Margins}
  (X : DistributionModel p dep M S) {m : M.Carrier} {G : JetRing K dep} {A : M.Sub Unit}
  {β : WittIndex dep} {E : WittIndex dep → WittIndex dep →₀ ℕ} {z : ι → WittVector p K} {θ : ℝ}

section

local notation "w" => normalizedWeight p (dep := dep)
local notation "wt" => Finsupp.weight (R := ℕ) w
local notation:max "𝐗[" z "]^" I:max => WittJet.translate dep (-z) (monomial I (1 : K))

section

variable (k : WittIndex dep → Fin (p ^ (S.a + 1) + 1))

abbrev jointTranslation (η : WittIndex dep → ι → WittVector p K) : Module.End K M.Carrier :=
  X.projectedProduct (lastPoint p) k fun β =>
    (X.translation β (axisPoint p β 1) / X.translation β (η β)).val

variable (E z) in
abbrev jointTaylor : Module.End K M.Carrier :=
  X.projectedProduct (lastPoint p) k fun β => X.taylor β z (E β)

theorem jointTranslation_eq_sum (z η) :
    X.jointTranslation k η = ∑ E ∈ Fintype.piFinset (X.taylor · z |>.support),
      (∏ β, eval K dep (-z + η β) (monomial (E β) 1)) • X.jointTaylor E z k := by
  simpa [polynomialMap_taylor] using
    map_polynomialMap (X.projectedProduct (lastPoint p) k) (X.taylor · z) (-z + η ·)

end

variable (p dep K S) in
structure DualityTest where
  level : WittIndex dep → Fin (p ^ (S.a + 1) + 1)
  ne_last : ∀ β, level β ≠ .last _
  measure : (ι → WittVector p K) × (WittIndex dep → ι → WittVector p K) →₀ K
  isPairingMeasure : IsPairingMeasure (S.N - S.margin) (3 * S.Δ) (level ·) .univ measure

include X in
theorem exists_dualityTest {k : WittIndex dep → Fin (p ^ (S.a + 1) + 1)} (ne : ∀ β, k β ≠ .last _)
    (large : ∀ β, S.N ≤ k β + 1 + S.Δ) : ∃ t : DualityTest p dep K S, t.level = k := by
  have hS := X.isAdmissible
  have one_le := hS.one_le_Δ
  have range (β) : (k β : ℝ) ∈ Icc 0 (p ^ (S.a + 1) - 1 : ℝ) :=
    ⟨(k β).1.cast_nonneg, le_sub_iff_add_le.2 (mod_cast Fin.val_lt_last (ne β))⟩
  choose ν hν using fun β =>
    exists_isNearlyApolar K (δ := 3 * S.Δ) (range β) (by linarith [hS.pow_le_Δ]) β
  obtain ⟨μ, hμ⟩ := exists_isPairingMeasure hν (by positivity) (T := .univ) (c := S.N - S.margin)
    (by simp [isLowerSet_univ]) fun β => by linarith [large β, X.card_mul_le .univ, X.ten_mul_delta_le_margin]
  exact ⟨⟨k, ne, μ, hμ⟩, rfl⟩

variable (t : DualityTest p dep K S)

abbrev unseen : Submodule K M.Carrier := (⨆ β, (X.total β).step S.Δ).toSubmodule

def test : JetRing K dep →ₗ[K] Module.End K M.Carrier :=
  t.measure.linearCombination K fun x =>
    (eval K dep x.1).toLinearMap.smulRight (X.jointTranslation t.level x.2)

theorem test_apply (z) : X.test t G m = ∑ E ∈ Fintype.piFinset (X.taylor · z |>.support),
    integral p G (fun β => 𝐗[z]^(E β)) .univ t.measure • X.jointTaylor E z t.level m := by
  simp only [test, integral, Finsupp.linearCombination_apply, Finsupp.sum,
    X.jointTranslation_eq_sum _ z]
  simp [eval_translate_eq_eval_add, Finset.smul_sum, Finset.sum_smul, smul_smul,
    Finset.sum_comm (s := t.measure.support)]

theorem mem_unseen (hA : A ∈ X.blockSubspaces β) (hm : m ∈ A.toSubmodule)
    (maps : ∀ v ∈ A.toSubmodule, X.level β (lastPoint p β) (t.level β) (X.taylor β z (E β) v) ∈
      ((X.total β).step S.Δ).toSubmodule) : X.jointTaylor E z t.level m ∈ X.unseen :=
  le_iSup (fun β => (X.total β).step S.Δ) β <|
    projectedProduct_mem (fun _ => X.taylor_mem_raising.1.1) hA X.step_total_mem maps hm

theorem mem_unseen_of_le_weight
    (hm : m ∈ ((X.y β).step (t.level β + 1 - wt (E β))).toSubmodule) :
    X.jointTaylor E z t.level m ∈ X.unseen := by
  refine X.mem_unseen t X.step_y_mem hm fun v hv => ?_
  have low (l : Fin _) (le : (l : ℝ) + wt (E β) ≤ t.level β) : X.level β 0 l v = 0 := by
    have le' : l ≤ t.level β := mod_cast le.trans' (le_add_of_nonneg_right (weight_nonneg _))
    exact X.step_le_ker (ne_top_of_le_ne_top (t.ne_last β) le') (by linarith) hv
  rw [level_apply_eq_zero X.taylor_mem_raising.2 low]
  exact zero_mem _

theorem mem_unseen_of_order_le (hm : m ∈ (X.distributionsUpTo β (z β.1) θ).toSubmodule)
    (le : θ + wt (E β) + 2 * S.Δ ≤ t.level β) : X.jointTaylor E z t.level m ∈ X.unseen :=
  X.mem_unseen t X.distributionsUpTo_mem hm fun _ hv => (X.total β).antitone_step (by linarith)
    (X.level_mem_step_total (t.ne_last β) (X.taylor_mem_raising.1.2 hv))

theorem monomial_mem_of_notMem_unseen (seen : X.jointTaylor E z t.level m ∉ X.unseen) (β) :
    monomial (E β) (1 : K) ∈ supportedWeightLE p K (Iic β) (t.level β) := by
  have ne : X.level β (lastPoint p β) (t.level β) * X.taylor β z (E β) ≠ 0 := fun zero =>
    have empty : X.jointTaylor E z t.level = 0 := projectedProduct_eq_zero zero
    seen (empty ▸ zero_mem _)
  exact monomial_mem_supportedWeightLE.2 ⟨X.taylor_mem_raising.2.1 (right_ne_zero_of_mul ne),
    le_of_not_gt (ne <| level_mul_eq_zero X.taylor_mem_raising.2 ·)⟩

def annihilator (A : M.Sub Unit) : Submodule K (JetRing K dep) :=
  normalizedWeightLE p K dep 1 (S.N - S.margin) ⊓
    ⨅ t, A.toSubmodule.orthogonalBilin ((X.test t).flip.compr₂ X.unseen.mkQ)

theorem mem_annihilator : G ∈ X.annihilator A ↔ G ∈ normalizedWeightLE p K dep 1 (S.N - S.margin) ∧
    ∀ t, ∀ m ∈ A.toSubmodule, X.test t G m ∈ X.unseen := by
  simp [annihilator, -Sub.mem_toSubmodule]

variable (low : G ∈ normalizedWeightLE p K dep 1 (S.N - S.margin))
include low

theorem mem_annihilator_of_forall_le {a : WittIndex dep → ℝ} (sign : 0 ≤ a ∨ z = 0)
    (abs_le : ∀ β, |a β| ≤ 1) (anti : Antitone a) (order : G ∈ vanishingOrderGE z (a * w) θ)
    (mem : ∀ (t : DualityTest p dep K S) (E : _ → _ →₀ ℕ),
      θ ≤ ∑ β, a β * (t.level β + 1 - wt (E β)) + 7 / 10 * S.margin →
      A.toSubmodule ≤ X.unseen.comap (X.jointTaylor E z t.level)) : G ∈ X.annihilator A := by
  refine X.mem_annihilator.2 ⟨low, fun t m hm => X.test_apply t z ▸ sum_mem fun E _ => ?_⟩
  by_cases zero : integral p G (fun β => 𝐗[z]^(E β)) .univ t.measure = 0
  · simp [zero]
  by_cases seen : X.jointTaylor E z t.level m ∈ X.unseen
  · exact Submodule.smul_mem _ _ seen
  refine absurd (mem t E ?_ hm) seen
  have block := X.monomial_mem_of_notMem_unseen t seen
  have light (β) : 𝐗[z]^(E β) ∈ supportedWeightLE p K (Iic β) (t.level β) :=
    translate_mem_supportedWeightLE (.Iic β) _ (block β)
  have factor (β) : a β * wt (E β) ≤ (E β).weight (a * w) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.mul_apply, mul_smul_comm]
    gcongr with γ hγ
    exacts [(normalizedWeight_pos γ).le, anti ((monomial_mem_supportedWeightLE.1 (block β)).1 γ hγ)]
  calc θ ≤ ∑ β, (a β * t.level β + 2 * (3 * S.Δ) - (E β).weight (a * w)) :=
        t.isPairingMeasure.le_sum ⟨by simp, low⟩ light sign abs_le order
          (fun _ => monomial_mem_vanishingOrderGE) zero
    _ ≤ ∑ β, (a β * (t.level β + 1 - wt (E β)) + 7 / 10 * (10 * S.Δ)) :=
        Finset.sum_le_sum fun β _ => by
          linarith [factor β, neg_le_of_abs_le (abs_le β), X.isAdmissible.one_le_Δ]
    _ ≤ _ := by
        grw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_left_comm, X.card_mul_le]

theorem mem_annihilator_of_weight_le {τ : ι → ℝ} (hτ : τ ∈ Icc 0 1) {γ : ℝ}
    (heavy : ∀ c : _ → ℝ, ∑ β : WittIndex dep, τ β.1 * c β + S.Δ ≤ γ → A ≤ ⨆ β, (X.y β).step (c β))
    (hG : G ∈ normalizedWeightLE p K dep τ (γ - S.margin)) : G ∈ X.annihilator A := by
  have order : G ∈ vanishingOrderGE (p := p) 0 ((-τ ·.1) * w) (S.margin - γ) := fun L hL => by
    simpa [Finsupp.weight_eq_sum, coordWeight, baseWeight, div_eq_mul_inv, mul_left_comm] using
      neg_le_neg (mem_weightLE.1 hG L (by simpa using! hL))
  have abs_le (β : WittIndex dep) : |-τ β.1| ≤ 1 := by simpa [abs_of_nonneg (hτ.1 _)] using hτ.2 β.1
  refine X.mem_annihilator_of_forall_le low (.inr rfl) abs_le (by rintro _ _ ⟨⟩; rfl) order
    fun t E le => ?_
  let c (β) := t.level β + 1 - wt (E β)
  have small : ∑ β : WittIndex dep, τ β.1 * c β + S.Δ ≤ γ := by
    simp only [neg_mul, Finset.sum_neg_distrib] at le
    linarith [X.ten_mul_delta_le_margin, X.Δ_pos]
  grw [Sub.toSubmodule_le_toSubmodule.2 (heavy c small), toSubmodule_iSup, iSup_le_iff]
  exact fun β _ => X.mem_unseen_of_le_weight t

theorem mem_annihilator_distributionsAt {T : Finset (WittIndex dep)}
    (hT : IsLowerSet (T : Set (WittIndex dep)))
    (order : G ∈ vanishingOrderGE z ((T : Set _).indicator w) (T.card * θ + 2 * S.margin)) :
    G ∈ X.annihilator (X.distributionsAt T z θ) := by
  have anti : Antitone (if · ∈ T then (1 : ℝ) else 0) := fun γ β le => by
    by_cases mem : β ∈ T <;> simp [mem, ite_nonneg, show β ∈ T → γ ∈ T from hT le]
  have weights : (T : Set _).indicator w = (if · ∈ T then 1 else 0) * w := by
    simp [funext_iff, indicator_apply]
  refine X.mem_annihilator_of_forall_le low (.inl fun β => by positivity) (by grind) anti
    (weights ▸ order) fun t E le m hm => ?_
  obtain ⟨β, hβ, light⟩ := Finset.exists_lt_of_sum_lt <| calc
    ∑ β ∈ T, (θ + 10 * S.Δ) < T.card * θ + 2 * S.margin - 7 / 10 * S.margin := by
        rw [Finset.sum_const, nsmul_eq_mul]
        linarith [X.ten_mul_delta_le_margin, X.card_mul_le T, X.Δ_pos]
    _ ≤ ∑ β ∈ T, (t.level β + 1 - wt (E β)) := by simpa using le
  exact X.mem_unseen_of_order_le t (X.distributionsAt_le hβ hm)
    (by linarith [X.isAdmissible.one_le_Δ])

theorem test_sub_smul_mem (hm : m ∈ (X.distributionsAt .univ 0 0).toSubmodule) :
    X.test t G m - G.coeff 0 • X.projectedProduct (lastPoint p) t.level 1 m ∈ X.unseen := by
  have one : X.projectedProduct (lastPoint p) t.level 1 m =
      ∑ E ∈ Fintype.piFinset (X.taylor · 0 |>.support),
        (∏ β, eval K dep (axisPoint p β (1 : K)) (monomial (E β) 1)) •
          X.jointTaylor E 0 t.level m := by
    simpa [jointTranslation, Pi.one_def] using
      congr($(X.jointTranslation_eq_sum t.level 0 (axisPoint p · 1)) m)
  rw [X.test_apply t 0, one, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine sum_mem fun E _ => ?_
  rw [smul_smul, ← sub_smul]
  by_cases seen : X.jointTaylor E 0 t.level m ∈ X.unseen
  · exact Submodule.smul_mem _ _ seen
  have heavy (β) : t.level β - 3 * S.Δ ≤ wt (E β) := le_of_not_ge fun le =>
    seen (X.mem_unseen_of_order_le t (X.distributionsAt_le (Finset.mem_univ β) hm)
      (by linarith [X.Δ_pos]))
  simp only [neg_zero, WittJet.translate_zero]
  rw [t.isPairingMeasure.integral_eq
    ⟨by simp, low⟩ (X.monomial_mem_of_notMem_unseen t seen) fun β =>
    weightGE_anti (heavy β) (monomial_mem_weightGE ..), sub_self, zero_smul]
  exact zero_mem _

omit low in
theorem distributionsAt_inf_le_highSpan (kills : G ∈ X.annihilator A) (ne : G.coeff 0 ≠ 0) :
    X.distributionsAt .univ 0 0 ⊓ A ≤ X.highSpan := by
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm => ?_
  obtain ⟨source, mem⟩ := Sub.mem_inf.1 hm
  obtain ⟨low, killed⟩ := X.mem_annihilator.1 kills
  obtain ⟨inside, order⟩ := Sub.mem_inf.1 source
  have block (β) : 1 ∈ X.blockOperators β := one_mem _
  let e (k) := X.projectedProduct (lastPoint p) k 1 m
  suffices ∀ k, e k ∈ X.highSpan.toSubmodule by
    simpa [Pi.one_def] using X.mem_of_forall_projectedProduct_mem _ this
  intro k
  by_cases! top : ∃ β, k β = .last _
  ·
    obtain ⟨β, top⟩ := top
    have heavy : e k ∈ ((X.y β).step (p ^ (S.a + 1))).toSubmodule := by
      simpa only [top, Fin.val_last, Nat.cast_pow] using!
        projectedProduct_mem_step_y (ω := k) block inside β
    exact le_iSup_of_le (f := X.highPart) β le_sup_left heavy
  by_cases! small : ∃ β, k β + 1 + S.Δ ≤ S.N
  ·
    obtain ⟨β, small⟩ := small
    have total : m ∈ ((X.total β).step (-0 + 0)).toSubmodule :=
      (X.x β 0).step_inf_step_le_step_coneAdd _ _ _ <| Sub.mem_inf.2
        ⟨Sub.mem_finset_inf.1 order β (Finset.mem_univ β), mem_iInf.1 inside β⟩
    have sharp : e k ∈ ((X.x β (lastPoint p β)).step (S.Δ - S.N)).toSubmodule :=
      projectedProduct_mem block X.step_total_mem X.step_x_mem (fun _ hv =>
        X.level_mem_step_x_of_total (top β) ((X.total β).antitone_step (by linarith) hv)) total
    exact le_iSup_of_le (f := X.highPart) β (le_sup_of_le_right le_sup_left) sharp
  obtain ⟨t, rfl⟩ := X.exists_dualityTest top fun β => (small β).le
  have multiple : G.coeff 0 • e t.level ∈ X.unseen := by
    simpa only [sub_sub_cancel] using sub_mem (killed t m mem) (X.test_sub_smul_mem t low source)
  have le : ⨆ β, (X.total β).step S.Δ ≤ X.highSpan :=
    iSup_mono fun _ => le_sup_of_le_right le_sup_right
  exact le ((Submodule.smul_mem_iff _ ne).1 multiple)

end

local notation "δ" => 10 * Margins.Δ S

open RealFiltration EuclideanCone WittVanishing.DistributionFiltrations in
def jetDuality {M : RankModule (AlgebraicClosure (ZMod p))} (H : DistributionModel p dep M S)
    {P : WittVanishing.DistributionFiltrations dep (ι → ℤ_[p]) (M.Sub Unit)} {z : ι → ℤ_[p]} {v : ℝ}
    (card_eq : Fintype.card (WittIndex dep) = S.b) (q_eq : P.q = S.ρ / 2)
    (x_eq : ∀ w β c, (H.x β (ofPadicInt p _ (w β.1 - z β.1))).step c = (P.x w β).step (c / S.σ))
    (y_eq : ∀ β c, (H.y β).step c = (P.y (Pi.single β 1)).step (c / S.σ))
    (sum : ∀ b, P.y b = coneSum .univ fun β => b β • P.y (Pi.single β 1))
    (large : ∀ k ≤ S.Δ / 8, ∀ k' ≤ S.Δ / 8,
      v ≤ relVal ((H.translate (-P.A · * δ) (-P.B · * δ)).distributionsAt .univ 0 0)
        (H.translate (k - P.A · * δ) (k' - P.B · * δ)).highSpan) :
    WittVanishing.JetDuality p dep (S.ρ / 2 ^ 31) S.b δ P z (v / (40 * S.ρ)) :=
  let X (t : ℝ) := H.translate (-t * S.σ - P.A · * δ) (-t * S.σ / S.b - P.B · * δ)
  let κ := S.Δ / 8 / S.σ
  have b_pos : (0 : ℝ) < S.b := mod_cast H.isAdmissible.b_pos
  have ⟨Δ_pos, σ_pos, le_ρ⟩ :=
    And.intro H.Δ_pos (And.intro H.isAdmissible.σ_pos H.isAdmissible.le_ρ)
  have κ_pos : 0 < κ := by positivity
  have div_eq (θ) : θ / P.q = θ * δ / S.σ := by
    rw [q_eq, Margins.Δ]
    field
  have N_eq : S.ρ / 2 ^ 31 * δ = S.N := by
    rw [Margins.N, Margins.Δ]
    field
  have low_eq : (S.ρ / 2 ^ 31 - S.b) * δ = S.N - S.margin := by rw [sub_mul, N_eq]
  have x_eq (t w β θ) : ((X t).x β (ofPadicInt p _ (w β.1 - z β.1))).step (-(θ * δ)) =
      (P.x w β).step (t - (θ - P.A β) / P.q) :=
    (x_eq ..).trans (congrArg _ (by rw [div_eq]; field))
  have y_eq (t β c) :
      ((X t).y β).step c = (P.y (Pi.single β 1)).step (t / S.b + P.B β / P.q + c / S.σ) :=
    (y_eq ..).trans (congrArg _ (by rw [div_eq]; field))
  have steps (t) : P.ambient.step t = step 0 t ⊓ (X t).window := by
    have scaled (β) : P.y (Pi.single β S.b) = (S.b : NNReal) • P.y (Pi.single β 1) := by
      rw [sum, coneSum_eq_single (Finset.mem_univ β)] <;> simp +contextual [EuclideanCone.zero_smul]
    simp [ambient, WittVanishing.DistributionFiltrations.weightGE, Pi.single_apply,
      apply_ite, step_fold_inf,
      step_translate, window, y_eq, Finset.inf_univ_eq_iInf, card_eq, scaled, step_smul, add_div,
      neg_div, mul_div_assoc, H.isAdmissible.b_pos.ne', -Fintype.card_sigma]
  have point {t} (le : t ≤ 0) (w T θ) : (P.distributionsAt w T θ).step t =
      (X t).distributionsAt T (fun l => ofPadicInt p _ (w l - z l)) (θ * δ) := by
    simp only [WittVanishing.DistributionFiltrations.distributionsAt, step_fold_inf,
      steps, step_zero, le,
      step_translate, distributionsAt, x_eq, ite_true, top_inf_eq]
  have levels {U J} (inside : U ≤ P.ambient) (le : ∀ t ≤ 0, step U t ≤ step J t) : U ≤ J :=
    fun t => (le_or_gt t 0).elim (le t) fun lt =>
      (inside t).trans (by simp [steps, step_zero, lt.not_ge])
  have above {t γ} {ω : _ → NNReal} {c : _ → ℝ}
      (le : t + γ / P.q ≤ ∑ β, ω β * (t / S.b + c β / S.σ)) :
      ⨅ β, ((X t).y β).step (c β) ≤ (P.weightGE ω γ).step t := by
    rw [WittVanishing.DistributionFiltrations.weightGE, sum]
    simp only [y_eq]
    refine (iInf_step_le_step_coneSum_smul _).trans (antitone_step _ ?_)
    simp only [mul_add, add_div, neg_div, Finset.sum_add_distrib, Finset.sum_div,
      mul_div_assoc] at le ⊢
    linarith
  { ambient_le {ω} le := levels le_rfl fun t ht => by
      have term (β) : t / S.b ≤ ω β * (t / S.b + 0 / S.σ) := by
        simpa using le_mul_of_le_one_left (div_nonpos_of_nonpos_of_nonneg ht b_pos.le) (le β)
      refine (steps t).trans_le (inf_le_of_right_le (above ?_))
      grw [← term]
      simp [card_eq, mul_div_cancel₀, b_pos.ne', -Fintype.card_sigma]
    distributionsAt_le {_ w y} _ _ _ _ vanish heavy near :=
      levels (le_distributionsAt_iff.1 le_rfl).1 fun t ht => by
      rw [point ht]
      refine (X t).distributionsAt_le_of_forall_eval_eq_zero
        (w := fun g l => w g l - z l)
        (z := fun l => ofPadicInt p _ (y l - z l)) (fun F degree order => ?_)
          (fun r le => (above ?_).trans (heavy t))
        fun g => by simpa only [point ht, add_mul, one_mul] using near g t
      · simpa [padicEval, eval_translate_eq_eval_add, sub_eq_neg_add, Pi.add_def] using vanish _
          (translate_mem_weightLE (baseWeight_nonneg zero_le_one) (-(ofPadicInt p _ ∘ z))
            (N_eq.symm ▸ degree))
          fun g => by
            simpa [mem_vanishingOrderGE, WittJet.translate_translate, sub_eq_add_neg,
              Pi.add_def] using order g
      · simpa [Finset.sum_add_distrib, card_eq, ← Finset.sum_div, mul_div_cancel₀,
          b_pos.ne', div_eq,
          N_eq, -Fintype.card_sigma] using
          div_le_div_of_nonneg_right le σ_pos.le
    annihilator U :=
      ((X (-κ)).annihilator (U.step (-κ))).comap
        (WittJet.translate dep (ofPadicInt p _ ∘ z)).toLinearMap
    annihilator_anti _ _ le _ mem := Submodule.mem_comap.2 <| (X (-κ)).mem_annihilator.2 <|
      ((X (-κ)).mem_annihilator.1 (Submodule.mem_comap.1 mem)).imp_right
        fun kills t m hm => kills t m (le _ hm)
    annihilator_sup U U' := by
      simp only [annihilator, step_sup, Sub.toSubmodule_sup, Submodule.orthogonalBilin_sup,
        iInf_inf_eq, inf_inf_distrib_left (normalizedWeightLE ..), Submodule.comap_inf]
    le_annihilator_distributionsAt w T θ hT G hG := by
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, point (neg_nonpos.2 κ_pos.le)]
      refine mem_annihilator_distributionsAt _ ?_ hT ?_
      · exact translate_mem_weightLE (baseWeight_nonneg zero_le_one) _ (low_eq ▸ hG.2)
      · simpa [mem_vanishingOrderGE, WittJet.translate_translate, Pi.add_def, add_mul,
          mul_assoc] using! hG.1
    le_annihilator_weightGE {τ} hτ γ G hG := by
      have nonneg (l) := (τ l).coe_nonneg
      rw [Submodule.mem_comap, AlgHom.toLinearMap_apply]
      refine mem_annihilator_of_weight_le _
        (translate_mem_weightLE (baseWeight_nonneg zero_le_one) _ (low_eq ▸ hG.2)) ⟨nonneg, hτ⟩
        (fun c le => ?_) (translate_mem_weightLE (baseWeight_nonneg nonneg) _ (sub_mul γ .. ▸ hG.1))
      rw [WittVanishing.DistributionFiltrations.weightGE, sum]
      simp only [y_eq]
      refine step_coneSum_smul_le _ ?_
      grw [div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 κ_pos.le) b_pos.le]
      have paid : (∑ β : WittIndex dep, τ β.1 * c β) / S.σ + κ < γ / P.q := by
        rw [div_eq, ← add_div]
        gcongr
        linarith
      simp only [zero_add, ← mul_div_assoc, ← Finset.sum_div, neg_div, add_div, mul_add,
        Finset.sum_add_distrib]
      linarith
    le_relVal {U F} T hF kills := by
      let V := (P.distributionsAt z .univ 0).step 0
      have inside : V ≤ (X (-κ)).distributionsAt .univ 0 0 := by
        simpa [V, point, κ_pos.le, ← Pi.zero_def] using
          (P.distributionsAt z .univ 0).antitone_step (neg_nonpos.2 κ_pos.le)
      have unseen : V ⊓ U.step (-κ) ≤ (X (-κ)).highSpan := (inf_le_inf_right _ inside).trans <|
        distributionsAt_inf_le_highSpan _ kills ((constantCoeff_translate _ F).trans_ne hF)
      have k_eq : κ * S.σ = S.Δ / 8 := div_mul_cancel₀ _ σ_pos.ne'
      calc _ = v * κ := by
            simp only [κ, Margins.Δ]
            field
        _ ≤ relVal V (X (-κ)).highSpan * κ := by
            grw [large _ k_eq.le (κ * S.σ / S.b)
              (by grw [← H.isAdmissible.one_le_b, k_eq, div_one])]
            simp [V, point, X, ← Pi.zero_def]
        _ ≤ relVal V (U.step (-κ)) * κ := by
            grw [relVal_mono le_rfl unseen, inf_comm, relVal_inf_eq_of_le le_rfl]
        _ ≤ relVal (P.distributionsAt z .univ 0) U := by
            simpa using! relVal_step_mul_le _ U (-κ) κ_pos.le
        _ ≤ _ := relVal_mono (distributionsAt_anti T.subset_univ) le_rfl }

end LocalComparison.DistributionModel
