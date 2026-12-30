import Gln.ForMathlib.Polynomial.Homogeneous.Apolarity
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetDuality.Block
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Set
open Finsupp (single linearCombination)

noncomputable section

namespace WittJet

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {dep : ι → ℕ}
  {ν : K × K →₀ K} {β : WittIndex dep} {L E : WittIndex dep →₀ ℕ} {G V : JetRing K dep}
  {T : Set (WittIndex dep)} {a : WittIndex dep → ℝ} {c k δ θ θ' : ℝ} {w : ι → WittVector p K}

local notation "𝐰" => normalizedWeight p (dep := dep)
local notation "𝐏" => ι → WittVector p K
local notation:max "𝐗[" w "]^" I:max => translate dep (-w) (monomial I (1 : K))

theorem monomial_mem_vanishingOrderGE : 𝐗[w]^L ∈ vanishingOrderGE w a (L.weight a) := by
  simp [mem_vanishingOrderGE, translate_translate, monomial_mem_weightGE]

theorem map₂_mem_of_forall_monomial {W : Type*} [AddCommGroup W] [Module K W]
    (f : JetRing K dep →ₗ[K] JetRing K dep →ₗ[K] W) {A : Submodule K W} (w : 𝐏)
    (mem : ∀ L ∈ (translate dep w G).support, ∀ E ∈ (translate dep w V).support,
      f 𝐗[w]^L 𝐗[w]^E ∈ A) : f G V ∈ A := by
  have expansion (F : JetRing K dep) :
      F = ∑ I ∈ (translate dep w F).support, (translate dep w F).coeff I • 𝐗[w]^I := by
    simpa [translate_translate] using map_eq_sum (translate dep (-w)).toLinearMap
      (translate dep w F)
  rw [expansion G, expansion V]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun E hE => A.smul_mem _ <| sum_mem fun L hL => A.smul_mem _ (mem L hL E hE)

variable (ν k δ) in
structure IsNearlyApolar (u : ℝ) : Prop where
  abs_sub_le : ∀ {c e : ℕ}, c * u ≤ k - 2 * δ → e * u ≤ k → ν.moment c e ≠ 0 →
    |(c + e) * u - k| ≤ 2 * δ
  coeff_zero : ∀ {c e : ℕ}, c * u ≤ k - 2 * δ → e * u ∈ Icc (k - δ) k →
    (ν.moment c e).coeff 0 = 0 ^ c

variable (K) in
theorem exists_isNearlyApolar [Infinite K] [CharP K p] {a : ℕ}
    (hk : k ∈ Icc 0 (p ^ (a + 1) - 1 : ℝ)) (le : 3 * p ^ a ≤ δ) (β : WittIndex dep) :
    ∃ ν : K × K →₀ K, IsNearlyApolar ν k δ (𝐰 β) := by
  obtain ⟨H, unit, le_H, H_le⟩ := exists_choose_ne_zero K hk β
  have one_le : (1 : ℝ) ≤ p ^ a := mod_cast NeZero.one_le
  let r := ⌈δ + p ^ a⌉₊ * p ^ (β.2.rev : ℕ)
  obtain ⟨le_r, r_lt⟩ : r * 𝐰 β ∈ Ico (δ + p ^ a) (δ + p ^ a + 1) := by
    simpa [r, mul_assoc, pow_mul_normalizedWeight, -Fin.val_rev] using
      And.intro (Nat.le_ceil _) (Nat.ceil_lt_add_one (by linarith))
  obtain ⟨ν, hν⟩ := exists_moment_eq_zero_pow unit r
  have cancel {i j : ℕ} : i ≤ j ↔ i * 𝐰 β ≤ j * 𝐰 β := by simp [normalizedWeight_pos]
  simp only [cancel, Nat.cast_add, add_mul] at hν
  refine ⟨ν, fun hc he ne => ?_, fun hc ⟨le_e, e_le⟩ => ?_⟩
  · obtain ⟨lower, upper⟩ := (hν _ _ (by linarith) (by linarith)).1 ne
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact (hν _ _ (by linarith) (by linarith)).2 (by linarith)

variable [DecidableEq ι]

variable (ν β) in
def axisPairing : JetRing K dep →ₗ[K] JetRing K dep →ₗ[K] JetRing K dep :=
  ν.linearCombination K fun s =>
    (LinearMap.mul K _).compl₁₂ (substitute β s.1).toLinearMap (substitute β s.2).toLinearMap

theorem axisPairing_apply : axisPairing ν β G V =
    ∑ s ∈ ν.support, ν s • (substitute β s.1 G * substitute β s.2 V) := by
  simp [axisPairing, Finsupp.linearCombination_apply, Finsupp.sum]

theorem axisPairing_mem_supported (hG : G ∈ supported K T) (hV : V ∈ supported K T) :
    axisPairing ν β G V ∈ supported K (T \ {β}) := by
  rw [axisPairing_apply]
  exact sum_mem fun s _ => Subalgebra.smul_mem _
    (mul_mem (substitute_mem_supported _ hG) (substitute_mem_supported _ hV)) _

theorem axisPairing_monomial (hL : ∀ v ∈ L.support, ¬β < v) (hE : ∀ v ∈ E.support, ¬β < v) :
    axisPairing ν β 𝐗[w]^L 𝐗[w]^E =
      (ν.moment (L β) (E β)).aeval (translate dep (-w) (X β : JetRing K dep) - X β) *
        (𝐗[w]^(L.erase β) * 𝐗[w]^(E.erase β)) := by
  simp only [axisPairing_apply, substitute_translate_monomial _ _ hL,
    substitute_translate_monomial _ _ hE, mul_mul_mul_comm _ 𝐗[w]^(L.erase β)]
  simp [Finsupp.moment, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]

namespace IsNearlyApolar

variable (hν : IsNearlyApolar ν k δ (normalizedWeight p β))
  (hG : G ∈ supportedWeightLE p K (Ioi β)ᶜ c) (le : c ≤ k - 2 * δ)
  (hV : V ∈ supportedWeightLE p K (Ioi β)ᶜ k)
include hν hG le hV

theorem coeff_zero_axisPairing (order : V ∈ weightGE K 𝐰 (k - δ)) :
    (axisPairing ν β G V).coeff 0 = G.coeff 0 * eval K dep (axisPoint p β 1) V := by
  have dirac := calc (axisPairing (single (0, 1) 1) β G V).coeff 0
    _ = eval K dep (0 : 𝐏) (substitute β 0 G) * eval K dep (0 : 𝐏) (substitute β 1 V) := by
        simp [axisPairing, eval_zero, ← CompatibilityTheory.MvPolynomial.constantCoeff_eq]
    _ = G.coeff 0 * eval K dep (axisPoint p β 1) V := by
        congr 1
        · simp [eval_zero, ← CompatibilityTheory.MvPolynomial.constantCoeff_eq, substitute, hom_bind₁, Function.update_apply,
            apply_ite]
        · simp [eval_updateCoord]
  let ν' := ν - single (0, 1) 1
  have linear : (axisPairing ν' β G V).coeff 0 =
      (axisPairing ν β G V).coeff 0 - (axisPairing (single (0, 1) 1) β G V).coeff 0 := by
    simp [ν', axisPairing]
  suffices zero : (axisPairing ν' β G V).coeff 0 = 0 by linear_combination zero - linear + dirac
  refine map₂_mem_of_forall_monomial (axisPairing ν' β) (A := (lcoeff K 0).ker) (0 : 𝐏)
    fun L hL E hE => ?_
  show (axisPairing ν' β 𝐗[(0 : 𝐏)]^L 𝐗[(0 : 𝐏)]^E).coeff 0 = 0
  rw [translate_zero] at hL hE
  obtain ⟨top, light⟩ := mem_supportedWeightLE.1 hG L hL
  obtain ⟨top', light'⟩ := mem_supportedWeightLE.1 hV E hE
  have value : (axisPairing ν' β 𝐗[(0 : 𝐏)]^L 𝐗[(0 : 𝐏)]^E).coeff 0 =
      (ν'.moment (L β) (E β)).coeff 0 *
        (constantCoeff (monomial (L.erase β) 1) * constantCoeff (monomial (E.erase β) 1)) := by
    rw [axisPairing_monomial top top']
    simp [← CompatibilityTheory.MvPolynomial.constantCoeff_eq, ← Polynomial.coeff_zero_eq_aeval_zero', -monomial_mul_monomial]
  rw [value]
  by_cases pure : E.erase β = 0
  ·
    have weight : E β * 𝐰 β = E.weight 𝐰 := by
      simpa [pure, eq_sub_iff_add_eq] using Finsupp.weight_erase 𝐰 E β
    have moment : (ν.moment (L β) (E β)).coeff 0 = 0 ^ L β :=
      hν.coeff_zero (by grw [mul_normalizedWeight_le, light, le])
        (weight ▸ ⟨mem_weightGE.1 order E hE, light'⟩)
    have zero : (ν'.moment (L β) (E β)).coeff 0 = 0 := by
      rw [map_sub, Polynomial.coeff_sub, moment]
      simp [Finsupp.moment, Polynomial.coeff_zero_eq_eval_zero]
    rw [zero, zero_mul]
  ·
    simp [constantCoeff_monomial, pure]

theorem axisPairing_mem_vanishingOrderGE (sign : 0 ≤ a ∨ w = 0) (abs_le : |a β| ≤ 1)
    (order : G ∈ vanishingOrderGE w (a * 𝐰) θ) (order' : V ∈ vanishingOrderGE w (a * 𝐰) θ') :
    axisPairing ν β G V ∈ vanishingOrderGE w (a * 𝐰) (θ + θ' - (a β * k + 2 * δ)) := by
  refine map₂_mem_of_forall_monomial _ w fun L hL E hE => ?_
  have lower := (IsUpperSet.Ioi β).compl
  obtain ⟨top, light⟩ := mem_supportedWeightLE.1 (translate_mem_supportedWeightLE lower w hG) L hL
  obtain ⟨top', light'⟩ := mem_supportedWeightLE.1 (translate_mem_supportedWeightLE lower w hV) E hE
  rw [axisPairing_monomial top top']
  by_cases zero : ν.moment (L β) (E β) = 0
  · simp [zero]
  have near : |(L β + E β) * 𝐰 β - k| ≤ 2 * δ := hν.abs_sub_le
    (by grw [mul_normalizedWeight_le, light, le]) (by grw [mul_normalizedWeight_le, light']) zero
  have lost : a β * ((L β + E β) * 𝐰 β - k) ≤ 2 * δ := by
    grw [le_abs_self (_ * _), abs_mul, abs_le, near, one_mul]
  have rest : θ + θ' - (a β * k + 2 * δ) ≤
      0 + ((L.erase β).weight (a * 𝐰) + (E.erase β).weight (a * 𝐰)) := by
    simp only [Finsupp.weight_erase, Pi.mul_apply]
    linarith [mem_weightGE.1 order L hL, mem_weightGE.1 order' E hE]
  refine vanishingOrderGE_anti rest (SetLike.mul_mem_graded ?moment
    (SetLike.mul_mem_graded monomial_mem_vanishingOrderGE monomial_mem_vanishingOrderGE))
  obtain nonneg | rfl := sign
  · exact mem_vanishingOrderGE_zero (mul_nonneg nonneg fun v => (normalizedWeight_pos v).le)
  · simpa [← Polynomial.coeff_zero_eq_aeval_zero'] using
      SetLike.algebraMap_mem_graded (vanishingOrderGE (0 : 𝐏) (a * 𝐰)) _

theorem axisPairing_mem_weightLE : axisPairing ν β G V ∈ weightLE K 𝐰 (c + 2 * δ) := by
  have order {F : JetRing K dep} {c} :
      F ∈ weightLE K 𝐰 c ↔ F ∈ vanishingOrderGE (0 : 𝐏) (-1 * 𝐰) (-c) := by
    simp [mem_vanishingOrderGE, mem_weightGE, mem_weightLE, Finsupp.weight_apply]
  refine order.2 (vanishingOrderGE_anti ?_ (hν.axisPairing_mem_vanishingOrderGE hG le hV (.inr rfl)
    (by simp) (order.1 hG.2) (order.1 hV.2)))
  simp only [Pi.neg_apply, Pi.one_apply]
  linarith

end IsNearlyApolar

variable {V : WittIndex dep → JetRing K dep} {k : WittIndex dep → ℝ} {T : Finset (WittIndex dep)}

variable (p G V T) in
def integral : (𝐏 × (WittIndex dep → 𝐏) →₀ K) →ₗ[K] K :=
  linearCombination K fun x => eval K dep x.1 G * ∏ β ∈ T, eval K dep (x.2 β) (V β)

variable (c δ k T) in
structure IsPairingMeasure (μ : 𝐏 × (WittIndex dep → 𝐏) →₀ K) : Prop where
  le_sum : ∀ {G V a θ} {w : 𝐏} {θ' : WittIndex dep → ℝ}, G ∈ supportedWeightLE p K T c →
    (∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β)) → 0 ≤ a ∨ w = 0 → (∀ β, |a β| ≤ 1) →
    G ∈ vanishingOrderGE w (a * 𝐰) θ → (∀ β, V β ∈ vanishingOrderGE w (a * 𝐰) (θ' β)) →
    integral p G V T μ ≠ 0 → θ ≤ ∑ β ∈ T, (a β * k β + 2 * δ - θ' β)
  integral_eq : ∀ {G V}, G ∈ supportedWeightLE p K T c →
    (∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β)) → (∀ β, V β ∈ weightGE K 𝐰 (k β - δ)) →
    integral p G V T μ = G.coeff 0 * ∏ β ∈ T, eval K dep (axisPoint p β 1) (V β)

variable (p ν β) in
def spreadOnAxis : (𝐏 × (WittIndex dep → 𝐏) →₀ K) →ₗ[K] (𝐏 × (WittIndex dep → 𝐏) →₀ K) :=
  linearCombination K fun x => ν.mapDomain fun s =>
    (updateCoord β x.1 s.1, Function.update x.2 β (updateCoord β x.1 s.2))

omit [Fact p.Prime] in
theorem integral_spreadOnAxis (mem : β ∈ T) (μ) : integral p G V T (spreadOnAxis p ν β μ) =
    integral p (axisPairing ν β G (V β)) V (T.erase β) μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add => simp [*]
  | single x m =>
    let rest := ∏ γ ∈ T.erase β, eval K dep (x.2 γ) (V γ)
    calc _ = m * ν.linearCombination K fun s => eval K dep x.1 (substitute β s.1 G) *
            (eval K dep x.1 (substitute β s.2 (V β)) * rest) := by
          simp [integral, spreadOnAxis, Finsupp.linearCombination_mapDomain, Function.comp_def,
            Function.apply_update fun γ η => eval K dep η (V γ), eval_updateCoord,
            Finset.prod_update_of_mem mem, rest, Finset.sdiff_singleton_eq_erase]
      _ = m * (eval K dep x.1 (axisPairing ν β G (V β)) * rest) := by
          simp [axisPairing_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul,
            mul_assoc]
      _ = _ := by simp [integral, rest]

theorem IsPairingMeasure.spreadOnAxis {μ} (hμ : IsPairingMeasure (c + 2 * δ) δ k (T.erase β) μ)
    (hν : IsNearlyApolar ν (k β) δ (𝐰 β)) (lower : IsLowerSet (T : Set (WittIndex dep)))
    (max : Maximal (· ∈ T) β) (light : c ≤ k β - 2 * δ) :
    IsPairingMeasure c δ k T (spreadOnAxis p ν β μ) := by
  have top {c} : supportedWeightLE p K T c ≤ supportedWeightLE p K (Ioi β)ᶜ c :=
    inf_le_inf_right _ (supported_mono fun _ => max.not_gt)
  have block : supportedWeightLE p K (Iic β) (k β) ≤ supportedWeightLE p K T (k β) :=
    inf_le_inf_right _ (supported_mono (lower.Iic_subset max.1))
  have low {G V} (hG hV) : axisPairing ν β G V ∈ supportedWeightLE p K (T.erase β) (c + 2 * δ) :=
    ⟨T.coe_erase β ▸ axisPairing_mem_supported (And.left hG) (block hV).1,
      hν.axisPairing_mem_weightLE (top hG) light (top (block hV))⟩
  refine ⟨fun {G V a θ w θ'} hG hV sign abs_le order order' ne => ?order,
    fun {G V} hG hV high => ?value⟩ <;> rw [integral_spreadOnAxis max.1] at *
  case order =>
    have paired : axisPairing ν β G (V β) ∈
        vanishingOrderGE w (a * 𝐰) (θ + θ' β - (a β * k β + 2 * δ)) :=
      hν.axisPairing_mem_vanishingOrderGE (top hG) light (top (block (hV β))) sign (abs_le β) order
        (order' β)
    rw [← T.add_sum_erase _ max.1]
    linarith [hμ.le_sum (low hG (hV β)) hV sign abs_le paired order' ne]
  case value =>
    rw [hμ.integral_eq (low hG (hV β)) hV high, ← T.mul_prod_erase _ max.1, ← mul_assoc,
      hν.coeff_zero_axisPairing (top hG) light (top (block (hV β))) (high β)]

theorem exists_isPairingMeasure {ν : WittIndex dep → K × K →₀ K}
    (hν : ∀ β, IsNearlyApolar (ν β) (k β) δ (𝐰 β)) (nonneg : 0 ≤ δ)
    (lower : IsLowerSet (T : Set (WittIndex dep))) (le : ∀ β, c + T.card * (2 * δ) ≤ k β) :
    ∃ μ : 𝐏 × (WittIndex dep → 𝐏) →₀ K, IsPairingMeasure c δ k T μ := by
  induction T using Finset.eraseInduction generalizing c with | _ T ih => ?_
  obtain rfl | nonempty := T.eq_empty_or_nonempty
  ·
    refine ⟨single 0 1, fun hG _ _ _ order _ ne =>
      ?_, by simp [integral, eval_zero, constantCoeff_eq]⟩
    obtain ⟨g, rfl⟩ : ∃ g, C g = _ := by simpa [Algebra.mem_bot] using hG.1
    simpa using mem_weightGE.1 order 0 (by simpa [integral] using ne)
  obtain ⟨β, max⟩ := T.exists_maximal nonempty
  replace le (γ) : c + 2 * δ + (T.erase β).card * (2 * δ) ≤ k γ := by
    simpa [← T.card_erase_add_one max.1, add_mul, add_comm, add_assoc] using le γ
  obtain ⟨μ, hμ⟩ := ih β max.1 (by simpa using lower.erase fun _ mem le => max.eq_of_ge mem le) le
  have light : c ≤ k β - 2 * δ := by nlinarith [le β, (T.erase β).card.cast_nonneg (α := ℝ)]
  exact ⟨_, hμ.spreadOnAxis (hν β) lower max light⟩

end WittJet
