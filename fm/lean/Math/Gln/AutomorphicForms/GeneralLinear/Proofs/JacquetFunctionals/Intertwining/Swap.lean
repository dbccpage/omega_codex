import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootFunctional

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IntertwiningExponentSwap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma getD_mid (A B : List CharacterEntry) (u v : CharacterEntry) (i : ℕ) : (A ++ u :: v :: B).getD i 0 =
    if i < A.length then A.getD i 0 else if i = A.length then u else if i = A.length + 1 then v else B.getD (i - A.length - 2) 0 := by
  by_cases h1 : i < A.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1, List.getD_append_right _ _ _ _ (not_lt.mp h1)]
    obtain ⟨j, rfl⟩ : ∃ j, i = A.length + j := ⟨i - A.length, by omega⟩
    rw [Nat.add_sub_cancel_left]
    match j with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      have e1 : ¬ A.length + (j + 2) = A.length := by omega
      have e2 : ¬ A.length + (j + 2) = A.length + 1 := by omega
      rw [if_neg e1, if_neg e2, List.getD_cons_succ, List.getD_cons_succ]
      congr 1

lemma ofFn_getD (L : List CharacterEntry) (m : ℕ) (h : L.length = m) : List.ofFn (fun i : Fin m => L.getD i 0) = L := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ _

lemma swapExponents_append_cons_cons (A B : List CharacterEntry) (x x' : CharacterEntry) (p q : Fin (A.length + B.length + 2)) (hp : p.val = A.length) (hq : q.val = A.length + 1) :
    swL (A.length + B.length + 2) p q (A ++ x' :: x :: B) = A ++ x :: x' :: B := by
  rw [← ofFn_getD (A ++ x :: x' :: B) (A.length + B.length + 2) (by simp; omega)]
  unfold swL
  congr 1
  funext ii
  obtain ⟨i, hi⟩ := ii
  · rw [getD_mid, getD_mid]
    by_cases e1 : i = A.length
    · have : (⟨i, hi⟩ : Fin _) = p := Fin.ext (by simp [e1, hp])
      rw [this, Equiv.swap_apply_left, hq]
      simp [hp]
    · by_cases e2 : i = A.length + 1
      · have : (⟨i, hi⟩ : Fin _) = q := Fin.ext (by simp [e2, hq])
        rw [this, Equiv.swap_apply_right, hp]
        simp [hq]
      · have n1 : (⟨i, hi⟩ : Fin _) ≠ p := fun e => e1 (by have := congrArg Fin.val e; simpa [hp] using this)
        have n2 : (⟨i, hi⟩ : Fin _) ≠ q := fun e => e2 (by have := congrArg Fin.val e; simpa [hq] using this)
        rw [Equiv.swap_apply_of_ne_of_ne n1 n2]
        simp only [e1, e2, if_false]

theorem main : ExponentListShiftRules → ExistsSimpleRootTestFunction → St_ell → SimpleRootFunctionalBounded → SimpleRootFunctionalBorelLaw → BorelFunctionalIntertwiningMap → JacquetFunctionalProportional → SimpleRootIntertwiningConstant → ArchimedeanWhittaker.St_swap := by
  intro _ hrd hell hellc hbt hind1 hind2 hswc 𝕜 _ _ _ μ c hSD hc A B x x' hLt
  set n := A.length + B.length + 2 with hn
  set p : Fin n := ⟨A.length, by omega⟩ with hp
  set q : Fin n := ⟨A.length + 1, by omega⟩ with hq
  set L' := A ++ x' :: x :: B with hL'
  intro f' hf'
  have hpq : p.val + 1 = q.val := rfl
  have gp : L'.getD p 0 = x' := by rw [hL', getD_mid]; simp [hp]
  have gq : L'.getD q 0 = x := by rw [hL', getD_mid]; simp [hq]
  obtain ⟨ρ, hρ⟩ := hrd 𝕜 μ hSD.1
  obtain ⟨ℓ, hℓ⟩ := hell 𝕜 μ n c p q ρ (L'.getD p 0 - L'.getD q 0) hSD hpq hρ
  have hC : Ctk (NormalisedPrincipalSeries (n := n) L') ℓ := by
    obtain ⟨N, C, h⟩ := hellc 𝕜 μ n c p q ρ hSD hpq hρ L' (max |((L'.getD p 0 - L'.getD q 0).1 : ℝ)| ‖(L'.getD p 0 - L'.getD q 0).2‖)
    refine ⟨N, C, fun f hf b hb => ?_⟩
    rw [hℓ f hf.1]
    exact h L' (fun i _ => ⟨rfl, by simp⟩) _ (le_max_left _ _) (le_max_right _ _) f hf b hb
  have hBT := hbt 𝕜 μ n c p q ρ hSD hpq hρ L' ℓ hℓ
  obtain ⟨a, ha⟩ := hind2 𝕜 μ n c L' (swL n p q L') ℓ hSD hc hC hBT
  have hiR : iR 𝕜 (L'.getD p 0 - L'.getD q 0) ≠ 0 := by
    rw [gp, gq]
    unfold iR
    refine mul_ne_zero (zpow_ne_zero _ Complex.I_ne_zero) ?_
    have e : ((-(x' - x).1, 1 - (x' - x).2) : CharacterEntry) = x - x' + (0, 1) := by
      refine Prod.ext ?_ ?_
      · show -(x'.1 - x.1) = x.1 - x'.1 + 0; ring
      · show 1 - (x'.2 - x.2) = x.2 - x'.2 + 1; ring
    rw [e]
    exact hLt
  have ha0 := hswc 𝕜 μ n c p q ρ hSD hc hpq hρ L' ℓ a hℓ (fun f hf => (ha f hf).1) hiR
  have hsw : swL n p q L' = A ++ x :: x' :: B := swapExponents_append_cons_cons A B x x' p q rfl rfl
  have hm := (hind1 𝕜 n L' (swL n p q L') ℓ hC hBT f' hf').1
  rw [hsw] at hm
  refine ⟨a⁻¹ • functionalRightTranslate ℓ f', ⟨fun g => ?_, fun y t g hy => ?_⟩, ?_⟩
  · obtain ⟨Φg, h1, h2⟩ := hm.1 g
    exact ⟨fun x => a⁻¹ * Φg x, contDiffOn_const.mul h1, fun h => by simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [hm.2 y t g hy]; ring
  · have h2 := (ha f' hf').2
    rw [hsw] at h2
    funext g
    have e : Wf μ c (A ++ x :: x' :: B) (a⁻¹ • functionalRightTranslate ℓ f') g = a⁻¹ * Wf μ c (A ++ x :: x' :: B) (functionalRightTranslate ℓ f') g := by
      unfold Wf
      have : (fun y => (a⁻¹ • functionalRightTranslate ℓ f') (y * g)) = a⁻¹ • fun y => functionalRightTranslate ℓ f' (y * g) := rfl
      rw [this, map_smul, smul_eq_mul]
    rw [e, h2, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end GeneralLinearForms.Proofs₂.IntertwiningExponentSwap
