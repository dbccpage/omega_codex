import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandContinuation.IntegrandBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

def CPBase : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ π : Form k,
  1 ≤ (base T).rank π ∧ 1 ≤ (base T).cond π ∧ (base T).rank (conjugateDualForm π) = (base T).rank π

def CPMean : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Tw : Tower2 k,
  Tw.N = 2 * n + 1 → ∀ σ₀ : ℝ, ∃ K : ℝ, ∀ (i : Fam Tw) (m m' : ℕ) (π : Fin m → Form k) (ρ : Fin m' → Form k),
    ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    DifferentiableOn ℂ (ContinuedDifferenceMean T Tw n gc R i 1 π ρ) {z | ∃ σ ≥ (0 : ℝ), Reg (th R) σ z} ∧
    ∀ (σ : ℝ) z, 0 ≤ σ → σ ≤ σ₀ → Reg (th R) σ z → ‖ContinuedDifferenceMean T Tw n gc R i 1 π ρ z‖ ≤ K

def InvPairFactorHolomorphicBound : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n : ℕ) (π : Form k),
  (base T).rank π ≤ R → ∀ θ : ℝ, 0 < θ → ∃ K : ℝ, ∀ π' : Form k, (base T).rank π' ≤ R →
    DifferentiableOn ℂ (fun z => exp (-pr (sh ((W0 T Tw n gc).dat π) z) ((W0 T Tw n gc).dat π'))) {z | 0 < z.re} ∧
    ∀ z : ℂ, θ ≤ z.re → ‖exp (-pr (sh ((W0 T Tw n gc).dat π) z) ((W0 T Tw n gc).dat π'))‖ ≤ K * (base T).cond π'

def PairFactorEntireContinuation : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ (Tw : Tower2 k) (n : ℕ)
  (σ b : ℝ), 1 ≤ σ → ∃ K : ℝ, 0 ≤ K ∧ ∀ π π' : Form k, (base T).rank π ≤ R → (base T).rank π' ≤ R →
    Differentiable ℂ (DEz (W0 T Tw n gc) π π') ∧
    (∀ z : ℂ, 0 < z.re → DEz (W0 T Tw n gc) π π' z =
      (if π = π' then z else 1) * D (sh ((W0 T Tw n gc).dat π) z) (st ((W0 T Tw n gc).dat π'))) ∧
    ∀ z : ℂ, -σ ≤ z.re → z.re ≤ b →
      ‖DEz (W0 T Tw n gc) π π' z‖ ≤ K * ((base T).cond π * (base T).cond π' * (2 + ‖z‖)) ^ (C * σ)

def AsaiContinuationBound : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n : ℕ) (π : Form k),
  (base T).rank π ≤ R → ∃ K : ℝ, 0 ≤ K ∧
    DifferentiableOn ℂ (AsC (W0 T Tw n gc) 1 π) {u | -(th R / 2) < u.re} ∧
    (∀ u : ℂ, 1 / 2 < u.re → AsC (W0 T Tw n gc) 1 π u = u * Apm 1 (sh ((W0 T Tw n gc).dat π) u)) ∧
    ∀ u : ℂ, -(th R / 2) ≤ u.re → ‖AsC (W0 T Tw n gc) 1 π u‖ ≤ K * Real.exp (‖u‖ ^ (3 / 2 : ℝ))

def EpsilonFactorInverseBound : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n : ℕ), Tw.N = 2 * n + 1 →
  R < Tw.N → ∀ π : Form k, (base T).rank π ≤ R → ∀ x₀ : ℝ, ∃ K : ℝ, 0 ≤ K ∧ ∀ i : Fam Tw,
    0 < (W0 T Tw n gc).X i ∧ Differentiable ℂ (eps Tw i π) ∧ ∀ u : ℂ, |u.re| ≤ x₀ →
      eps Tw i π u ≠ 0 ∧ ‖(eps Tw i π u)⁻¹‖ ≤ K * (W0 T Tw n gc).X i ^ (((base T).rank π : ℝ) * u.re)

def CPLine : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n m : ℕ) (π : Fin m → Form k),
  ∑ a, (base T).rank (π a) ≤ R → ∀ u : Fin m → ℂ, (∀ a, 1 / 2 < (u a).re) →
    (∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) (u a)) *
      (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b) else 1) =
    (∏ a, ∏ b, if a ≤ b then u a + u b else 1) * Apm 1 (bd T Tw n gc π u)

def CPLine2 : Prop := Ana → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ (R : ℕ) (Tw : Tower2 k) (n m m' : ℕ)
  (π : Fin m → Form k) (π' : Fin m' → Form k), ∑ a, (base T).rank (π a) ≤ R → ∑ b, (base T).rank (π' b) ≤ R →
  ∀ (u : Fin m → ℂ) (s : Fin m' → ℂ), (∀ a b, 0 < (u a - s b).re ∧ 0 < (u a + s b).re) →
    (∏ a, ∏ b, DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b) *
      exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))) =
    D (bd T Tw n gc π u) (ShiftedDualDifferenceSum T Tw n gc π' s) * MatchedPoleProduct π π' s u

def CPGauss : Prop := ∀ (α b c D E F : ℝ), 0 < α → 0 ≤ c → ∃ K : ℝ, ∀ S : ℝ, 0 ≤ S →
  Real.exp (-(α * S ^ 2) + b * S + D * (c + S) ^ (3 / 2 : ℝ)) * (2 + c + S) ^ E * (1 + S) ^ F ≤ K
end ArtinGalois.AutomorphicHeckeAnalysis

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl ArtinGaloisProofs.PsiContinuation
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

theorem contPsi2_of (hB : CPBase) (hM : CPMean) (hpr : InvPairFactorHolomorphicBound) (hD : PairFactorEntireContinuation) (hAs : AsaiContinuationBound) (he : EpsilonFactorInverseBound)
    (hL : CPLine) (hL2 : CPLine2) (hG : CPGauss) : ContPsi2 := by
  intro A k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨C, hC1, hDR⟩ := hD A k k' L K hS T gc hk R
  obtain ⟨n₀, hMR⟩ := hM A k k' L K hS T gc hk R
  have hBa := hB A k k' L K hS T gc hk
  refine ⟨(R : ℝ) * (C + 1), 0, max n₀ R, ?_⟩
  intro n hn Tw hN m π x σ θ κ' κ hR hθ hθR hθσ hκ'1 hκ'2 hκ'3 hκ
  have hth : 0 < th R := by unfold th; positivity
  have hth1 : th R ≤ 1 := by
    unfold th; rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (R : ℝ)]
  have hrk : ∀ a, (base T).rank (π a) ≤ R := fun a =>
    (Finset.single_le_sum (f := fun a => (base T).rank (π a)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hR
  have hmR : m ≤ R := by
    calc m = ∑ _a : Fin m, 1 := by simp
      _ ≤ ∑ a, (base T).rank (π a) := Finset.sum_le_sum fun a _ => (hBa (π a)).1
      _ ≤ R := hR
  have hn0 : n₀ ≤ n := le_of_max_le_left hn
  have hnR : R < Tw.N := by have := le_of_max_le_right hn; omega
  choose KA hKA0 hKAd hKAe hKAb using fun a => hAs A k k' L K hS T gc hk R Tw n (π a) (hrk a)
  set x₀ : ℝ := |κ'| + |κ| + 1 with hx₀
  choose KE hKE0 hKEp using fun a => he A k k' L K hS T gc hk R Tw n hN hnR (π a) (hrk a) x₀
  set σ3 : ℝ := 2 * |κ'| + 1 with hσ3
  obtain ⟨K3, hK30, hD3⟩ := hDR Tw n σ3 (2 * κ + 1) (by have := abs_nonneg κ'; linarith)
  set σL : ℝ := σ + 1 - κ' with hσL
  have hσL1 : 1 ≤ σL := by linarith
  obtain ⟨K6, hK60, hD6⟩ := hDR Tw n σL (κ + 1) hσL1
  choose KP hKP using fun a => hpr A k k' L K hS T gc hk R Tw n (π a) (hrk a) θ hθ
  obtain ⟨KM, hKM⟩ := hMR n hn0 Tw hN σ
  set cc : ℝ := ∑ a, ∑ b, (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)) + 1 with hcc
  set cc6 : ℝ := ∑ a, (base T).cond (π a) + 1 with hcc6
  set KPs : ℝ := ∑ a, |KP a| with hKPs
  set κ₀ : ℝ := |κ'| + |κ| with hκ₀
  set e3 : ℝ := C * σ3 with he3
  set e6 : ℝ := C * σL with he6
  have hcond : ∀ π₁ : Form k, 0 ≤ (base T).cond π₁ := fun π₁ => by linarith [(hBa π₁).2.1]
  have hcc1 : 1 ≤ cc := by
    have : 0 ≤ ∑ a, ∑ b, (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hcond _) (hcond _)
    linarith
  have hcc61 : 1 ≤ cc6 := by
    have : 0 ≤ ∑ a, (base T).cond (π a) := Finset.sum_nonneg fun a _ => hcond _
    linarith
  have hKPs0 : 0 ≤ KPs := Finset.sum_nonneg fun a _ => abs_nonneg _
  have he30 : 0 ≤ e3 := mul_nonneg (by linarith) (by have := abs_nonneg κ'; linarith)
  have he60 : 0 ≤ e6 := mul_nonneg (by linarith) (by linarith)
  obtain ⟨KG, hKG⟩ := hG (1 / ((m : ℝ) + 1)) (∑ a, ‖x a‖) κ₀ (m : ℝ)
    ((1 + e3) * ((m * m : ℕ) : ℝ) + ((m * m : ℕ) : ℝ) + e6 * ((m * R : ℕ) : ℝ)) (2 * (m : ℝ)) (by positivity)
    (by positivity)
  refine ⟨KG * Real.exp ((m : ℝ) * κ₀ ^ 2 + (∑ a, ‖x a‖) * κ₀) * (∏ a, 2 * KA a) *
    (1 + 2 * K3 * (2 * cc) ^ e3) ^ (m * m) * 2 ^ (m * m) * (1 + K6 * KPs * cc6 ^ e6) ^ (m * R) *
    (∏ a, KE a) * KM, ?_⟩
  intro i m' π' hπ' s hs
  have hrk' : ∀ b, (base T).rank (π' b) ≤ R := fun b =>
    (Finset.single_le_sum (f := fun b => (base T).rank (π' b)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)).trans hπ'
  have hm'R : m' ≤ R := by
    calc m' = ∑ _b : Fin m', 1 := by simp
      _ ≤ ∑ b, (base T).rank (π' b) := Finset.sum_le_sum fun b _ => (hBa (π' b)).1
      _ ≤ R := hπ'
  have hρ : ∑ a, (base T).rank (Fin.append (fun a => conjugateDualForm (π' a)) π a) ≤ 2 * R := by
    rw [Fin.sum_univ_add]
    have e1 : ∀ b, (base T).rank (Fin.append (fun a => conjugateDualForm (π' a)) π (Fin.castAdd m b)) = (base T).rank (π' b) :=
      fun b => by erw [Fin.append_left]; exact (hBa (π' b)).2.2
    have e2 : ∀ a, (base T).rank (Fin.append (fun a => conjugateDualForm (π' a)) π (Fin.natAdd m' a)) = (base T).rank (π a) :=
      fun a => by erw [Fin.append_right]
    rw [Finset.sum_congr rfl fun b _ => e1 b, Finset.sum_congr rfl fun a _ => e2 a]
    omega
  have hs1 : ∀ j, -σ - th R / 8 < -(s j).re := fun j => by
    have := (abs_le.1 (hs j)).2; linarith
  have hs2 : ∀ j, |(s j).re - σ| < th R / 8 := fun j => by linarith [hs j]
  have hsl : ∀ j, σ - θ ≤ (s j).re := fun j => by have := (abs_le.1 (hs j)).1; linarith
  have hsu : ∀ j, (s j).re ≤ σ + θ := fun j => by have := (abs_le.1 (hs j)).2; linarith
  have hσ0 : 0 ≤ σ := by linarith
  intro Ψ
  refine ⟨⟨OpenPolyStrip m (κ' - θ / 4) (κ + θ / 4), isOpen_OpenPolyStrip _ _ _, ?_, ?_⟩, ?_, ?_⟩
  · intro u hu a _
    exact ⟨by linarith [(hu a).1], by linarith [(hu a).2]⟩
  · refine differentiableOn_continuedIntegrand T Tw n gc R i π x π' s (κ' - θ / 4) (κ + θ / 4) σ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hσ0 hs2 hs1 ?_
    · intro a
      exact (hKAd a).mono fun z hz => by
        show -(th R / 2) < z.re
        have : κ' - θ / 4 < z.re := hz
        linarith
    · intro a b
      exact (hD3 (π a) (conjugateDualForm (π b)) (hrk a) (by rw [(hBa (π b)).2.2]; exact hrk b)).1
    · intro a b
      exact (hD6 (π a) (π' b) (hrk a) (hrk' b)).1
    · intro a; exact ((hKEp a) i).2.1
    · intro a z h1 h2
      refine (((hKEp a) i).2.2 z ?_).1
      rw [abs_le]; constructor <;> cases abs_cases κ' <;> cases abs_cases κ <;> linarith
    · intro a b; exact (hKP a (π' b) (hrk' b)).1
    · intro b; linarith [hsl b]
    · exact (hKM i m' (m' + m) π' (Fin.append (fun a => conjugateDualForm (π' a)) π) hπ' hρ).1
    · linarith
  · intro t
    have hre : ∀ a, (line κ t a).re = κ := fun a => by simp [line]
    apply continuedIntegrand_eq_mul_poleProduct
    · exact hL A k k' L K hS T gc hk R Tw n m π hR (line κ t) fun a => by rw [hre a]; linarith
    · refine hL2 A k k' L K hS T gc hk R Tw n m m' π π' hR hπ' (line κ t) s fun a b => ?_
      rw [sub_re, add_re, hre a]
      constructor <;> linarith [hsl b, hsu b]
  · intro u hu
    have hre : ∀ a, |(u a).re| ≤ κ₀ := fun a => by
      rw [abs_le]; constructor <;> cases abs_cases κ' <;> cases abs_cases κ <;> linarith [(hu a).1, (hu a).2]
    have hκ0 : 0 ≤ κ₀ := by positivity
    have hb := norm_continuedIntegrand_le T Tw n gc R i π x π' s u κ₀ hκ0 hre KA hKA0
      (fun a => hKAb a (u a) (by linarith [(hu a).1])) K3 cc e3 hK30 hcc1 he30 ?_ KE hKE0
      ((W0 T Tw n gc).X i) (X_pos T Tw n gc i) ?_ K6 KPs cc6 e6 hK60 hKPs0 hcc61 he60 (fun b => (hBa (π' b)).2.1)
      ?_ ?_ R hm'R ((R : ℝ) * (C + 1) * (σ + 1 - κ')) ?_ KM ?_ KG hKG
    · refine hb.trans (le_of_eq ?_)
      rw [Real.rpow_zero, mul_one]
    · intro a b _
      have hz1 : -σ3 ≤ (u a + u b).re := by
        rw [add_re]; have := neg_abs_le κ'; linarith [(hu a).1, (hu b).1]
      have hz2 : (u a + u b).re ≤ 2 * κ + 1 := by rw [add_re]; linarith [(hu a).2, (hu b).2]
      refine ((hD3 (π a) (conjugateDualForm (π b)) (hrk a) (by rw [(hBa (π b)).2.2]; exact hrk b)).2.2 _ hz1 hz2).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity [hcond (π a), hcond (conjugateDualForm (π b))]) ?_ he30) hK30
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have : (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)) ≤
          ∑ a, ∑ b, (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)) :=
        (Finset.single_le_sum (f := fun b => (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)))
          (fun b _ => mul_nonneg (hcond _) (hcond _)) (Finset.mem_univ b)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, (base T).cond (π a) * (base T).cond (conjugateDualForm (π b)))
            (fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hcond _) (hcond _)) (Finset.mem_univ a))
      linarith
    · intro a
      refine (((hKEp a) i).2.2 (u a) ?_).2
      rw [abs_le]; constructor <;> cases abs_cases κ' <;> cases abs_cases κ <;> linarith [(hu a).1, (hu a).2]
    · intro a b
      have hz1 : -σL ≤ (u a - s b).re := by rw [sub_re]; linarith [(hu a).1, hsu b]
      have hz2 : (u a - s b).re ≤ κ + 1 := by rw [sub_re]; linarith [(hu a).2, hsl b]
      refine ((hD6 (π a) (π' b) (hrk a) (hrk' b)).2.2 _ hz1 hz2).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity [hcond (π a), hcond (π' b)]) ?_ he60) hK60
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hcond _)) (by positivity)
      have : (base T).cond (π a) ≤ ∑ a, (base T).cond (π a) :=
        Finset.single_le_sum (f := fun a => (base T).cond (π a)) (fun a _ => hcond _) (Finset.mem_univ a)
      linarith
    · intro a b
      have hz : θ ≤ (u a + s b).re := by rw [add_re]; linarith [(hu a).1, hsl b]
      refine ((hKP a (π' b) (hrk' b)).2 _ hz).trans (mul_le_mul_of_nonneg_right ?_ (hcond _))
      exact (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |KP a|) (fun a _ => abs_nonneg _) (Finset.mem_univ a))
    · have hm : (m : ℝ) ≤ R := by exact_mod_cast hmR
      have : (0 : ℝ) ≤ m := by positivity
      show (C * σL + 1) * m ≤ R * (C + 1) * (σ + 1 - κ')
      rw [← hσL]
      nlinarith
    · refine (hKM i m' (m' + m) π' (Fin.append (fun a => conjugateDualForm (π' a)) π) hπ' hρ).2 σ _ hσ0 le_rfl ⟨?_, ?_⟩
      · intro j; exact hs2 j
      · intro j
        show -σ - th R / 8 < (Fin.append (-s) u j).re
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · rw [Fin.append_left, Pi.neg_apply, neg_re]; exact hs1 j
        · rw [Fin.append_right]; linarith [(hu j).1]

theorem xCont2_of (hB : CPBase) (hM : CPMean) (hpr : InvPairFactorHolomorphicBound) (hD : PairFactorEntireContinuation) (hAs : AsaiContinuationBound) (he : EpsilonFactorInverseBound)
    (hL : CPLine) (hL2 : CPLine2) (hG : CPGauss) : XCont2 := by
  have h := contPsi2_of hB hM hpr hD hAs he hL hL2 hG
  refine ⟨h, ?_⟩
  intro A k _ _ k' L K _ _ hS T gc hk R
  obtain ⟨C₂, C₃, n₀, H⟩ := h A k k' L K hS T gc hk R
  refine ⟨C₂, C₃, n₀, fun n hn Tw hN m π x σ θ κ' κ h1 h2 h3 h4 h5 h6 h7 h8 => ?_⟩
  obtain ⟨K₁, H'⟩ := H n hn Tw hN m π x σ θ κ' κ h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨K₁, fun i m' π' h9 s hs => ⟨_, H' i m' π' h9 s hs⟩⟩
end ArtinGalois.AutomorphicHeckeAnalysis
