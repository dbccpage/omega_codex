import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.CoordinateFactorization
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.LogarithmVanishing
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Part06
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LogarithmCancellation.Statement
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Part03
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.Main
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem laurentMonomial_zero_eq_one {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K) :
    DiscMonomial₃ L 0 = 1 := by
  apply laurent_eq_of_coeff_eq L
  funext j n
  rw [coeff_discMonomial₄, laurent_coeff_one]
  dsimp only
  rw [Pi.single_apply, Pi.zero_apply]

theorem logCoeffCancelsUnderNegation_holds (hN3 : N3) (hL3 : L3) : LogCoeffCancelsUnderNegation := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' T W α w α' w' hA hA' γ
  haveI := S.C.um.1
  haveI := W.C.um.1
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hQl := doubleSeries_splitting_padic_condition hL3 W
  have hLS := hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C
  have hcA : ∀ c0 : ℂ_[l], S.C.c c0 ∈ S.C.A := fun c0 => (hLS.2.1 c0 0).1
  have hcB : ∀ c0 : ℂ_[l], S.C.c c0 ∈ S.C.B := fun c0 => (hLS.2.1 c0 0).2.1
  have hTA := isClosed_subring_A₂ S.C.toCe
  have hTB : IsClosed (S.C.B : Set S.K) := S.C.um.2.2.2
  have hx2B : (T.p 2).1 ∈ S.C.B := by
    obtain ⟨s2, hs2⟩ := T.sh.2.2.2.2.2.2.1; rw [← hs2]; exact hcB s2
  obtain ⟨I0, β0, β0i, w0, u0, hI0, he0, hi0, hb0B, hbi0B, hb0, hb0n, hbi0n, hw0, hu0, hwu0, hw0T, hu0T⟩ :=
    exists_factorization_coordinate_sub T W S.C.A hTA hcA (T.p 0).1 T.sh.2.1 (point_mem_rationalSeriesSubring T 0).1 (T.on 0).1.1 (fun j hj => by
      obtain ⟨v, hv, hv1, hvn⟩ := (T.on 0).2.2.2.2 j hj
      exact ⟨v, by rwa [if_pos rfl] at hv, hv1, hvn⟩)
  obtain ⟨I1, β1, β1i, w1, u1, hI1, he1, hi1, hb1B, hbi1B, hb1, hb1n, hbi1n, hw1, hu1, hwu1, hw1T, hu1T⟩ :=
    exists_factorization_coordinate_sub T W S.C.B hTB hcB (T.p 1).1 T.sh.2.2.2.1 (point_mem_rationalSeriesSubring T 1).1 (T.on 1).1.1 (fun j hj => by
      obtain ⟨v, hv, hv1, hvn⟩ := (T.on 1).2.2.2.2 j hj
      exact ⟨v, by rwa [if_neg (by decide)] at hv, hv1, hvn⟩)
  obtain ⟨I2, β2, β2i, w2, u2, hI2, he2, hi2, hb2B, hbi2B, hb2, hb2n, hbi2n, hw2, hu2, hwu2, hw2T, hu2T⟩ :=
    exists_factorization_coordinate_sub T W S.C.B hTB hcB (T.p 2).1 hx2B (point_mem_rationalSeriesSubring T 2).1 (T.on 2).1.1 (fun j hj => by
      obtain ⟨v, hv, hv1, hvn⟩ := (T.on 2).2.2.2.2 j hj
      exact ⟨v, by rwa [if_neg (by decide)] at hv, hv1, hvn⟩)
  set c := W.C.c with hc
  set X := W.ψ T.x with hX
  set Y := W.ψ T.y with hY
  have hg : ∀ (i : Fin 3) (I : W.K), (X - c (T.p i).1) * I = 1 → T.g W i = (Y + c (T.p i).2) * I ∧
      (NegatedTerm T).g W i = (Y - c (T.p i).2) * I := by
    intro i I hI
    constructor
    · show (W.ψ T.y + W.C.c (T.p i).2) * Ring.inverse (W.ψ T.x - W.C.c (T.p i).1) = _
      rw [ringInverse_eq_of_mul_eq_one₃ hI]
    · show (W.ψ T.y + W.C.c (-(T.p i).2)) * Ring.inverse (W.ψ T.x - W.C.c (T.p i).1) = _
      rw [ringInverse_eq_of_mul_eq_one₃ hI, map_neg, ← sub_eq_add_neg]
  have hXA : X ∈ W.C.A := psi_mem_A_of_mem W hL3 T.sh.1.1
  have hYA : Y ∈ W.C.A := psi_mem_A_of_mem W hL3 T.sh.1.2.1
  have hcW : ∀ s, c s ∈ W.C.A := doubleSeries_const_mem_A W hL3
  have H1 : Y ^ 2 = X * (X - 1) * (X - c (S.C.c E.la.1)) := by
    have h := congrArg W.ψ T.sh.1.2.2.2.2.1
    simp only [map_pow, map_mul, map_sub, map_one, psi_const_eq_const_const] at h
    exact h
  have h2S : (2 : S.K) * S.C.c (2⁻¹) = 1 := by
    rw [← map_ofNat S.C.c 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  have hpair : ∀ (i : Fin 3) (I : W.K), (X - c (T.p i).1) * I = 1 →
      Submodule.span W.C.A {1, (Y + c (T.p i).2) * I} * Submodule.span W.C.A {1, (Y - c (T.p i).2) * I} =
        Submodule.span W.C.A {I} := by
    intro i I hI
    obtain ⟨z, -, hz, -⟩ := (T.on i).2.2.2.1
    have hS : (2 * (T.p i).2) * (S.C.c (2⁻¹) * z) = 1 := by linear_combination ((T.p i).2 * z) * h2S + hz
    have hv : (2 * c (T.p i).2) * c (S.C.c (2⁻¹) * z) = 1 := by
      rw [show (2 : W.K) * c (T.p i).2 = c (2 * (T.p i).2) by rw [map_mul, map_ofNat], ← map_mul, hS, map_one]
    have H2 : c (T.p i).2 ^ 2 = c (T.p i).1 * (c (T.p i).1 - 1) * (c (T.p i).1 - c (S.C.c E.la.1)) := by
      have h := congrArg c (T.on i).2.2.1
      simp only [map_pow, map_mul, map_sub, map_one] at h
      exact h
    exact LtL_O5_Sq_pair W.C.A X Y (c (T.p i).1) (c (T.p i).2) (c (S.C.c E.la.1)) I (c (S.C.c (2⁻¹) * z))
      hXA hYA (hcW _) (hcW _) (hcW _) (hcW _) H1 H2 hI hv
  obtain ⟨hg0, hn0⟩ := hg 0 I0 hI0
  obtain ⟨hg1, hn1⟩ := hg 1 I1 hI1
  obtain ⟨hg2, hn2⟩ := hg 2 I2 hI2
  have hp := hA.2.2.2
  rw [hg0, hg1, hg2] at hp
  have hn := hA'.2.2.2
  rw [hn0, hn1, hn2] at hn
  obtain ⟨cst, hcstA, hcst⟩ := LtL_O5_Sq_a W.C.A α α' ((Y + c (T.p 0).2) * I0) ((Y - c (T.p 0).2) * I0)
    ((Y + c (T.p 1).2) * I1) ((Y + c (T.p 2).2) * I2) ((Y - c (T.p 1).2) * I1) ((Y - c (T.p 2).2) * I2) I0 I1 I2
    hp hn (hpair 0 I0 hI0) (hpair 1 I1 hI1) (hpair 2 I2 hI2)
  have hcst' : cst = α * α' * I0 * ((X - c (T.p 1).1) * (X - c (T.p 2).1)) := by
    linear_combination -(cst) * ((X - c (T.p 2).1) * I2 * hI1 + hI2) - ((X - c (T.p 1).1) * (X - c (T.p 2).1)) * hcst
  obtain ⟨β, hβB, ⟨βi, hβiB, hββi, hβin⟩, hβn, hαe⟩ := hA.2.2.1
  obtain ⟨β', hβ'B, ⟨βi', hβiB', hββi', hβin'⟩, hβn', hα'e⟩ := hA'.2.2.1
  set E' : Fin (r' + 1) → ℤ := fun j => (T.e j : ℤ)
  set N : Fin (r' + 1) → ℤ := fun j => -(2 * (T.e j : ℤ))
  have hmono : DiscMonomial₃ W.C.toLr E' * DiscMonomial₃ W.C.toLr E' * DiscMonomial₃ W.C.toLr (-N) *
      DiscMonomial₃ W.C.toLr N * DiscMonomial₃ W.C.toLr N = 1 := by
    rw [discMonomial_mul_discMonomial, discMonomial_mul_discMonomial, discMonomial_mul_discMonomial, discMonomial_mul_discMonomial]
    have : E' + E' + -N + N + N = 0 := by funext j; simp only [E', N, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]; ring
    rw [this, laurentMonomial_zero_eq_one]
  have hαe' : α = DiscMonomial₃ W.C.toLr E' * β * w := hαe
  have hα'e' : α' = DiscMonomial₃ W.C.toLr E' * β' * w' := hα'e
  set Bt := β * β' * β0i * β1 * β2
  set Bti := βi * βi' * β0 * β1i * β2i
  set Wt := w * w' * u0 * w1 * w2
  have hcsum : cst = Bt * Wt := by
    rw [hcst', hαe', hα'e', hi0, he1, he2]
    simp only [Bt, Wt]
    linear_combination (β * β' * β0i * β1 * β2 * (w * w' * u0 * w1 * w2)) * hmono
  have hBtB : Bt ∈ W.C.B := Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ hβB hβ'B)
    hbi0B) hb1B) hb2B
  have hBt1 : Bt * Bti = 1 := by
    simp only [Bt, Bti]
    linear_combination (β' * βi' * β0i * β0 * β1 * β1i * β2 * β2i) * hββi + (β0i * β0 * β1 * β1i * β2 * β2i) * hββi'
      + (β1 * β1i * β2 * β2i) * (by rw [mul_comm]; exact hb0 : β0i * β0 = 1) + (β2 * β2i) * hb1 + hb2
  have hBtin : ‖Bti‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ hβin hβin')
    hb0n) hbi1n) hbi2n
  have hBtn : ‖Bt‖ ≤ 1 := norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ (norm_mul_le_of_le_one_of_le₄ hβn hβn')
    hbi0n) hb1n) hb2n
  have h1W : ‖(1 : W.K)‖ ≤ 1 := W.C.um.2.2.1
  have hww : ‖w * w' - 1‖ ≤ ρ := norm_mul_sub_one_le_of_near_one hρ1.le h1W hA.1 hA'.1
  have hwwu : ‖w * w' * u0 - 1‖ ≤ ρ := norm_mul_sub_one_le_of_near_one hρ1.le h1W hww hu0
  have hwwuw : ‖w * w' * u0 * w1 - 1‖ ≤ ρ := norm_mul_sub_one_le_of_near_one hρ1.le h1W hwwu hw1
  have hWt : ‖Wt - 1‖ ≤ ρ := norm_mul_sub_one_le_of_near_one hρ1.le h1W hwwuw hw2
  have hhW := gapPart_log_eq_zero_of_factorization W.C hN3 hL3 hQl hρ1 hcstA hBtB hBt1 hBtin hBtn hWt hcsum
  have hN := (hN3 l W.K W.C.toCe hQl).1
  have U : ∀ x : W.K, ‖x - 1‖ ≤ ρ → U1 x := fun x hx => lt_of_le_of_lt hx hρ1
  have hlo : lo l Wt = lo l w + lo l w' + lo l u0 + lo l w1 + lo l w2 := by
    simp only [Wt]
    rw [(hN _ (U _ hwwuw)).2.2.2.2 _ (U _ hw2), (hN _ (U _ hwwu)).2.2.2.2 _ (U _ hw1),
      (hN _ (U _ hww)).2.2.2.2 _ (U _ hu0), (hN _ (U _ hA.1)).2.2.2.2 _ (U _ hA'.1)]
  rw [hlo, map_add, map_add, map_add, map_add] at hhW
  have ht : ∀ T' : Subring S.K, (∀ c0 : ℂ_[l], S.C.c c0 ∈ T') → S.C.c ((l : ℂ_[l])⁻¹) ∈ T' := fun T' h => h _
  have hlt : (l : W.K) * W.C.c (S.C.c (l : ℂ_[l])⁻¹) = 1 := by
    rw [show (l : W.K) = W.C.c (S.C.c (l : ℂ_[l])) by simp, ← map_mul, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero), map_one, map_one]
  have hιA : ∀ o, W.C.ι o ∈ S.C.A := fun o => by rw [W.ok.1]; exact hcA _
  have hιB : ∀ o, W.C.ι o ∈ S.C.B := fun o => by rw [W.ok.1]; exact hcB _
  have hhu0 := h_mem_coeffSubringSeries W.C S.C.A hTA hιA (padicLog_mem_coeffSubring W.C hN3 hQl S.C.A hTA (ht _ hcA) hlt hu0T (U _ hu0))
  have hhw1 := h_mem_coeffSubringSeries W.C S.C.B hTB hιB (padicLog_mem_coeffSubring W.C hN3 hQl S.C.B hTB (ht _ hcB) hlt hw1T (U _ hw1))
  have hhw2 := h_mem_coeffSubringSeries W.C S.C.B hTB hιB (padicLog_mem_coeffSubring W.C hN3 hQl S.C.B hTB (ht _ hcB) hlt hw2T (U _ hw2))
  have key : W.C.h (lo l w) + W.C.h (lo l w') =
      -(W.C.h (lo l u0) + W.C.h (lo l w1) + W.C.h (lo l w2)) := by linear_combination hhW
  show S.C.h (po (W.C.co (W.C.h (lo l w))) γ + po (W.C.co (W.C.h (lo l w'))) γ) = 0
  have hpo : po (W.C.co (W.C.h (lo l w))) γ + po (W.C.co (W.C.h (lo l w'))) γ =
      po (W.C.co (W.C.h (lo l w) + W.C.h (lo l w'))) γ := by
    simp only [po, map_add, Pi.add_apply]
  rw [hpo, key]
  simp only [po, map_neg, map_add, Pi.neg_apply, Pi.add_apply]
  rw [gapPart_eq_zero_of_mem_A S.C (hhu0 _ _), gapPart_eq_zero_of_mem_B S.C (hhw1 _ _), gapPart_eq_zero_of_mem_B S.C (hhw2 _ _)]
  simp

theorem logarithm_cancellation (hN3 : N3) (hL0 : L0) (hL1 : L1) (hL2 : L2) (hL3 : L3) : O5 :=
  logarithm_cancellation_of_logCoeffCancels (O1_of hL0 hL1 hL2 hL3) (logCoeffCancelsUnderNegation_holds hN3 hL3)

end PadicSections.G.LocalCurveModels
