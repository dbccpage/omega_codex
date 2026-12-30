import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.AngleEstimate
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TowerRankinSelbergBounds
open ArtinGalois.Pair ArtinGalois.TwistedNonvanishingTowers₂ ArtinGalois.FieldTowers ArtinGalois.InducedDatumApproximation DworkFamily.St ArtinGaloisProofs.e_adj

section Lemmas₂
variable {k : Fld} [NumberField k] [IsCMField k]

theorem two_pow_le_tower_cutoff (Tw : Tower k) (e : ℕ) : (2 : ℝ) ^ e ≤ Tw.X e := by
  obtain ⟨w, hw⟩ := Tw.ne
  have hT : (2 : ℝ) ^ e ≤ Tw.T e := by
    unfold Tower.T
    have h1 : ∀ v ∈ Tw.Sd, (1 : ℝ) ≤ RamanujanSelberg.q v ^ e := fun v _ => one_le_pow₀ (one_lt_residueCard₁₈ v).le
    have h2 : RamanujanSelberg.q w ^ e ≤ ∏ v ∈ Tw.Sd, RamanujanSelberg.q v ^ e := by
      rw [← Finset.mul_prod_erase _ _ hw]
      have h3 : (1 : ℝ) ≤ ∏ v ∈ Tw.Sd.erase w, RamanujanSelberg.q v ^ e := by
        have := Finset.prod_le_prod₀ (s := Tw.Sd.erase w) (f := fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)
          (fun v hv => h1 v (Finset.mem_of_mem_erase hv))
        simpa using this
      have h4 : 0 ≤ RamanujanSelberg.q w ^ e := (h1 w hw).trans' zero_le_one
      nlinarith
    refine le_trans ?_ h2
    have : (2 : ℝ) ≤ RamanujanSelberg.q w := by unfold RamanujanSelberg.q; exact_mod_cast DirichletSeriesPositivity.two_le_norm k w
    exact pow_le_pow_left₀ (by norm_num) this e
  unfold Tower.X
  have hN : 1 ≤ Tw.N := Tw.odd.pos
  have hT1 : 1 ≤ Tw.T e := le_trans (one_le_pow₀ (by norm_num)) hT
  exact hT.trans (le_self_pow₀ hT1 (by omega))

theorem Y_ge {X M : ℝ} {A : ℕ} (hX : 1 ≤ X) (hM : 0 ≤ M) (hXM : M ^ 2 ≤ X) (hA : 1 ≤ A) :
    M ≤ X ^ ((A : ℝ) / 2) := by
  have h1 : X ^ ((1 : ℝ) / 2) ≤ X ^ ((A : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hX (by have h : (1 : ℝ) ≤ A := (by exact_mod_cast hA); linarith)
  refine le_trans ?_ h1
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hXM

theorem hasSum_dirichlet_series_hd {Tw : Tower k} (Δ : Dat k) {Y : ℝ} (hY : 0 ≤ Y) (t t' : Tw.Dat) (u : ℂ) :
    HasSum (fun n : ℕ => hc Tw Δ Y t t' n * (n : ℂ) ^ (-u)) (hd Tw Δ Y t t' u) := by
  rw [differencePolynomial_eq_sum_range Tw Δ hY t t' u]
  refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
  have : ¬ ((n : ℝ) ≤ Y) := by
    intro h
    exact hn (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h)))
  simp [hc, this]

theorem two_le_and_pow_ne_of_primePower {Tw : Tower k} {Sig : Finset (RamanujanSelberg.Pl k)} {n₀ : ℕ} (hn₀2 : 2 ≤ n₀)
    (hn₀ : ∀ p : ℕ, p.Prime → (∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) →
      ∀ a : ℕ, p ^ a ≠ n₀) {q : ℕ}
    (h : ∃ (p : ℕ) (j : ℕ), p.Prime ∧ 1 ≤ j ∧ q = p ^ j ∧
      ∃ w : RamanujanSelberg.Pl k, (w ∈ Tw.S ∨ w ∈ Sig) ∧ (p : 𝓞 k) ∈ w.asIdeal) :
    2 ≤ q ∧ ∀ a, q ^ a ≠ n₀ := by
  obtain ⟨p, j, hp, hj, rfl, hw⟩ := h
  refine ⟨le_trans hp.two_le (Nat.le_self_pow (by omega) p), fun a ha => ?_⟩
  rw [← pow_mul] at ha
  exact hn₀ p hp hw _ ha

end Lemmas₂

end ArtinGaloisProofs.TowerRankinSelbergBounds
