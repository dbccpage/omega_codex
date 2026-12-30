import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.MatrixCoefficientDecay
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.SupportAndBounds
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BallsAndConductor
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace ArtinGaloisProofs.WhittakerGrowthBound

def lastIndexOfPos {n : ℕ} (hn : 0 < n) : Fin n := ⟨n - 1, by omega⟩
def fst {n : ℕ} (hn : 0 < n) : Fin n := ⟨0, hn⟩
def hh {n : ℕ} (hn : 0 < n) (ν : Fin n → ℤ) : ℕ :=
  (ν (fst hn) - ν (lastIndexOfPos hn)).toNat + 2 * (ν (lastIndexOfPos hn)).natAbs
def om {n : ℕ} (i : Fin n) : Fin n → ℤ := fun x => if x ≤ i then 1 else 0

theorem fin_le_lst {n : ℕ} (hn : 0 < n) (x : Fin n) : x ≤ lastIndexOfPos hn := by
  rw [Fin.le_def]; simp only [lastIndexOfPos]; omega
theorem fst_le {n : ℕ} (hn : 0 < n) (x : Fin n) : fst hn ≤ x := by
  rw [Fin.le_def]; simp only [fst]; omega

theorem antitone_om {n : ℕ} (i : Fin n) : Antitone (om i) := fun x y h => by
  unfold om
  by_cases hy : y ≤ i
  · rw [if_pos (h.trans hy), if_pos hy]
  · rw [if_neg hy]; split_ifs <;> norm_num

theorem gen_ind {n : ℕ} (hn : 0 < n) (P : (Fin n → ℤ) → ℝ) (hP : ∀ ν, 0 ≤ P ν) (h0 : P 0 ≤ 1)
    (hadd : ∀ μ ν, Antitone μ → Antitone ν → P (μ + ν) ≤ P μ * P ν) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ν, Antitone ν → P ν ≤ M ^ hh hn ν := by
  set M : ℝ := 1 + P (fun _ => -1) + ∑ i, P (om i) with hM
  have hsum := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hP (om j))
  have hneg := hP (fun _ => -1)
  have hs : ∀ i, P (om i) ≤ M := fun i => by
    have := Finset.single_le_sum (f := fun i => P (om i)) (fun j _ => hP (om j)) (Finset.mem_univ i)
    linarith
  have hm1 : P (fun _ => -1) ≤ M := by linarith
  have M1 : 1 ≤ M := by linarith
  suffices H : ∀ k, ∀ ν, Antitone ν → hh hn ν = k → P ν ≤ M ^ k from
    ⟨M, M1, fun ν hν => H _ ν hν rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro ν hν hk
  have step : ∀ ν' ω, Antitone ν' → Antitone ω → ν = ν' + ω → hh hn ν' < k → P ω ≤ M → P ν ≤ M ^ k := by
    intro ν' ω h1 h2 e hlt hω
    rw [e]
    calc P (ν' + ω) ≤ P ν' * P ω := hadd _ _ h1 h2
      _ ≤ M ^ hh hn ν' * M := mul_le_mul (ih _ hlt ν' h1 rfl) hω (hP _) (pow_nonneg (by linarith) _)
      _ = M ^ (hh hn ν' + 1) := (pow_succ _ _).symm
      _ ≤ M ^ k := pow_le_pow_right₀ M1 (Nat.succ_le_of_lt hlt)
  rcases lt_trichotomy (ν (lastIndexOfPos hn)) 0 with hl | hl | hl
  · refine step (ν + fun _ => 1) (fun _ => -1) ?_ (fun _ _ _ => le_rfl) (by ext x; simp) ?_ hm1
    · intro x y h; simp only [Pi.add_apply]; linarith [hν h]
    · rw [← hk]; simp only [hh, Pi.add_apply]; omega
  · by_cases hz : ν (fst hn) ≤ 0
    · have : ν = 0 := funext fun x =>
        le_antisymm ((hν (fst_le hn x)).trans hz) (by show (0:ℤ) ≤ ν x; rw [← hl]; exact hν (fin_le_lst hn x))
      subst this; exact h0.trans (one_le_pow₀ M1)
    · push Not at hz
      set S := Finset.univ.filter (fun j => ν j = ν (fst hn)) with hS
      have hSne : S.Nonempty := ⟨fst hn, by simp [S]⟩
      set i := S.max' hSne with hi_def
      have hi : ν i = ν (fst hn) := (Finset.mem_filter.1 (S.max'_mem hSne)).2
      have hiS : ∀ j, ν j = ν (fst hn) → j ≤ i := fun j hj => S.le_max' j (by simp [S, hj])
      have hil : i ≠ lastIndexOfPos hn := fun e => by rw [e] at hi; omega
      refine step (ν - om i) (om i) ?_ (antitone_om i) (by ext x; simp) ?_ (hs i)
      · intro x y h
        simp only [Pi.sub_apply, om]
        by_cases hy : y ≤ i
        · rw [if_pos (h.trans hy), if_pos hy]; linarith [hν h]
        · rw [if_neg hy]
          by_cases hx : x ≤ i
          · rw [if_pos hx]
            have h1 : ν y ≠ ν (fst hn) := fun e => hy (hiS y e)
            have h2 : ν y ≤ ν (fst hn) := hν (fst_le hn y)
            have h3 : ν i ≤ ν x := hν hx
            have h4 : ν x ≤ ν (fst hn) := hν (fst_le hn x)
            omega
          · rw [if_neg hx]; linarith [hν h]
      · rw [← hk]; simp only [hh, Pi.sub_apply, om]
        rw [if_pos (fst_le hn i), if_neg (fun h => hil (le_antisymm (fin_le_lst hn i) h))]
        omega
  · refine step (ν + fun _ => -1) (om (lastIndexOfPos hn)) ?_ (antitone_om _) ?_ ?_ (hs _)
    · intro x y h; simp only [Pi.add_apply]; linarith [hν h]
    · ext x; simp [om, fin_le_lst hn x]
    · rw [← hk]; simp only [hh, Pi.add_apply]; omega

theorem fd_bound {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {n : ℕ} (hn : 0 < n)
    (U : (Fin n → ℤ) → Module.End ℂ W) (h0 : U 0 = 1)
    (hadd : ∀ μ ν, Antitone μ → Antitone ν → U (μ + ν) = U μ * U ν) (f : W →ₗ[ℂ] ℂ) (x : W) :
    ∃ C M : ℝ, 0 ≤ C ∧ 1 ≤ M ∧ ∀ ν, Antitone ν → ‖f (U ν x)‖ ≤ C * M ^ hh hn ν := by
  let e := (Module.finBasis ℂ W).equivFun
  let φ : Module.End ℂ W → ((Fin (Module.finrank ℂ W) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ W) → ℂ)) :=
    fun T => LinearMap.toContinuousLinearMap (e.conj T)
  have φa : ∀ T y, φ T y = e (T (e.symm y)) := fun T y => by
    simp [φ, LinearEquiv.conj_apply]
  have φm : ∀ S T, φ (S * T) = φ S * φ T := fun S T => by
    ext1 y; simp [φa]
  have φ1 : ‖φ 1‖ ≤ 1 := by
    have : φ 1 = ContinuousLinearMap.id ℂ _ := by ext1 y; simp [φa]
    rw [this]; exact ContinuousLinearMap.norm_id_le
  obtain ⟨M, M1, hM⟩ := gen_ind hn (fun ν => ‖φ (U ν)‖) (fun _ => norm_nonneg _)
    (by show ‖φ (U 0)‖ ≤ 1; rw [h0]; exact φ1)
    (fun μ ν hμ hν => by show ‖φ (U (μ + ν))‖ ≤ ‖φ (U μ)‖ * ‖φ (U ν)‖; rw [hadd μ ν hμ hν, φm]; exact norm_mul_le _ _)
  let f' := LinearMap.toContinuousLinearMap (f ∘ₗ e.symm.toLinearMap)
  refine ⟨‖f'‖ * ‖e x‖, M, by positivity, M1, fun ν hν => ?_⟩
  have e1 : f (U ν x) = f' (φ (U ν) (e x)) := by simp [f', φa]
  rw [e1]
  calc ‖f' (φ (U ν) (e x))‖ ≤ ‖f'‖ * ‖φ (U ν) (e x)‖ := f'.le_opNorm _
    _ ≤ ‖f'‖ * (‖φ (U ν)‖ * ‖e x‖) := mul_le_mul_of_nonneg_left ((φ (U ν)).le_opNorm _) (norm_nonneg _)
    _ ≤ ‖f'‖ * (M ^ hh hn ν * ‖e x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM ν hν) (norm_nonneg _)) (norm_nonneg _)
    _ = ‖f'‖ * ‖e x‖ * M ^ hh hn ν := by ring

theorem pow_le_R {q M R : ℝ} {K : ℕ} (hq : 1 < q) (hM : 1 ≤ M) (hR : q ^ K ≤ R) :
    M ^ K ≤ R ^ ⌈Real.logb q M⌉₊ := by
  have q0 : 0 < q := by linarith
  have h1 : M ≤ q ^ ⌈Real.logb q M⌉₊ := by
    rw [← Real.rpow_natCast]
    calc M = q ^ Real.logb q M := (Real.rpow_logb q0 hq.ne' (by linarith)).symm
      _ ≤ q ^ (⌈Real.logb q M⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hq.le (Nat.le_ceil _)
  calc M ^ K ≤ (q ^ ⌈Real.logb q M⌉₊) ^ K := pow_le_pow_left₀ (by linarith) h1 _
    _ = (q ^ K) ^ ⌈Real.logb q M⌉₊ := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ R ^ ⌈Real.logb q M⌉₊ := pow_le_pow_left₀ (by positivity) hR _

theorem pow_natAbs_le_of_zpow_le {q R : ℝ} {k : ℤ} (h1 : q ^ (-k) ≤ R) (h2 : q ^ k ≤ R) : q ^ k.natAbs ≤ R := by
  have : ((k.natAbs : ℤ) = k ∨ (k.natAbs : ℤ) = -k) := by omega
  rw [← zpow_natCast]; rcases this with h | h <;> rw [h] <;> assumption

theorem mul_pow_hh_le {n : ℕ} (hn : 0 < n) {q M R C : ℝ} (hq : 1 < q) (hM : 1 ≤ M) (hC : 0 ≤ C) (ν : Fin n → ℤ)
    (h1 : q ^ (ν (fst hn)).natAbs ≤ R) (h2 : q ^ (ν (lastIndexOfPos hn)).natAbs ≤ R) :
    C * M ^ hh hn ν ≤ C * R ^ (⌈Real.logb q M⌉₊ + ⌈Real.logb q (M ^ 3)⌉₊) := by
  apply mul_le_mul_of_nonneg_left _ hC
  have R0 : 0 ≤ R := le_trans (by positivity) h1
  have e : hh hn ν ≤ (ν (fst hn)).natAbs + 3 * (ν (lastIndexOfPos hn)).natAbs := by unfold hh; omega
  calc M ^ hh hn ν ≤ M ^ ((ν (fst hn)).natAbs + 3 * (ν (lastIndexOfPos hn)).natAbs) := pow_le_pow_right₀ hM e
    _ = M ^ (ν (fst hn)).natAbs * (M ^ 3) ^ (ν (lastIndexOfPos hn)).natAbs := by rw [pow_add, pow_mul]
    _ ≤ R ^ ⌈Real.logb q M⌉₊ * R ^ ⌈Real.logb q (M ^ 3)⌉₊ :=
      mul_le_mul (pow_le_R hq hM h1) (pow_le_R hq (one_le_pow₀ hM) h2) (by positivity) (pow_nonneg R0 _)
    _ = _ := (pow_add _ _ _).symm

end ArtinGaloisProofs.WhittakerGrowthBound
