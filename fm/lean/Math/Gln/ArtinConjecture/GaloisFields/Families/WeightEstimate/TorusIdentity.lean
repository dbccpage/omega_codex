import Gln.ArtinConjecture.GaloisFields.Families.WeightEstimate.Alternant
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.TraceWeightEstimate

theorem orth_int {n : ℕ} (k ρ : Fin n → ℤ) :
    IntegrableOn (fun θ : Fin n → ℝ => SymplecticAlternant₃ k (tpt θ) * conj (SymplecticAlternant₃ ρ (tpt θ))) (Set.univ.pi fun _ : Fin n => Set.Ioc (0 : ℝ) 1) := by
  refine (integrableOn_sum_monomial_tpt Finset.univ (fun a : (Equiv.Perm (Fin n) × (Fin n → Bool)) × (Equiv.Perm (Fin n) × (Fin n → Bool)) =>
      signedPermutationSign a.2.1 a.2.2 * conj (signedPermutationSign a.1.1 a.1.2)) (fun a j => SignedPermutedExponent k a.2.1 a.2.2 j - SignedPermutedExponent ρ a.1.1 a.1.2 j)).congr_fun
    (fun θ _ => (alternant_mul_conj_eq_sum k ρ (tpt θ) (norm_torusPoint_apply θ)).symm) (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)

theorem orth {n : ℕ} (k ρ : Fin n → ℤ) (h : ∀ σ s τ t, SignedPermutedExponent k σ s ≠ SignedPermutedExponent ρ τ t) :
    ArtinGalois.AutomorphicAnalyticInputs.torusMean (fun x => SymplecticAlternant₃ k x * conj (SymplecticAlternant₃ ρ x)) = 0 := by
  rw [torusMean_congr _ _ (fun x hx => alternant_mul_conj_eq_sum k ρ x hx), torusMean_sum_monomial]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [if_neg, mul_zero]
  intro he
  apply h a.2.1 a.2.2 a.1.1 a.1.2
  funext j
  have := congrFun he j
  simp only [Pi.zero_apply] at this
  linarith

theorem sum_abs_of_Ex {n : ℕ} (k ρ : Fin n → ℤ) (hρ : ∀ i, 0 < ρ i) (σ : Equiv.Perm (Fin n)) (s : Fin n → Bool)
    (τ : Equiv.Perm (Fin n)) (t : Fin n → Bool) (he : SignedPermutedExponent k σ s = SignedPermutedExponent ρ τ t) : ∑ i, |k i| = ∑ i, ρ i := by
  have h1 : ∀ j, |k (σ j)| = ρ (τ j) := fun j => by
    have := congrFun he j
    unfold SignedPermutedExponent boolSign at this
    have hpos := hρ (τ j)
    split_ifs at this with h1 h2 h2 <;> simp at this
    all_goals first
      | (rw [this]; exact abs_of_pos hpos)
      | (rw [← this]; simp; exact abs_of_pos hpos)
      | (have : k (σ j) = -ρ (τ j) := by linarith
         rw [this, abs_neg]; exact abs_of_pos hpos)
      | (rw [abs_of_pos (by linarith)]; linarith)
      | (rw [abs_of_neg (by linarith)]; linarith)
  calc ∑ i, |k i| = ∑ j, |k (σ j)| := (Equiv.sum_comp σ (fun i => |k i|)).symm
    _ = ∑ j, ρ (τ j) := Finset.sum_congr rfl fun j _ => h1 j
    _ = ∑ i, ρ i := Equiv.sum_comp τ ρ


theorem sum_update_abs {n : ℕ} (ρ : Fin n → ℤ) (hρ : ∀ i, 0 < ρ i) (i : Fin n) (a : ℤ) :
    ∑ l, |Function.update ρ i a l| = ∑ l, ρ l - ρ i + |a| := by
  have e0 : (fun l => |Function.update ρ i a l|) = Function.update (fun l => |ρ l|) i |a| := by
    funext l
    by_cases h : l = i
    · subst h; simp
    · simp [h]
  rw [show ∑ l, |Function.update ρ i a l| = ∑ l, Function.update (fun l => |ρ l|) i |a| l from by rw [← e0]]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i)]
  have e : ∑ l ∈ Finset.univ \ {i}, |ρ l| = ∑ l ∈ Finset.univ \ {i}, ρ l :=
    Finset.sum_congr rfl fun l _ => abs_of_pos (hρ l)
  rw [e, ← Finset.sum_sdiff (Finset.subset_univ {i}) (f := ρ), Finset.sum_singleton]
  ring

set_option maxHeartbeats 800000 in
theorem torusC : TorusC := by
  intro n m hm2 hev h2m
  set ρ : Fin n → ℤ := fun i => (n : ℤ) - i.val with hρd
  have hρ : ∀ i, 0 < ρ i := fun i => by simp only [hρd]; have := i.isLt; omega
  obtain ⟨r, hr⟩ := hev
  have hr1 : 1 ≤ r := by omega
  have hrn : r ≤ n := by omega
  set i₀ : Fin n := ⟨n - r, by omega⟩ with hi₀
  have hρi₀ : ρ i₀ = r := by simp only [hρd, hi₀]; push_cast [Nat.cast_sub hrn]; ring
  set Kp : Fin n → Fin n → ℤ := fun i => Function.update ρ i (ρ i + m) with hKp
  set Km : Fin n → Fin n → ℤ := fun i => Function.update ρ i (ρ i - m) with hKm
  have hsumρ : ∀ i, ∑ l, ρ l - ρ i + |ρ i + m| ≠ ∑ l, ρ l := fun i => by
    rw [abs_of_pos (by have := hρ i; omega)]; omega
  have hKp0 : ∀ i, ∀ σ s τ t, SignedPermutedExponent (Kp i) σ s ≠ SignedPermutedExponent ρ τ t := fun i σ s τ t he => by
    have := sum_abs_of_Ex (Kp i) ρ hρ σ s τ t he
    rw [hKp] at this; simp only at this
    rw [sum_update_abs ρ hρ i] at this
    exact hsumρ i this
  have hKm0 : ∀ i ∈ Finset.univ.erase i₀, ∀ σ s τ t, SignedPermutedExponent (Km i) σ s ≠ SignedPermutedExponent ρ τ t := fun i hi σ s τ t he => by
    have := sum_abs_of_Ex (Km i) ρ hρ σ s τ t he
    rw [hKm] at this; simp only at this
    rw [sum_update_abs ρ hρ i] at this
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hab : |ρ i - m| = ρ i := by linarith
    have hρne : ρ i ≠ r := fun h => hne (by
      apply Fin.ext
      have h' : (n : ℤ) - i.val = r := h
      simp only [hi₀]; omega)
    rcases abs_eq (hρ i).le |>.1 hab with h | h <;> omega
  have hpt : ∀ x : Fin n → ℂ, (∀ j, ‖x j‖ = 1) →
      (1 + ∑ j, (x j ^ m + (x j)⁻¹ ^ m)) * ((‖ArtinGalois.AutomorphicAnalyticInputs.weylNumeratorSp 0 x‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, SymplecticAlternant₃ (Kp i) x * conj (SymplecticAlternant₃ ρ x) + ∑ i ∈ Finset.univ.erase i₀, SymplecticAlternant₃ (Km i) x * conj (SymplecticAlternant₃ ρ x) := by
    intro x hx
    have hx0 : ∀ j, x j ≠ 0 := fun j h => by have := hx j; rw [h, norm_zero] at this; exact zero_ne_one this
    rw [altC_zero_eq_alternant x]
    have hn : ((‖SymplecticAlternant₃ ρ x‖ ^ 2 : ℝ) : ℂ) = SymplecticAlternant₃ ρ x * conj (SymplecticAlternant₃ ρ x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hn, add_mul, one_mul, ← mul_assoc, scale_row ρ x hx0 m, Finset.sum_mul]
    simp only [add_mul, Finset.sum_add_distrib]
    rw [← Finset.add_sum_erase Finset.univ (fun i => SymplecticAlternant₃ (Function.update ρ i (ρ i - m)) x * conj (SymplecticAlternant₃ ρ x))
      (Finset.mem_univ i₀)]
    have hneg : SymplecticAlternant₃ (Function.update ρ i₀ (ρ i₀ - m)) x = -SymplecticAlternant₃ ρ x := by
      have : ρ i₀ - m = -ρ i₀ := by rw [hρi₀]; push_cast; omega
      rw [this, neg_row]
    rw [hneg]
    simp only [hKp, hKm]
    push_cast
    ring
  rw [torusMean_congr _ _ hpt, torusMean_eq]
  rw [integral_add (integrable_finsetSum _ fun i _ => orth_int (Kp i) ρ)
    (integrable_finsetSum _ fun i _ => orth_int (Km i) ρ)]
  rw [integral_finsetSum _ fun i _ => orth_int (Kp i) ρ, integral_finsetSum _ fun i _ => orth_int (Km i) ρ]
  rw [Finset.sum_eq_zero fun i _ => (by rw [← torusMean_eq (fun x => SymplecticAlternant₃ (Kp i) x * conj (SymplecticAlternant₃ ρ x))]; exact orth _ _ (hKp0 i)),
    Finset.sum_eq_zero fun i hi => (by rw [← torusMean_eq (fun x => SymplecticAlternant₃ (Km i) x * conj (SymplecticAlternant₃ ρ x))]; exact orth _ _ (hKm0 i hi)),
    add_zero]

end ArtinGaloisProofs.TraceWeightEstimate
