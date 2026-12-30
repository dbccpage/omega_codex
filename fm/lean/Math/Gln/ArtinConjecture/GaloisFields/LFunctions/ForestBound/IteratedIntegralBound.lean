import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.A6Rest

theorem tsum_lintegral_le {α β : Type*} [MeasurableSpace α] (μ : Measure α) (f : β → α → ℝ≥0∞) :
    ∑' k, ∫⁻ x, f k x ∂μ ≤ ∫⁻ x, ∑' k, f k x ∂μ := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h : ∀ s : Finset β, ∑ k ∈ s, ∫⁻ x, f k x ∂μ ≤ ∫⁻ x, ∑ k ∈ s, f k x ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine (add_le_add le_rfl ih).trans ?_
      refine (le_lintegral_add _ _).trans (le_of_eq ?_)
      congr 1; funext x; rw [Finset.sum_insert ha]
  exact (h s).trans (lintegral_mono fun x => ENNReal.sum_le_tsum s)

variable {K : Type*} (ν : K → Measure ℝ)

def Phi (n : ℕ) (G : (Fin n → K × ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' κ : Fin n → K, ∫⁻ t, G (fun a => (κ a, t a)) ∂(Measure.pi fun a => ν (κ a))

def TsumLIntegral (h : K × ℝ → ℝ≥0∞) : ℝ≥0∞ := ∑' k, ∫⁻ x, h (k, x) ∂ν k

theorem Phi_mono {n : ℕ} {G G' : (Fin n → K × ℝ) → ℝ≥0∞} (h : ∀ ξ, G ξ ≤ G' ξ) : Phi ν n G ≤ Phi ν n G' :=
  ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => h _

theorem tsumLIntegral_mono {G G' : K × ℝ → ℝ≥0∞} (h : ∀ ξ, G ξ ≤ G' ξ) : TsumLIntegral ν G ≤ TsumLIntegral ν G' :=
  ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => h _

theorem Phi_mul_const {n : ℕ} (G : (Fin n → K × ℝ) → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Phi ν n (fun ξ => G ξ * c) = Phi ν n G * c := by
  unfold Phi
  rw [← ENNReal.tsum_mul_right]
  congr 1; funext κ
  exact lintegral_mul_const' c _ hc

theorem tsumLIntegral_mul_const (G : K × ℝ → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    TsumLIntegral ν (fun ξ => G ξ * c) = TsumLIntegral ν G * c := by
  unfold TsumLIntegral
  rw [← ENNReal.tsum_mul_right]
  congr 1; funext κ
  exact lintegral_mul_const' c _ hc

variable [∀ k, SigmaFinite (ν k)]

theorem Phi_split {n : ℕ} (i : Fin (n + 1)) (G : (Fin (n + 1) → K × ℝ) → ℝ≥0∞) :
    Phi ν (n + 1) G ≤ Phi ν n (fun η => TsumLIntegral ν (fun x => G (i.insertNth x η))) := by
  unfold Phi TsumLIntegral
  rw [← Equiv.tsum_eq (Fin.insertNthEquiv (fun _ => K) i), ENNReal.tsum_prod']
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun κ' => ?_
  refine le_trans ?_ (tsum_lintegral_le _ _)
  refine ENNReal.tsum_le_tsum fun k => ?_
  set κ : Fin (n + 1) → K := i.insertNth k κ'
  have hp := measurePreserving_piFinSuccAbove (fun a => ν (κ a)) i
  have hκi : κ i = k := by simp [κ]
  have hκs : ∀ j, κ (i.succAbove j) = κ' j := by intro j; simp [κ]
  change (∫⁻ t, G (fun a => (κ a, t a)) ∂Measure.pi fun a => ν (κ a)) ≤ _
  rw [← hp.symm.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rw [← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans (le_of_eq ?_)
  have e1 : (Measure.pi fun j => ν (κ (i.succAbove j))) = Measure.pi fun j => ν (κ' j) := by
    congr 1; funext j; rw [hκs]
  have e2 : ν (κ i) = ν k := by rw [hκi]
  rw [e1, e2]
  congr 1; funext η; congr 1; funext x
  simp only [Prod.swap_prod_mk]
  congr 1
  refine funext fun a => ?_
  refine Fin.succAboveCases i ?_ (fun j => ?_) a
  · simp only [κ, Fin.insertNth_apply_same]
    exact congrArg _ (show (Fin.insertNthEquiv (fun _ => ℝ) i) (x, η) i = x by simp)
  · simp only [κ, Fin.insertNth_apply_succAbove]
    exact congrArg _ (show (Fin.insertNthEquiv (fun _ => ℝ) i) (x, η) (i.succAbove j) = η j by simp)

theorem Phi_zero_one : Phi ν 0 (fun _ => 1) ≤ 1 := by
  unfold Phi
  rw [tsum_eq_single (fun a => a.elim0) (fun b hb => absurd (Subsingleton.elim b _) hb)]
  simp

theorem forest (c : ℝ≥0∞) (hc : c ≠ ⊤) : ∀ (n : ℕ) (f : Fin n → (Fin n → K × ℝ) → ℝ≥0∞) (rk : Fin n → ℕ),
    (∀ a ξ ξ', (∀ b, b = a ∨ rk b < rk a → ξ b = ξ' b) → f a ξ = f a ξ') → (∀ a ξ, f a ξ ≠ ⊤) →
    (∀ a ξ, TsumLIntegral ν (fun x => f a (Function.update ξ a x)) ≤ c) →
    Phi ν n (fun ξ => ∏ a, f a ξ) ≤ c ^ n := by
  intro n
  induction n with
  | zero => intro f rk _ _ _; simpa using Phi_zero_one ν
  | succ n ih =>
    intro f rk hloc hfin hint
    by_cases hK : IsEmpty K
    · have : IsEmpty (Fin (n + 1) → K) := by
        refine ⟨fun κ => hK.false (κ 0)⟩
      simp [Phi]
    rw [not_isEmpty_iff] at hK
    obtain ⟨k₀⟩ := hK
    set x₀ : K × ℝ := (k₀, 0)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ rk ⟨0, Finset.mem_univ _⟩
    set f' : Fin n → (Fin n → K × ℝ) → ℝ≥0∞ := fun j η => f (i.succAbove j) (i.insertNth x₀ η)
    have hrest : ∀ x η j, f (i.succAbove j) (i.insertNth x η) = f' j η := by
      intro x η j
      apply hloc
      intro b hb
      refine Fin.succAboveCases i ?_ (fun b' => ?_) b hb
      · intro hb
        exfalso
        rcases hb with hb | hb
        · exact Fin.succAbove_ne i j hb.symm
        · exact absurd (hi _ (Finset.mem_univ _)) (not_le.2 hb)
      · intro _; simp
    have hprod : ∀ x η, ∏ a, f a (i.insertNth x η) = f i (i.insertNth x η) * ∏ j, f' j η := by
      intro x η
      rw [Fin.prod_univ_succAbove _ i]
      simp only [hrest]
    have hf'fin : ∀ η, ∏ j, f' j η ≠ ⊤ := fun η => ENNReal.prod_ne_top fun j _ => hfin _ _
    refine (Phi_split ν i _).trans ?_
    have step : ∀ η : Fin n → K × ℝ, TsumLIntegral ν (fun x => ∏ a, f a (i.insertNth x η)) ≤ (∏ j, f' j η) * c := by
      intro η
      simp_rw [hprod]
      rw [tsumLIntegral_mul_const ν _ _ (hf'fin η), mul_comm]
      refine mul_le_mul_right ?_ _
      have := hint i (i.insertNth x₀ η)
      simpa [Fin.update_insertNth] using this
    refine (Phi_mono ν step).trans ?_
    rw [Phi_mul_const ν _ _ hc, pow_succ]
    refine mul_le_mul_left ?_ _
    refine ih f' (fun j => rk (i.succAbove j)) ?_ (fun j η => hfin _ _) ?_
    · intro j ξ ξ' hξ
      apply hloc
      intro b hb
      refine Fin.succAboveCases i ?_ (fun b' => ?_) b hb
      · intro _; simp
      · intro hb
        simp only [Fin.insertNth_apply_succAbove]
        apply hξ
        rcases hb with hb | hb
        · exact Or.inl (Fin.succAbove_right_injective hb)
        · exact Or.inr hb
    · intro j η
      have := hint (i.succAbove j) (i.insertNth x₀ η)
      simpa [f', Fin.insertNth_update] using this
end ArtinGaloisProofs.A6Rest
