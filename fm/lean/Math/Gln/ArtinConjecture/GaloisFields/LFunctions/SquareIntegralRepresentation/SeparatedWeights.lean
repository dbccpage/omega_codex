import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.MixedMonomials
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places

set_option linter.unusedSectionVars false
variable {P : Places}

def separatedWeight {ι : Type} (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (A Aφ Aψ A' Aφ' Aψ' : P.P → ℂ) : ℂ :=
  ∑ e ∈ Fs, d e * mon A Aφ Aψ (s₁ e) * conj (mon A' Aφ' Aψ' (s₂ e))

theorem exp_pt (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {ι : Type} (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)
    (κ : P.P →₀ ℕ) (A Aφ Aψ A' Aφ' Aψ' : P.P → ℂ) :
    separatedWeight Fs d s₁ s₂ A Aφ Aψ A' Aφ' Aψ' * mono (fun p => l₁ * A p + l₂ * st A' p) κ =
      ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ, (d q.1 * bw l₁ l₂ κ q.2) *
        (mon A Aφ Aψ (s₁ q.1 + (q.2.1, 0, 0)) * conj (mon A' Aφ' Aψ' (s₂ q.1 + (monomialCompBar q.2.2, 0, 0)))) := by
  rw [pe hMexp, separatedWeight, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mon_add, mon_add, mon_first, mon_first, map_mul]
  ring

theorem exp_int (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) {U U' ι : Type} [MeasurableSpace U] [MeasurableSpace U'] (m : Measure U)
    (m' : Measure U') [SigmaFinite m] [SigmaFinite m'] (Fs : Finset ι) (d : ι → ℂ) (s₁ s₂ : ι → Shape P) (l₁ l₂ : ℂ)
    (κ : P.P →₀ ℕ) (g N : U → ℂ) (A Aφ Aψ : U → P.P → ℂ) (g' N' : U' → ℂ) (A' Aφ' Aψ' : U' → P.P → ℂ)
    (hi : ∀ s, Integrable (fun t => g t * N t * mon (A t) (Aφ t) (Aψ t) s) m)
    (hi' : ∀ s, Integrable (fun t => g' t * N' t * mon (A' t) (Aφ' t) (Aψ' t) s) m') :
    Integrable (fun t : U × U' => g t.1 * N t.1 * conj (g' t.2 * N' t.2) *
        separatedWeight Fs d s₁ s₂ (A t.1) (Aφ t.1) (Aψ t.1) (A' t.2) (Aφ' t.2) (Aψ' t.2) *
        mono (fun p => l₁ * A t.1 p + l₂ * st (A' t.2) p) κ) (m.prod m') ∧
    ∫ t : U × U', g t.1 * N t.1 * conj (g' t.2 * N' t.2) *
        separatedWeight Fs d s₁ s₂ (A t.1) (Aφ t.1) (Aψ t.1) (A' t.2) (Aφ' t.2) (Aψ' t.2) *
        mono (fun p => l₁ * A t.1 p + l₂ * st (A' t.2) p) κ ∂(m.prod m') =
      ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ, (d q.1 * bw l₁ l₂ κ q.2) *
        ((∫ t, g t * N t * mon (A t) (Aφ t) (Aψ t) (s₁ q.1 + (q.2.1, 0, 0)) ∂m) *
          conj (∫ t, g' t * N' t * mon (A' t) (Aφ' t) (Aψ' t) (s₂ q.1 + (monomialCompBar q.2.2, 0, 0)) ∂m')) := by
  let g₁ : ι × ((P.P →₀ ℕ) × (P.P →₀ ℕ)) → U → ℂ := fun q t =>
    g t * N t * mon (A t) (Aφ t) (Aψ t) (s₁ q.1 + (q.2.1, 0, 0))
  let g₂ : ι × ((P.P →₀ ℕ) × (P.P →₀ ℕ)) → U' → ℂ := fun q t =>
    g' t * N' t * mon (A' t) (Aφ' t) (Aψ' t) (s₂ q.1 + (monomialCompBar q.2.2, 0, 0))
  have hpt : ∀ t : U × U', g t.1 * N t.1 * conj (g' t.2 * N' t.2) *
        separatedWeight Fs d s₁ s₂ (A t.1) (Aφ t.1) (Aψ t.1) (A' t.2) (Aφ' t.2) (Aψ' t.2) *
        mono (fun p => l₁ * A t.1 p + l₂ * st (A' t.2) p) κ =
      ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ, (d q.1 * bw l₁ l₂ κ q.2) * (g₁ q t.1 * conj (g₂ q t.2)) := by
    intro t
    rw [mul_assoc _ (separatedWeight _ _ _ _ _ _ _ _ _ _), exp_pt hMexp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [g₁, g₂, map_mul]; ring
  have e := int_prod_sum m m' (Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ) (fun q => d q.1 * bw l₁ l₂ κ q.2) g₁ g₂
    (fun q => hi _) (fun q => hi' _)
  have hI : Integrable (fun t : U × U' => ∑ q ∈ Fs ×ˢ Finset.HasAntidiagonal.antidiagonal κ,
      (d q.1 * bw l₁ l₂ κ q.2) * (g₁ q t.1 * conj (g₂ q t.2))) (m.prod m') :=
    integrable_finsetSum _ fun q _ => ((hi _).mul_prod (int_conj (hi' _))).const_mul _
  refine ⟨hI.congr (Filter.Eventually.of_forall fun t => (hpt t).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt)]
  exact e

def ee {Y : Type} (b : P.P → Y → ℂ) (y : Y) (ν : P.P →₀ ℕ) : ℂ := (fact ν : ℂ)⁻¹ * mono (fun p => -b p y) ν

theorem ee_mbar_eq_conj {Y : Type} (b : P.P → Y → ℂ) (y : Y) (hbb : ∀ p, b (bar p) y = conj (b p y)) (ν : P.P →₀ ℕ) :
    ee b y (monomialCompBar ν) = conj (ee b y ν) := by
  unfold ee
  rw [fact_mbar_eq, mono_mbar_eq_mono_comp_bar, map_mul, map_inv₀, map_natCast, ← mono_conj]
  congr 2; funext p; rw [hbb, map_neg]

theorem forall_mem_support_of_ee_ne_zero {Y : Type} (b : P.P → Y → ℂ) (y : Y) (bigp : P.P → Prop) (norms_le_uniformBound : ∀ p, b p y ≠ 0 → bigp p)
    (ν : P.P →₀ ℕ) (h : ee b y ν ≠ 0) : ∀ p ∈ ν.support, bigp p := by
  intro p hp
  by_contra hc
  apply h
  unfold ee mono Finsupp.prod
  rw [Finset.prod_eq_zero hp, mul_zero]
  have : b p y = 0 := by by_contra h'; exact hc (norms_le_uniformBound p h')
  show (-b p y) ^ ν p = 0
  rw [this, neg_zero, zero_pow (Finsupp.mem_support_iff.mp hp)]

theorem one_le_len (hnm : ∀ p : P.P, 1 ≤ nm p) (μ : P.P →₀ ℕ) : 1 ≤ len μ := by
  unfold len Finsupp.prod
  exact Finset.one_le_prod' fun p _ => Nat.one_le_pow _ _ (hnm p)

theorem len_le_add (hnm : ∀ p : P.P, 1 ≤ nm p) (μ κ : P.P →₀ ℕ) : (len κ : ℝ) ≤ len (μ + κ) := by
  rw [len_add, Nat.cast_mul]
  have := one_le_len hnm μ
  have h0 : (0 : ℝ) ≤ len κ := Nat.cast_nonneg _
  nlinarith [(Nat.one_le_cast (α := ℝ)).mpr this]

theorem len_le_add' (hnm : ∀ p : P.P, 1 ≤ nm p) (μ κ : P.P →₀ ℕ) : (len μ : ℝ) ≤ len (μ + κ) := by
  rw [add_comm]; exact len_le_add hnm κ μ

theorem len_mono (hnm : ∀ p : P.P, 1 ≤ nm p) {κ μ : P.P →₀ ℕ} (h : κ ≤ μ) : (len κ : ℝ) ≤ len μ := by
  rw [← add_tsub_cancel_of_le h]; exact len_le_add' hnm κ (μ - κ)

theorem sum_antidiag_split (S S₂ : Finset (P.P →₀ ℕ)) (W : (P.P →₀ ℕ) × (P.P →₀ ℕ) → ℂ)
    (hW : ∀ k, W k ≠ 0 → k.1 ∈ S ∧ k.2 ∈ S) (hSS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S₂) :
    ∑ ν ∈ S₂, ∑ k ∈ Finset.HasAntidiagonal.antidiagonal ν, W k = ∑ k ∈ S ×ˢ S, W k := by
  rw [← Finset.sum_biUnion]
  · refine (Finset.sum_subset (fun k hk => ?_) fun k hk hk' => ?_).symm
    · rw [Finset.mem_product] at hk
      simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
      exact ⟨_, hSS _ hk.1 _ hk.2, rfl⟩
    · by_contra h
      exact hk' (Finset.mem_product.mpr (hW k h))
  · intro μ _ ν _ hμν
    refine Finset.disjoint_left.mpr fun x hx hx' => hμν ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hx'
    rw [← hx, ← hx']

end ArtinGaloisProofs.A6Flat
