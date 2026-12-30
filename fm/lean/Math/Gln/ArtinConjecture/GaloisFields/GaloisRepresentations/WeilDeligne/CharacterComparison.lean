import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.ConstituentCount
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.CommutingNormalSubgroup
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilGroupInducedCharacters
open ArtinGalois.Par ArtinGalois.EL
open LocalCorrespondence (WD)

section cmp
variable {z : LocalCorrespondence.LF} {n : ℕ}

theorem hom_eq_one (hB : WDb) {R R' : WD z n}
    (hm : ∀ μ : z.W →* ℂˣ, IsOpen {w | μ w = 1} → mult R μ = mult R' μ) {l : ℕ} (T : WD z l) (hl : l = 1) :
    hom R T = hom R' T := by
  subst hl
  rw [← (hB z).2.1 n R T (chr T) (chr_tr T), ← (hB z).2.1 n R' T (chr T) (chr_tr T)]
  exact hm _ (chr_open T)

theorem ab_eq (hA : WDa) (hB : WDb) (R R' : WD z n) (hab : ∀ u v, R.ρ u * R.ρ v = R.ρ v * R.ρ u)
    (hm : ∀ μ : z.W →* ℂˣ, IsOpen {w | μ w = 1} → mult R μ = mult R' μ) : R.tr = R'.tr := by
  refine count hA R R' fun l T hT h0 => ?_
  have hl := irr_comm T hT fun u v => inter_comm R T hT h0 u v (hab u v)
  exact (hom_eq_one hB hm T hl).symm

theorem sum_tr_eq_sum_card_fiber_mul {k : ℕ} {d : Fin k → ℕ} (T : ∀ i, WD z (d i)) (s : Finset (Fin k))
    (S : Finset (z.W → ℂ)) (hs : ∀ i ∈ s, (T i).tr ∈ S) (w : z.W) :
    ∑ i ∈ s, (T i).tr w = ∑ t ∈ S, ((s.filter fun i => (T i).tr = t).card : ℂ) * t w := by
  rw [← Finset.sum_fiberwise_of_maps_to hs]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2]), Finset.sum_const, nsmul_eq_mul]

theorem tr_one_dim (hA : WDa) {k : ℕ} {d : Fin k → ℕ} (R : WD z n) (T : ∀ i, WD z (d i))
    (hT : ∀ i, (T i).Irr) (hV : R.tr = ∑ i, (T i).tr) (H : Subgroup z.W)
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, R.ρ h₁ * R.ρ h₂ = R.ρ h₂ * R.ρ h₁) (w : z.W)
    (hn : ∀ h ∈ H, w⁻¹ * h * w ∈ H) (hg : ∀ u, ∃ a : ℕ, ∃ h ∈ H, u = w ^ a * h)
    (S : Finset (z.W → ℂ)) (hS : ∀ i, d i = 1 → (T i).tr ∈ S) (hS1 : ∀ t ∈ S, t 1 = 1) :
    R.tr w = ∑ t ∈ S, ((Finset.univ.filter fun i => (T i).tr = t).card : ℂ) * t w := by
  have hz : ∀ i, d i ≠ 1 → (T i).tr w = 0 := by
    intro i hi
    have h0 : hom R (T i) ≠ 0 := by
      rw [hom_eq_count hA R T hT hV (T i) (hT i)]
      exact Finset.card_ne_zero.2 ⟨i, by simp⟩
    exact tr_zero (T i) (hT i) hi H (fun a ha b hb => inter_comm R (T i) (hT i) h0 a b (hH a ha b hb)) w hn hg
  set s := Finset.univ.filter fun i => d i = 1
  have e1 : R.tr w = ∑ i ∈ s, (T i).tr w := by
    rw [hV, Finset.sum_apply]
    refine (Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hz i ?_).symm
    simpa [s] using hi
  rw [e1, sum_tr_eq_sum_card_fiber_mul T s S (fun i hi => hS i (Finset.mem_filter.1 hi).2) w]
  refine Finset.sum_congr rfl fun t ht => ?_
  congr 3
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, s]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have := tr_one (T i)
    rw [h, hS1 t ht] at this
    exact_mod_cast this.symm

theorem tr_eq_at (hA : WDa) (hB : WDb) (R R' : WD z n) (H : Subgroup z.W)
    (hH : ∀ h₁ ∈ H, ∀ h₂ ∈ H, R.ρ h₁ * R.ρ h₂ = R.ρ h₂ * R.ρ h₁)
    (hH' : ∀ h₁ ∈ H, ∀ h₂ ∈ H, R'.ρ h₁ * R'.ρ h₂ = R'.ρ h₂ * R'.ρ h₁) (w : z.W)
    (hn : ∀ h ∈ H, w⁻¹ * h * w ∈ H) (hg : ∀ u, ∃ a : ℕ, ∃ h ∈ H, u = w ^ a * h)
    (hm : ∀ μ : z.W →* ℂˣ, IsOpen {w | μ w = 1} → mult R μ = mult R' μ) : R.tr w = R'.tr w := by
  obtain ⟨k, d, T, hT, hV⟩ := (hA z).2.1 n R
  obtain ⟨k', d', T', hT', hV'⟩ := (hA z).2.1 n R'
  set S := (Finset.univ.filter (fun i => d i = 1)).image (fun i => (T i).tr) ∪
    (Finset.univ.filter (fun i => d' i = 1)).image (fun i => (T' i).tr)
  have hS : ∀ i, d i = 1 → (T i).tr ∈ S := fun i hi =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  have hS' : ∀ i, d' i = 1 → (T' i).tr ∈ S := fun i hi =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
  have hreal : ∀ t ∈ S, ∃ (l : ℕ) (U : WD z l), U.Irr ∧ l = 1 ∧ U.tr = t := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact ⟨d i, T i, (hT i).1, (Finset.mem_filter.1 hi).2, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      exact ⟨d' i, T' i, (hT' i).1, (Finset.mem_filter.1 hi).2, rfl⟩
  have hS1 : ∀ t ∈ S, t 1 = 1 := by
    intro t ht
    obtain ⟨l, U, -, hl, rfl⟩ := hreal t ht
    rw [tr_one, hl, Nat.cast_one]
  rw [tr_one_dim hA R T (fun i => (hT i).1) hV H hH w hn hg S hS hS1,
    tr_one_dim hA R' T' (fun i => (hT' i).1) hV' H hH' w hn hg S hS' hS1]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨l, U, hU, hl, rfl⟩ := hreal t ht
  rw [← hom_eq_count hA R T (fun i => (hT i).1) hV U hU, ← hom_eq_count hA R' T' (fun i => (hT' i).1) hV' U hU,
    hom_eq_one hB hm U hl]

end cmp
end ArtinGaloisProofs.WeilGroupInducedCharacters
