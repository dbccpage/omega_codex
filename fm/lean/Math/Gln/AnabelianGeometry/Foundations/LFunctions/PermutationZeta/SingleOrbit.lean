import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Coefficients

noncomputable section

namespace PadicSections
namespace G

open HR
open Classical

theorem weightZeta_comp_injective {k X : Type} [Field k] (ph : Equiv.Perm X) (X' : Type) (ph' : Equiv.Perm X')
    (ι : X' → X) (w : X → k) (hι : Function.Injective ι) (heq : ∀ x, ι (ph' x) = ph (ι x))
    (hw : ∀ x, x ∉ Set.range ι → w x = 0) : weightedOrbitZeta ph w = weightedOrbitZeta ph' (w ∘ ι) := by
  have hrange : ∀ x, ph x ∈ Set.range ι ↔ x ∈ Set.range ι := by
    intro x; constructor
    · rintro ⟨y, hy⟩
      exact ⟨ph'⁻¹ y, ph.injective (by rw [← heq]; simpa using hy)⟩
    · rintro ⟨y, rfl⟩; exact ⟨ph' y, heq y⟩
  have hprod : ∀ E' : X' →₀ ℕ, weightZetaTerm w (Finsupp.mapDomain ι E') = weightZetaTerm (w ∘ ι) E' := by
    intro E'; unfold weightZetaTerm
    exact Finsupp.prod_mapDomain_index_inj hι
  have hdeg : ∀ E' : X' →₀ ℕ,
      ((Finsupp.mapDomain ι E').sum fun _ a => a) = E'.sum fun _ a => a := by
    intro E'; exact Finsupp.sum_mapDomain_index_inj hι
  ext m
  rw [coeff_zetaW_eq_finsum, coeff_zetaW_eq_finsum, ← finsum_mem_inter_support (weightZetaTerm w),
    ← finsum_mem_inter_support (weightZetaTerm (w ∘ ι))]
  symm
  apply finsum_mem_eq_of_bijOn (fun E' => Finsupp.mapDomain ι E')
  · refine ⟨?_, ?_, ?_⟩
    · rintro E' ⟨⟨hinv, hd⟩, hne⟩
      refine ⟨⟨fun x => ?_, by rw [hdeg]; exact hd⟩, ?_⟩
      · by_cases hx : x ∈ Set.range ι
        · obtain ⟨y, rfl⟩ := hx
          rw [← heq, Finsupp.mapDomain_apply_of_injective hι, Finsupp.mapDomain_apply_of_injective hι, hinv]
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hx,
            Finsupp.mapDomain_of_notMem_range _ _ (fun h => hx ((hrange x).1 h))]
      · rw [Function.mem_support, hprod]; exact hne
    · intro E1 _ E2 _ h; exact Finsupp.mapDomain_injective hι h
    · rintro E ⟨⟨hinv, hd⟩, hne⟩
      have hsupp : ↑E.support ⊆ Set.range ι := by
        intro x hx; by_contra h; exact weightZetaTerm_ne w E hne x hx (hw x h)
      refine ⟨Finsupp.comapDomain ι E hι.injOn, ⟨⟨fun y => ?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [Finsupp.comapDomain_apply, heq, hinv]
      · rw [← hdeg, Finsupp.mapDomain_comapDomain ι hι E hsupp]; exact hd
      · rw [Function.mem_support, ← hprod, Finsupp.mapDomain_comapDomain ι hι E hsupp]; exact hne
      · exact Finsupp.mapDomain_comapDomain ι hι E hsupp
  · intro E' _; exact (hprod E').symm

def constExponentOn {X : Type} (Y : Set X) (T : Finset X) (hT : ∀ x, x ∈ Y → x ∈ T) (c : ℕ) : X →₀ ℕ :=
  Finsupp.onFinset T (fun x => if x ∈ Y then c else 0) (by
    intro x hx; by_contra h; exact hx (by rw [if_neg (fun hy => h (hT x hy))]))

theorem coeff_zetaW_indicator_orbit {k X : Type} [Field k] (ph : Equiv.Perm X) (Y : Set X) (L : ℕ)
    (hY : Y.Finite) (hne : Y.Nonempty) (hcard : Nat.card Y = L)
    (htr : ∀ x ∈ Y, ∀ y ∈ Y, ∃ i : ℕ, (ph ^ i) x = y) (hst : ∀ x, ph x ∈ Y ↔ x ∈ Y) (m : ℕ) :
    PowerSeries.coeff m (weightedOrbitZeta ph (Y.indicator (1 : X → k))) = if L ∣ m then 1 else 0 := by
  set T := hY.toFinset with hTdef
  have hT : ∀ x, x ∈ Y → x ∈ T := fun x hx => hY.mem_toFinset.2 hx
  have hTY : ∀ x, x ∈ T → x ∈ Y := fun x hx => hY.mem_toFinset.1 hx
  have hTc : T.card = L := by
    rw [← hcard, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card Y hY]
  obtain ⟨x0, hx0⟩ := hne
  rw [coeff_zetaW_eq_sum_finsuppAntidiag ph _ m T (fun E _ _ h x hx => by
    have := weightZetaTerm_ne _ E h x hx
    by_contra hxT
    exact this (Set.indicator_of_notMem (fun hy => hxT (hT x hy)) _))]
  have hone : ∀ E ∈ (Finset.finsuppAntidiag T m).filter (fun E => ∀ x, E (ph x) = E x),
      weightZetaTerm (Y.indicator (1 : X → k)) E = 1 := by
    intro E hE
    simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hE
    unfold weightZetaTerm Finsupp.prod
    refine Finset.prod_eq_one fun x hx => ?_
    show Y.indicator 1 x ^ E x = 1
    rw [Set.indicator_of_mem (hTY x (hE.1.2 hx))]; simp
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hconst : ∀ E : X →₀ ℕ, (∀ x, E (ph x) = E x) → ∀ y ∈ Y, E y = E x0 := by
    intro E hE y hy
    obtain ⟨i, rfl⟩ := htr x0 hx0 y hy
    exact finsupp_apply_perm_pow_of_invariant ph E hE i x0
  by_cases hd : L ∣ m
  · rw [if_pos hd]
    obtain ⟨c, rfl⟩ := hd
    have : (Finset.finsuppAntidiag T (L * c)).filter (fun E => ∀ x, E (ph x) = E x) =
        {constExponentOn Y T hT c} := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hs, hsub⟩, hinv⟩
        have hE : E = constExponentOn Y T hT (E x0) := by
          ext y
          simp only [constExponentOn, Finsupp.onFinset_apply]
          split_ifs with hy
          · exact hconst E hinv y hy
          · by_contra h0
            exact hy (hTY y (hsub (Finsupp.mem_support_iff.2 h0)))
        have hs' : T.sum E = L * E x0 := by
          rw [Finset.sum_congr rfl (fun y hy => hconst E hinv y (hTY y hy)), Finset.sum_const,
            hTc, smul_eq_mul]
        have hL : 0 < L := by
          rw [← hTc]; exact Finset.card_pos.2 ⟨x0, hT x0 hx0⟩
        have : E x0 = c := by
          rw [hs'] at hs; exact Nat.eq_of_mul_eq_mul_left hL hs
        rw [hE, this]
      · rintro rfl
        refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, fun x => ?_⟩
        · show ∑ y ∈ T, (if y ∈ Y then c else 0) = L * c
          rw [Finset.sum_congr rfl (fun y hy => if_pos (hTY y hy)), Finset.sum_const, hTc,
            smul_eq_mul]
        · simp only [constExponentOn, Finsupp.onFinset_apply, hst]
    rw [this, Finset.card_singleton, Nat.cast_one]
  · rw [if_neg hd]
    have : (Finset.finsuppAntidiag T m).filter (fun E => ∀ x, E (ph x) = E x) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun E hE => hd ?_
      simp only [Finset.mem_filter, Finset.mem_finsuppAntidiag] at hE
      obtain ⟨⟨hs, _⟩, hinv⟩ := hE
      rw [← hs, Finset.sum_congr rfl (fun y hy => hconst E hinv y (hTY y hy)), Finset.sum_const,
        hTc, smul_eq_mul]
      exact dvd_mul_right L _
    rw [this, Finset.card_empty, Nat.cast_zero]

theorem weightZeta_indicator_orbit {k X : Type} [Field k] (ph : Equiv.Perm X) (Y : Set X) (L : ℕ) (hL : 1 ≤ L)
    (hY : Y.Finite) (hne : Y.Nonempty) (hcard : Nat.card Y = L)
    (htr : ∀ x ∈ Y, ∀ y ∈ Y, ∃ i : ℕ, (ph ^ i) x = y) (hst : ∀ x, ph x ∈ Y ↔ x ∈ Y) :
    weightedOrbitZeta ph (Y.indicator (1 : X → k)) * (1 - (PowerSeries.X : PowerSeries k) ^ L) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_one,
    coeff_zetaW_indicator_orbit ph Y L hY hne hcard htr hst n]
  by_cases h : L ≤ n
  · have h1 : L ∣ n - L ↔ L ∣ n := by
      rw [← Nat.dvd_add_right (dvd_refl L), Nat.add_sub_cancel' h]
    have h2 : n ≠ 0 := by omega
    rw [if_pos h, coeff_zetaW_indicator_orbit ph Y L hY hne hcard htr hst (n - L)]
    simp only [h1, if_neg h2]
    split_ifs <;> simp
  · have h1 : L ∣ n ↔ n = 0 :=
      ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd (by omega), fun h0 => h0 ▸ dvd_zero L⟩
    rw [if_neg h]
    simp only [h1]
    split_ifs <;> simp

end G
end PadicSections
