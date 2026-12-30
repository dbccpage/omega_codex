import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.PermutationZeta.Coefficients

noncomputable section

namespace PadicSections
namespace G

open HR
open Classical

theorem coeff_weightZeta_pow {k X : Type} [Field k] (ph : Equiv.Perm X) (w : X → k) (O : Type)
    (ρ : Equiv.Perm O) (π : X → O) (o0 : O) (f : ℕ) (hfp : f = Function.minimalPeriod ρ o0)
    (hf : 1 ≤ f) (hπ : ∀ x, π (ph x) = ρ (π x))
    (hw : ∀ x, (¬ ∃ i : ℕ, (ρ ^ i) o0 = π x) → w x = 0) (m : ℕ) :
    PowerSeries.coeff (f * m) (weightedOrbitZeta ph w) =
        PowerSeries.coeff m (weightedOrbitZeta (ph ^ f)
          (fun x => if π x = o0 then ∏ i ∈ Finset.range f, w ((ph ^ i) x) else 0)) ∧
      (¬ f ∣ m → PowerSeries.coeff m (weightedOrbitZeta ph w) = 0) := by
  set w' : X → k := fun x => if π x = o0 then ∏ i ∈ Finset.range f, w ((ph ^ i) x) else 0
    with hw'
  have aiX : ∀ (σ : Equiv.Perm X) y, σ (σ⁻¹ y) = y := fun σ y => by
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have iaX : ∀ (σ : Equiv.Perm X) y, σ⁻¹ (σ y) = y := fun σ y => by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have aiO : ∀ (σ : Equiv.Perm O) y, σ (σ⁻¹ y) = y := fun σ y => by
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  have iaO : ∀ (σ : Equiv.Perm O) y, σ⁻¹ (σ y) = y := fun σ y => by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  have hπi : ∀ (i : ℕ) (z : X), π ((ph ^ i) z) = (ρ ^ i) (π z) := by
    intro i; induction i with
    | zero => intro z; simp
    | succ i ih =>
      intro z; rw [pow_succ', Equiv.Perm.mul_apply, hπ, ih, pow_succ', Equiv.Perm.mul_apply]
  have hπinv : ∀ (i : ℕ) (y : X), π ((ph ^ i)⁻¹ y) = (ρ ^ i)⁻¹ (π y) := by
    intro i y
    have h := hπi i ((ph ^ i)⁻¹ y)
    rw [aiX] at h
    rw [h, iaO]
  have hper : (ρ ^ f) o0 = o0 := by
    rw [← Equiv.Perm.iterate_eq_pow, hfp]; exact Function.iterate_minimalPeriod
  have hinj : ∀ i j, i < f → j < f → (ρ ^ i) o0 = (ρ ^ j) o0 → i = j := by
    intro i j hi hj h
    rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
    subst hfp
    exact Function.iterate_injOn_Iio_minimalPeriod hi hj h
  have hpow : ∀ q, (ρ ^ (f * q)) o0 = o0 := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
  have hred : ∀ i, ∃ r, r < f ∧ (ρ ^ i) o0 = (ρ ^ r) o0 := by
    intro i
    refine ⟨i % f, Nat.mod_lt _ (by omega), ?_⟩
    conv_lhs => rw [← Nat.mod_add_div i f, pow_add, Equiv.Perm.mul_apply, hpow]
  let Φ : (X →₀ ℕ) → (X →₀ ℕ) := fun E' =>
    ∑ i ∈ Finset.range f, Finsupp.equivMapDomain (ph ^ i) E'
  have hΦa : ∀ E' y, Φ E' y = ∑ i ∈ Finset.range f, E' ((ph ^ i)⁻¹ y) := by
    intro E' y
    simp only [Φ, Finsupp.finsetSum_apply, Finsupp.equivMapDomain_apply, Equiv.Perm.inv_def]
  have hΦz : ∀ E' : X →₀ ℕ, (∀ x, E' x ≠ 0 → π x = o0) → ∀ y,
      (∀ r, r < f → π y ≠ (ρ ^ r) o0) → Φ E' y = 0 := by
    intro E' hE' y hy
    rw [hΦa]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_contra h
    have := hE' _ h
    rw [hπinv] at this
    apply hy i (Finset.mem_range.1 hi)
    rw [← this, aiO]
  have hΦr : ∀ E' : X →₀ ℕ, (∀ x, E' x ≠ 0 → π x = o0) → ∀ y r, r < f → π y = (ρ ^ r) o0 →
      Φ E' y = E' ((ph ^ r)⁻¹ y) := by
    intro E' hE' y r hr hy
    rw [hΦa]
    refine Finset.sum_eq_single r (fun i hi hir => ?_) (fun h => absurd (Finset.mem_range.2 hr) h)
    by_contra h
    have := hE' _ h
    rw [hπinv] at this
    apply hir
    apply hinj i r (Finset.mem_range.1 hi) hr
    rw [← hy, ← this, aiO]
  have hΦinv : ∀ E' : X →₀ ℕ, (∀ x, E' ((ph ^ f) x) = E' x) → ∀ y, Φ E' (ph y) = Φ E' y := by
    intro E' hE' y
    rw [hΦa, hΦa]
    obtain ⟨n, hn⟩ : ∃ n, f = n + 1 := ⟨f - 1, by omega⟩
    rw [hn, Finset.sum_range_succ', Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply, iaX]
    · rw [pow_zero, inv_one, Equiv.Perm.one_apply, ← hE' ((ph ^ n)⁻¹ y), hn, pow_succ',
        Equiv.Perm.mul_apply, aiX]
  have hΦdeg : ∀ E' : X →₀ ℕ, ((Φ E').sum fun _ a => a) = f * (E'.sum fun _ a => a) := by
    intro E'
    simp only [Φ]
    rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) (fun _ _ _ => rfl)]
    rw [Finset.sum_congr rfl (fun i _ => (show ((Finsupp.equivMapDomain (ph ^ i) E').sum
        fun _ a => a) = E'.sum fun _ a => a by
          rw [Finsupp.equivMapDomain_eq_mapDomain,
            Finsupp.sum_mapDomain_index_inj (ph ^ i).injective])),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hΦt : ∀ E' : X →₀ ℕ, (∀ x, E' x ≠ 0 → π x = o0) → weightZetaTerm w (Φ E') = weightZetaTerm w' E' := by
    intro E' hE'
    unfold weightZetaTerm; simp only [Φ]
    rw [← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    have h1 : ∀ i, (Finsupp.equivMapDomain (ph ^ i) E').prod (fun x a => w x ^ a) =
        E'.prod (fun x a => w ((ph ^ i) x) ^ a) := by
      intro i
      rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.prod_mapDomain_index_inj (ph ^ i).injective]
    simp only [h1]
    unfold Finsupp.prod
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun x hx => ?_
    show (∏ i ∈ Finset.range f, w ((ph ^ i) x) ^ E' x) = w' x ^ E' x
    rw [hw']
    dsimp only
    rw [if_pos (hE' x (Finsupp.mem_support_iff.1 hx)), Finset.prod_pow]
  have hsupp' : ∀ E' : X →₀ ℕ, weightZetaTerm w' E' ≠ 0 → ∀ x, E' x ≠ 0 → π x = o0 := by
    intro E' h x hx
    have := weightZetaTerm_ne w' E' h x (Finsupp.mem_support_iff.2 hx)
    by_contra h0; apply this; simp only [hw', if_neg h0]
  have hfs : ∀ E : X →₀ ℕ, ∀ x, (E.filter (fun x => π x = o0)) x ≠ 0 → π x = o0 := by
    intro E x hx; by_contra h; rw [Finsupp.filter_apply, if_neg h] at hx; exact hx rfl
  have hdec : ∀ E : X →₀ ℕ, (∀ x, E (ph x) = E x) → weightZetaTerm w E ≠ 0 →
      Φ (E.filter (fun x => π x = o0)) = E ∧
      (∀ x, (E.filter (fun x => π x = o0)) ((ph ^ f) x) = (E.filter (fun x => π x = o0)) x) := by
    intro E hinv hne
    constructor
    · ext y
      by_cases hy : ∃ i : ℕ, (ρ ^ i) o0 = π y
      · obtain ⟨i, hi⟩ := hy
        obtain ⟨r, hr, hir⟩ := hred i
        have hy' : π y = (ρ ^ r) o0 := by rw [← hi, hir]
        rw [hΦr _ (hfs E) y r hr hy', Finsupp.filter_apply,
          if_pos (by rw [hπinv, hy', iaO]), ← finsupp_apply_perm_pow_of_invariant ph E hinv r ((ph ^ r)⁻¹ y), aiX]
      · rw [hΦz _ (hfs E) y (fun r hr h => hy ⟨r, h.symm⟩)]
        by_contra h0
        exact weightZetaTerm_ne w E hne y (Finsupp.mem_support_iff.2 (Ne.symm h0)) (hw y hy)
    · intro x
      rw [Finsupp.filter_apply, Finsupp.filter_apply, finsupp_apply_perm_pow_of_invariant ph E hinv, hπi]
      have : (ρ ^ f) (π x) = o0 ↔ π x = o0 := by
        constructor
        · intro h; apply (ρ ^ f).injective; rw [h, hper]
        · intro h; rw [h, hper]
      simp only [this]
  constructor
  · rw [coeff_zetaW_eq_finsum, coeff_zetaW_eq_finsum, ← finsum_mem_inter_support (weightZetaTerm w),
      ← finsum_mem_inter_support (weightZetaTerm w')]
    symm
    apply finsum_mem_eq_of_bijOn Φ
    · refine ⟨?_, ?_, ?_⟩
      · rintro E' ⟨⟨hinv, hd⟩, hne⟩
        have hs := hsupp' E' hne
        refine ⟨⟨hΦinv E' hinv, by rw [hΦdeg, hd]⟩, ?_⟩
        rw [Function.mem_support, hΦt E' hs]; exact hne
      · rintro E1 ⟨_, h1⟩ E2 ⟨_, h2⟩ h
        have s1 := hsupp' E1 h1
        have s2 := hsupp' E2 h2
        ext x
        by_cases hx : π x = o0
        · have e1 := hΦr E1 s1 x 0 (by omega) (by rw [pow_zero, Equiv.Perm.one_apply]; exact hx)
          have e2 := hΦr E2 s2 x 0 (by omega) (by rw [pow_zero, Equiv.Perm.one_apply]; exact hx)
          simp only [pow_zero, inv_one, Equiv.Perm.one_apply] at e1 e2
          rw [← e1, ← e2]
          exact congrArg (fun E => E x) h
        · have z1 : E1 x = 0 := by by_contra h0; exact hx (s1 x h0)
          have z2 : E2 x = 0 := by by_contra h0; exact hx (s2 x h0)
          rw [z1, z2]
      · rintro E ⟨⟨hinv, hd⟩, hne⟩
        obtain ⟨hΦE, hinv'⟩ := hdec E hinv hne
        refine ⟨E.filter (fun x => π x = o0), ⟨⟨hinv', ?_⟩, ?_⟩, hΦE⟩
        · have := hΦdeg (E.filter (fun x => π x = o0))
          rw [hΦE, hd] at this
          exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
        · rw [Function.mem_support, ← hΦt _ (hfs E), hΦE]; exact hne
    · intro E' hE'; exact (hΦt E' (hsupp' E' hE'.2)).symm
  · intro hndvd
    rw [coeff_zetaW_eq_finsum]
    apply finsum_mem_eq_zero_of_forall_eq_zero
    rintro E ⟨hinv, hd⟩
    by_contra hne
    obtain ⟨hΦE, _⟩ := hdec E hinv hne
    apply hndvd
    have := hΦdeg (E.filter (fun x => π x = o0))
    rw [hΦE, hd] at this
    exact ⟨_, this⟩

end G
end PadicSections
