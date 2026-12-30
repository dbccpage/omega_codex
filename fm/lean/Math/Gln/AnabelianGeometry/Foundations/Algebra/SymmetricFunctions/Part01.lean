import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra

private theorem coord {ι : Type} {s : ℕ} (S : Finset ι) (m : ι → ℤ) (v : ι → Fin s → ℤ) (e : ℤ)
    (h0 : ∑ x ∈ S, m x = 0) (hv : ∀ x ∈ S, v x ≤ 0)
    (hg : ∀ a : Fin s → ℤ, ∑ x ∈ S, (if a ≤ v x then m x else 0) = if a = 0 then e else 0) (i : Fin s) :
    ∑ x ∈ S, m x * v x i = if s = 1 then e else 0 := by
  obtain ⟨B, hB⟩ := ((S ×ˢ Finset.univ).image fun p : ι × Fin s => v p.1 p.2).finite_toSet.bddBelow
  set N := min B (-1) with hN
  have hN1 : N < 0 := by omega
  have hNv : ∀ x ∈ S, ∀ j, N ≤ v x j := fun x hx j => by
    have : B ≤ v x j := hB (by simp only [Finset.coe_image]; exact ⟨(x, j), by simp [hx], rfl⟩)
    omega
  have key : ∀ x ∈ S, m x * v x i = N * m x +
      ∑ t ∈ Finset.Ioc N 0, (if Function.update (fun _ => N) i t ≤ v x then m x else 0) := by
    intro x hx
    have h1 : (Finset.Ioc N 0).filter (fun t => Function.update (fun _ => N) i t ≤ v x)
        = Finset.Ioc N (v x i) := by
      ext t
      have : v x i ≤ 0 := hv x hx i
      simp only [Finset.mem_filter, Finset.mem_Ioc, update_le_iff]
      constructor
      · rintro ⟨⟨a, _⟩, b, _⟩; exact ⟨a, b⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, by omega⟩, b, fun j _ => hNv x hx j⟩
    rw [← Finset.sum_filter, h1, Finset.sum_const, nsmul_eq_mul, Int.card_Ioc_of_le _ _ (hNv x hx i)]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ← Finset.mul_sum, h0, Finset.sum_comm]
  simp only [hg, mul_zero, zero_add]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single 0]
    · rw [if_pos]; funext j; rw [Subsingleton.elim j i]; simp
    · intro b _ hb; rw [if_neg]; intro h; exact hb (by simpa using congrFun h i)
    · intro h; exact absurd (Finset.mem_Ioc.2 ⟨hN1, le_rfl⟩) h
  · have : Nontrivial (Fin s) := Fin.nontrivial_iff_two_le.2 (by have := i.2; omega)
    obtain ⟨j, hj⟩ := exists_ne i
    refine Finset.sum_eq_zero fun t _ => if_neg fun h => ?_
    have := congrFun h j
    rw [Function.update_of_ne hj] at this
    exact hN1.ne this

theorem fl_holds₄ : PosetMoebiusVanishing := by
  intro s PP _ _ mu v ell f L₀ _ hmu hv hle hR hord hfin hinv
  have hL0 : v L₀ = 0 := by
    have h1 : 0 ≤ v L₀ := (hle 0 L₀).1 (by simp)
    have h2 : L₀ ≤ v L₀ +ᵥ L₀ := (hle _ _).2 le_rfl
    have h3 : v L₀ +ᵥ L₀ ≤ (0 : Fin s → ℤ) +ᵥ L₀ := (hle _ _).2 (by rw [(hv _ _).1]; exact add_nonneg h1 h1)
    rw [zero_vadd] at h3
    have := congrArg v (le_antisymm h3 h2)
    rw [(hv _ _).1] at this
    simpa using this
  set R := hR.toFinset
  have mR : ∀ L, L ∈ R ↔ v L = 0 := fun L => hR.mem_toFinset
  obtain ⟨C, mC⟩ : ∃ C : PP → Finset PP, ∀ L L', L' ∈ C L ↔ mu L' L ≠ 0 :=
    ⟨fun L => (hfin L).1.toFinset, fun L L' => (hfin L).1.mem_toFinset⟩
  obtain ⟨D, mD⟩ : ∃ D : PP → Finset PP, ∀ L' L, L ∈ D L' ↔ mu L' L ≠ 0 :=
    ⟨fun L => (hfin L).2.1.toFinset, fun L L' => (hfin L).2.1.mem_toFinset⟩
  have sC : ∀ L, ∑ L' ∈ C L, mu L' L = 0 := fun L => by
    rw [← (hfin L).2.2.1, finsum_eq_sum_of_support_subset (s := C L)]
    intro x hx; exact (mC _ _).2 hx
  have sD : ∀ L', ∑ L ∈ D L', mu L' L = 0 := fun L => by
    rw [← (hfin L).2.2.2, finsum_eq_sum_of_support_subset (s := D L)]
    intro x hx; exact (mD _ _).2 hx
  let G : PP → PP → ℤ := fun L' L => mu L' L * (ell L' - ∑ i, f i * v L i)
  have hG : ∀ (a : Fin s → ℤ) L' L, G (a +ᵥ L') (a +ᵥ L) = G L' L := fun a L' L => by
    simp only [G, hmu, (hv _ _).1, (hv _ _).2, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have e1 : ∑ᶠ (L) (_ : v L = 0), ∑ᶠ L', mu L' L * (ell L' - ell L) = ∑ L ∈ R, ∑ L' ∈ C L, G L' L := by
    refine (finsum_mem_eq_finite_toFinset_sum _ hR).trans (Finset.sum_congr rfl fun L hL => ?_)
    rw [finsum_eq_sum_of_support_subset (s := C L)]
    · simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sC, zero_mul]
    · intro x hx; exact (mC _ _).2 (left_ne_zero_of_mul hx)
  have e2 : ∑ L ∈ R, ∑ L' ∈ C L, G L' L = ∑ L' ∈ R, ∑ L ∈ D L', G L' L := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij' (fun p => ⟨(-v p.2) +ᵥ p.2, (-v p.2) +ᵥ p.1⟩)
      (fun p => ⟨(-v p.2) +ᵥ p.2, (-v p.2) +ᵥ p.1⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨x, y⟩ h
      simp only [Finset.mem_sigma, mR, mC, mD] at h
    · simp only [Finset.mem_sigma, mR, mD, hmu, (hv _ _).1]; exact ⟨by simp, h.2⟩
    · simp only [Finset.mem_sigma, mR, mC, hmu, (hv _ _).1]; exact ⟨by simp, h.2⟩
    · simp [(hv _ _).1, h.1]
    · simp [(hv _ _).1, h.1]
    · exact (hG _ _ _).symm
  have e3 : ∀ L' ∈ R, ∀ i, ∑ L ∈ D L', mu L' L * v L i
      = if s = 1 then (if L' = L₀ then 1 else 0) else 0 := by
    intro L' hL'
    rw [mR] at hL'
    refine coord _ _ _ _ (sD L') (fun L hL => ?_) fun a => ?_
    · rw [← hL', ← hle]; exact (hord _ _ ((mD _ _).1 hL)).trans ((hle _ _).2 le_rfl)
    · by_cases ha : L' ≤ a +ᵥ L₀
      · have h := hinv _ _ ha
        simp only [finsum_eq_if, hle] at h
        rw [finsum_eq_sum_of_support_subset (s := D L')] at h
        · refine Eq.trans (by convert h) ?_
          by_cases h0 : a = 0
          · simp [h0]
          · rw [if_neg h0, if_neg]
            intro e
            rw [e, (hv _ _).1, hL0, add_zero] at hL'
            exact h0 hL'
        · intro x hx
          refine (mD _ _).2 fun h0 => hx ?_
          simp [h0]
      · rw [if_neg]
        · exact Finset.sum_eq_zero fun L hL => if_neg fun h =>
            ha ((hord _ _ ((mD _ _).1 hL)).trans ((hle _ _).2 h))
        · rintro rfl; exact ha ((hle _ _).2 hL'.ge)
  have e4 : ∀ L' ∈ R, ∑ L ∈ D L', G L' L
      = if L' = L₀ then -(if s = 1 then ∑ i, f i else 0) else 0 := by
    intro L' hL'
    have : ∑ L ∈ D L', mu L' L * ∑ i, f i * v L i = ∑ i, f i * ∑ L ∈ D L', mu L' L * v L i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [G, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sD, this, e3 L' hL']
    split_ifs <;> simp
  rw [e1, e2, Finset.sum_congr rfl e4, Finset.sum_ite_eq', if_pos ((mR _).2 hL0), neg_neg]
end PadicSections.G.FunctionFieldLanglands.SymmetricFunctionAlgebra
