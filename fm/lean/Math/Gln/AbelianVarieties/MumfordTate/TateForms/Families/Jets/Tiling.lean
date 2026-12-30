import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.Defs

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def HasTopTerm {σ k : Type} [Field k] (m : σ →₀ ℕ) (c : k) (F : MvPowerSeries σ k) : Prop :=
  (∀ μ, MvPowerSeries.coeff μ F ≠ 0 → μ ≤ m) ∧ MvPowerSeries.coeff m F = c

theorem hasTopTerm_mul {σ k : Type} [Field k] {m m' : σ →₀ ℕ} {c c' : k} {F G : MvPowerSeries σ k}
    (hF : HasTopTerm m c F) (hG : HasTopTerm m' c' G) : HasTopTerm (m + m') (c * c') (F * G) := by
  classical
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_mul] at hμ
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    exact add_le_add (hF.1 _ (left_ne_zero_of_mul hne)) (hG.1 _ (right_ne_zero_of_mul hne))
  · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (m, m'), hF.2, hG.2]
    · intro p hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_contra h
      have h1 := hF.1 _ (left_ne_zero_of_mul h)
      have h2 := hG.1 _ (right_ne_zero_of_mul h)
      have e1 : p.1 = m := le_antisymm h1 ((add_le_add_iff_right m').mp
        (by rw [← hp]; exact add_le_add le_rfl h2))
      have e2 : p.2 = m' := by rw [e1] at hp; exact add_left_cancel hp
      exact hne (Prod.ext e1 e2)
    · intro h; exact (h (by simp)).elim

theorem hasTopTerm_one {σ k : Type} [Field k] : HasTopTerm (0 : σ →₀ ℕ) (1 : k) 1 := by
  classical
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_one] at hμ
    by_cases h : μ = 0
    · rw [h]
    · simp [h] at hμ
  · exact MvPowerSeries.coeff_zero_one

theorem hasTopTerm_pow {σ k : Type} [Field k] {m : σ →₀ ℕ} {c : k} {F : MvPowerSeries σ k}
    (hF : HasTopTerm m c F) (j : ℕ) : HasTopTerm (j • m) (c ^ j) (F ^ j) := by
  induction j with
  | zero => simpa using (hasTopTerm_one (σ := σ) (k := k))
  | succ j ih => rw [pow_succ, pow_succ, succ_nsmul]; exact hasTopTerm_mul ih hF

theorem hasTopTerm_prod {σ k ι : Type} [Field k] (s : Finset ι) (m : ι → σ →₀ ℕ) (c : ι → k)
    (F : ι → MvPowerSeries σ k) (h : ∀ i ∈ s, HasTopTerm (m i) (c i) (F i)) :
    HasTopTerm (∑ i ∈ s, m i) (∏ i ∈ s, c i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasTopTerm_one (σ := σ) (k := k))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact hasTopTerm_mul (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasTopTerm_X {σ k : Type} [Field k] (i : σ) :
    HasTopTerm (Finsupp.single i 1) (1 : k) (MvPowerSeries.X i) := by
  classical
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_X] at hμ
    by_cases h : μ = Finsupp.single i 1
    · exact le_of_eq h
    · simp [h] at hμ
  · rw [MvPowerSeries.coeff_X, if_pos rfl]

theorem hasTopTerm_C_add_X {σ k : Type} [Field k] (i : σ) (y : k) :
    HasTopTerm (Finsupp.single i 1) (1 : k) (MvPowerSeries.C y + MvPowerSeries.X i) := by
  classical
  refine ⟨fun μ hμ => ?_, ?_⟩
  · rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X] at hμ
    by_cases h0 : μ = 0
    · rw [h0]; simp
    · by_cases h1 : μ = Finsupp.single i 1
      · exact le_of_eq h1
      · simp [h0, h1] at hμ
  · rw [map_add, MvPowerSeries.coeff_C, MvPowerSeries.coeff_X,
      if_neg (Finsupp.single_ne_zero.mpr one_ne_zero), if_pos rfl, zero_add]

def TilingMonomial (e r : Fin n → ℕ) (a : (∀ i, Fin (e i)) × ∀ i, Fin (r i)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a.1 i : ℕ) + e i * a.2 i

theorem hasTopTerm_tilingMonomial {k : Type} [Field k] (y : Fin n → k) (e r : Fin n → ℕ)
    (a : (∀ i, Fin (e i)) × ∀ i, Fin (r i)) :
    HasTopTerm (TilingMonomial e r a) 1 ((∏ i, (.C (y i) + .X i : MvPowerSeries (Fin n) k) ^ (a.1 i : ℕ)) *
      ∏ i, .X i ^ (e i * a.2 i)) := by
  have h1 := hasTopTerm_prod Finset.univ _ _ _ fun i _ => hasTopTerm_pow (hasTopTerm_C_add_X (k := k) i (y i)) (a.1 i : ℕ)
  have h2 := hasTopTerm_prod Finset.univ _ _ _ fun i _ => hasTopTerm_pow (hasTopTerm_X (k := k) i) (e i * a.2 i)
  convert hasTopTerm_mul h1 h2 using 1
  · ext j
    simp [TilingMonomial, Finsupp.finset_sum_apply, Finsupp.single_apply]
  · simp

theorem add_mul_mod_and_div_of_lt (p q E : ℕ) (hp : p < E) : (p + E * q) % E = p ∧ (p + E * q) / E = q := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, zero_add]

theorem tiling_coeff_matrix_mulVec_injective {k : Type} [Field k] (y : Fin n → k) (e r o : Fin n → ℕ) (h : ∀ i, e i * r i ≤ o i) :
    (Matrix.of fun (x : ∀ i, Fin (o i)) (a : (∀ i, Fin (e i)) × ∀ i, Fin (r i)) => MvPowerSeries.coeff (boxMultiIndex x)
      ((∏ i, (.C (y i) + .X i : MvPowerSeries (Fin n) k) ^ (a.1 i : ℕ)) * ∏ i, .X i ^ (e i * a.2 i))).mulVec.Injective := by
  classical
  intro v w hvw
  rw [← sub_eq_zero]
  have h0 := sub_eq_zero.mpr hvw
  rw [← Matrix.mulVec_sub] at h0
  generalize v - w = u at h0 ⊢
  by_contra hu
  obtain ⟨a0, ha0⟩ := Function.ne_iff.mp hu
  obtain ⟨a, haS, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a => u a ≠ 0)
    (fun a : (∀ i, Fin (e i)) × ∀ i, Fin (r i) => ∑ i, ((a.1 i : ℕ) + e i * a.2 i))
    ⟨a0, by simpa using ha0⟩
  have hua : u a ≠ 0 := (Finset.mem_filter.mp haS).2
  have hlt : ∀ i, (a.1 i : ℕ) + e i * a.2 i < o i := by
    intro i
    have h1 := (a.1 i).isLt
    have h2 := (a.2 i).isLt
    calc (a.1 i : ℕ) + e i * a.2 i < e i + e i * a.2 i := by omega
      _ = e i * ((a.2 i : ℕ) + 1) := by ring
      _ ≤ e i * r i := Nat.mul_le_mul_left _ h2
      _ ≤ o i := h i
  have hjx : boxMultiIndex (fun i => (⟨_, hlt i⟩ : Fin (o i))) = TilingMonomial e r a := rfl
  have hx := congrFun h0 (fun i => (⟨_, hlt i⟩ : Fin (o i)))
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hjx] at hx
  rw [Finset.sum_eq_single a, (hasTopTerm_tilingMonomial y e r a).2, one_mul] at hx
  · exact hua hx
  · intro b _ hb
    by_cases hub : u b = 0
    · rw [hub, mul_zero]
    by_cases hc : MvPowerSeries.coeff (TilingMonomial e r a) ((∏ i, (.C (y i) + .X i : MvPowerSeries (Fin n) k) ^ (b.1 i : ℕ)) *
        ∏ i, .X i ^ (e i * b.2 i)) = 0
    · rw [hc, zero_mul]
    exfalso
    have hle := (hasTopTerm_tilingMonomial y e r b).1 _ hc
    have hpt : ∀ i ∈ Finset.univ, (a.1 i : ℕ) + e i * a.2 i ≤ b.1 i + e i * b.2 i := by
      intro i _
      have := Finsupp.le_def.mp hle i
      simpa [TilingMonomial] using this
    have hbS : b ∈ Finset.univ.filter fun a => u a ≠ 0 := by simpa using hub
    have hs := le_antisymm (Finset.sum_le_sum hpt) (hmax b hbS)
    have heq := (Finset.sum_eq_sum_iff_of_le hpt).mp hs
    apply hb
    refine Prod.ext (funext fun i => Fin.ext ?_) (funext fun i => Fin.ext ?_)
    · have h1 := (add_mul_mod_and_div_of_lt _ (a.2 i : ℕ) _ (a.1 i).isLt).1
      have h2 := (add_mul_mod_and_div_of_lt _ (b.2 i : ℕ) _ (b.1 i).isLt).1
      rw [← h1, ← h2, heq i (Finset.mem_univ _)]
    · have h1 := (add_mul_mod_and_div_of_lt _ (a.2 i : ℕ) _ (a.1 i).isLt).2
      have h2 := (add_mul_mod_and_div_of_lt _ (b.2 i : ℕ) _ (b.1 i).isLt).2
      rw [← h1, ← h2, heq i (Finset.mem_univ _)]
  · intro h; exact absurd (Finset.mem_univ a) h
end MumfordTateTateForms.LU
