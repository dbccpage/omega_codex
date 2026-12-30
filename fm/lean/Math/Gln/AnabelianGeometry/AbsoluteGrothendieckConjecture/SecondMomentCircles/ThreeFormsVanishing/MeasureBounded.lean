import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.ThreeFormsVanishing.VanishingFromDecay

namespace AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
open Classical
variable (p : ℕ) [Fact p.Prime]

def lt_diag (u : Fin 3 → ℤ_[p]) : Lat p (Fin 3) →ₗ[ℤ_[p]] Lat p (Fin 3) where
  toFun x i := u i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem lt_Lev_mono {ι Y : Type} (g : Lat p ι → Y) (n m : ℕ) (h : Lev p g n) (hnm : n ≤ m) :
    Lev p g m := fun x y hxy => h x y fun i => le_trans (hxy i) (invPrimePow_antitone₂ p hnm)

theorem lt_norm_U2 (x : ℤ_[p]) (hx : x ∈ U2 p) : ‖x‖ = 1 := by
  have h1 : ‖x - 1‖ < 1 := by
    have : (p : ℝ) ^ (-2 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
    exact lt_of_le_of_lt hx this
  have : x = 1 + (x - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp; linarith)]
  simp; linarith

theorem lt_mul_cell (N' N : ℕ) (hN : N' ≤ N) (c : Fin 3 → ℤ_[p]) (hc : ∀ i, ‖c i - 1‖ ≤ InvPrimePow₂ p N)
    (x : Lat p (Fin 3)) : (fun i => c i * x i) ∈ cell p N' (fun _ => 1) ↔ x ∈ cell p N' (fun _ => 1) := by
  have key : ∀ i, ‖c i * x i - x i‖ ≤ InvPrimePow₂ p N' := fun i => by
    have : c i * x i - x i = (c i - 1) * x i := by ring
    rw [this, norm_mul]
    calc ‖c i - 1‖ * ‖x i‖ ≤ InvPrimePow₂ p N * 1 :=
          mul_le_mul (hc i) (PadicInt.norm_le_one _) (norm_nonneg _) (by unfold InvPrimePow₂; positivity)
      _ ≤ InvPrimePow₂ p N' := by rw [mul_one]; exact invPrimePow_antitone₂ p hN
  simp only [cell, Set.mem_ofPred_eq]
  constructor
  · intro h i
    have : x i - 1 = (c i * x i - 1) + (x i - c i * x i) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (h i) (by rw [norm_sub_rev]; exact key i))
  · intro h i
    have : c i * x i - 1 = (c i * x i - x i) + (x i - 1) := by ring
    rw [this]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le (key i) (h i))

theorem lt_phase_mul (lg : ℤ_[p] → ℤ_[p]) (h1 : ∀ u ∈ U2 p, ∀ v ∈ U2 p, lg (u * v) = lg u + lg v)
    (α : Fin 3 → ℤ_[p]) (N' N : ℕ) (hN' : 2 ≤ N') (hN : N' ≤ N) (c : Fin 3 → ℤ_[p])
    (hc : ∀ i, ‖c i - 1‖ ≤ InvPrimePow₂ p N) (hs : ∑ i, α i * lg (c i) = 0) (x : Lat p (Fin 3)) :
    lt_phase p lg α N' (fun i => c i * x i) = lt_phase p lg α N' x := by
  unfold lt_phase
  rw [if_congr (lt_mul_cell p N' N hN c hc x) rfl rfl]
  split_ifs with hx
  · have hcU : ∀ i, c i ∈ U2 p := fun i => by
      have := invPrimePow_antitone₂ p (le_trans hN' hN)
      have h22 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
      simp only [U2, Set.mem_ofPred_eq]; linarith [hc i]
    have : ∀ i, α i * lg (c i * x i) = α i * lg (c i) + α i * lg (x i) := fun i => by
      rw [h1 _ (hcU i) _ (lt_cell_U2 p N' hN' x hx i)]; ring
    simp only [this, Finset.sum_add_distrib, hs, zero_add]
  · rfl

theorem lt_NuBdd_thm (hOB : LatticeOrbitBound p) (hD2L : LocallyConstantHasLevel p) : lt_NuBdd p := by
  intro μ B N' N u hN' hN'N hO hFT hR hSc hInv hu hinj lg h1 h2 h3 α hsum hsumu hα0 f hf hc
  obtain ⟨c, hc0⟩ := hO
  have hu01 : u 0 - u 1 ≠ 0 := fun h => by
    have := hinj (sub_eq_zero.mp h); exact absurd this (by decide)
  set κ := (u 0 - u 1).valuation
  have hκ : ‖u 0 - u 1‖ = InvPrimePow₂ p κ := by
    rw [PadicInt.norm_eq_zpow_neg_valuation hu01]
  have hN2 : 2 ≤ N := le_trans hN' hN'N
  have h22 : InvPrimePow₂ p 2 = (p : ℝ) ^ (-2 : ℤ) := by unfold InvPrimePow₂; norm_num
  have hPN := invPrimePow_antitone₂ p hN2
  set b : ℤ_[p] := 1 + (p : ℤ_[p]) ^ N
  have hb : ‖b - 1‖ = InvPrimePow₂ p N := by simp [b, PadicInt.norm_p_pow, InvPrimePow₂]
  have hbU : b ∈ U2 p := by simp only [U2, Set.mem_ofPred_eq]; linarith
  have huU : ∀ i, u i ∈ U2 p := fun i => by simp only [U2, Set.mem_ofPred_eq]; linarith [hu i]
  refine ⟨(p : ℝ) ^ (c + 2 * (κ + N)), fun h S hh => ?_⟩
  simp only [base_push_apply, base_res_apply]
  set F := f * LocallyConstant.comap ⟨lt_phase p lg α N', hc⟩ h with hF
  obtain ⟨n0, hn0⟩ := hD2L (Fin 3) ℂ_[p] F
  set n := n0 + 1
  have hn : Lev p F n := lt_Lev_mono p F n0 n hn0 (by omega)
  have hFv : ∀ x, F x = f x * h (lt_phase p lg α N' x) := fun x => rfl
  have hFmul : ∀ (cc : Fin 3 → ℤ_[p]), (∀ i, ‖cc i - 1‖ ≤ InvPrimePow₂ p N) →
      ∑ i, α i * lg (cc i) = 0 → ∀ x, F (fun i => cc i * x i) = F x := by
    intro cc hcc hs x
    rw [hFv, hFv, lt_phase_mul p lg h1 α N' N hN' hN'N cc hcc hs x]
    congr 1
    by_cases hx : x ∈ cell p N' (fun _ => 1)
    · rw [(hf x).1 hx, (hf _).1 ((lt_mul_cell p N' N hN'N cc hcc x).2 hx)]
    · rw [(hf x).2 hx, (hf _).2 (fun h' => hx ((lt_mul_cell p N' N hN'N cc hcc x).1 h'))]
  have hbsum : ∑ i, α i * lg ((fun _ : Fin 3 => b) i) = 0 := by
    simp only [← Finset.sum_mul, hsum, zero_mul]
  have key := hOB (Fin 3) μ b N (lt_diag p u) ![LinearMap.proj 0, LinearMap.proj 1] ![u 0, u 1]
    κ n 0 ((p : ℝ) ^ (2 * n + c)) F hbU hb ?_ (hSc b hb.le) hInv ?_ ?_ (by simpa using hκ) hn
    ?_ ?_ ?_ ?_ (by omega) (by have := lt_p_pos p; positivity)
  · calc ‖μ F‖ ≤ (p : ℝ) ^ (2 * n + c) * (p : ℝ) ^ (2 * (0 + κ + N)) / (p : ℝ) ^ (2 * n) := key
      _ = (p : ℝ) ^ (c + 2 * (κ + N)) := by
        have hp0 : (p : ℝ) ≠ 0 := (lt_p_pos p).ne'
        rw [zero_add, pow_add, pow_add]
        field_simp
  · intro x i
    show ‖u i * x i - x i‖ < 1
    have : u i * x i - x i = (u i - 1) * x i := by ring
    rw [this, norm_mul]
    have : (p : ℝ) ^ (-2 : ℤ) < 1 := zpow_lt_one_of_neg₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) (by norm_num)
    have := PadicInt.norm_le_one (x i)
    have := huU i
    simp only [U2, Set.mem_ofPred_eq] at this
    nlinarith [norm_nonneg (u i - 1)]
  · intro j x
    fin_cases j <;> rfl
  · intro j
    fin_cases j
    · exact huU 0
    · exact huU 1
  · intro x
    have := hFmul (fun _ => b) (fun _ => hb.le) hbsum x
    rw [show b • x = (fun i => b * x i) from rfl]
    exact this
  · intro x
    exact hFmul u hu hsumu x
  · intro x
    rw [hFv]
    by_cases hx : x ∈ cell p N' (fun _ => 1)
    · rw [(hf x).1 hx, one_mul]
      by_cases hy : lt_phase p lg α N' x ∈ S
      · rw [(hh _).1 hy]; simp
      · rw [(hh _).2 hy]; simp
    · rw [(hf x).2 hx, zero_mul]; simp
  · intro x hx
    have hxS : x ∈ cell p N' (fun _ => 1) := by
      by_contra hx'
      apply hx
      rw [hFv, (hf x).2 hx', zero_mul]
    refine ⟨fun j => ?_, fun g hg => ?_⟩
    · fin_cases j
      · simp [InvPrimePow₂, lt_norm_U2 p _ (lt_cell_U2 p N' hN' x hxS 0)]
      · simp [InvPrimePow₂, lt_norm_U2 p _ (lt_cell_U2 p N' hN' x hxS 1)]
    · exact hc0 n x g hg

end
end AbsoluteGrothendieck.SecondMomentDistributions.ThreeFormsVanishing
