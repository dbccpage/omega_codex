import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.AddingVector

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] {R : ℕ}

theorem linearCombo_castSucc_eq_lastCases {m : ℕ} (e : Fin (m + 1) → Fin R → Φ) (c : Fin m → Φ) :
    orE (fun i => e i.castSucc) c = orE e (Fin.lastCases 0 c) := by
  rw [linearCombo_castSucc_add_last e]; simp

theorem or_step2 {N : (Fin R → Φ) → ℝ} {Γ : Type} {a : Γ → Φ →+* Φ}
    {b : Γ → (Fin R → Φ) →+ (Fin R → Φ)} {P : Subfield Φ} {Q : AddSubgroup Φ} {A : ℝ}
    (hN1 : ∀ (c : Φ) v, N (c • v) = ‖c‖ * N v) (hN2 : ∀ v w, N (v + w) ≤ max (N v) (N w))
    (hc : ∃ c1 : ℝ, 0 < c1 ∧ ∀ v, c1 * ‖v‖ ≤ N v)
    (hb : ∀ σ (c : Φ) v, b σ (c • v) = a σ c • b σ v) (hiso : ∀ σ v, N (b σ v) = N v)
    (hpq : ∀ σ, ∀ c ∈ P, a σ c - c ∈ Q) (hmq : ∀ c ∈ P, ∀ q ∈ Q, c * q ∈ Q)
    (hrr : ∀ (f : Φ) (ε : ℝ), 0 ≤ ε → (∀ σ, ∃ q ∈ Q, ‖a σ f - f - q‖ ≤ ε) → ∃ f0 ∈ P, ‖f - f0‖ ≤ A * ε)
    {m : ℕ} {K K' : ℝ} (hK : 1 ≤ K) (hK' : 1 ≤ K') {e : Fin (m + 1) → Fin R → Φ}
    (he : LinearIndependent Φ e) (hfix : ∀ σ i, b σ (e i) = e i)
    {W : Matrix (Fin (m + 1)) (Fin (m + 1)) Φ} (hW : OrV P W) (hO : AlmostOrthogonalFamily N K' e W)
    (hR : AlmostOrthogonalRelative N a P Q K (fun i => e i.castSucc)) :
    AlmostOrthogonalRelative N a P Q (max A 1 * K * K' ^ 2) e := by
  intro x ε hε hx
  set e' : Fin m → Fin R → Φ := fun i => e i.castSucc with he'
  set l := Fin.last m with hl
  set g : Fin (m + 1) → Φ := fun j => W j l with hg
  have hgP : ∀ j, g j ∈ P := fun j => hW.1 j l
  have hgl : g l = 1 := hW.2.1 l
  set cl := orE e g with hcl
  have hNn : ∀ v, 0 ≤ N v := by
    obtain ⟨c1, hc1, hcN⟩ := hc
    intro v; exact le_trans (by positivity) (hcN v)
  have hclpos : 0 < N cl := by
    obtain ⟨c1, hc1, hcN⟩ := hc
    have h1 : 0 < ‖cl‖ := norm_pos_iff.mpr (or_ne e he hW l)
    exact lt_of_lt_of_le (mul_pos hc1 h1) (hcN cl)
  have hTC : ∀ y, ‖y l‖ * N cl ≤ K' * N (orE e y) := by
    intro y
    obtain ⟨la, hla, hll⟩ := or_coord e hW y
    have h1 := hO la l
    rw [hll, hla] at h1
    exact h1
  set A' := max A 1 with hA'
  have hA1 : 1 ≤ A' := le_max_right _ _
  have hAA : A ≤ A' := le_max_left _ _
  choose q hqQ hqN using hx
  have htop : ∀ σ, ‖a σ (x l) - x l - q σ l‖ ≤ K' * ε / N cl := by
    intro σ
    rw [le_div_iff₀ hclpos]
    have h1 := hTC (fun j => a σ (x j) - x j - q σ j)
    exact h1.trans (mul_le_mul_of_nonneg_left (hqN σ) (by linarith))
  obtain ⟨f0, hf0P, hf0⟩ := hrr (x l) (K' * ε / N cl) (by positivity) (fun σ => ⟨q σ l, hqQ σ l, htop σ⟩)
  set d := x l - f0 with hd
  have hdN : ‖d‖ * N cl ≤ A' * K' * ε := by
    calc ‖d‖ * N cl ≤ A * (K' * ε / N cl) * N cl := mul_le_mul_of_nonneg_right hf0 hclpos.le
      _ = A * (K' * ε) := by rw [mul_assoc, div_mul_cancel₀ _ hclpos.ne']
      _ ≤ A' * (K' * ε) := mul_le_mul_of_nonneg_right hAA (by positivity)
      _ = A' * K' * ε := by ring
  set x' : Fin m → Φ := fun i => x i.castSucc - x l * g i.castSucc with hx'
  have hmain : ∀ σ, ∃ q' : Fin m → Φ, (∀ j, q' j ∈ Q) ∧
      N (orE e' (fun j => a σ (x' j) - x' j - q' j)) ≤ A' * K' ^ 2 * ε := by
    intro σ
    set p : Fin (m + 1) → Φ := fun j => a σ (f0 * g j) - f0 * g j with hp
    have hpQ : ∀ j, p j ∈ Q := fun j => hpq σ _ (mul_mem hf0P (hgP j))
    set s := q σ l - p l with hs
    have hsQ : s ∈ Q := sub_mem (hqQ σ l) (hpQ l)
    refine ⟨fun i => q σ i.castSucc - p i.castSucc - g i.castSucc * s,
      fun i => sub_mem (sub_mem (hqQ σ _) (hpQ _)) (hmq _ (hgP _) _ hsQ), ?_⟩
    set y : Fin (m + 1) → Φ := fun j => a σ (x j) - x j - q σ j with hy
    set z : Fin (m + 1) → Φ := fun j => a σ (d * g j) - d * g j with hz
    have hwl : y l - z l = -s := by
      simp only [hy, hz, hs, hp, hgl, hd, mul_one, map_sub]; ring
    have hw : orE e' (fun j => a σ (x' j) - x' j - (q σ j.castSucc - p j.castSucc - g j.castSucc * s)) =
        orE e (fun j => y j - z j) + s • cl := by
      rw [hcl, ← linearCombo_smul, ← linearCombo_add, linearCombo_castSucc_eq_lastCases]
      apply linearCombo_congr
      intro j
      cases j using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        rw [hwl, hgl]; ring
      | cast i =>
        simp only [Fin.lastCases_castSucc, hx', hy, hz, hp, hd, map_sub, map_mul]; ring
    rw [hw]
    have hz' : orE e z = b σ (orE e (fun j => d * g j)) - orE e (fun j => d * g j) := by
      rw [semilinear_map_linearCombo e hb σ (hfix σ), ← linearCombo_sub]
    have hzN : N (orE e z) ≤ A' * K' * ε := by
      rw [hz']
      refine (norm_sub_le_max_vector hN1 hN2 _ _).trans ?_
      rw [hiso, max_self, linearCombo_smul, hN1]
      exact hdN
    have hyz : N (orE e (fun j => y j - z j)) ≤ A' * K' * ε := by
      rw [linearCombo_sub]
      refine (norm_sub_le_max_vector hN1 hN2 _ _).trans (max_le ?_ hzN)
      refine (hqN σ).trans ?_
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ A' - 1) (by linarith : (0:ℝ) ≤ K')) hε,
        mul_nonneg (by linarith : (0:ℝ) ≤ K' - 1) hε]
    have hsN : ‖s‖ * N cl ≤ K' * (A' * K' * ε) := by
      have h1 := hTC (fun j => y j - z j)
      try simp only at h1
      rw [hwl, norm_neg] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hyz (by linarith))
    refine (hN2 _ _).trans (max_le ?_ ?_)
    · refine hyz.trans ?_
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ A') (by linarith : (0:ℝ) ≤ K')) hε,
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ A') (by linarith : (0:ℝ) ≤ K')) hε)
          (by linarith : (0:ℝ) ≤ K' - 1)]
    · rw [hN1]; refine hsN.trans (le_of_eq (by ring))
  obtain ⟨f', hf'P, hf'N⟩ := hR x' (A' * K' ^ 2 * ε) (by positivity) hmain
  refine ⟨Fin.lastCases f0 (fun i => f' i + f0 * g i.castSucc), ?_, ?_⟩
  · intro j
    cases j using Fin.lastCases with
    | last => simpa using hf0P
    | cast i => simpa using add_mem (hf'P i) (mul_mem hf0P (hgP _))
  have hfin : orE e (fun j => x j - Fin.lastCases f0 (fun i => f' i + f0 * g i.castSucc) j) =
      orE e' (fun i => x' i - f' i) + d • cl := by
    rw [hcl, ← linearCombo_smul, linearCombo_castSucc_eq_lastCases, ← linearCombo_add]
    apply linearCombo_congr
    intro j
    cases j using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; rw [hgl, hd]; ring
    | cast i => simp only [Fin.lastCases_castSucc, hx', hd]; ring
  rw [hfin]
  refine (hN2 _ _).trans (max_le ?_ ?_)
  · refine hf'N.trans (le_of_eq (by ring))
  · rw [hN1]
    refine hdN.trans ?_
    have h1 : 1 ≤ K * K' := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ A') (by linarith : (0:ℝ) ≤ K')) hε)
      (by linarith : (0:ℝ) ≤ K * K' - 1)]

end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
