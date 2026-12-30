import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.AddingVector

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
open Matrix
noncomputable section

variable {Φ : Type} [NormedField Φ] {R : ℕ}

theorem or_step1 {N : (Fin R → Φ) → ℝ} {Γ : Type} {a : Γ → Φ →+* Φ}
    {b : Γ → (Fin R → Φ) →+ (Fin R → Φ)} {P : Subfield Φ} {Q : AddSubgroup Φ}
    (hN1 : ∀ (c : Φ) v, N (c • v) = ‖c‖ * N v) (hN2 : ∀ v w, N (v + w) ≤ max (N v) (N w))
    (hc : ∃ c1 : ℝ, 0 < c1 ∧ ∀ v, c1 * ‖v‖ ≤ N v)
    (hb : ∀ σ (c : Φ) v, b σ (c • v) = a σ c • b σ v) (hiso : ∀ σ v, N (b σ v) = N v)
    {m : ℕ} {K : ℝ} (hK : 1 ≤ K) {e : Fin (m + 1) → Fin R → Φ} (he : LinearIndependent Φ e)
    (hfix : ∀ σ i, b σ (e i) = e i) {V : Matrix (Fin m) (Fin m) Φ} (hV : OrV P V)
    (hO : AlmostOrthogonalFamily N K (fun i => e i.castSucc) V) (hR : AlmostOrthogonalRelative N a P Q K (fun i => e i.castSucc)) :
    ∃ f : Fin m → Φ, OrV P (orExt V f) ∧ AlmostOrthogonalFamily N (2 * K ^ 2) e (orExt V f) := by
  set e' : Fin m → Fin R → Φ := fun i => e i.castSucc with he'
  have hNn : ∀ v, 0 ≤ N v := by
    obtain ⟨c1, hc1, hcN⟩ := hc
    intro v; exact le_trans (by positivity) (hcN v)
  obtain ⟨δ, hδ, hsep⟩ := or_sep hc he
  have hsep' : ∀ x, δ ≤ N (e (Fin.last m) - orE e' x) := hsep
  set S := Set.range (fun x : Fin m → Φ => N (e (Fin.last m) - orE e' x)) with hSdef
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨x, rfl⟩; exact hNn _⟩
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  set de := sInf S with hdedef
  have hde : δ ≤ de := le_csInf hne (by rintro _ ⟨x, rfl⟩; exact hsep' x)
  have hde0 : 0 < de := lt_of_lt_of_le hδ hde
  have hdeS : ∀ x, de ≤ N (e (Fin.last m) - orE e' x) := fun x => csInf_le hbdd ⟨x, rfl⟩
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hne (show de < 2 * de by linarith)
  have hx' : N (e (Fin.last m) - orE e' x) < 2 * de := hx
  have hbu : ∀ σ, b σ (e (Fin.last m) - orE e' x) = e (Fin.last m) - orE e' (fun j => a σ (x j)) := by
    intro σ
    rw [map_sub, hfix, semilinear_map_linearCombo e' hb σ (fun i => hfix σ _)]
  have hR1 : ∀ σ, ∃ q : Fin m → Φ, (∀ j, q j ∈ Q) ∧
      N (orE e' (fun j => a σ (x j) - x j - q j)) ≤ 2 * de := by
    intro σ
    refine ⟨0, fun j => zero_mem Q, ?_⟩
    have h1 : orE e' (fun j => a σ (x j) - x j - (0 : Fin m → Φ) j) =
        (e (Fin.last m) - orE e' x) - b σ (e (Fin.last m) - orE e' x) := by
      rw [hbu]
      simp only [Pi.zero_apply, sub_zero]
      rw [linearCombo_sub]; abel
    rw [h1]
    refine (norm_sub_le_max_vector hN1 hN2 _ _).trans ?_
    rw [hiso, max_self]; exact hx'.le
  obtain ⟨f, hfP, hfN⟩ := hR x (2 * de) (by linarith) hR1
  refine ⟨f, orExt_V V f hV hfP, ?_⟩
  set cl := e (Fin.last m) - orE e' f with hcldef
  have hcl : orCol (orExt V f) e (Fin.last m) = cl := orCol_ext_last V f e
  have hK0 : 0 ≤ K := by linarith
  have hclN : N cl ≤ 2 * K * de := by
    have h1 : cl = (e (Fin.last m) - orE e' x) + orE e' (fun j => x j - f j) := by
      rw [hcldef, linearCombo_sub]; abel
    rw [h1]
    refine (hN2 _ _).trans (max_le ?_ ?_)
    · nlinarith [mul_nonneg hde0.le (sub_nonneg.mpr hK)]
    · linarith
  have hclD : ∀ z : Fin m → Φ, de ≤ N (cl + orE e' z) := by
    intro z
    have h1 : cl + orE e' z = e (Fin.last m) - orE e' (fun j => f j - z j) := by
      rw [hcldef, linearCombo_sub]; abel
    rw [h1]; exact hdeS _
  intro la k
  set T := ∑ j, la j • orCol (orExt V f) e j with hTdef
  set Sv := ∑ k, la k.castSucc • orCol V e' k with hSvdef
  have hT : T = Sv + la (Fin.last m) • cl := by
    rw [hTdef, Fin.sum_univ_castSucc, hcl, hSvdef]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [orCol_ext_cs]
  have hlast : ‖la (Fin.last m)‖ * de ≤ N T := by
    by_cases h0 : la (Fin.last m) = 0
    · rw [h0, norm_zero, zero_mul]; exact hNn _
    · have hz : Sv = orE e' (V *ᵥ fun k => la k.castSucc) := or_lc e' V _
      have h1 : T = la (Fin.last m) • (cl + orE e' (fun j => (la (Fin.last m))⁻¹ * (V *ᵥ fun k => la k.castSucc) j)) := by
        rw [hT, hz, smul_add, linearCombo_smul, smul_smul, mul_inv_cancel₀ h0, one_smul, add_comm]
      rw [h1, hN1]
      exact mul_le_mul_of_nonneg_left (hclD _) (norm_nonneg _)
  have hA : ‖la (Fin.last m)‖ * N cl ≤ 2 * K * N T := by
    calc ‖la (Fin.last m)‖ * N cl ≤ ‖la (Fin.last m)‖ * (2 * K * de) :=
          mul_le_mul_of_nonneg_left hclN (norm_nonneg _)
      _ = 2 * K * (‖la (Fin.last m)‖ * de) := by ring
      _ ≤ 2 * K * N T := mul_le_mul_of_nonneg_left hlast (by positivity)
  have hKT : N T ≤ 2 * K * N T := by nlinarith [hNn T]
  have hS : N Sv ≤ 2 * K * N T := by
    have h1 : Sv = T - la (Fin.last m) • cl := by rw [hT]; abel
    rw [h1]
    refine (norm_sub_le_max_vector hN1 hN2 _ _).trans (max_le hKT ?_)
    rw [hN1]; exact hA
  have hKK : 2 * K * N T ≤ 2 * K ^ 2 * N T := by
    nlinarith [mul_nonneg (mul_nonneg hK0 (hNn T)) (sub_nonneg.mpr hK)]
  cases k using Fin.lastCases with
  | last => rw [hcl]; exact hA.trans hKK
  | cast k =>
    rw [orCol_ext_cs]
    have h1 := hO (fun k => la k.castSucc) k
    calc _ ≤ K * N Sv := h1
      _ ≤ K * (2 * K * N T) := mul_le_mul_of_nonneg_left hS hK0
      _ = 2 * K ^ 2 * N T := by ring

end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
