import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.AddedVectorOrthogonal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.AlmostOrthogonalBases.AlmostInvariantCombinations

namespace AbsoluteGrothendieck.ConstantClassPlane.Orth
open Matrix
noncomputable section

def almostOrthogonalConst (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 4 * max A 1 * almostOrthogonalConst A n ^ 5

theorem one_le_almostOrthogonalConst (A : ℝ) (n : ℕ) : 1 ≤ almostOrthogonalConst A n := by
  induction n with
  | zero => simp [almostOrthogonalConst]
  | succ n ih =>
    simp only [almostOrthogonalConst]
    have h1 : 1 ≤ max A 1 := le_max_right _ _
    have h2 : 1 ≤ almostOrthogonalConst A n ^ 5 := one_le_pow₀ ih
    nlinarith [mul_le_mul h1 h2 zero_le_one (by linarith)]

theorem AlmostOrthogonalFamily.or_mono {Φ : Type} [NormedField Φ] {R m : ℕ} {N : (Fin R → Φ) → ℝ} {K K' : ℝ}
    {e : Fin m → Fin R → Φ} {V : Matrix (Fin m) (Fin m) Φ} (h : AlmostOrthogonalFamily N K e V) (hN : ∀ v, 0 ≤ N v)
    (hK : K ≤ K') : AlmostOrthogonalFamily N K' e V :=
  fun la k => (h la k).trans (mul_le_mul_of_nonneg_right hK (hN _))

theorem AlmostOrthogonalRelative.or_mono {Φ : Type} [NormedField Φ] {R m : ℕ} {N : (Fin R → Φ) → ℝ} {Γ : Type}
    {a : Γ → Φ →+* Φ} {P : Subfield Φ} {Q : AddSubgroup Φ} {K K' : ℝ} {e : Fin m → Fin R → Φ}
    (h : AlmostOrthogonalRelative N a P Q K e) (hK : K ≤ K') : AlmostOrthogonalRelative N a P Q K' e := by
  intro x ε hε hx
  obtain ⟨f, hf, hfN⟩ := h x ε hε hx
  exact ⟨f, hf, hfN.trans (mul_le_mul_of_nonneg_right hK hε)⟩

theorem or_ind {Φ : Type} [NormedField Φ] {R : ℕ} {N : (Fin R → Φ) → ℝ} {Γ : Type} {a : Γ → Φ →+* Φ}
    {b : Γ → (Fin R → Φ) →+ (Fin R → Φ)} {P : Subfield Φ} {Q : AddSubgroup Φ} {A : ℝ}
    (hN1 : ∀ (c : Φ) v, N (c • v) = ‖c‖ * N v) (hN2 : ∀ v w, N (v + w) ≤ max (N v) (N w))
    (hc : ∃ c1 : ℝ, 0 < c1 ∧ ∀ v, c1 * ‖v‖ ≤ N v)
    (hb : ∀ σ (c : Φ) v, b σ (c • v) = a σ c • b σ v) (hiso : ∀ σ v, N (b σ v) = N v)
    (hpq : ∀ σ, ∀ c ∈ P, a σ c - c ∈ Q) (hmq : ∀ c ∈ P, ∀ q ∈ Q, c * q ∈ Q)
    (hrr : ∀ (f : Φ) (ε : ℝ), 0 ≤ ε → (∀ σ, ∃ q ∈ Q, ‖a σ f - f - q‖ ≤ ε) → ∃ f0 ∈ P, ‖f - f0‖ ≤ A * ε) :
    ∀ (m : ℕ) (e : Fin m → Fin R → Φ), LinearIndependent Φ e → (∀ σ i, b σ (e i) = e i) →
      ∃ V : Matrix (Fin m) (Fin m) Φ, OrV P V ∧ AlmostOrthogonalFamily N (almostOrthogonalConst A m) e V ∧ AlmostOrthogonalRelative N a P Q (almostOrthogonalConst A m) e := by
  have hNn : ∀ v, 0 ≤ N v := by
    obtain ⟨c1, hc1, hcN⟩ := hc
    intro v; exact le_trans (by positivity) (hcN v)
  intro m
  induction m with
  | zero =>
    intro e _ _
    refine ⟨0, ⟨fun i => i.elim0, fun k => k.elim0, fun i => i.elim0⟩, fun _ k => k.elim0, ?_⟩
    intro x ε hε _
    refine ⟨fun j => j.elim0, fun j => j.elim0, ?_⟩
    have h0 : orE e (fun j => x j - Fin.elim0 j) = 0 := by simp [orE]
    rw [h0, or_N0 hN1]
    simp only [almostOrthogonalConst, one_mul]; exact hε
  | succ m ih =>
    intro e he hfix
    obtain ⟨V, hV, hO, hR⟩ := ih (fun i => e i.castSucc) (he.comp _ (Fin.castSucc_injective m))
      (fun σ i => hfix σ _)
    have hK := one_le_almostOrthogonalConst A m
    obtain ⟨f, hVf, hOf⟩ := or_step1 hN1 hN2 hc hb hiso hK he hfix hV hO hR
    have hK2 : 1 ≤ 2 * almostOrthogonalConst A m ^ 2 := by nlinarith
    have hRf := or_step2 hN1 hN2 hc hb hiso hpq hmq hrr hK hK2 he hfix hVf hOf hR
    have hA1 : 1 ≤ max A 1 := le_max_right _ _
    refine ⟨orExt V f, hVf, hOf.or_mono hNn ?_, hRf.or_mono (le_of_eq (by simp only [almostOrthogonalConst]; ring))⟩
    simp only [almostOrthogonalConst]
    have h3 : almostOrthogonalConst A m ^ 2 ≤ almostOrthogonalConst A m ^ 5 := pow_le_pow_right₀ hK (by norm_num)
    nlinarith [mul_le_mul hA1 h3 (by positivity) (by linarith)]

theorem or_main : Orth_Cut := by
  intro m A
  refine ⟨almostOrthogonalConst A m, lt_of_lt_of_le zero_lt_one (one_le_almostOrthogonalConst A m), ?_⟩
  intro Φ _ _ R N Γ a b P Q e hN1 hN2 hc hb hiso hpq hmq hrr he hfix
  obtain ⟨V, hV, hO, -⟩ := or_ind hN1 hN2 hc hb hiso hpq hmq hrr m e he hfix
  exact ⟨V, hV.1, hV.2.1, hV.2.2, hO⟩

end
end AbsoluteGrothendieck.ConstantClassPlane.Orth
