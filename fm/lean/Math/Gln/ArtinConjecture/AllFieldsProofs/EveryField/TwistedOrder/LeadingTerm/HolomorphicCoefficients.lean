import Gln.ArtinConjecture.AllFieldsProofs.EveryField.TwistedOrder.GenericOrder.JetCoefficients
import Gln.ArtinConjecture.AllFields.EveryField.Companions.HyperplaneJets
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RetractionTameTwist
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.L Filter Topology

theorem lead_series_approx {p : ℕ} [Fact p.Prime] {G H C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H]
    [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℚ_[p] C] [CompleteSpace C] [IsUltrametricDist C] [IndComplete p C]
    {X : Set (Chars G C)} {f : Chars G C → C} (h : An.HolOn X f) {d : G → C} (hc : Continuous d) (hd : ∀ a b, d (a * b) = d a + d b)
    (φ : G →ₜ* H) {U : Set (Chars H C)} {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (hU : ∀ V ∈ U, V.comp φ ∈ Chars.ball C .univ r)
    (dom : ∀ᶠ x : C in 𝓝 0, ∀ V ∈ U, An.expChar (x • d) * V.comp φ ∈ X)
    (a : Chars H C → ℕ → C) (ha : ∀ V ∈ U, ∀ᶠ x : C in 𝓝 0, HasSum (fun n => x ^ n • a V n) (f (An.expChar (x • d) * V.comp φ))) (i : ℕ) :
    Chars.Approx U fun V => a V i := by
  have hA : Chars.Affinoid (Chars.ball C (.univ : Set G) r ∩ X) :=
    Chars.affinoid_iff.2 ⟨r, r0, r1, Set.inter_subset_left⟩
  have hF := h _ Set.inter_subset_right hA
  let b : (G →₀ C) → Chars H C → ℕ → C := fun α V n => ∑ g ∈ α.support, (V (φ g) : C) * α g * ((Nat.factorial n : C)⁻¹ * d g ^ n)
  let D : C → Prop := fun x => (∀ V ∈ U, An.expChar (x • d) * V.comp φ ∈ Chars.ball C (.univ : Set G) r ∩ X) ∧
    ∀ g, ‖(An.expChar (x • d) g : C) - 1‖ < (p : ℝ)⁻¹ ∧ P.padicLogarithm (An.expChar (x • d) g : C) = x * d g
  have hD : ∀ᶠ x : C in 𝓝 0, D x := by
    filter_upwards [dom, An.Runge.ev_exp (p := p) hc hd r0] with x hx hx'
    exact ⟨fun V hV => ⟨Chars.mul_mem_ball r1 hx'.1 (hU V hV), hx V hV⟩, hx'.2⟩
  have hb : ∀ α V x, D x → HasSum (fun n => x ^ n • b α V n) (Chars.poly α (An.expChar (x • d) * V.comp φ)) := by
    intro α V x hx
    have h1 := Pi.hasSum.1 (An.Runge.hasSum_exp (p := p) (d := d) (φ := fun g => (An.expChar (x • d) g : C)) (x := x) (t := 1)
      (fun g => by simpa using hx.2 g))
    have h2 := hasSum_sum (s := α.support) fun g _ => (h1 g).mul_left ((V (φ g) : C) * α g)
    convert h2 using 2 with n
    all_goals
      try simp only [b, Chars.poly, Finsupp.sum, smul_eq_mul, Finset.mul_sum, Pi.smul_apply, Pi.pow_apply, one_smul, ContinuousMonoidHom.mul_apply, ContinuousMonoidHom.comp_toFun, Units.val_mul]
      all_goals first
        | (refine Finset.sum_congr rfl fun g _ => ?_; ring)
        | rfl
  have est : ∀ (c : ℕ → C) (F : C → C) (k : ℕ) (M : ℝ), (∀ x : C, ‖x‖ ≤ 1 → HasSum (fun n => (x * (p : C) ^ k) ^ n • c n) (F (x * (p : C) ^ k))) →
      (∀ x : C, ‖x‖ ≤ 1 → ‖F (x * (p : C) ^ k)‖ ≤ M) → ‖c i‖ ≤ M / ‖((p : C) ^ k) ^ i‖ := by
    intro c F k M hs hM
    have h1 := An.Runge.cauchy (p := p) (C := C) (a := fun n => ((p : C) ^ k) ^ n * c n)
      (f := fun x => F (algebraMap (PadicAlgCl p) C x * (p : C) ^ k))
      (fun x hx => by
        refine (hs _ (by rw [norm_algebraMap']; exact hx.le)).congr_fun fun n => ?_
        simp only [smul_eq_mul, mul_pow]; ring)
      (fun x hx => hM _ (by rw [norm_algebraMap']; exact hx.le)) i
    have hp : (0 : ℝ) < ‖((p : C) ^ k) ^ i‖ := norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _ (An.Runge.p_ne p C)))
    rw [le_div_iff₀ hp, mul_comm, ← norm_mul]
    exact h1
  obtain ⟨k, hk⟩ := An.Runge.exists_disc p hD
  have hp : ∀ k : ℕ, (0 : ℝ) < ‖((p : C) ^ k) ^ i‖ := fun k =>
    norm_pos_iff.2 (pow_ne_zero _ (pow_ne_zero _ (An.Runge.p_ne p C)))
  intro η hη
  obtain ⟨α, hα⟩ := hF (η * ‖((p : C) ^ k) ^ i‖) (mul_pos hη (hp k))
  refine ⟨α.support.sum (fun g => Finsupp.single (φ g) (α g * ((Nat.factorial i : C)⁻¹ * d g ^ i))), fun V hV => ?_⟩
  have hpoly : Chars.poly (α.support.sum fun g => Finsupp.single (φ g) (α g * ((Nat.factorial i : C)⁻¹ * d g ^ i))) V = b α V i := by
    simp only [Chars.poly]
    rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [mul_add])]
    simp only [b]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finsupp.sum_single_index (by simp)]
    simp [mul_assoc]
  rw [hpoly]
  refine le_of_forall_pos_le_add fun θ hθ => ?_
  obtain ⟨k', hk'⟩ := An.Runge.exists_disc p (hD.and (ha V hV))
  obtain ⟨β, hβ⟩ := hF (min (η * ‖((p : C) ^ k) ^ i‖) (θ * ‖((p : C) ^ k') ^ i‖)) (lt_min (mul_pos hη (hp k)) (mul_pos hθ (hp k')))
  have e1 : ‖a V i - b β V i‖ ≤ θ := by
    refine (est (fun n => a V n - b β V n) (fun x => f (An.expChar (x • d) * V.comp φ) - Chars.poly β (An.expChar (x • d) * V.comp φ)) k' _
      (fun x hx => ?_) (fun x hx => (hβ _ ((hk' x hx).1.1 V hV)).trans (min_le_right _ _))).trans
      (le_of_eq (mul_div_cancel_right₀ _ (hp k').ne'))
    simpa [smul_sub, mul_sub] using (hk' x hx).2.sub (hb β V _ (hk' x hx).1)
  have e2 : ‖b β V i - b α V i‖ ≤ η := by
    refine (est (fun n => b β V n - b α V n) (fun x => Chars.poly β (An.expChar (x • d) * V.comp φ) - Chars.poly α (An.expChar (x • d) * V.comp φ)) k _
      (fun x hx => ?_) (fun x hx => ?_)).trans (le_of_eq (mul_div_cancel_right₀ _ (hp k).ne'))
    · simpa [smul_sub, mul_sub] using (hb β V _ (hk x hx)).sub (hb α V _ (hk x hx))
    · have m := (hk x hx).1 V hV
      rw [show Chars.poly β _ - Chars.poly α _ = (f (An.expChar ((x * (p : C) ^ k) • d) * V.comp φ) - Chars.poly α (An.expChar ((x * (p : C) ^ k) • d) * V.comp φ)) -
        (f (An.expChar ((x * (p : C) ^ k) • d) * V.comp φ) - Chars.poly β (An.expChar ((x * (p : C) ^ k) • d) * V.comp φ)) by ring]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hα _ m) (by rw [norm_neg]; exact (hβ _ m).trans (min_le_left _ _)))
  calc ‖a V i - b α V i‖ = ‖(a V i - b β V i) + (b β V i - b α V i)‖ := by rw [sub_add_sub_cancel]
    _ ≤ θ + η := (norm_add_le _ _).trans (add_le_add e1 e2)
    _ = η + θ := add_comm _ _

end ArtinAllFieldsProofs.RetractionTameTwist
