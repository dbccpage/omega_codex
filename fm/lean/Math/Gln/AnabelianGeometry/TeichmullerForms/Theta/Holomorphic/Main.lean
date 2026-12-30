import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Limits
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.AbelianRatios
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Solenoid
import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Main
import Gln.AnabelianGeometry.TeichmullerForms.Theta.TheoremOfTheCube.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
open Filter Topology Nil MeasureTheory ComplexConjugate

variable {p : ℕ} [Fact p.Prime] {U m : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [Fintype m]

def translateRatio (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) (G : U → ℂ) (k : U × U) (w : Solenoid ι) : ℂ :=
  lift ι G (w + ofVector ι k.1) / lift ι G (w + ofVector ι k.2)

namespace IsSection
variable {ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]} {G : U → ℂ} (h : IsSection ι G)
include h

theorem hasFullSupport : HasFullSupport (ofVector ι) := fun _ _ => frequently_ofVector_mem h.independent

theorem continuousAt_translateRatio {k : U × U} {w : Solenoid ι} (hw : lift ι G (w + ofVector ι k.2) ≠ 0) :
    ∀ᶠ x in 𝓝 w, ContinuousAt (translateRatio ι G k) x := by
  have hc (a x) := (h.continuous_lift_mul_conj a k.2).continuousAt (x := x)
  filter_upwards [((hc k.2 w).eventually_ne (y := 0) (by simpa)).eventually_nhds] with x hx
  exact ((hc k.1 x).div (hc k.2 x) hx.self_of_nhds).congr
    (hx.mono fun _ hy => mul_div_mul_right _ _ (right_ne_zero_of_mul hy))

theorem generic_lift_ne_zero (h0 : ∀ᶠ y in conull U, G y ≠ 0) (b : U) :
    ∀ᶠ w in generic (Solenoid ι), lift ι G (w + ofVector ι b) ≠ 0 :=
  (h.hasFullSupport.ne_zero (.of_forall fun _ => (h.continuous_lift_mul_conj b b).continuousAt)
    (by simpa [← map_add, h.lift_ofVector] using (tendsto_add_conull b).eventually h0)).mono
      fun _ => left_ne_zero_of_mul

theorem lift_mul_lift_eq (h0 : ∀ᶠ y in conull U, G y ≠ 0) {a b : U} {t : Solenoid ι}
    (ht : ∀ᶠ w in generic _, translateRatio ι G (a, b) (w + t) = translateRatio ι G (a, b) w) (w : Solenoid ι) :
    lift ι G (w + t + ofVector ι a) * lift ι G (w + ofVector ι b) =
      lift ι G (w + ofVector ι a) * lift ι G (w + t + ofVector ι b) := by
  let D (w) := lift ι G (w + t + ofVector ι a) * lift ι G (w + ofVector ι b) -
    lift ι G (w + ofVector ι a) * lift ι G (w + t + ofVector ι b)
  have hc (a b c d) := ((h.continuous_lift_mul_conj a b).comp (continuous_add_const t)).mul
    (h.continuous_lift_mul_conj c d)
  have hD : Continuous fun w => D w * conj (D w) :=
    (((hc a a b b).add (hc b b a a)).sub ((hc a b b a).add (hc b a a b))).congr fun w => by simp [D]; ring
  refine sub_eq_zero.1 (show D w = 0 from ?_)
  suffices D w * conj (D w) = 0 by simpa using this
  refine tendsto_nhds_unique_of_frequently_eq (hD.tendsto w) tendsto_const_nhds (generic_frequently ?_ w)
  filter_upwards [ht, h.generic_lift_ne_zero h0 b, generic_add_const (h.generic_lift_ne_zero h0 b) t] with x hx h₁ h₂
  exact mul_eq_zero_of_left (sub_eq_zero.2 ((div_eq_div_iff h₂ h₁).1 hx)) _

theorem isThetaFunction_of_isAdditionFamily (h0 : ∀ᶠ y in conull U, G y ≠ 0) (he : ∀ y, G (-y) = G y)
    (hG : IsAdditionFamily (translateRatio ι G) (Fintype.card m)) : IsThetaFunction ι G := by
  obtain ⟨K, hK, hd⟩ := hG.exists_differentiableAt (continuous_ofReal ι)
  have hl (x a) : lift ι G (ofReal ι x + ofVector ι a) = realForm ι (fun z => G (a + z)) x := by rw [add_comm, lift_add]
  refine h.isThetaFunction (Function.ne_iff.2 h0.exists) he K (by simpa using hK) (fun n hn a b x hx => ?_) fun a b => ?_
  · simpa only [translateRatio, ← map_add, hl] using
      hd n hn (a, b) (ofReal ι x) (h.continuousAt_translateRatio (by rwa [hl]))
  obtain ⟨I, _, _, A, B, hab, -⟩ := hG.addition (a, b)
  obtain ⟨s, hs, hp⟩ := hab.exists_periods
  obtain ⟨N, hN, hNs⟩ := exists_lattice_subset hs
  refine ⟨N, hN, fun k x => ?_⟩
  have := hp (ofReal ι fun i => N * k i) fun n => by
    rw [← map_nsmul]
    convert hNs (n • k) using 2
    ext; simp [mul_left_comm]
  simpa only [← map_add, hl] using h.lift_mul_lift_eq h0 this (ofReal ι x)

end IsSection

variable [FiniteDimensional ℚ_[p] U] {δ : ℚ_[p]} {F : U → Qbar}

theorem ae_hasLimit_ratio (hF : IsPureComponent δ F) (a b : U) : ∀ᵐ σ : Embedding, ∀ G, HasLimit σ F G → ∀ a' b',
    (∀ y, F (y + a) = F (y + a')) → (∀ y, F (y + b) = F (y + b')) →
      HasLimit σ (fun y => F (y + a) / F (y + b)) fun y => G (y + a') / G (y + b') := by
  filter_upwards [ae_hasLimit_div (hF.isFraction.translate a) (hF.isFraction.translate b)
    ((tendsto_add_conull b).eventually hF.ne_zero)] with σ h G hG a' b' ha hb
  exact h _ _ (funext ha ▸ hasLimit_comp hG (tendsto_add_conull a')) (funext hb ▸ hasLimit_comp hG (tendsto_add_conull b'))

theorem hasAdditionTheorem_ratio (hF : IsPureComponent δ F) (a b : U) :
    HasAdditionTheorem fun y => F (y + a) / F (y + b) := by
  refine ((hF.isFraction.translate a).div (hF.isFraction.translate b)).hasAdditionTheorem (Eventually.frequently ?_)
  filter_upwards [hF.limit, ae_hasLimit_ratio hF a b, hF.isFraction.ae_limit_ne_zero hF.ne_zero.frequently]
    with σ ⟨_, _, ι, G, _, hG, _, hl⟩ h h0
  replace h0 := (tendsto_add_conull b).eventually (h0 G hl)
  exact ⟨_, _, _, hG.translate a, hG.translate b, Function.ne_iff.2 h0.exists,
    ((hG.translate b).bounded.mul_tendsto (h G hl a b (fun _ => rfl) fun _ => rfl)).congr'
      (h0.mono fun y hy => by simp only [mul_sub, mul_div_cancel₀ _ hy, mul_comm])⟩

theorem ae_isThetaFunction (hF : IsPureComponent δ F) (hd : RatiosDependent F (Module.finrank ℚ_[p] U)) :
    ∀ᵐ σ : Embedding, ∀ (m : Type) [Fintype m] (ι : U →ₗ[ℚ_[p]] m ⊕ m → ℚ_[p]) (G : U → ℂ),
      Fintype.card m = Module.finrank ℚ_[p] U → IsSection ι G → HasLimit σ F G → (∀ y, G (-y) = G y) →
        IsThetaFunction ι G := by
  choose c r hr using exists_seq_translates hF.isFraction
  have hf (k : ℕ × ℕ) := (hF.isFraction.translate (c k.1)).div (hF.isFraction.translate (c k.2))
  filter_upwards [hF.isFraction.ae_limit_ne_zero hF.ne_zero.frequently,
    ae_all_iff.2 fun k : ℕ × ℕ => ae_hasLimit_ratio hF (c k.1) (c k.2),
    ae_all_iff.2 fun k => ae_isAdditionTheorem (hf k) (hasAdditionTheorem_ratio hF _ _),
    ae_all_iff.2 fun k : Fin (Module.finrank ℚ_[p] U + 1) → ℕ × ℕ => ae_exists_relation (fun i => hf (k i)) (hd _ _)]
    with σ h0 hlim hadd hrel m _ ι G hm hG hl he
  have hc (k) : ∀ᶠ w in generic _, ContinuousAt (translateRatio ι G k) w :=
    (hG.generic_lift_ne_zero (h0 G hl) k.2).mono fun _ hw => (hG.continuousAt_translateRatio hw).self_of_nhds
  replace hlim (k : U × U) : HasLimit σ (fun y => F (y + c (r k.1)) / F (y + c (r k.2)))
      fun y => translateRatio ι G k (ofVector ι y) := by
    simpa only [translateRatio, ← map_add, hG.lift_ofVector] using hlim (r k.1, r k.2) G hl _ _ (hr _) (hr _)
  refine hG.isThetaFunction_of_isAdditionFamily (h0 G hl) he (hm ▸ ⟨fun k => ?_, fun k =>
    hrel (fun i => (r (k i).1, r (k i).2)) _ _ _ hG.hasFullSupport (fun i => hc (k i)) fun i => hlim (k i)⟩)
  obtain ⟨I, _, b, A, B, h⟩ := hadd (r k.1, r k.2) _ _ _ hG.hasFullSupport (hc k) (hlim k)
  exact ⟨I, _, _, A, B, h, fun i => ⟨(b i + k.1, b i + k.2), fun x => by simp [translates, translateRatio, add_assoc]⟩⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Holomorphic
