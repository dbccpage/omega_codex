import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements

noncomputable section

namespace PadicSections
namespace G

section
variable {C : Type} [Field C]

private theorem valuationSubring_lt_one_iff_inv_notMem₂ {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x ∈ A ∧ (x ≠ 0 → x⁻¹ ∉ A) := by
  by_cases hx : x = 0
  · subst hx; simp
  constructor
  · intro h
    refine ⟨(A.valuation_le_one_iff _).1 h.le, fun _ hi => ?_⟩
    have h1 := (A.valuation_le_one_iff _).2 hi
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).2 (by simpa using h)
    exact absurd h1 (not_le.2 h2)
  · rintro ⟨_, h⟩
    have h1 : ¬ A.valuation x⁻¹ ≤ 1 := fun h' => h hx ((A.valuation_le_one_iff _).1 h')
    have h2 := (Valuation.one_lt_val_iff A.valuation (inv_ne_zero hx)).1 (not_le.1 h1)
    simpa using h2

private theorem mem_act_iff₂ (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (a : HE.Cl C) :
    a ∈ HE.act g u ↔ g.symm a ∈ u := by
  simp [HE.act, ValuationSubring.mem_comap]

private theorem act_valuation_lt_one_iff_symm (g : HE.GK C) (u : ValuationSubring (HE.Cl C)) (x : HE.Cl C) :
    (HE.act g u).valuation x < 1 ↔ u.valuation (g.symm x) < 1 := by
  rw [valuationSubring_lt_one_iff_inv_notMem₂, valuationSubring_lt_one_iff_inv_notMem₂, mem_act_iff₂, mem_act_iff₂, map_inv₀]
  simp

private theorem mul_mul_inv_apply_eq_symm (g x : HE.GK C) (a : HE.Cl C) :
    (g * x * g⁻¹) a = g (x (g.symm a)) := rfl

private theorem inertAt_act_of_inertAt {g x : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (h : HE.InertAt x u) : HE.InertAt (g * x * g⁻¹) (HE.act g u) := by
  refine ⟨?_, fun a ha => ?_⟩
  · intro a
    simp only [mem_act_iff₂, mul_mul_inv_apply_eq_symm, AlgEquiv.symm_apply_apply]
    exact h.1 _
  rw [act_valuation_lt_one_iff_symm]
  rw [mem_act_iff₂] at ha
  simpa [map_sub, mul_mul_inv_apply_eq_symm] using h.2 _ ha

private theorem inertAt_mul_of_inertAt {g h : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (hg : HE.InertAt g u) (hh : HE.InertAt h u) : HE.InertAt (g * h) u := by
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · show g (h a) ∈ u ↔ a ∈ u
    rw [hg.1, hh.1]
  · have e : (g * h) a - a = (g (h a) - h a) + (h a - a) := by
      show g (h a) - a = _
      ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt (hg.2 _ ((hh.1 a).2 ha)) (hh.2 _ ha))

private theorem inertAt_inv_of_inertAt {g : HE.GK C} {u : ValuationSubring (HE.Cl C)}
    (hg : HE.InertAt g u) : HE.InertAt g⁻¹ u := by
  have hs : ∀ a, g⁻¹ a ∈ u ↔ a ∈ u := by
    intro a
    rw [← hg.1 (g⁻¹ a)]
    show g (g.symm a) ∈ u ↔ a ∈ u
    rw [g.apply_symm_apply]
  refine ⟨hs, fun a ha => ?_⟩
  have hb := hg.2 (g⁻¹ a) ((hs a).2 ha)
  have e : g⁻¹ a - a = -(g (g⁻¹ a) - g⁻¹ a) := by
    have : g (g⁻¹ a) = a := g.apply_symm_apply a
    rw [this]; ring
  rw [e, Valuation.map_neg]
  exact hb

private theorem not_valuation_lt_one_of_pow_eq_self {L : Type} [Field L] (A : ValuationSubring L) {x : L} {N : ℕ}
    (hN : 2 ≤ N) (hx : x ^ N = x) (hx0 : x ≠ 0) (hv : A.valuation x < 1) : False := by
  have h1 : x ^ (N - 1) = 1 := by
    have : x * x ^ (N - 1) = x * 1 := by
      rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), hx]
    exact mul_left_cancel₀ hx0 this
  have h2 : A.valuation x ^ (N - 1) < 1 := pow_lt_one₀ zero_le hv (by omega)
  rw [← map_pow, h1, map_one] at h2
  exact lt_irrefl _ h2

private theorem kSet_fixed_of_inertAt (p : ℕ) [hp : Fact p.Prime] [CharP (HE.Cl C) p] {g : HE.GK C}
    {u : ValuationSubring (HE.Cl C)} (h : HE.InertAt g u) :
    ∀ k ∈ HE.kSet (K := C) p, g k = k := by
  rintro k ⟨m, hm, hk⟩
  have hN : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.out.pos hm
  have hku : k ∈ u := by
    by_contra hks
    have hk0 : k ≠ 0 := by rintro rfl; exact hks u.zero_mem
    have h1 : 1 < u.valuation k := by
      rw [← not_le]
      exact fun h' => hks ((u.valuation_le_one_iff _).1 h')
    have h2 : u.valuation k⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
    exact not_valuation_lt_one_of_pow_eq_self u hN (by rw [inv_pow, hk]) (inv_ne_zero hk0) h2
  by_contra hne
  have hd0 : g k - k ≠ 0 := sub_ne_zero.2 hne
  have hd : (g k - k) ^ (p ^ m) = g k - k := by
    rw [sub_pow_char_pow, ← map_pow, hk]
  exact not_valuation_lt_one_of_pow_eq_self u hN hd hd0 (h.2 k hku)

private theorem proL_map_of_continuous {D : Type} [Field D] (f : HE.GK C →* HE.GK D) (hf : Continuous f)
    {r : ℕ} {x : HE.GK C} (h : HE.IsProLElement r x) : HE.IsProLElement r (f x) := by
  intro N hN
  obtain ⟨a, ha⟩ := h (N.comap f) (hN.preimage hf)
  exact ⟨a, by simpa [Subgroup.mem_comap, map_pow] using ha⟩

end

theorem inertiaImageInertialAtConjugate_of_centralizing (hN : FunctionFieldGaloisInertia) (hR : RatFuncZModIsFunctionField) (hC : InertiaCentralizingConjugate) :
    InertiaImageInertialAtConjugate := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin r r' s W hr hr' hrp hr'p hH si hsi hsiP
  obtain ⟨ta, ph, n, hP, hI, hS, hne, hIW, hF, hW⟩ := hH
  obtain ⟨g, hg, hcm⟩ := hC p F K' hK r r' s ta si hr hr' hrp hr'p hP hI hS hsi hsiP
  have hcI : HE.InertAt (g * si * g⁻¹) s :=
    inertAt_mul_of_inertAt (inertAt_mul_of_inertAt hg hsi) (inertAt_inv_of_inertAt hg)
  have hpK : ((p : ℕ) : K') = 0 := by
    rw [← map_natCast (algebraMap F K') p, CharP.cast_eq_zero, map_zero]
  have : CharP (HE.Cl K') p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    rw [← map_natCast (algebraMap K' (HE.Cl K')) p, hpK, map_zero]
  have hcK := kSet_fixed_of_inertAt p hcI
  have hthK := (hin.ker (g * si * g⁻¹)).2 hcK
  have hcm' : Commute (th (g * si * g⁻¹)) (th ta) := hcm.map th
  have hWt : W ≠ ⊤ := by
    rintro rfl
    apply hne
    ext x
    have h0 := (valuationSubring_lt_one_iff_inv_notMem₂ _ _).1 (hIW.2 x (by simp))
    by_contra hx
    exact h0.2 (sub_ne_zero.2 hx) (by simp)
  have hPr : HE.IsProLElement r (th ta) := proL_map_of_continuous th hin.cont hP
  have hL := hN p (ZMod p) (RatFunc (ZMod p))
  have hfix := centralizerFixesFixedPlaces_of_isFunField₂ hL (Fact.out) inferInstance inferInstance (hR p) r hr hrp (th ta) hne
    hPr W hWt hIW.1 (th (g * si * g⁻¹)) hcm'
  have hin2 : HE.InertAt (th (g * si * g⁻¹)) W := by
    have := fixesPlaceAndConstantsInInertia_holds p (ZMod p) (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))
      (isFiniteFunctionFieldSetting_closure p (ZMod p) (Fact.out) inferInstance inferInstance (hR p)) W hWt
      (th (g * si * g⁻¹)) ((fixesValuationSubring_closure_iff _ _).mpr hfix) (fun c hc => hthK c hc)
    exact (isInertiaElement_iff_inertAt _ _).mp this
  refine ⟨g⁻¹, inertAt_inv_of_inertAt hg, ?_⟩
  have := inertAt_act_of_inertAt (g := (th g)⁻¹) hin2
  rw [map_inv]
  convert this using 1
  simp only [map_mul, map_inv]
  group

end G
end PadicSections
