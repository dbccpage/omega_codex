import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.AbelianStatements

namespace PadicSections
namespace G
namespace KummerRatioAtPlace

section
variable {C : Type} [Field C] (p : ℕ) [Fact p.Prime]

theorem vOne_of_pow (w : ValuationSubring C) (x : C) (n : ℕ) (hn : n ≠ 0) (h : x ^ n = 1) : w.valuation x = 1 := by
  have : w.valuation x ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff_left hn).mp this

theorem pow_prime_pow_sub_one_eq_one (n : ℕ) (d : C) (hd : d ^ p ^ n = d) (h0 : d ≠ 0) : d ^ (p ^ n - 1) = 1 := by
  have h1 : 1 ≤ p ^ n := Nat.one_le_pow _ _ (Nat.Prime.pos (Fact.out))
  have : d ^ (p ^ n - 1) * d = 1 * d := by
    rw [← pow_succ, Nat.sub_add_cancel h1, hd, one_mul]
  exact mul_right_cancel₀ h0 this

theorem prime_pow_sub_one_ne_zero (n : ℕ) (hn : 1 ≤ n) : p ^ n - 1 ≠ 0 := by
  have : 2 ≤ p ^ n := by
    calc 2 ≤ p := (Fact.out : p.Prime).two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n := Nat.pow_le_pow_right (Nat.Prime.pos (Fact.out)) hn
  omega

theorem valuation_eq_one_iff_mem_and_inv_mem₁₄ (A : ValuationSubring C) (x : C) (hx : x ≠ 0) : A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((Valuation.one_le_val_iff A.valuation hx).mpr h2)

theorem cmem (w : ValuationSubring C) (n : ℕ) (hn : 1 ≤ n) (c : C) (hc : c ^ p ^ n = c) : c ∈ w := by
  by_cases h0 : c = 0
  · rw [h0]; exact w.zero_mem
  · rw [← w.valuation_le_one_iff, vOne_of_pow w _ _ (prime_pow_sub_one_ne_zero p n hn) (pow_prime_pow_sub_one_eq_one p n _ hc h0)]

variable [CharP C p]

theorem valuation_sub_eq_one_of_pow_eq_self (w : ValuationSubring C) (n : ℕ) (hn : 1 ≤ n) (c c' : C) (hc : c ^ p ^ n = c) (hc' : c' ^ p ^ n = c')
    (hne : c ≠ c') : w.valuation (c - c') = 1 := by
  have hd : (c - c') ^ p ^ n = c - c' := by rw [sub_pow_char_pow, hc, hc']
  exact vOne_of_pow w _ _ (prime_pow_sub_one_ne_zero p n hn) (pow_prime_pow_sub_one_eq_one p n _ hd (sub_ne_zero.mpr hne))

theorem inert_const (w : ValuationSubring C) (g : C →+* C) (hg : ∀ a ∈ w, w.valuation (g a - a) < 1)
    (n : ℕ) (hn : 1 ≤ n) (c : C) (hc : c ^ p ^ n = c) : g c = c := by
  by_contra hne
  have h1 := valuation_sub_eq_one_of_pow_eq_self p w n hn (g c) c (by rw [← map_pow, hc]) hc hne
  have h2 := hg c (cmem p w n hn c hc)
  rw [h1] at h2
  exact lt_irrefl _ h2
end

theorem kummer_ratio_pow_eq_one {C : Type} [Field C] (p l e a : ℕ) (hp : 1 ≤ p ^ a) (hdiv : l ^ e ∣ p ^ a - 1) (g : C →+* C) (t : C) (ht : t ≠ 0)
    (hfix : g (t ^ l ^ e) = t ^ l ^ e) : (g t / t) ^ l ^ e = 1 ∧ (g t / t) ^ p ^ a = g t / t ∧ g t = (g t / t) * t := by
  have hz : (g t / t) ^ l ^ e = 1 := by
    rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ ht)]
  refine ⟨hz, ?_, by field_simp⟩
  obtain ⟨k, hk⟩ := hdiv
  have : p ^ a = l ^ e * k + 1 := by omega
  rw [this, pow_succ, pow_mul, hz, one_pow, one_mul]

end KummerRatioAtPlace

open AffineCurveCorrespondences in
theorem iguTaK_holds : AffineCurveCorrespondences.TaK := by
  intro p l _ _ _ ka K _ _ _ _ _ _
  intro Y a a' e u f hY ha' hdiv hu hu0 hunit hf g hg
  have hp1 : 1 ≤ p ^ a' := Nat.one_le_pow _ _ (Nat.Prime.pos (Fact.out))
  have hf0 : f ≠ 0 := by
    rintro rfl; apply hu0; rw [← hf, zero_pow (pow_ne_zero _ (Nat.Prime.pos (Fact.out : l.Prime)).ne')]
  have : FiniteDimensional K Y.F := hY.1
  have fixKQ : ∀ σ : HE.GK K, σ ∈ Y.G → (∀ c : HE.Cl K, c ^ p ^ a' = c → σ c = c) →
      ∀ x ∈ SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a', σ x = x := by
    intro σ hσ hc x hx
    have hle : SubfieldWithFiniteConstants p (Y.F : Set (HE.Cl K)) a' ≤ RingHom.eqLocusField (σ : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
      apply Subfield.closure_le.mpr
      rintro y (hy | hy)
      · exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ y hy
      · exact hc y hy
    exact hle hx
  have orbfix : ∀ σ : HE.GK K, σ ∈ Y.G → (∀ c : HE.Cl K, c ^ p ^ a' = c → σ c = c) →
      ∀ h ∈ Y.G, σ (h u) = h u := by
    intro σ hσ hc h hh
    have hP : (h⁻¹ * σ * h) u = u := by
      apply fixKQ _ (Y.G.mul_mem (Y.G.mul_mem (Y.G.inv_mem hh) hσ) hh) _ u hu
      intro c hcc
      have hhc : (h c) ^ p ^ a' = h c := by rw [← map_pow, hcc]
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hc _ hhc, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at hP
    have := congrArg h hP
    rwa [AlgEquiv.apply_symm_apply] at this
  have tpow : ∀ h : HE.GK K, (h f) ^ l ^ e = h u := by intro h; rw [← map_pow, hf]
  have t0 : ∀ h : HE.GK K, h f ≠ 0 := fun h => by simpa using hf0
  have ratio : ∀ σ : HE.GK K, σ ∈ Y.G → (∀ c : HE.Cl K, c ^ p ^ a' = c → σ c = c) → ∀ h ∈ Y.G,
      (σ (h f) / h f) ^ l ^ e = 1 ∧ (σ (h f) / h f) ^ p ^ a' = σ (h f) / h f ∧ σ (h f) = (σ (h f) / h f) * h f := by
    intro σ hσ hc h hh
    exact KummerRatioAtPlace.kummer_ratio_pow_eq_one p l e a' hp1 hdiv (σ : HE.Cl K →+* HE.Cl K) (h f) (t0 h)
      (by show σ ((h f) ^ l ^ e) = (h f) ^ l ^ e; rw [tpow]; exact orbfix σ hσ hc h hh)
  let U : Subgroup (HE.GK K) :=
    { carrier := {σ | σ ∈ Y.G ∧ ∀ h ∈ Y.G, σ (h f) = h f}
      one_mem' := ⟨Y.G.one_mem, fun h _ => rfl⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        exact ⟨Y.G.mul_mem hx hy, fun h hh => by rw [AlgEquiv.mul_apply, hy' h hh, hx' h hh]⟩
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨Y.G.inv_mem hx, fun h hh => ?_⟩
        rw [AlgEquiv.aut_inv]
        conv_lhs => rw [← hx' h hh]
        exact AlgEquiv.symm_apply_apply _ _ }
  apply (hg U ?_ ?_ ?_ ?_ ?_).2 1 Y.G.one_mem
  ·
    let T : Set (HE.Cl K) := Set.range fun h : Y.G => (h : HE.GK K) f
    have hint : IsIntegral K f := Algebra.IsIntegral.isIntegral f
    have hT : T.Finite := by
      apply (Polynomial.rootSet_finite (minpoly K f) (HE.Cl K)).subset
      rintro _ ⟨h, rfl⟩
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      show Polynomial.aeval ((h : HE.GK K) f) (minpoly K f) = 0
      rw [show ((h : HE.GK K) f) = ((h : HE.GK K) : HE.Cl K →ₐ[K] HE.Cl K) f from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
    have : Finite T := hT.to_subtype
    have : FiniteDimensional K (IntermediateField.adjoin K T) :=
      IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
    have h1 := IntermediateField.fixingSubgroup_isOpen Y.F
    have h2 := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin K T)
    apply Subgroup.isOpen_mono (H₁ := Y.G ⊓ (IntermediateField.adjoin K T).fixingSubgroup)
    · rintro σ ⟨hσ1, hσ2⟩
      refine ⟨hσ1, fun h hh => ?_⟩
      exact (IntermediateField.mem_fixingSubgroup_iff _ σ).1 hσ2 _ (IntermediateField.subset_adjoin K T ⟨⟨h, hh⟩, rfl⟩)
    · rw [Subgroup.coe_inf]; exact h1.inter h2
  · exact fun σ hσ => hσ.1
  ·
    rintro h hh x ⟨hx, hx'⟩
    refine ⟨Y.G.mul_mem (Y.G.mul_mem hh hx) (Y.G.inv_mem hh), fun h' hh' => ?_⟩
    have := hx' (h⁻¹ * h') (Y.G.mul_mem (Y.G.inv_mem hh) hh')
    rw [AlgEquiv.mul_apply] at this
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
  ·
    intro w hw i hi hin
    have hc : ∀ c : HE.Cl K, c ^ p ^ a' = c → i c = c := fun c hcc =>
      KummerRatioAtPlace.inert_const p w (i : HE.Cl K →+* HE.Cl K) hin.2 a' ha' c hcc
    refine ⟨hi, fun h hh => ?_⟩
    obtain ⟨_, hz2, hz3⟩ := ratio i hi hc h hh
    have hwu : w.valuation (h u) = 1 := by
      let w' := w.comap (h : HE.Cl K →+* HE.Cl K)
      have hgd : Gd Y.F Y.S w' := by
        refine ⟨?_, ?_⟩
        · intro htop
          apply hw.1
          refine eq_top_iff.mpr (fun y _ => ?_)
          have : h.symm y ∈ w' := by rw [htop]; exact ValuationSubring.mem_top _
          have := ValuationSubring.mem_comap.mp this
          simpa using this
        · have : w'.comap (algebraMap Y.F (HE.Cl K)) = w.comap (algebraMap Y.F (HE.Cl K)) := by
            rw [ValuationSubring.comap_comap]
            congr 1
            ext x
            exact (IntermediateField.mem_fixingSubgroup_iff _ h).1 hh x x.2
          rw [this]; exact hw.2
      have h1 := hunit w' hgd
      rw [KummerRatioAtPlace.valuation_eq_one_iff_mem_and_inv_mem₁₄ w' u hu0] at h1
      rw [KummerRatioAtPlace.valuation_eq_one_iff_mem_and_inv_mem₁₄ w (h u) (by simpa using hu0)]
      refine ⟨ValuationSubring.mem_comap.mp h1.1, ?_⟩
      have := ValuationSubring.mem_comap.mp h1.2
      simpa using this
    have hwt : w.valuation (h f) = 1 := by
      have : w.valuation (h f) ^ l ^ e = 1 := by rw [← map_pow, tpow, hwu]
      exact (pow_eq_one_iff_left (pow_ne_zero _ (Nat.Prime.pos (Fact.out : l.Prime)).ne')).mp this
    have htw : h f ∈ w := by rw [← w.valuation_le_one_iff, hwt]
    have hlt := hin.2 _ htw
    by_contra hne
    have hz1 : i (h f) / h f ≠ 1 := by
      intro h1; apply hne; rw [hz3, h1, one_mul]
    have hd := KummerRatioAtPlace.valuation_sub_eq_one_of_pow_eq_self p w a' ha' _ 1 hz2 (one_pow _) hz1
    have : i (h f) - h f = (i (h f) / h f - 1) * h f := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ (t0 h)]
    rw [this, map_mul, hd, hwt, one_mul] at hlt
    exact lt_irrefl _ hlt
  ·
    rintro h₀ ⟨hh₀, hk⟩
    refine ⟨e, Y.G.pow_mem hh₀ _, fun h hh => ?_⟩
    have hc : ∀ c : HE.Cl K, c ^ p ^ a' = c → h₀ c = c := fun c hcc => hk c ⟨a', ha', hcc⟩
    obtain ⟨hz1, hz2, hz3⟩ := ratio h₀ hh₀ hc h hh
    set ζ := h₀ (h f) / h f with hζ
    have hζf : h₀ ζ = ζ := hk ζ ⟨a', ha', hz2⟩
    have key : ∀ n : ℕ, (h₀ ^ n) (h f) = ζ ^ n * h f := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hζf, hz3]; ring
    rw [key, hz1, one_mul]

end G
end PadicSections
