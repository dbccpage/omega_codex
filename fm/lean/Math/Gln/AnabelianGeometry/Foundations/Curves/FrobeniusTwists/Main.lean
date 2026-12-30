import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Averaging

namespace PadicSections
namespace G
namespace FixedPlaceAsymptotics

open B WeilBoundSetting

theorem fixedPlaceTwoSidedBound_of_twists (hS : SeparationProperty₂) (hC : ExistsGaloisClosureFrobenius) (hN : GaloisFixedPlaceCountOfFinite) (hR : RatFuncFixedPlaceCount) (hT : TwistIsFrobenius) :
    FixedPlaceTwoSidedBoundOfUpperBound := by
  intro hB1 p k L _ _ _ g d s hF
  obtain ⟨b, t, hb, hbt, htr, hfd, hsep⟩ := hS p k L g d s hF
  obtain ⟨M, _, _, _, _, _, _, _, _, c, g', φ, hc, hFM, hres⟩ :=
    hC p k L g d s hF b t hb hbt htr hfd hsep
  have hp := hF.prime
  have hp2 : 2 ≤ p := hp.two_le
  have hd := hF.d_pos
  have hD : 1 ≤ d * (b * c) :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (Nat.mul_ne_zero (by omega) (by omega)))
  have htn : (⇑s.σ)^[b * c] t = t :=
    (show Function.IsPeriodicPt (⇑s.σ) b t from hbt).mul_const c
  have hφt : φ.σ (algebraMap L M t) = algebraMap L M t := by rw [hres, htn]
  have hsymt : φ.σ.symm (algebraMap L M t) = algebraMap L M t := by
    calc φ.σ.symm (algebraMap L M t) = φ.σ.symm (φ.σ (algebraMap L M t)) := by rw [hφt]
      _ = algebraMap L M t := φ.σ.symm_apply_apply _
  have h1 := adjoin_simple_stable_of_fixes_generator φ.σ φ.keep _ hφt
  have h2 := adjoin_simple_stable_of_fixes_generator φ.σ.symm φ.keep_symm _ hsymt
  let K0 := IntermediateField.adjoin k {algebraMap L M t}
  let ψ0 : ConstantPreservingAut₃ k K0 := restr φ K0 h1 h2
  have hc0 : ∀ x : K0, φ.σ (algebraMap K0 M x) = algebraMap K0 M (ψ0.σ x) := fun x => rfl
  have hc1 : ∀ x : L, φ.σ (algebraMap L M x) = algebraMap L M ((constantAutPow s (b * c)).σ x) := by
    intro x; rw [constantAutPow_apply]; exact hres x
  have norms_le_uniformBound : ∀ m, g' ^ 2 + 3 * g' + 2 ≤ m → g' ^ 2 + 3 * g' + 1 < p ^ (d * (b * c) * m) := by
    intro m hm
    have e1 : m < 2 ^ m := Nat.lt_two_pow_self
    have e2 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp2 m
    have e3 : p ^ m ≤ p ^ (d * (b * c) * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    omega
  have hB : ∀ (τ : ConstantPreservingAut₃ k M) (m : ℕ), g' ^ 2 + 3 * g' + 2 ≤ m →
      Frob p k M g' (d * (b * c) * (2 * m)) τ →
      (PlacesFixedByIterate τ 1).Finite ∧ (PlacesFixedByIterate τ 1).ncard ≤
        (p ^ (d * (b * c) * m)) ^ 2 + (2 * g' + 1) * p ^ (d * (b * c) * m) := by
    intro τ m hm hτ
    exact hB1 p k M g' (d * (b * c) * (2 * m)) τ hτ _ (d * (b * c) * m) rfl
      (by rw [← pow_mul]; congr 1; ring) (norms_le_uniformBound m hm)
  have htr' : Transcendental k (algebraMap L M t) :=
    (transcendental_algebraMap_iff (algebraMap L M).injective).2 htr
  let t0 : K0 := ⟨algebraMap L M t, IntermediateField.mem_adjoin_simple_self k _⟩
  have htr0 : Transcendental k t0 :=
    (transcendental_algebraMap_iff (A := M) (algebraMap K0 M).injective).1 htr'
  have hrat := hR p k K0 (d * (b * c)) t0 ψ0 hp hF.closed hF.char hD htr0
    (adjoin_generator_eq_top (algebraMap L M t)) (Subtype.ext hφt) (fun c => Subtype.ext (hFM.const c))
  have key : ∀ m, g' ^ 2 + 3 * g' + 2 ≤ m →
      |((PlacesFixedByIterate s (b * c * (2 * m))).ncard : ℤ) - (((p ^ (d * (b * c) * m)) ^ 2 : ℕ) : ℤ)| ≤
        ((Fintype.card (M ≃ₐ[K0] M) * (2 * g' + 1) : ℕ) : ℤ) * ((p ^ (d * (b * c) * m) : ℕ) : ℤ) := by
    intro m hm
    classical
    have hj : 1 ≤ 2 * m := by omega
    have hTw0 : ∀ γ : M ≃ₐ[K0] M,
        Frob p k M g' (d * (b * c) * (2 * m)) (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ (2 * m))) :=
      fun γ => hT p k K0 M g' (d * (b * c)) φ hFM (fun x => ⟨ψ0.σ x, hc0 x⟩) γ (2 * m) hj
    have hTw1 : ∀ h : M ≃ₐ[L] M,
        Frob p k M g' (d * (b * c) * (2 * m)) (constantAutComp₂ (ofAlg (k := k) h) (constantAutPow φ (2 * m))) :=
      fun h => hT p k L M g' (d * (b * c)) φ hFM (fun x => ⟨(constantAutPow s (b * c)).σ x, hc1 x⟩) h (2 * m) hj
    obtain ⟨-, hsum0⟩ := hN k K0 M φ ψ0 hc0 (2 * m) hj (fun γ => (hB _ m hm (hTw0 γ)).1)
    obtain ⟨-, hsumL⟩ := hN k L M φ (constantAutPow s (b * c)) hc1 (2 * m) hj
      (fun h => (hB _ m hm (hTw1 h)).1)
    rw [(hrat (2 * m) hj).2] at hsum0
    set r := p ^ (d * (b * c) * m) with hr
    have hQ : (p ^ (d * (b * c))) ^ (2 * m) = r ^ 2 := by
      rw [hr, ← pow_mul, ← pow_mul]; congr 1; ring
    rw [hQ] at hsum0
    set cG := Fintype.card (M ≃ₐ[K0] M) with hcG
    have hcG1 : 1 ≤ cG := Fintype.card_pos
    have hhi0 : ∀ γ : M ≃ₐ[K0] M,
        (((PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ (2 * m))) 1).ncard : ℕ) : ℤ) ≤
          ((r ^ 2 + (2 * g' + 1) * r : ℕ) : ℤ) :=
      fun γ => by exact_mod_cast (hB _ m hm (hTw0 γ)).2
    have hlo0 := card_mul_sub_le_of_sum_eq_of_le (fun γ : M ≃ₐ[K0] M => (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ (2 * m))) 1).ncard)
      ((r ^ 2 + 1 : ℕ) : ℤ) ((r ^ 2 + (2 * g' + 1) * r : ℕ) : ℤ) (by exact_mod_cast hsum0) hhi0
    have hlift : ∀ h : M ≃ₐ[L] M, ∃ γ : M ≃ₐ[K0] M,
        constantAutComp₂ (ofAlg (k := k) h) (constantAutPow φ (2 * m)) = constantAutComp₂ (ofAlg (k := k) γ) (constantAutPow φ (2 * m)) := by
      intro h
      have hfx : ∀ x : K0, h.toRingEquiv (algebraMap K0 M x) = algebraMap K0 M x := fun x =>
        apply_eq_self_of_mem_adjoin_simple h.toRingEquiv (fun c => by
            change h (algebraMap k M c) = _
            rw [IsScalarTower.algebraMap_apply k L M]; exact h.commutes _)
          (algebraMap L M t) (h.commutes t) x.1 x.2
      refine ⟨AlgEquiv.ofRingEquiv (f := h.toRingEquiv) hfx, ?_⟩
      exact constantPreservingAut_ext _ _ (fun x => rfl)
    have hloL : ∀ h : M ≃ₐ[L] M,
        (cG : ℤ) * ((r ^ 2 + 1 : ℕ) : ℤ) - ((cG : ℤ) - 1) * ((r ^ 2 + (2 * g' + 1) * r : ℕ) : ℤ) ≤
          (((PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) h) (constantAutPow φ (2 * m))) 1).ncard : ℕ) : ℤ) := by
      intro h
      obtain ⟨γ, hγ⟩ := hlift h
      rw [hγ]; exact hlo0 γ
    have hhiL : ∀ h : M ≃ₐ[L] M,
        (((PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) h) (constantAutPow φ (2 * m))) 1).ncard : ℕ) : ℤ) ≤
          ((r ^ 2 + (2 * g' + 1) * r : ℕ) : ℤ) :=
      fun h => by exact_mod_cast (hB _ m hm (hTw1 h)).2
    obtain ⟨hA, hB'⟩ := average_mem_bounds (fun h : M ≃ₐ[L] M => (PlacesFixedByIterate (constantAutComp₂ (ofAlg (k := k) h) (constantAutPow φ (2 * m))) 1).ncard)
      (((PlacesFixedByIterate (constantAutPow s (b * c)) (2 * m)).ncard : ℕ) : ℤ) _ _ (by exact_mod_cast hsumL) hloL hhiL
    rw [Nf_kpow_eq_Nf_mul] at hA hB'
    push_cast at hA hB' ⊢
    have hr0 : (0 : ℤ) ≤ r := by positivity
    have hc1' : (1 : ℤ) ≤ cG := by exact_mod_cast hcG1
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨b * c * (2 * (g' ^ 2 + 3 * g' + 2)), Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)),
    ((Fintype.card (M ≃ₐ[K0] M) * (2 * g' + 1) : ℕ) : ℝ), fun j hj => ?_⟩
  have hm : g' ^ 2 + 3 * g' + 2 ≤ (g' ^ 2 + 3 * g' + 2) * j := Nat.le_mul_of_pos_right _ hj
  have hk := key _ hm
  rw [show b * c * (2 * (g' ^ 2 + 3 * g' + 2)) * j = b * c * (2 * ((g' ^ 2 + 3 * g' + 2) * j)) by ring]
  set m := (g' ^ 2 + 3 * g' + 2) * j
  have e1 : ((p ^ d : ℕ) : ℝ) ^ (b * c * (2 * m)) = (((p ^ (d * (b * c) * m)) ^ 2 : ℕ) : ℝ) := by
    push_cast; rw [← pow_mul, ← pow_mul]; congr 1; ring
  have e2 : Real.sqrt ((p ^ d : ℕ) : ℝ) ^ (b * c * (2 * m)) = ((p ^ (d * (b * c) * m) : ℕ) : ℝ) := by
    rw [show b * c * (2 * m) = 2 * (b * c * m) by ring, pow_mul, Real.sq_sqrt (by positivity)]
    push_cast; rw [← pow_mul]; congr 1; ring
  rw [e1, e2]
  have hk' := (Int.cast_le (R := ℝ)).2 hk
  push_cast at hk' ⊢
  exact hk'

end FixedPlaceAsymptotics
end G
end PadicSections
