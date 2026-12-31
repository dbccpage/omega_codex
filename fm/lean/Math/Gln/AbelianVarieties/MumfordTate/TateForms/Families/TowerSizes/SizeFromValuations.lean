import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerSizes.ValueBounds
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize

noncomputable section
namespace MumfordTateTateForms.LG
variable {𝔉 : Families}
open Polynomial

variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem bd_mem_polynomialRing (h : Std Φ K l) : bd Φ ∈ Pol Φ K := by
  obtain ⟨D', hD, -⟩ := bd_pol h
  rw [← pol_range]
  exact RingHom.mem_range.mpr ⟨_, hD⟩

theorem polynomial_mem_towerRing (X : Tow Φ K N) (x) : pol Φ K x ∈ X.S :=
  X.le (pol_le (by rw [← pol_range]; exact RingHom.mem_range.mpr ⟨x, rfl⟩))

theorem exists_tower_unit_eq_bd (X : Tow Φ K N) (h : Std Φ K l) :
    ∃ B : X.S, B.1 = bd Φ ∧ ∃ B' : X.S, B * B' = 1 := by
  refine ⟨⟨bd Φ, X.le (pol_le (bd_mem_polynomialRing h))⟩, rfl,
    ⟨(bd Φ)⁻¹, X.le (Subring.subset_closure (.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))⟩, ?_⟩
  apply Subtype.ext
  funext τ
  simp [bd_ne h.fam τ]

theorem norm_map_bd_le_pow (X : Tow Φ K N) (h : Std Φ K l) (B : X.S) (hB : B.1 = bd Φ) (φ : X.S →+* ℂ) :
    ‖φ B‖ ≤ (2 + ‖fun i => φ (X.y i)‖) ^ (cc Φ ^ 2 - 1) := by
  obtain ⟨D', hD, hj⟩ := bd_pol h
  have := hj (φ.comp ((pol Φ K).codRestrict X.S (polynomial_mem_towerRing X)))
  have e1 : (φ.comp ((pol Φ K).codRestrict X.S (polynomial_mem_towerRing X))) (Φ.b * D') = φ B := by
    rw [RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    rw [hB, ← hD]
    rfl
  have e2 : (fun i => (φ.comp ((pol Φ K).codRestrict X.S (polynomial_mem_towerRing X))) (MvPolynomial.X i)) =
      fun i => φ (X.y i) := by
    funext i
    rw [RingHom.comp_apply]
    congr 1
    apply Subtype.ext
    show pol Φ K (MvPolynomial.X i) = yy Φ i
    rw [pol, MvPolynomial.eval₂Hom_X']
  rw [e1, e2] at this
  exact this

theorem Tow.towerSize_of_valuation_bound (X : Tow Φ K N) (h : Std Φ K l) (s : ℕ) (f : X.S)
    (hf : ∀ (F : Type) [Field F] [CharZero F] (φ : X.S →+* F) (γ : ScaledAbsoluteValue F), Resp X.HasIntegralSize φ γ → γ.Bd s (φ f)) : X.HasIntegralSize s f := by
  obtain ⟨B, hB, B', hBB'⟩ := exists_tower_unit_eq_bd X h
  have hne : ∀ (F : Type) [Field F] (φ : X.S →+* F), φ B ≠ 0 := fun F _ φ =>
    left_ne_zero_of_mul_eq_one (by rw [← map_mul, hBB', map_one])
  have hrw : ∀ s' (f' h' : X.S), h'.1 = bd Φ ^ s' * f'.1 → h' = B ^ s' * f' := fun s' f' h' e =>
    Subtype.ext (by rw [e]; simp [hB])
  refine ⟨B ^ s * f, by simp [hB], ?_, ?_⟩
  swap
  · intro φ
    obtain ⟨a, ha⟩ : ∃ a, a = ‖fun i => φ (X.y i)‖ := ⟨_, rfl⟩
    rw [← ha]
    have ha0 : 0 ≤ a := ha ▸ norm_nonneg _
    have hB0 : 0 < ‖φ B‖ := norm_pos_iff.mpr (hne ℂ φ)
    have hBle := norm_map_bd_le_pow X h B hB φ
    rw [← ha] at hBle
    obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 + a) ^ (cc Φ ^ 2 + 1) / ‖φ B‖ := ⟨_, rfl⟩
    have hWB : W * ‖φ B‖ = (2 + a) ^ (cc Φ ^ 2 + 1) := by rw [hW, div_mul_cancel₀ _ hB0.ne']
    have h2a : (1 : ℝ) ≤ 2 + a := by linarith
    have hW2 : 2 ≤ W := by
      rw [hW, le_div_iff₀ hB0]
      calc 2 * ‖φ B‖ ≤ (2 + a) * (2 + a) ^ (cc Φ ^ 2 - 1) :=
            mul_le_mul (by linarith) hBle (norm_nonneg _) (by positivity)
        _ = (2 + a) ^ (cc Φ ^ 2 - 1 + 1) := by ring
        _ ≤ (2 + a) ^ (cc Φ ^ 2 + 1) := pow_le_pow_right₀ h2a (by omega)
    obtain ⟨γ, hγ⟩ := ScaledAbsoluteValue.ofNorm ℂ W hW2
    have hres : Resp X.HasIntegralSize φ γ := by
      rintro s' f' ⟨h', hh', -, hgr⟩
      rw [hγ]
      have hh := hgr φ
      rw [hrw s' f' h' hh', map_mul, map_pow, norm_mul, norm_pow, ← ha] at hh
      have hpos : 0 < ‖φ B‖ ^ s' := pow_pos hB0 _
      refine le_of_mul_le_mul_left ?_ hpos
      calc ‖φ B‖ ^ s' * ‖φ f'‖ ≤ (2 + a) ^ ((cc Φ ^ 2 + 1) * s') := hh
        _ = ‖φ B‖ ^ s' * W ^ s' := by rw [pow_mul, ← hWB]; ring
    have hfs := hf ℂ φ γ hres
    rw [hγ] at hfs
    rw [map_mul, map_pow, norm_mul, norm_pow]
    calc ‖φ B‖ ^ s * ‖φ f‖ ≤ ‖φ B‖ ^ s * W ^ s := mul_le_mul_of_nonneg_left hfs (by positivity)
      _ = (2 + a) ^ ((cc Φ ^ 2 + 1) * s) := by rw [pow_mul, ← hWB]; ring
  · haveI : IsDomain X.S := isDomain_of_le_analyticSubring h.fam (X.an' h.fam)
    haveI : CharZero X.S := by
      obtain ⟨τ⟩ : Nonempty Φ.T := by
        by_contra hT
        rw [not_nonempty_iff] at hT
        exact zero_ne_one (Subtype.ext (funext fun τ => (hT.false τ).elim) : (0 : X.S) = 1)
      refine ⟨fun a b hab => ?_⟩
      have := congrArg (fun x : X.S => x.1 τ) hab
      simpa using this
    haveI : CharZero (FractionRing X.S) :=
      charZero_of_injective_algebraMap (IsFractionRing.injective X.S (FractionRing X.S))
    have hι : Function.Injective (algebraMap X.S (FractionRing X.S)) :=
      IsFractionRing.injective X.S (FractionRing X.S)
    have hle : Pol Φ K ≤ X.S := pol_le.trans X.le
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Pol Φ K →+* FractionRing X.S,
        ψ = (algebraMap X.S (FractionRing X.S)).comp (Subring.inclusion hle) := ⟨_, rfl⟩
    have hI : ∀ x : X.S, IsIntegral (Pol Φ K) x.1 →
        IsIntegral (Subring.closure (Set.range ψ)) (algebraMap X.S (FractionRing X.S) x) := by
      rintro x ⟨p, hm, hp⟩
      refine ⟨p.map (ψ.codRestrict (Subring.closure (Set.range ψ)) fun y => Subring.subset_closure ⟨y, rfl⟩),
        hm.map _, ?_⟩
      rw [eval₂_map]
      have h0 : p.eval₂ (Subring.inclusion hle) x = 0 := by
        apply Subtype.ext
        rw [show ((p.eval₂ (Subring.inclusion hle) x : X.S) : BaseFunction Φ) =
          X.S.subtype (p.eval₂ (Subring.inclusion hle) x) from rfl, hom_eval₂]
        exact hp
      rw [show (algebraMap (Subring.closure (Set.range ψ)) (FractionRing X.S)).comp
        (ψ.codRestrict (Subring.closure (Set.range ψ)) fun y => Subring.subset_closure ⟨y, rfl⟩) = ψ from
        RingHom.ext fun _ => rfl, hψ, ← hom_eval₂, h0, map_zero]
    have hV : ∀ V : ValuationSubring (FractionRing X.S), Set.range ψ ⊆ V.toSubring → ∀ x : X.S,
        IsIntegral (Pol Φ K) x.1 → algebraMap X.S (FractionRing X.S) x ∈ V := by
      intro V hsV x hx
      have hmem : algebraMap X.S (FractionRing X.S) x ∈
          (integralClosure (Subring.closure (Set.range ψ)) (FractionRing X.S)).toSubring :=
        Subalgebra.mem_toSubring.mpr (hI x hx)
      rw [← iInf_valuationSubring_superset] at hmem
      exact Subring.mem_iInf.mp hmem ⟨V, hsV⟩
    have hall : ∀ V : ValuationSubring (FractionRing X.S), Set.range ψ ⊆ V.toSubring →
        algebraMap X.S (FractionRing X.S) (B ^ s * f) ∈ V.toSubring := by
      intro V hsV
      have hBV : V.valuation (algebraMap X.S (FractionRing X.S) B) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (hne _ _)
      have hB1 : V.valuation (algebraMap X.S (FractionRing X.S) B) ≤ 1 := by
        rw [ValuationSubring.valuation_le_one_iff]
        refine hsV ⟨⟨bd Φ, bd_mem_polynomialRing h⟩, ?_⟩
        rw [hψ, RingHom.comp_apply]
        congr 1
        exact Subtype.ext hB.symm
      have hW1 : 1 ≤ (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹ := by
        by_contra hc
        push_neg at hc
        have h2 := mul_le_mul_left hB1 (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹
        rw [mul_inv_cancel₀ hBV, one_mul] at h2
        exact lt_irrefl _ (lt_of_le_of_lt h2 hc)
      let γ : ScaledAbsoluteValue (FractionRing X.S) :=
        { Γ := V.ValueGroup
          w := V.valuation.toMonoidWithZeroHom
          W := (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹
          one_le := hW1
          add := fun a b => le_trans (V.valuation.map_add a b) (le_mul_of_one_le_left' hW1) }
      have hres : Resp X.HasIntegralSize (algebraMap X.S (FractionRing X.S)) γ := by
        rintro s' f' ⟨h', hh', hint, -⟩
        have hin := (V.valuation_le_one_iff _).mpr (hV V hsV h' hint)
        rw [hrw s' f' h' hh', map_mul, map_pow, map_mul, map_pow] at hin
        show V.valuation (algebraMap X.S (FractionRing X.S) f') ≤
          (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹ ^ s'
        calc V.valuation (algebraMap X.S (FractionRing X.S) f') =
              (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹ ^ s' *
              (V.valuation (algebraMap X.S (FractionRing X.S) B) ^ s' *
                V.valuation (algebraMap X.S (FractionRing X.S) f')) := by
              rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hBV, one_pow, one_mul]
          _ ≤ _ := mul_le_of_le_one_right' hin
      have hfs := hf (FractionRing X.S) (algebraMap X.S (FractionRing X.S)) γ hres
      change V.valuation (algebraMap X.S (FractionRing X.S) f) ≤
        (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹ ^ s at hfs
      rw [ValuationSubring.mem_toSubring, ← V.valuation_le_one_iff, map_mul, map_pow, map_mul, map_pow]
      calc V.valuation (algebraMap X.S (FractionRing X.S) B) ^ s * V.valuation (algebraMap X.S (FractionRing X.S) f)
          ≤ V.valuation (algebraMap X.S (FractionRing X.S) B) ^ s *
            (V.valuation (algebraMap X.S (FractionRing X.S) B))⁻¹ ^ s := mul_le_mul_right hfs _
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hBV, one_pow]
    have hmem : algebraMap X.S (FractionRing X.S) (B ^ s * f) ∈
        (integralClosure (Subring.closure (Set.range ψ)) (FractionRing X.S)).toSubring := by
      rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
      exact fun V => hall V.1 V.2
    obtain ⟨p, hm, hp⟩ : IsIntegral (Subring.closure (Set.range ψ)) (algebraMap X.S (FractionRing X.S) (B ^ s * f)) :=
      Subalgebra.mem_toSubring.mp hmem
    have hcl : Subring.closure (Set.range ψ) ≤ ψ.range :=
      Subring.closure_le.mpr fun y ⟨z, hz⟩ => RingHom.mem_range.mpr ⟨z, hz⟩
    have hlift : p.map (Subring.closure (Set.range ψ)).subtype ∈ Polynomial.lifts ψ := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro k
      rw [coeff_map]
      exact RingHom.mem_range.mp (hcl (p.coeff k).2)
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hm.map _)
    refine ⟨q, hqm, ?_⟩
    have h0 : q.eval₂ (Subring.inclusion hle) (B ^ s * f) = 0 := by
      apply hι
      rw [hom_eval₂, map_zero, ← hψ, ← eval_map, hq, eval_map]
      exact hp
    have h1 := congrArg X.S.subtype h0
    rw [hom_eval₂, map_zero] at h1
    exact h1

end MumfordTateTateForms.LG
