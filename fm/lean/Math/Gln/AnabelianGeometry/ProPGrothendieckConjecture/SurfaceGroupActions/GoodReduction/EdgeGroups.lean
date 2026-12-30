import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GoodReduction.InertiaElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Reduction.DirectionPoints

noncomputable section
namespace ProPGrothendieck.CurveFamilyReduction
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open scoped Classical
section
variable {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {σ : RingAut K} {ν : K → ℚ} {π : K → k}
theorem IsInertiaGenerator.zpow (d : IsInertiaGenerator O σ ν) {a : K} (ha : a ≠ 0) (n : ℤ) : ν (a ^ n) = n * ν a := by
  have h1 : ν 1 = 0 := by have := d.mul 1 one_ne_zero 1 one_ne_zero; rw [one_mul] at this; linarith
  have h2 : ∀ n : ℤ, ν (a ^ (n + 1)) = ν (a ^ n) + ν a := fun n => by rw [zpow_add_one₀ ha, d.mul _ (zpow_ne_zero _ ha) _ ha]
  induction n using Int.induction_on with
  | zero => simp [h1]
  | succ n ih => rw [h2, ih]; push_cast; ring
  | pred n ih => have := h2 (-n - 1); rw [sub_add_cancel, ih] at this; push_cast at this ⊢; linarith
theorem IsInertiaGenerator.div (d : IsInertiaGenerator O σ ν) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : ν (a / b) = ν a - ν b := by
  have := d.mul _ (div_ne_zero ha hb) _ hb
  rw [div_mul_cancel₀ _ hb] at this; linarith
theorem residue_zpow₂ (h : IsResidueMap₂ O π) {a : K} (ha : a ∈ O) (h0 : π a ≠ 0) (n : ℤ) : a ^ n ∈ O ∧ π (a ^ n) = π a ^ n := by
  rcases n with n | n
  · simpa using And.intro (pow_mem ha n) (h.pow ha n)
  · rw [zpow_negSucc, zpow_negSucc, ← h.pow ha]
    exact h.inv (pow_mem ha _) (by rw [h.pow ha]; exact pow_ne_zero _ h0)
end
theorem exists_eq_algebraMap_of_pow_eq_one {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] {z : L} {n : ℕ} (hn : n ≠ 0) (h : z ^ n = 1) : ∃ c : K, z = algebraMap K L c := by
  have : IsIntegral K z := IsIntegral.of_pow (Nat.pos_of_ne_zero hn) (h ▸ isIntegral_one)
  obtain ⟨c, hc⟩ := minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible this))
  exact ⟨c, hc.symm⟩
theorem edgeGroups_of_placeRestriction_of_kummerCovers (g : G0) (hR : DirectionRestriction) (hK : KummerTwoRoots) (h0 : OppositeTangentCharacter) : EdgeLaw := by
  intro K _ _ _ k _ _ _ O π hπ T B M Φ hT hE σ ν θ d o δ ε q f s s' l x i e xe q0 hf hq hs hs'
  obtain ⟨nrm, g0, -, -, reg, chr, cnt, -⟩ := g
  have ρ0 : ∀ j, T.ρ j ≠ 0 := fun j => (hT.ne j).1
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans (one_le_ramificationIndex ε.2))
  have n0 : n ≠ 0 := by have := one_le_ramificationIndex ε.2; omega
  have hb : (T.c (Φ.i ε.1) - T.c (Φ.i δ.1)) / T.ρ (Φ.i δ.1) ∈ O := by
    have e1 := e.1
    unfold Fa.dw at e1
    rw [xe] at e1
    rcases ends_of_region_of_rd_eq hT.sb e1 with a | ⟨-, a | a⟩
    · rw [(Prod.mk.inj a).1, sub_self, zero_div]; exact O.zero_mem
    · exact absurd rfl a.2.1
    · rw [a.2.2]
      refine (hT.up _ fun c => ?_).2
      obtain ⟨ξ, hξ⟩ := Option.ne_none_iff_exists'.1 a.2.1
      simp [hξ, rd, c] at e1
  have un : ∀ v b, (b - T.c (Φ.i v)) / T.ρ (Φ.i v) ∈ O → (Φ.R v).valuation (M.κ (T.ρ (Φ.i v))⁻¹ * (M.x - M.κ b)) = 1 := fun v b h => by
    rw [← (Φ.ga v).2 _ h]; congr 1; rw [map_div₀, map_sub, map_inv₀]; ring
  obtain ⟨N, ι, r, hN, hr, hτ⟩ := hK K M B θ ![f, M.x - M.κ (T.c (Φ.i ε.1))] ![q, n * q] hE l (Fin.forall_fin_two.2
    ⟨⟨fun c : f = 0 => by simp [c] at hs, q0, hf, fun P _ => hq P⟩, x_sub_const_ne_zero _, mul_ne_zero n0 q0, show θ (_ - _) = _ - _ by rw [map_sub, o.1, o.2, (x _).1], fun P hP => by
      have : CoordinatisedFunctionField.ev P (M.x - M.κ (T.c (Φ.i ε.1))) ≠ 0 := by
        rw [place_ev_sub₂ P hP.1 (const_mem_place₂ P _), place_ev_const, sub_ne_zero]
        exact fun c => hP.2 (c ▸ (hT.ne _).2)
      exact ((place_ev_ne_zero_iff P _).1 this).2 ▸ dvd_zero _⟩)
  obtain ⟨Ψ⟩ := g0 K k O π hπ N T.I T.c T.ρ ρ0
  obtain ⟨D, m, sD, hD⟩ := hR K k O π hπ T B N Ψ hT hN M Φ ι
  obtain ⟨δ', rfl⟩ := sD δ
  obtain ⟨ε', rfl, e'⟩ : ∃ ε', D ε' = ε ∧ Ψ.AreEdgeDirections δ' ε' := by
    obtain ⟨z, hz⟩ := ((reg K k O π hπ T B hT).2 (Ψ.dw δ')).1
    obtain ⟨P, rfl, hP⟩ := exists_place_specialises_of_mem_region Ψ nrm chr hπ hT hN δ' hz
    obtain ⟨ε', a, b⟩ := (chr K k O π hπ T B N Ψ hT hN).2.1 P (Φ.i ε.1) (CoordinatisedFunctionField.xp ε.2) (by rw [dw_eq_rd_of_en_eq Ψ (hD δ').1.symm] at hz; change In O π T (Φ.dw ε) _; rw [← e.1]; exact hz)
    have c := Fa.SpecializesToDirection.edge_of₂ (reg K k O π hπ T B hT).1 hP b
    exact ⟨ε', (cnt K k O π hπ T B M Φ hT hE).1 _ _ ((hD ε').1.trans a) (((hD δ').2.2.2.2 _ c).symm.trans e), c⟩
  obtain ⟨τ, iτ, cτ⟩ := hτ (Ψ.R δ'.1) (by rwa [show (Ψ.R δ'.1).comap (ι : M.F →+* N.F) = Φ.R (D δ').1 from SetLike.ext (hD δ').2.1])
  have ικ : ∀ a, ι (M.κ a) = N.κ a := fun a => (ι.restrictScalars K).commutes a
  have ιx : ι M.x = N.x := ι.commutes _
  obtain ⟨y, y0, hy⟩ := h0 K k O π hπ T B N Ψ hT hN σ ν τ d ⟨fun a => by rw [← ικ, cτ, o.1, ικ], by rw [← ιx, cτ, o.2]⟩ δ' ε' x iτ e'
  have key : ∀ (F : M.F) (R : N.F) (c : ℕ) (t t' : K), c ≠ 0 → R ^ c = ι F → θ F = F → (Φ.R (D δ').1).valuation (M.κ t * F) = 1 → (Φ.R (D ε').1).valuation (M.κ t' * F) = 1 →
      ∃ (w : K) (a : ℤ), w ≠ 0 ∧ c * ν w = ν t' - ν t ∧ π (σ w / w) = y ^ a ∧ c * a = m ε' * ord (D ε').2 (Φ.r (D ε').1 (M.κ t' * F)) := by
    intro F R c t t' c0 hc hF h1 h2
    have up : ∀ (η : Ψ.GaussFamilyDirection) (t : K), (Φ.R (D η).1).valuation (M.κ t * F) = 1 → ∃ S : K, S ≠ 0 ∧ c * ν S = ν t ∧ (N.κ S * R) ^ c = ι (M.κ t * F) ∧ (Ψ.R η.1).valuation (N.κ S * R) = 1 := fun η t h => by
      obtain ⟨S, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero c0)
      have S0 : S ≠ 0 := fun e => by simp [e, c0] at h
      have e1 : (N.κ S * R) ^ c = ι (M.κ (S ^ c) * F) := by rw [mul_pow, hc, map_mul, ικ, map_pow]
      refine ⟨S, S0, by simpa using (d.zpow S0 c).symm, e1, (pow_eq_one_iff_of_nonneg zero_le c0).1 ?_⟩
      have eq : (Φ.R (D η).1).valuation.IsEquiv ((Ψ.R η.1).valuation.comap (ι : M.F →+* N.F)) := by
        rw [Valuation.isEquiv_iff_val_le_one]
        intro x
        rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
        exact ((hD η).2.1 x).symm
      rw [← map_pow, e1]; exact eq.eq_one_iff_eq_one.1 h
    obtain ⟨S, S0, a1, -, a3⟩ := up _ t h1
    obtain ⟨S', S1, b1, b2, b3⟩ := up _ t' h2
    have R0 : R ≠ 0 := fun e => by simp [e] at a3
    obtain ⟨ζ, hζ⟩ := exists_eq_algebraMap_of_pow_eq_one (K := K) (z := τ R / R) c0 (by rw [div_pow, ← map_pow, hc, cτ, hF, ← hc, div_self (pow_ne_zero _ R0)])
    refine ⟨S' / S, _, div_ne_zero S1 S0, by rw [d.div S1 S0, mul_sub, a1, b1], hy R ζ S S' ((div_eq_iff R0).1 hζ) a3 b3, ?_⟩
    rw [← (hD ε').2.2.2.1 _ ((ValuationSubring.valuation_le_one_iff _ _).1 h2.le), ← b2, (Ψ.rs _).pow ((ValuationSubring.valuation_le_one_iff _ _).1 b3.le), ord_pow]
  obtain ⟨w, a, w0, a1, a2, a3⟩ := key f _ q s s' q0 (hr 0) hf hs hs'
  obtain ⟨u, b, u0, b1, b2, b3⟩ := key _ _ (n * q) _ _ (mul_ne_zero n0 q0) (hr 1) (show θ (_ - _) = _ - _ by rw [map_sub, o.1, o.2, (x _).1]) (un _ _ hb) (un _ _ (by simp))
  have ox : ord (D ε').2 (Φ.r (D ε').1 (M.κ (T.ρ (Φ.i (D ε').1))⁻¹ * (M.x - M.κ (T.c (Φ.i (D ε').1))))) = -n := by
    rw [map_inv₀, ← div_eq_inv_mul, Φ.tx, ← hn, e_none xe, neg_neg]
  replace b3 := b3.trans (congrArg _ ox)
  generalize ord (D ε').2 (Φ.r (D ε').1 (M.κ s' * f)) = A at a3 ⊢
  have z : a + b * A = 0 := by
    refine mul_left_cancel₀ (a := ((n * q : ℕ) : ℤ)) (by exact_mod_cast mul_ne_zero n0 q0) ?_
    push_cast at b3 ⊢
    linear_combination n * a3 + A * b3
  have mO : ∀ t : K, t ≠ 0 → σ t / t ∈ O := fun t t0 => (O.valuation_le_one_iff _).1 (by rw [map_div₀, d.ine.2, div_self (by simpa using t0)])
  obtain ⟨c1, c2⟩ := residue_zpow₂ hπ (mO u u0) (by rw [b2]; exact zpow_ne_zero _ y0) A
  have W0 := mul_ne_zero w0 (zpow_ne_zero A u0)
  obtain ⟨j, hj⟩ := d.int _ W0 ((hπ.eq_iff (mO _ W0) O.one_mem).1 (by
    rw [map_mul, map_zpow₀, mul_div_mul_comm, ← div_zpow, hπ.mul _ (mO w w0) _ c1, c2, a2, b2, ← zpow_mul, ← zpow_add₀ y0, z, zpow_zero, hπ.one]))
  rw [d.mul _ w0 _ (zpow_ne_zero A u0), d.zpow u0] at hj
  rw [← zpow_neg_one, ← zpow_neg_one, d.zpow (ρ0 _), d.zpow (ρ0 _)] at b1
  refine ⟨j, ?_⟩
  have n1 : (n : ℚ) ≠ 0 := by exact_mod_cast n0
  rw [hn, ← hj, ← a1]
  push_cast at b1 ⊢
  field_simp
  linear_combination (-A : ℚ) * b1
end ProPGrothendieck.CurveFamilyReduction
