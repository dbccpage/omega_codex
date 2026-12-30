import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar (Fn IsResidueFieldOf DivisorDivisibleBy CoveringFullnessCondition)

theorem rootsOfUnity_eq_of_norm_sub_lt_one {p : ℕ} [Fact p.Prime] (a b : (Qb p)ˣ) (m : ℕ) (hm : ¬ p ∣ m) (ha : a ^ m = 1) (hb : b ^ m = 1)
    (h : ‖(a : Qb p) - b‖ < 1) : a = b := by
  by_contra ne
  have m0 : m ≠ 0 := fun e => hm (e ▸ dvd_zero p)
  have nb : ‖(b : Qb p)‖ = 1 := by
    have := congrArg (fun u : (Qb p)ˣ => ‖(u : Qb p)‖) hb
    simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) m0).1 this
  have hu : (a * b⁻¹) ^ m = 1 := by rw [mul_pow, inv_pow, ha, hb, inv_one, mul_one]
  have u1 : a * b⁻¹ ≠ 1 := fun e => ne (mul_inv_eq_one.1 e)
  have dv := orderOf_dvd_of_pow_eq_one hu
  have o0 : orderOf (a * b⁻¹) ≠ 0 := fun e => m0 (Nat.eq_zero_of_zero_dvd (e ▸ dv))
  have o1 : orderOf (a * b⁻¹) ≠ 1 := fun e => u1 (orderOf_eq_one_iff.1 e)
  have pr := IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf (a * b⁻¹))
  have k := (ProPGrothendieck.CurveTowers.R.norm_primitiveRoot_sub_one_eq_one pr (fun e => hm (e.trans dv)) (by omega)).2
  have e : (a : Qb p) - b = (((a * b⁻¹ : (Qb p)ˣ) : Qb p) - 1) * b := by
    rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right]
  rw [e, norm_mul, k, nb, one_mul] at h
  exact lt_irrefl _ h

theorem valuationRoot_mid {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F}
    (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) {k : Type} [Field k] [IsAlgClosed k] {ρ : Qb p → k} {Y T : Fn k}
    {d : Derivation k Y.F Y.F} {d' : Derivation k T.F T.F} (ψ : Y.F →ₐ[k] T.F) {L L' : IntermediateField (Qb p) F} {r : F → Y.F} {r' : F → T.F}
    (R : IsResidueFieldOf v D L ρ d r) (R' : IsResidueFieldOf v D L' ρ d' r') (LL : L ≤ L') (cp : ∀ a ∈ L, v a ≤ 1 → ψ (r a) = r' a) (n g : ℕ) (hn : ¬ p ∣ n)
    (se : ∀ (l : ℕ) [Fact l.Prime] r (f : Fin r → Y.F), AbsoluteGrothendieck.ClassGroupPTorsion.Ind l f → (∀ i, DivisorDivisibleBy k l (f i)) → r ≤ g)
    {Γ G : Type} [Group Γ] [CommGroup G] [Fintype G] (cG : Fintype.card G = n ^ g) (af : Γ →* RingAut F)
    (lin : ∀ d c, af d (algebraMap (Qb p) F c) = algebraMap (Qb p) F c) (π : Γ →* G) (sj : Function.Surjective π)
    (mL : ∀ a, a ∈ L ↔ ∀ d, af d a = a) (mL' : ∀ a, a ∈ L' ↔ ∀ d, π d = 1 → af d a = a) (iv : ∀ d, ∀ a ∈ L', v (af d a) = v a)
    (gn : ∀ x : G, x ^ n = 1) (eig : ∀ χ : G →* (Qb p)ˣ, ∃ y ≠ 0, ∀ d, af d y = ((χ (π d) : (Qb p)ˣ) : Qb p) • y)
    (val : ∀ a ∈ L', a ≠ 0 → ∃ c : Qb p, v a = ‖c‖) (dd : ∀ f ∈ L, v f = 1 → (∃ y, y ^ n = f) → DivisorDivisibleBy k n (r f)) : CoveringFullnessCondition ψ n := by
  have hp : p.Prime := Fact.out
  have n0 : n ≠ 0 := fun e => hn (e ▸ dvd_zero p)
  have pm : ¬ p ∣ Fintype.card G := by rw [cG]; exact fun h => hn (hp.dvd_of_dvd_pow h)
  have : NeZero ((Monoid.exponent G : ℕ) : Qb p) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have cJ0 := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G (Qb p)
  have : Finite (G →* (Qb p)ˣ) := Nat.finite_of_card_ne_zero (by rw [cJ0, Nat.card_eq_fintype_card]; exact Fintype.card_ne_zero)
  let _ : Fintype (G →* (Qb p)ˣ) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, cG] at cJ0
  have sm : ∀ d (c : Qb p) z, af d (c • z) = c • af d z := fun d c z => by rw [Algebra.smul_def, map_mul, lin, ← Algebra.smul_def]
  have vs : ∀ (c : Qb p) z, v (c • z) = ‖c‖ * v z := fun c z => by rw [Algebra.smul_def, map_mul, hc]
  have ex : ∀ χ : G →* (Qb p)ˣ, ∃ y, v y = 1 ∧ ∀ d, af d y = ((χ (π d) : (Qb p)ˣ) : Qb p) • y := by
    intro χ
    obtain ⟨y, y0, hy⟩ := eig χ
    obtain ⟨c, hc'⟩ := val y ((mL' y).2 fun d h => by rw [hy, h, map_one, Units.val_one, one_smul]) y0
    have c0 : ‖c‖ ≠ 0 := by rw [← hc']; exact (v.pos y0).ne'
    exact ⟨c⁻¹ • y, by rw [vs, norm_inv, hc', inv_mul_cancel₀ c0], fun d => by rw [sm, hy, smul_comm]⟩
  choose y vy hy using ex
  have yL' : ∀ χ, y χ ∈ L' := fun χ => (mL' _).2 fun d h => by rw [hy, h, map_one, Units.val_one, one_smul]
  have y0 : ∀ χ, y χ ≠ 0 := fun χ e => by have := vy χ; rw [e, map_zero] at this; exact zero_ne_one this
  have ynL : ∀ χ, y χ ^ n ∈ L := fun χ => (mL _).2 fun d => by
    rw [map_pow, hy, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, gn, map_one, Units.val_one, one_smul]
  have pc : ∀ (χ : G →* (Qb p)ˣ) x, χ x ^ Fintype.card G = 1 := fun χ x => by rw [← map_pow, pow_card_eq_one, map_one]
  refine valuationRoot_core hv ψ R R' LL cp n g n0 se cJ0 y
    (fun χ => ⟨yL' χ, vy χ, ynL χ, dd _ (ynL χ) (by rw [map_pow, vy, one_pow]) ⟨_, rfl⟩⟩) ?_ ?_
  · intro i j b bL h
    refine MonoidHom.ext fun x => ?_
    obtain ⟨e, rfl⟩ := sj x
    refine rootsOfUnity_eq_of_norm_sub_lt_one _ _ _ pm (pc i _) (pc j _) ?_
    have zL : y i - b * y j ∈ L' := sub_mem (yL' i) (mul_mem (LL bL) (yL' j))
    have h1 : v (af e (y i - b * y j)) < 1 := by rw [iv e _ zL]; exact h
    have nj : ‖((j (π e) : (Qb p)ˣ) : Qb p)‖ = 1 := by
      have := congrArg (fun u : (Qb p)ˣ => ‖(u : Qb p)‖) (pc j (π e))
      simp only [Units.val_pow_eq_pow_val, norm_pow, Units.val_one, norm_one] at this
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 this
    have h2 : v (((j (π e) : (Qb p)ˣ) : Qb p) • (y i - b * y j)) < 1 := by rw [vs, nj, one_mul]; exact h
    have e1 : af e (y i - b * y j) - ((j (π e) : (Qb p)ˣ) : Qb p) • (y i - b * y j) =
        (((i (π e) : (Qb p)ˣ) : Qb p) - ((j (π e) : (Qb p)ˣ) : Qb p)) • y i := by
      rw [map_sub, map_mul, (mL b).1 bL, hy, hy, smul_sub, sub_smul, mul_smul_comm]
      ring
    have h3 : v ((((i (π e) : (Qb p)ˣ) : Qb p) - ((j (π e) : (Qb p)ˣ) : Qb p)) • y i) < 1 := by
      rw [← e1, sub_eq_add_neg]
      exact (hv _ _).trans_lt (max_lt h1 (by rwa [v.map_neg]))
    rwa [vs, vy, mul_one] at h3
  · intro a aL va
    have vc : v (Fintype.card G : F) = 1 := by
      rw [← map_natCast (algebraMap (Qb p) F), hc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap',
        Padic.norm_natCast_eq_one_iff, hp.coprime_iff_not_dvd]
      exact pm
    obtain ⟨e, e1, e2⟩ := exists_isotypic_decomposition_valuation_le (K := Qb p) (Nat.cast_ne_zero.2 Fintype.card_ne_zero) af lin π sj v hv vc a ((mL' a).1 aL) (fun d => iv d a aL)
    refine ⟨fun χ => e χ / y χ, fun χ => ⟨(mL _).2 fun d => ?_, ?_⟩, ?_⟩
    · rw [map_div₀, (e2 χ).1, hy, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((map_ne_zero _).2 (Units.ne_zero _))]
    · rw [map_div₀, vy, div_one]
      exact (e2 χ).2.trans va
    · rw [e1]
      exact Finset.sum_congr rfl fun χ _ => (div_mul_cancel₀ _ (y0 χ)).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
