import Gln.AbelianVarieties.UniformBounds.Part01
import Gln.ZilberPink.SiegelEffective.EffectiveStatements.ComplexityDescent

set_option autoImplicit false
noncomputable section
namespace AndrePinkZannierTheory.P
open SiegelZilberPink Matrix IntermediateField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem Cx0.fld (L : IntermediateField (⊥ : Subfield ℂ) ℂ) : ∃ k : IntermediateField ℚ ℂ, (∀ a ∈ L, a ∈ k) ∧ Module.finrank ℚ k = Module.finrank (⊥ : Subfield ℂ) L := by
  have e : (⊥ : IntermediateField ℚ ℂ).toSubfield = ⊥ := le_bot_iff.1 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact SubfieldClass.ratCast_mem _ q
  refine ⟨L.toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q, fun _ h => h, ?_⟩
  rw [← IntermediateField.relfinrank_bot_left]
  change Subfield.relfinrank (⊥ : IntermediateField ℚ ℂ).toSubfield L.toSubfield = _
  rw [e, Subfield.relfinrank_eq_finrank_of_le bot_le]
  rfl

theorem Cx0.root {m : ℕ} (h : 0 < m) {z : ℂ} (hz : z ^ m = 1) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ m := by
  have a : (Polynomial.X ^ m - Polynomial.C 1 : Polynomial ℚ).Monic := Polynomial.monic_X_pow_sub_C _ h.ne'
  have b : Polynomial.aeval z (Polynomial.X ^ m - Polynomial.C 1 : Polynomial ℚ) = 0 := by simp [hz]
  have i : IsIntegral ℚ z := ⟨_, a, b⟩
  refine ⟨adjoin.finiteDimensional i, ?_⟩
  rw [adjoin.finrank i]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z b) a.ne_zero).trans_eq Polynomial.natDegree_X_pow_sub_C

theorem cx0 (auxiliaryClaim : AbelianUniformBounds.ComplexityDegreeBound₂) (mumfordTateSpan : AbelianUniformBounds.MumfordTateSmallSpan) (num : AbelianUniformBounds.NumericalBounds₂) (g6 : SiegelZilberPink.MumfordTateComplexityBound.G6n) (t0 : SiegelZilberPink.T0) (l2 : SiegelZilberPink.L2) (l4 : SiegelZilberPink.L4) (l11 : SiegelZilberPink.SpecialDomainsAdmissible) (l12 : SiegelZilberPink.LieTransportOfStructure) : AndrePinkZannierTheory.CX0 := by
  intro g M R n lv sc MR x hx ⟨L, fL, dL, hL⟩
  obtain ⟨⟨M0, -, c, c', η, -, -, -, -, -, bs⟩, gal⟩ := lv
  have bg := sc.1
  have g4 := (sc.2 g le_rfl).2.2
  obtain ⟨k₀, m₀, d₀⟩ := Cx0.fld L
  have f₀ : FiniteDimensional ℚ k₀ := FiniteDimensional.of_finrank_pos (by rw [d₀]; exact Module.finrank_pos)
  obtain ⟨f₁, d₁⟩ := Cx0.root (m := 2 * M ^ 2) (by positivity) (z := zt M) (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
    rw [zt, ex, ← Complex.exp_nat_mul]
    refine Eq.trans (congrArg Complex.exp ?_) Complex.exp_two_pi_mul_I
    push_cast
    field_simp)
  have ov : AbelianUniformBounds.Over (ℚ⟮zt M⟯ ⊔ k₀) x := ⟨hx, fun σ hσ => by
    obtain ⟨p, u, mk, -, hp, s, s0, hs⟩ := (t0 g M M0 gal).1 σ (hσ _ (le_sup_left (b := k₀) (mem_adjoin_simple_self _ _))) x hx
    obtain ⟨T, hT, n0⟩ := bs.chi x hx
    obtain ⟨c₀, hc⟩ : T.Nonempty := Finset.card_pos.1 (by rw [bs.card T hT]; positivity)
    have a0 : thetaNull₂ M x c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 n0 c₀ hc
    have a1 : σ (thetaNull₂ M x c₀) ≠ 0 := fun h => a0 (σ.injective (h.trans (map_zero σ).symm))
    obtain ⟨γ, -, hγ⟩ := bs.sep p hp x hx ⟨thetaNull₂ M x c₀ / (s * σ (thetaNull₂ M x c₀)), div_ne_zero a0 (mul_ne_zero s0 a1), funext fun i => by
      have r : σ (thetaNull₂ M x i / thetaNull₂ M x c₀) = thetaNull₂ M x i / thetaNull₂ M x c₀ := hσ _ (le_sup_right (a := ℚ⟮zt M⟯) (m₀ _ (hL c₀ i)))
      rw [map_div₀, div_eq_iff a1] at r
      rw [hs]
      change _ = _ * (s * σ (thetaNull₂ M x i))
      rw [r]
      field_simp⟩
    exact ⟨p, u, γ, mk, hγ.symm⟩⟩
  obtain ⟨γ, 𝔥, rd, ad, sm⟩ := auxiliaryClaim g R _ x sc inferInstance ov
  have b1 : Module.finrank ℚ (ℚ⟮zt M⟯ ⊔ k₀ : IntermediateField ℚ ℂ) ≤ AbelianUniformBounds.pw 1 R n := by
    refine (finrank_sup_le _ _).trans ((Nat.mul_le_mul (d₁.trans ?_) (d₀.le.trans dL)).trans ((num.2.1 0 R n bg).2.2 M MR).1)
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, sq]
    exact Nat.lt_two_pow_self.le
  obtain ⟨X, s2, b2⟩ : ∃ X : ℕ, MumfordTateComplexity.Small (SiegelZilberPink.MumfordTateComplexityBound.st (SiegelZilberPink.mt (act γ.1 x))) X ∧ X ≤ AbelianUniformBounds.pw 18 R n := ⟨_, mumfordTateSpan g R _ _ 𝔥 bg g4 ad sm,
    num.1 9 17 18 R _ n bg (by norm_num) (by norm_num) (num.1 16 1 17 R _ n bg (by norm_num) (by norm_num) b1)⟩
  have R1 : 1 ≤ R := le_trans (by norm_num) (show 65536 ≤ R from bg)
  obtain ⟨κ, hκ, h6⟩ := g6 g 1 one_pos R bg (by omega) (by rw [inv_one]; exact_mod_cast R1)
  obtain ⟨N, dn, hN⟩ := (h6 _ _ ((l11 g _).2.1 _ ((l4 g).2.2.2.2 _ rd.1).1).1).2 _ (Nat.cast_nonneg _) s2
  refine ⟨N, ?_, ?_⟩
  · have b3 : N ≤ (X + 2) ^ κ := by exact_mod_cast hN
    have b4 : (X + 2) ^ κ ≤ (X + 2) ^ SiegelEffective.E 13 R := Nat.pow_le_pow_right (by omega) hκ
    exact (b3.trans b4).trans (num.1 13 18 30 R X n bg (by norm_num) (by norm_num) b2)
  · obtain ⟨e1, e2, e3, e4⟩ := l2 g
    obtain ⟨-, j1, j2⟩ := l12 g _ (e2 γ⁻¹).1
    have q : toQ (γ⁻¹).1 * toQ γ.1 = 1 := by
      have : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
      have a := congrArg (Int.castRingHom ℚ).mapMatrix this
      rwa [map_mul, map_one] at a
    have := (j2 _ _ (j1 _ rd.1).1).2.1 γ⁻¹ rfl N dn
    rwa [e1, ← ((e4 _ (e2 γ).1).2 x hx).2.2 _ (e2 γ⁻¹).1, q, (e3 x).1] at this

end AndrePinkZannierTheory.P
