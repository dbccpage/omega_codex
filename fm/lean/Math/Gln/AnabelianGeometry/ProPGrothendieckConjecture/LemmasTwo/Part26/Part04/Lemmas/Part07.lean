import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part04.Lemmas.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section23.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section02.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.D
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T.B Polynomial
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open AbsoluteGrothendieck.L0 (Qb)

theorem radicialStep_of_discDivisorsPrincipal (km : Z.TowerLayersStatement) (we : DiscDivisorsPrincipal) : RadicialStep := by
  intro p hp X U O W s hOU hN dk y sm yp hO hu
  have na := X.gd.1
  have vc := X.gd.2.1
  have pp := hp.out
  have pt := dk.1
  have fxU := (km p X U _ rfl).2.2.2.2.2.1
  have y0 : y ≠ 0 := by rintro rfl; simp at hu
  have D0 : X.D s ≠ 0 := sm.2.2.2.1
  have vp : X.v (p : X.T.KK) < 1 := by
    rw [← map_natCast (algebraMap (Qb p) X.T.KK), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have bd : ∀ a ∈ fx (Qb p) X.T.af U, a ≠ 0 → X.v (p * X.D a / a / X.D s) < 1 := fun a ma a0 => by
    rw [map_div₀, map_div₀, map_mul, div_div, div_lt_one (mul_pos (X.v.pos a0) (X.v.pos D0))]
    calc X.v p * X.v (X.D a) ≤ X.v p * (X.v a * X.v (X.D s)) := mul_le_mul_of_nonneg_left (sm.2.2.2.2 a ma).2 (X.v.nonneg _)
      _ < 1 * (X.v a * X.v (X.D s)) := mul_lt_mul_of_pos_right vp (mul_pos (X.v.pos a0) (X.v.pos D0))
      _ = _ := one_mul _
  obtain ⟨g, mg, mz, lz⟩ := we p X U O W s hOU hN dk y y0 p pp.ne_zero yp
  have g0 : g ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_pow pp.ne_zero, zero_sub, Valuation.map_neg, map_one] at lz
    exact lt_irrefl _ lz
  obtain ⟨z, hz⟩ : ∃ z, z = g * y := ⟨_, rfl⟩
  rw [← hz] at mz lz
  have z0 : z ≠ 0 := hz ▸ mul_ne_zero g0 y0
  obtain ⟨S, hS⟩ : ∃ S, S = z ^ p - 1 := ⟨_, rfl⟩
  have ez : z ^ p = 1 + S := by rw [hS]; ring
  have mS : S ∈ W.A := hS ▸ sub_mem mz (one_mem _)
  have lS : W.valuation S < 1 := hS ▸ lz
  have eD : X.D S / X.D s = z ^ p * (p * X.D y / y / X.D s + p * X.D g / g / X.D s) := by
    rw [hS, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, hz, Derivation.leibniz,
      ← pow_sub_one_mul pp.ne_zero (g * y)]
    generalize (g * y) ^ (p - 1) = q
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
  have u1 : W.valuation (z ^ p) = 1 := (W.W.valuation.map_eq_of_sub_lt (by rw [map_one]; exact lz)).trans (map_one _)
  have u2 : W.valuation (X.D S / X.D s) = 1 := by
    rw [eD, map_mul, u1, one_mul, Valuation.map_add_eq_of_lt_left _ (by rw [hu]; exact valuation_lt_one_of_abs_lt_one pt (bd g mg g0)), hu]
  have eW := valuation_eq_parameter_of_deriv_unit vc dk mS lS u2
  have unS : IsParameterAt (fx (Qb p) X.T.af U) W.W S := ⟨dk.mL mS, lS, fun a ma h => (dk.2.1.2.2 a ma h).trans_eq eW.symm⟩
  have dkS := Dk_of_Un vc dk mS eW na D0 unS
  have vD : X.v (X.D S) = X.v (X.D s) := by
    have := a0_v1 pt u2
    rwa [map_div₀, div_eq_one_iff_eq (X.v.ne_zero D0)] at this
  have DS0 : X.D S ≠ 0 := X.v.ne_zero_iff.1 (vD ▸ X.v.ne_zero D0)
  have smS : IsSmoothWithCoordinate X.v X.D (fx (Qb p) X.T.af U) S := by
    have h := (s0_holds p _ X.v X.D _ X.odd na vc s sm).2 S (dk.mL mS)
    exact h.2.2 ((h.2.1 (dk.le mS)).2 vD)
  have azg : ∀ d ∈ U, X.T.af d z = g * X.T.af d y := fun d hd => by rw [hz, map_mul, (fxU g).1 mg d hd]
  have : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨ζ0, h0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have hk : ∀ d ∈ U.toSubgroup, ∃ c : Qb p, c ^ p = 1 ∧ X.T.af d z = c • z := fun d hd => by
    have w1 : (X.T.af d z / z) ^ p = 1 := by
      rw [div_pow, ← map_pow, (fxU _).1 (dk.mL mz) d hd, div_self (pow_ne_zero _ z0)]
    obtain ⟨i, -, hi⟩ := (h0.map_of_injective (algebraMap (Qb p) X.T.KK).injective).eq_pow_of_pow_eq_one w1
    refine ⟨ζ0 ^ i, by rw [← pow_mul, mul_comm, pow_mul, h0.pow_eq_one, one_pow], ?_⟩
    rw [Algebra.smul_def, map_pow, hi, div_mul_cancel₀ _ z0]
  have hk' : ∀ d, d ∈ O.toSubgroup ↔ d ∈ U.toSubgroup ∧ X.T.af d z = z := fun d =>
    ⟨fun h => ⟨hOU h, by rw [azg d (hOU h), ((hO d (hOU h)).1 h), hz]⟩, fun ⟨h, e⟩ => (hO d h).2 (by
      rw [azg d h, hz] at e; exact mul_left_cancel₀ g0 e)⟩
  obtain h | ⟨ζ, σ, hζ, σU, σz, -, eL⟩ := CurveTowers.U.exists_kummer_generator_fx X.T U.toSubgroup O.toSubgroup z0 hk hk'
  · exfalso
    have my : y ∈ fx (Qb p) X.T.af U := (fxU y).2 fun d hd => (hO d hd).1 (show d ∈ O.toSubgroup by rw [h]; exact hd)
    exact absurd (a0_v1 pt hu) (bd y my y0).ne
  have em := (h0_main p _ X.v X.D _ X.odd na vc S (isAlgebraic_adjoin_branchedGaloisCover X.T (CurveTowers.A.P.k0_tr X.T DS0)) DS0).1 W dkS
  obtain ⟨c, A', hc, le, em'⟩ := exists_expansion_adjoin_root_one_add hζ na vc em (fun a m => dkS.le m) ez
  have c0 : c ≠ 0 := fun o => by rw [o, zero_pow pp.ne_zero] at hc; exact zero_ne_one hc
  obtain ⟨t, ht⟩ : ∃ t, t = c • z - 1 := ⟨_, rfl⟩
  rw [← ht] at em'
  have et : (1 + t) ^ p = 1 + S := by rw [ht, add_sub_cancel, _root_.smul_pow, hc, one_smul, ez]
  have Dz0 : X.D z ≠ 0 := fun o => DS0 (by rw [hS, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, o, smul_zero, smul_zero])
  have Dt0 : X.D t ≠ 0 := by
    rw [ht, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.map_smul]
    exact smul_ne_zero c0 Dz0
  obtain ⟨W2, dk2, hA'⟩ := (h0_main p _ X.v X.D _ X.odd na vc t (isAlgebraic_adjoin_branchedGaloisCover X.T (CurveTowers.A.P.k0_tr X.T Dt0)) Dt0).2 A' em'
  have le2 : W.A ≤ W2.A := fun a m => hA' a (le m) (dkS.le m)
  have eA : (fx (Qb p) X.T.af U)⟮c • z⟯ = (fx (Qb p) X.T.af U)⟮z⟯ := by
    have cm : ∀ (K : IntermediateField (fx (Qb p) X.T.af U) X.T.KK) (d : Qb p), algebraMap (Qb p) X.T.KK d ∈ K := fun K d =>
      K.algebraMap_mem (⟨_, (fx (Qb p) X.T.af U).algebraMap_mem d⟩ : fx (Qb p) X.T.af U)
    refine le_antisymm (adjoin_simple_le_iff.2 ?_) (adjoin_simple_le_iff.2 ?_)
    · rw [Algebra.smul_def]; exact mul_mem (cm _ c) (mem_adjoin_simple_self _ z)
    · have : z = algebraMap (Qb p) X.T.KK c⁻¹ * (c • z) := by
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0, map_one, one_mul]
      have hm : algebraMap (Qb p) X.T.KK c⁻¹ * (c • z) ∈ (fx (Qb p) X.T.af U)⟮c • z⟯ := mul_mem (cm _ _) (mem_adjoin_simple_self _ _)
      rwa [← this] at hm
  let σ' : X.T.KK ≃ₐ[fx (Qb p) X.T.af U] X.T.KK := AlgEquiv.ofRingEquiv (f := X.T.af σ) fun a => (fxU a.1).1 a.2 σ σU
  have lin : ∀ (d : Qb p) (a : X.T.KK), X.T.af σ (d • a) = d • X.T.af σ a := fun d a => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, (fxU _).1 ((fx (Qb p) X.T.af U).algebraMap_mem d) σ σU]
  have sp1 : IsRadicialStep X.v X.D (fx (Qb p) X.T.af U) ζ 1 S (c • z) t σ' :=
    ⟨hζ, by rw [norm_one]; exact (norm_sub_one_pos_and_lt_one hζ).2, norm_one.le, smS, by rw [one_pow, one_smul, _root_.smul_pow, hc, one_smul, ez],
      by rw [one_smul, ht]; ring, by
        change X.T.af σ (c • z) = ζ • c • z
        rw [lin, σz, smul_comm]⟩
  have rep := (st_of s0_holds p _ X.v X.D _ X.odd na vc ζ 1 S (c • z) t σ' _ _ sp1 rfl rfl).2.2.2
  rw [eA] at rep
  have int := isIntegral_discRing_of_root_one_add hζ na vc dkS dk2 le2 et fun a m => (rep a m).1
  have hW : ∀ a ∈ W2.A, a ∈ W.W := fun a m => mem_valuationSubring_of_isIntegral_subring W.W dk.2.2.2.1 (int a m)
  have mt : t ∈ W.W := hW t dk2.sA
  have t0 : t ≠ 0 := fun o => Dt0 (by rw [o, map_zero])
  have lt : W.valuation t < 1 := by
    have e1 := add_pow_prime_eq pp (1 : X.T.KK) t
    rw [et, one_pow] at e1
    have e2 : t ^ p = S - p * (t * ∑ k ∈ Finset.Ioo 0 p, 1 ^ (k - 1) * t ^ (p - k - 1) * ((p.choose k / p : ℕ) : X.T.KK)) := by
      linear_combination -e1
    have l1 : W.valuation (p * (t * ∑ k ∈ Finset.Ioo 0 p, 1 ^ (k - 1) * t ^ (p - k - 1) * ((p.choose k / p : ℕ) : X.T.KK))) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((W.W.valuation_le_one_iff _).2 (mul_mem mt (sum_mem fun k _ =>
        mul_mem (mul_mem (pow_mem (one_mem _) _) (pow_mem mt _)) (natCast_mem _ _))))) (valuation_lt_one_of_abs_lt_one pt vp)
    have l2 : W.valuation (t ^ p) < 1 := by
      rw [e2]; exact (Valuation.map_sub _ _ _).trans_lt (max_lt lS l1)
    rwa [map_pow, pow_lt_one_iff pp.ne_zero] at l2
  have ww := mem_iff_mem_of_dk_of_inv_not_mem dk2 hW (fun a _ h => pt.2.1 a h) (inv_not_mem_of_valuation_lt_one _ t0 lt)
  have dk3 := dk_congr_of_eqOn dk2 pt (fun _ _ => rfl) ww
  exact ⟨⟨W.W, W2.A⟩, t, ⟨rfl, le2, fun a m => ⟨1, one_mem _, isIntegral_one, map_one _, by rw [mul_one]; exact int a m⟩⟩, eL ▸ dk3⟩

theorem stated_property_holds : RadicialStep := radicialStep_of_discDivisorsPrincipal Z.towerLayersStatement_holds discDivisorsPrincipal_holds

end ProPGrothendieck.MotivicMarkedExtensions.T1.D
