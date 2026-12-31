import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Section02.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Multiplicative ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.V
open AbsoluteGrothendieck.L0 (Qb)
theorem curveOrLayerAlternative_at_weierstrass_point : G.ForAllValuedTowersWithCoordinate fun p _ _ T v D x => ∀ W s, IsTowerFrame T v D x ⊤ → (∀ d a, D (T.af d a) = T.af d (D a)) → CurveTowers.T.L.IsDiscParameter₂ v D (fx _ T.af ⊤) W s → IsCanonicalMapRamifiedAt v D (fx _ T.af ⊤) W.W s →
    ∃ y, y ^ p ∈ fx (Qb p) T.af ⊤ ∧ W.valuation (lg T ((D s)⁻¹ • D) y) = 1 ∧ CurveOrLayerAlternative T v ((D s)⁻¹ • D) W y := by
  intro p hp Y T v D x fu na vc xm dx W s oy dc' dk we
  have dc := fun d (_ : True) => dc' d
  obtain ⟨iv, lay, -⟩ := fr_head p Y T v D x fu na vc xm dx oy
  obtain ⟨X, A, r, ρ, h⟩ := S.p0_ex (Y := Y) ⟨fu, na, vc, xm, dx, iv, fun O o => (lay O o).1⟩
  have ok := standing_conditions_hold h y_A1 y_A5 y_D1
  have pa := fun w o => ((p1_holds p X ⊤ hp.1 ok).1 w o).1
  have M2 := fun U {m} => p0_M2 h discs_statement_holds y_A1 y_D1 logarithmicFormsLemma_holds pa U (lay (U.comap ρ h.c) (p0_in h _)).2 (m := m)
  obtain ⟨w, pw, e⟩ := p0_dn h dk.1
  obtain ⟨-, v1, v2⟩ := CurveTowers.W.Sm_disc_coordinate Y.odd na vc oy.1.1 dk
  rw [dx, map_one] at v1
  lift s to A using p0_A h (O := ⊤) (Set.subset_univ _) dk.2.1.1 v2.le
  have nz : ∀ {b : A}, v b = 1 → r b ≠ 0 := fun o z => ((h.ker _).1 z).ne o
  have q : ∀ (a b : A) {y : T.KK} {z : X.E}, v b = 1 → y = a / b → z = r a / r b → (y ∈ W.W ↔ z ∈ w) ∧ (W.valuation y < 1 ↔ w.valuation z < 1) ∧ (w.valuation z = 1 → W.valuation y = 1) := by
    rintro a b _ _ o rfl rfl
    obtain ⟨c, c1, c2⟩ := p0_div h a (nz o)
    rw [← c1, ← c2]
    exact ⟨e c, p0_lt h dk.1 e c, fun u => ((W.W.valuation_le_one_iff _).2 ((e c).2 ((w.valuation_le_one_iff _).1 u.le))).eq_of_not_lt fun l => u.not_lt ((p0_lt h dk.1 e c).1 l)⟩
  obtain ⟨δ, d1, d2⟩ : ∃ δ : A → A, (∀ a, (δ a).1 = D a) ∧ ∀ a, r (δ a) = X.d (r a) := ⟨fun a => ⟨_, derivation_apply_mem_subring h a⟩, fun _ => rfl, fun a => (h.der a _ rfl).symm⟩
  have ps : X.IsParameterAtPlace w (r s) := ⟨pw, reduction_fixed_of_mem_fixedField h (U := ⊤) dk.2.1.1, (p0_lt h dk.1 e s).1 dk.2.1.2.1, fun a l => by
    obtain ⟨z, hz⟩ := pa w pw
    obtain ⟨z, z1, rfl⟩ := p0_K h ⊤ hz.2.1
    have := (w.valuation_le_one_iff _).2 ((q z s v2 rfl rfl).1.1 ((W.W.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (dk.2.1.2.2 _ z1 ((p0_lt h dk.1 e z).2 hz.2.2.1)) zero_le)))
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (nz v2)))] at this
    exact (hz.2.2.2 a l).trans this⟩
  obtain ⟨χ, σ, m, mM, lc, c1, H⟩ := formsAtWeierstrassPoint_holds p X ⊤ hp.1 ok w _ Y.odd ps fun m m' f f' g => by
    obtain ⟨m, u, rfl⟩ := p0_K h ⊤ f
    obtain ⟨m', u', rfl⟩ := p0_K h ⊤ f'
    exact (q (m * δ m' - m' * δ m) (δ s ^ 3) (by simp [d1, v1]) (by simp [d1]) (by simp [d2, CurveTowers.W.X.wr])).2.1.1 (we _ _ (rg_fx_comap_of_forall_rg h discs_statement_holds pa ⊤ m u fun w => (g w).1) (rg_fx_comap_of_forall_rg h discs_statement_holds pa ⊤ m' u' fun w => (g w).2))
  obtain ⟨η1, -, η4⟩ := H _ rfl
  obtain ⟨σ, rfl⟩ := h.s σ
  let U : OpenSubgroup X.F := ⟨χ.ker, lc {1}⟩
  let V : OpenSubgroup Y.Q := U.comap ρ h.c
  obtain ⟨a, y, ym, ay, rfl⟩ := M2 U mM
  have y0 : y ≠ 0 := fun o => by simp [show a = 0 from Subtype.ext (by simp [ay, o])] at η1
  have sq : ∀ (d : Y.Q) (j : ZMod p), (σ ^ (j + toAdd (χ (ρ d))).val)⁻¹ * d * σ ^ j.val ∈ (χ.comp ρ).ker := fun d j => toAdd.injective (by simp [c1, -ZMod.natCast_val, ZMod.natCast_zmod_val])
  obtain ⟨z, hz⟩ : ∃ z, z = ∏ j : ZMod p, T.af (σ ^ j.val) y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := hz ▸ Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 y0
  have zm : z ^ p ∈ fx (Qb p) T.af ⊤ := (tower_mem_fixedField_iff T _ _).2 fun d _ => by
    simp only [hz, ← Finset.prod_pow, ← map_pow, map_prod]
    exact Fintype.prod_equiv (Equiv.addRight (toAdd (χ (ρ d)))) _ _ fun j => Eq.trans (by simp only [← RingAut.mul_apply, ← map_mul]; congr 2; simp [mul_assoc]) (congrArg (T.af (σ ^ (j + toAdd (χ (ρ d))).val)) ((tower_mem_fixedField_iff T _ _).1 ym _ (sq d j)))
  obtain ⟨η, e1, e2⟩ : ∃ η : A, η.1 = p * D z / z ∧ r η = ∑ j : ZMod p, ρ σ ^ j.val • r a := ⟨∑ j : ZMod p, ⟨_, h.act (σ ^ j.val) a a.2⟩, by
    have : ∀ S : Finset (ZMod p), ∑ j ∈ S, T.af (σ ^ j.val) a = p * (D (∏ j ∈ S, T.af (σ ^ j.val) y) / ∏ j ∈ S, T.af (σ ^ j.val) y) := fun S => S.induction_on (by simp) fun j S n i => by
      rw [Finset.sum_insert n, Finset.prod_insert n, derivation_mul_div_mul_eq_add D ((map_ne_zero _).2 y0) (Finset.prod_ne_zero_iff.2 fun _ _ => (map_ne_zero _).2 y0), mul_add, i, ay, map_div₀, map_mul, map_natCast, dc _ trivial, mul_div_assoc]
    rw [hz, mul_div_assoc, ← this]; exact AddSubmonoidClass.coe_finsetSum .., (map_sum ..).trans (Finset.sum_congr rfl fun j _ => (h.eqv _ a _ rfl).trans (by rw [map_pow]))⟩
  rw [← e2] at η1 η4
  have vη : v η = 1 := p0_one h fun o => by simp [o] at η1
  have lf : ∀ (O : OpenSubgroup Y.Q), AuxiliaryGroupSubset T v ⊆ O → ∀ y : T.KK, y ^ p ∈ fx (Qb p) T.af O → p * D y / y ∈ fx (Qb p) T.af O ∧ v (p * D y / y) ≤ 1 := fun O o y m => (eq_or_ne y 0).elim (fun z => by simp [z]) fun z => by
    have := (lay O o).1.1.1.2.2.2.2 _ m
    rw [mul_div_assoc, ← g2_dp D z]
    exact ⟨div_mem this.1 m, by rw [map_div₀]; exact div_le_one_of_le₀ (by simpa [dx] using this.2) (v.nonneg _)⟩
  have D0 : D s ≠ 0 := v.pos_iff.1 (v1 ▸ one_pos)
  have ls : ∀ u, lg T ((D s)⁻¹ • D) u = p * D u / u / D s := fun u => by rw [lg, Derivation.smul_apply, smul_eq_mul]; ring
  have cj : ∀ (g : Y.Q), ∀ u ∈ fx (Qb p) T.af V, T.af g u ∈ fx (Qb p) T.af V := fun g u m => (tower_mem_fixedField_iff T _ _).2 fun d o => Eq.trans (by simp only [← RingAut.mul_apply, ← map_mul]; congr 2; group)
    (congrArg (T.af g) ((tower_mem_fixedField_iff T _ _).1 m _ ((χ.comp ρ).normal_ker.conj_mem' d o g)))
  refine ⟨z, zm, by rw [ls, ← e1]; exact (q η (δ s) (d1 s ▸ v1) (by rw [d1]) (by rw [d2])).2.2 η1, .inr ⟨V, σ, _, (Subgroup.index_ker (χ.comp ρ)).trans ?_, fun o => one_ne_zero (α := ZMod p) (congrArg toAdd (c1.symm.trans o)), p0_in h _, rfl, ?_, ?_⟩⟩
  · rw [MonoidHom.range_eq_top.2 fun j => ⟨σ ^ j.toAdd.val, toAdd.injective (by simp [c1, -ZMod.natCast_val, ZMod.natCast_zmod_val])⟩, Subgroup.card_top]; exact Nat.card_zmod p
  · have n0 : ∀ j, T.af j y ≠ 0 := fun _ => (map_ne_zero _).2 y0
    refine ⟨∏ j : ZMod p, T.af (σ ^ j.val) y ^ (-j).val, Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (n0 _), by
      rw [← Finset.prod_pow]; exact prod_mem fun j _ => by rw [pow_right_comm, ← map_pow]; exact pow_mem (cj _ _ ym) _, ?_⟩
    rw [hz, ← Finset.prod_mul_distrib, map_prod, ← Equiv.prod_comp (Equiv.addRight (1 : ZMod p)) fun j => T.af (σ ^ j.val) y ^ (-j).val * T.af (σ ^ j.val) y, ← Finset.prod_div_distrib]
    refine prod_mem fun j _ => ?_
    have c := sq σ j
    rw [c1, toAdd_ofAdd] at c
    obtain ⟨ζ, z1⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
    obtain ⟨i, -, e⟩ := (z1.map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af _ y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 ym _ c, div_self (pow_ne_zero _ y0)])
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((-j).val - ((-(j + 1)).val + 1 : ℕ)) p).1 (by simp [-ZMod.natCast_val, ZMod.natCast_zmod_val])
    convert cj (σ ^ (j + 1).val) _ (mul_mem (pow_mem (pow_mem ((fx (Qb p) T.af V).algebraMap_mem ζ) i) (-j).val) (zpow_mem ym k)) using 1
    rw [e, ← zpow_natCast y p, ← zpow_mul, ← hk, zpow_sub₀ y0, zpow_natCast, zpow_natCast, div_pow, div_mul_div_cancel₀ (pow_ne_zero _ y0), map_div₀, pow_succ, map_mul (T.af (σ ^ _)), map_pow (T.af σ), map_pow (T.af (σ ^ _)), map_pow (T.af (σ ^ _)), ← RingAut.mul_apply, ← RingAut.mul_apply (T.af (σ ^ (j + 1).val)) (T.af _), ← map_mul T.af, ← map_mul T.af,
      mul_assoc, mul_inv_cancel_left]; rfl
  rintro u ⟨u0, um, uσ⟩
  obtain ⟨m2, m3⟩ := lf V (p0_in h _) u um
  obtain ⟨b, eb⟩ : ∃ b : A, b.1 = p * D u / u := ⟨⟨_, p0_A h (p0_in h _) m2 m3⟩, rfl⟩
  obtain ⟨c, c1, c2⟩ := p0_div h b (nz vη)
  have t := η4 _ (p0_M1 h y_A1 U (b + b) (u * u) (mul_pow u u p ▸ mul_mem um um) (by rw [Subring.coe_add, eb, mul_div_assoc, mul_div_assoc, derivation_mul_div_mul_eq_add D u0 u0, mul_add])) (.inl (by
    have s0 := div_ne_zero ((map_ne_zero (T.af σ)).2 u0) (mul_ne_zero u0 z0)
    have l := ((lay V (p0_in h _)).1.1.1.2.2.2.2 _ uσ).2
    rw [dx, map_one, mul_one, ← div_le_one (v.pos s0), ← map_div₀] at l
    have e3 := derivation_mul_div_mul_eq_add D s0 (mul_ne_zero u0 z0)
    rw [div_mul_cancel₀ _ (mul_ne_zero u0 z0), derivation_mul_div_mul_eq_add D u0 z0] at e3
    have : ρ σ • r b = r (b + η) := by
      rw [← h.eqv σ _ ⟨_, h.act σ _ b.2⟩ rfl, p0_eq h]
      convert abv_mul_lt_of_lt_of_le_one (show v p < 1 by rw [s0_nat vc]; exact Padic.norm_p_lt_one) l using 2
      change T.af σ b - (b + η) = _
      rw [eb, e1, map_div₀, map_mul, map_natCast, ← dc' σ, mul_div_assoc, e3]; ring
    rw [map_add, smul_add, this, map_add]; ring))
  rw [FormRatioIsCoordinate, ls, ls, div_div_div_cancel_right₀ D0, ← eb, ← e1, ← c1, Derivation.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  refine (q (δ c) (δ s) (d1 s ▸ v1) (by rw [d1, d1]) rfl).2.2 ?_
  rw [map_add, add_div, ← c2, map_add, add_div, ← two_mul, map_mul, ← map_ofNat (algebraMap X.k X.E) 2, CurveTowers.W.valuation_algebraMap_eq_one_of_constants_mem w (fun c => pw.2 _ (isAlgebraic_algebraMap c)) (c := 2) fun o => Y.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff X.k p 2).1 o)), one_mul] at t
  rwa [d2, d2]
end ProPGrothendieck.CurveTowers.X
