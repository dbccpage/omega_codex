import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40

noncomputable section
namespace ProPGrothendieck.CurveTowers.V
open Multiplicative ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.S ProPGrothendieck.CurveTowers.T.B PadicInt Filter
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem auxiliary_reduction_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) : TwoTowersLemma := by
  intro p hp Y T v D x _ na vc xm dx ζ A₁ B₁ t hζ sf fu gd od rt kt W s dk _ we
  let Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨Y.Q, Y.g, A₁, B₁, Y.odd, Y.pro, sf⟩
  obtain ⟨iv, lay, -⟩ := fr_head p Y' T v D x fu na vc xm dx ⟨gd, od⟩
  obtain ⟨X, A, r, ρ, h⟩ := S.p0_ex (Y := Y') ⟨fu, na, vc, xm, dx, iv, fun O o => (lay O o).1⟩
  have ok := standing_conditions_hold h y_A1 y_A5 y_D1
  have pa := fun w o => ((p1_holds p X ⊤ hp.1 ok).1 w o).1
  have M2 := fun U {m} => p0_M2 h discs_statement_holds y_A1 y_D1 logarithmicFormsLemma_holds pa U (lay (U.comap ρ h.c) (p0_in h _)).2 (m := m)
  obtain ⟨w, pw, e⟩ := p0_dn h dk.1
  obtain ⟨-, v1, v2⟩ := CurveTowers.W.Sm_disc_coordinate Y.odd na vc gd.1 dk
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
  obtain ⟨η1, ⟨η', η2, η3⟩, η4⟩ := H _ rfl
  have ρt : ∀ d, ρ (t d) = ρ d := fun d => inv_mul_eq_one.1 (by rw [← map_inv, ← map_mul]; exact h.k.ge (kt.le (show t _ = 1 by simp [rt.2.1])))
  obtain ⟨σ, rfl, tσ⟩ : ∃ d, ρ d = σ ∧ t d = d := (h.s σ).elim fun d o => ⟨t d, (ρt d).trans o, rt.2.1 d⟩
  let U : OpenSubgroup X.F := ⟨χ.ker, lc {1}⟩
  let V : OpenSubgroup Y.Q := U.comap ρ h.c
  obtain ⟨a, y, ym, ay, rfl⟩ := M2 U mM
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hζ 1).1
  have y0 : y ≠ 0 := fun o => by simp [show a = 0 from Subtype.ext (by simp [ay, o])] at η1
  have dc := (lu p Y T v D ζ ⊤ x na vc hζ gd.1).2.1
  let ψ := AddChar.zmodChar p z1.pow_eq_one
  have ij : ∀ {y : T.KK} (a b : ZMod p), y ≠ 0 → ψ a • y = ψ b • y → a = b := fun a b y0 e => ZMod.val_injective _ (z1.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (smul_left_injective _ y0 e))
  have km : ∀ r : ℤ_[p], ζ 1 ^ r.appr 1 = ψ (toZMod r) := fun r => by
    rw [← AddChar.zmodChar_apply' z1.pow_eq_one, ← map_natCast (toZMod (p := p)), sub_eq_zero.1 ((map_sub toZMod r (r.appr 1)).symm.trans ((FreeQuotientUniqueCurveFinGen.a2_z _).2 (by simpa using Ideal.mem_span_singleton.1 (appr_spec 1 r))))]
  have cj : ∀ (g d : Y.Q) y, T.af d (T.af g y) = T.af g (T.af (g⁻¹ * d * g) y) := fun g d y => by simp only [← RingAut.mul_apply, ← map_mul]; congr 2; group
  obtain ⟨β, hβ⟩ : ∃ β : (χ.comp ρ).ker →* Multiplicative (ZMod p), ∀ d, T.af d.1 y = ψ (toAdd (β d)) • y := by
    choose i _ hi using fun d : (χ.comp ρ).ker => (z1.map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af d y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 ym d d.2, div_self (pow_ne_zero _ y0)])
    replace hi : ∀ d, T.af d.1 y = ψ (i d) • y := fun d => by rw [AddChar.zmodChar_apply', Algebra.smul_def, map_pow, hi, div_mul_cancel₀ _ y0]
    exact ⟨.mk' (fun d => ofAdd (i d : ZMod p)) fun a b => ij _ (i a + i b) y0 (by rw [AddChar.map_add_eq_mul, mul_comm, mul_smul, ← hi, ← fieldAction_smul, ← hi]; exact (hi _).symm.trans (by rw [Subgroup.coe_mul, map_mul]; rfl)), hi⟩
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
  rw [← e2] at η1 η3 η4
  have vη : v η = 1 := p0_one h fun o => by simp [o] at η1
  obtain ⟨τ, T₀, ⟨l, l1, l2⟩, tτ, ld, t1, t2, tw⟩ := characterKernel_c1 (Y := Y') discs_statement_holds y_A1 fu na vc xm dx iv hζ z1 ⟨gd, od⟩ rt kt (e1 ▸ vη) zm
  rw [← e1] at ld
  have cτ : Continuous τ := ld.1.comp (continuous_id.subtype_mk fun _ => trivial)
  have lg : ∀ (O : OpenSubgroup Y.Q), AuxiliaryGroupSubset (Y := Y') T v ⊆ O → ∀ y : T.KK, y ^ p ∈ fx (Qb p) T.af O → p * D y / y ∈ fx (Qb p) T.af O ∧ v (p * D y / y) ≤ 1 := fun O o y m => (eq_or_ne y 0).elim (fun z => by simp [z]) fun z => by
    have := (lay O o).1.1.1.2.2.2.2 _ m
    rw [mul_div_assoc, ← g2_dp D z]
    exact ⟨div_mem this.1 m, by rw [map_div₀]; exact div_le_one_of_le₀ (by simpa [dx] using this.2) (v.nonneg _)⟩
  have fin : ∀ (i : ℕ) (b : A), r b / X.d (r s) ∈ w → w.valuation (X.d (r b / r η) / (r s ^ i * X.d (r s))) = 1 → b.1 / η ∈ W.W ∧ W.valuation (D (b / η) / (s ^ i * D s)) = 1 := fun i b o u => by
    obtain ⟨c, c1, c2⟩ := p0_div h b (nz vη)
    refine ⟨(q b η vη rfl rfl).1.2 ?_, (q (δ c) (s ^ i * δ s) (by simp [d1, v1, v2]) (by simp [d1, c1]) (by simp [d2, c2])).2.2 u⟩
    rw [← div_div_div_cancel_right₀ (d2 s ▸ nz (d1 s ▸ v1)), ← w.valuation_le_one_iff, map_div₀, η1, div_one]; exact (w.valuation_le_one_iff _).2 o
  refine ⟨wholeGroupClassDatum τ cτ, η, ⟨rfl, rfl, e1 ▸ (lg ⊤ (Set.subset_univ _) z zm).1, ld, (q η (δ s) (d1 s ▸ v1) (by rw [d1]) (by rw [d2])).2.2 η1⟩, ⟨le_top, ld.1, fun d o => tτ o⟩, ⟨Set.subset_univ _, ?_⟩, V, p0_in h _, ?_⟩
  · obtain ⟨b, y', m', by', rfl⟩ := M2 ⊤ η2
    obtain ⟨f, f0, f1⟩ := tw y' (by' ▸ p0_one h (a := b) fun o => by simp [o] at η3) m'
    have i0 : (⊤ : Subgroup Y.Q) ≤ C.CyclicTowerLevel (Y := Y') τ 0 := fun d _ => Ideal.mem_span_singleton.2 (by simp)
    have lk : ∀ {k d}, d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ cτ).τ k → d ∈ C.CyclicTowerLevel (Y := Y') τ k := fun o => Ideal.mem_span_singleton.2 ((mem_Lk_wholeGroupClassDatum_iff_pow_dvd τ cτ _ _).1 o)
    have gl := fun k => (k1_gl (Y := Y) (K := ⊥) (O := CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ cτ).τ k) (f := fun d => toAdd (f k d)) 1 (f1 k).1 (fun _ => lk) (fun a b _ => map_mul (f k) a b) fun d o => by
      obtain rfl : d = 1 := o; exact ⟨one_mem _, one_mem _, (f k).map_one⟩).2.1
    have bc := fun k (g : Y.Q) {d} => conj_mem_characterLevelSubgroup (wholeGroupClassDatum τ cτ).τ k (d := d) (u := g) trivial
    refine ⟨(f 0).comp (Subgroup.inclusion i0), b, by' ▸ (lg ⊤ (Set.subset_univ _) y' m').1, by' ▸ ⟨f0.1.comp (continuous_subtype_val.subtype_mk _), f0.2.mono fun j o y k => o y ⟨k.1, fun d => k.2 ⟨d, trivial⟩⟩⟩, ?_⟩
    refine and_assoc.1 ⟨fin 1 b (η2.2 w _ ps) (by rwa [pow_one]), fun d o _ => ⟨_, fun k x => _ - _, layer_condition_congr (l := wholeGroupClassDatum τ cτ) (d := ⟨T₀, trivial⟩) (fun k => ⟨characterKernel_gl ((gl k).1.mono Set.inter_subset_left) fun x u y u' => (gl k).2 x u.1 y u'.1,
      characterKernel_gl (((gl k).1.comp (f := fun d => T₀⁻¹ * d * T₀) (by fun_prop) fun _ => bc k T₀).sub (gl k).1) fun x u y u' => ?_, fun x _ => ⟨fun _ => (dvd_zero _).trans (sub_self _).symm.dvd, fun u => ?_⟩⟩) trivial trivial (o.trans t2.symm),
      fun c => ((k1_x _ (Subgroup.inclusion i0 c)).trans (one_mul _)).symm⟩⟩
    · simp only [Function.comp]
      rw [show T₀⁻¹ * (x * y) * T₀ = T₀⁻¹ * x * T₀ * (T₀⁻¹ * y * T₀) by group, (gl k).2 _ (bc k T₀ u) _ (bc k T₀ u'), (gl k).2 x u y u']; ring
    have u' : x ∈ C.CyclicTowerLevel (Y := Y') τ k := Ideal.mem_span_singleton.2 ((pow_dvd_pow _ k.le_succ).trans ((mem_Lk_wholeGroupClassDatum_iff_pow_dvd τ cτ _ _).1 u))
    rw [Finset.sum_range]
    exact ((k1_x _ (⟨x, u'⟩ : C.CyclicTowerLevel (Y := Y') τ k)).trans (one_mul _)).trans ((congrArg toAdd ((f1 k).2 ⟨x, u'⟩ (fun i => ⟨_, lk (bc _ (T₀ ^ (i.1 * p ^ k)) u)⟩) fun _ => rfl)).trans ((toAdd_prod ..).trans
      (Finset.sum_congr rfl fun i _ => ((k1_x _ (⟨_, lk (bc _ _ u)⟩ : C.CyclicTowerLevel (Y := Y') τ (k + 1))).trans (one_mul _)).symm)))
  let G : ZMod p → (χ.comp ρ).ker →* Multiplicative (ZMod p) := fun j => β.comp (MulAut.conjNormal (σ ^ j.val)⁻¹).toMonoidHom
  have G1 : ∀ j x, G j (MulAut.conjNormal σ⁻¹ x) = G (j + 1) x := fun j x => by
    have c := sq σ j
    rw [c1, toAdd_ofAdd] at c
    exact (congrArg β (show _ = (⟨_, c⟩ : (χ.comp ρ).ker)⁻¹ * MulAut.conjNormal (σ ^ (j + 1).val)⁻¹ x * ⟨_, c⟩ from Subtype.ext (show (σ ^ j.val)⁻¹ * (σ⁻¹ * x.1 * σ⁻¹⁻¹) * (σ ^ j.val)⁻¹⁻¹ = ((σ ^ (j + 1).val)⁻¹ * σ * σ ^ j.val)⁻¹ * ((σ ^ (j + 1).val)⁻¹ * x.1 * (σ ^ (j + 1).val)⁻¹⁻¹) * ((σ ^ (j + 1).val)⁻¹ * σ * σ ^ j.val) by group))).trans (by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]; rfl)
  have G2 : ∀ x : (χ.comp ρ).ker, toZMod (l x) = ∑ j, toAdd (G j x) := fun x => ij _ _ z0 ((l1 x).symm.trans (by
    rw [hz, map_prod, show ψ (∑ j, toAdd (G j x)) = ∏ j, ψ (toAdd (G j x)) from map_prod ψ.toMonoidHom (G · x) _, ← Finset.prod_smul]
    exact Finset.prod_congr rfl fun j _ => (cj _ _ _).trans ((congrArg _ ((congrArg (T.af · y) (show _ = (σ ^ j.val)⁻¹ * x.1 * (σ ^ j.val)⁻¹⁻¹ by rw [inv_inv])).trans (hβ (MulAut.conjNormal (σ ^ j.val)⁻¹ x)))).trans (fieldAction_smul ..))))
  obtain ⟨b, hb⟩ : ∃ b : (χ.comp ρ).ker →* Multiplicative (ZMod p), ∀ x, toAdd (b (MulAut.conjNormal σ⁻¹ x)) = toAdd (b x) + toZMod (l x) := ⟨∏ j, G j ^ (-j).val, fun x => by
    simp only [MonoidHom.finsetProd_apply, MonoidHom.pow_apply, toAdd_prod, toAdd_pow, G1, G2, nsmul_eq_mul, ZMod.natCast_zmod_val, ← Finset.sum_add_distrib]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => by simp only [Equiv.coe_addRight]; ring⟩
  let t' : (χ.comp ρ).ker →* (χ.comp ρ).ker := (t.comp (Subgroup.subtype _)).codRestrict _ fun d => (congrArg χ (ρt d)).trans d.2
  have T1 : T₀ ∈ V := p0_in h _ t1
  obtain ⟨f, g, nc, fσ⟩ := exists_Nc_wholeGroupClassDatum_dvd_conj_sub sf cτ (χ := χ.comp ρ) (lc.comp_continuous h.c) c1 (tτ ⟨σ, tσ⟩) t2 T1 (b / b.comp t') fun x => toAdd.injective (by
    have := hb (t' x)
    rw [show MulAut.conjNormal σ⁻¹ (t' x) = t' (MulAut.conjNormal σ⁻¹ x) from Subtype.ext (show σ⁻¹ * t x * σ⁻¹⁻¹ = t (σ⁻¹ * x * σ⁻¹⁻¹) by simp [tσ])] at this
    simp only [MonoidHom.div_apply, MonoidHom.comp_apply, toAdd_div, toAdd_mul, toAdd_ofAdd, hb, this, l2, map_add, map_mul, map_neg, map_one]
    exact (fun _ _ _ _ => by ring : ∀ a b c d : ZMod p, a + b - (c + d) = a - c + (b + -1 * d)) _ _ _ _)
  obtain ⟨e₀, ce, he⟩ := CurveTowers.W.exists_continuousHom_toAdd_eq (V := V) (nc 0).1
  have vp : v p < 1 := by rw [s0_nat vc]; exact Padic.norm_p_lt_one
  have ku := fun (O : OpenSubgroup Y.Q) o e c => ((lu p Y T v D ζ O x na vc hζ (lay O o).1.1.1).2.2.2 e 1 c).elim fun ⟨y, k⟩ u =>
    show ∃ y, Km T ζ e 1 y ∧ IsLeadApproximation T v D ζ e (p * D y / y) 1 from ⟨y, k, by simpa using u 1 y k (by simpa [dx] using vp)⟩
  obtain ⟨y₁, k1, k2⟩ := ku V (p0_in h _) e₀ ce
  obtain ⟨y₂, k3, k4⟩ := ku ⊤ (Set.subset_univ _) _ ld.1
  have m1 : y₁ ^ p ∈ fx (Qb p) T.af V := (tower_mem_fixedField_iff T _ _).2 fun d o => by rw [map_pow, k1.2 ⟨d, o⟩, smul_pow, pow_right_comm, z1.pow_eq_one, one_pow, one_smul]
  obtain ⟨m2, m3⟩ := lg V (p0_in h _) y₁ m1
  have m4 := p0_M1 h y_A1 U ⟨_, p0_A h (p0_in h _) m2 m3⟩ y₁ m1 rfl
  refine ⟨e₀, _, m2, k2, and_assoc.1 ⟨fin 0 _ (m4.2 w _ ps) (by
    rw [pow_zero, one_mul]
    refine η4 _ m4 (.inl ?_)
    rw [← h.eqv σ _ ⟨_, h.act σ _ (Subtype.prop _)⟩ rfl, ← map_sub, two_mul, ← map_add, p0_eq h]
    obtain ⟨j, j1, j2⟩ := (ld.2.and k4.2).exists
    obtain ⟨y₃, k5⟩ := ((lu p Y T v D ζ ⊤ x na vc hζ gd.1).2.2.2 _ j ld.1).1
    have n := abv_sub_lt_of_lt_of_lt na (j1 _ k5) (j2 _ k5)
    have s0 : T.af σ y₁ ≠ 0 := (map_ne_zero _).2 k1.1
    have u := ((lay V (p0_in h _)).1.1.1.2.2.2.2 (T.af σ y₁ / (y₁ * y₂ * y₂)) ((tower_mem_fixedField_iff T _ _).2 fun d o => by
      have o' : σ⁻¹ * d * σ ∈ V := (χ.comp ρ).normal_ker.conj_mem' d o σ
      rw [map_div₀, map_mul, map_mul, cj, k1.2 ⟨_, o'⟩, fieldAction_smul, k1.2 ⟨d, o⟩, k3.2 ⟨d, trivial⟩, km, km, km, he, he, smul_mul_smul_comm, smul_mul_smul_comm, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← map_add, ← map_add,
        sub_eq_zero.1 ((map_sub toZMod _ _).symm.trans ((FreeQuotientUniqueCurveFinGen.a2_z _).2 (fσ d o))), two_mul, ← add_assoc, Algebra.smul_def, Algebra.smul_def]
      exact mul_div_mul_left _ _ ((map_ne_zero _).2 (pow_ne_zero _ (z1.ne_zero hp.1.ne_zero))))).2
    have u0 := div_ne_zero s0 (mul_ne_zero (mul_ne_zero k1.1 k3.1) k3.1)
    rw [dx, map_one, mul_one, ← div_le_one (v.pos u0), ← map_div₀] at u
    have e3 := derivation_mul_div_mul_eq_add D u0 (mul_ne_zero (mul_ne_zero k1.1 k3.1) k3.1)
    rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero k1.1 k3.1) k3.1), derivation_mul_div_mul_eq_add D (mul_ne_zero k1.1 k3.1) k3.1, derivation_mul_div_mul_eq_add D k1.1 k3.1] at e3
    convert abv_add_lt_of_lt_of_lt na (abv_add_lt_of_lt_of_lt na (abv_mul_lt_of_lt_of_le_one vp u) n) n using 2
    change T.af σ (p * D y₁ / y₁) - p * D y₁ / y₁ - (η.1 + η.1) = _
    rw [map_div₀, map_mul, map_natCast, ← dc σ trivial, mul_div_assoc, e3]; ring), fun d o u => ⟨f, g, layer_condition_congr (l := wholeGroupClassDatum τ cτ) (d := ⟨T₀, trivial⟩) nc T1 u (o.trans t2.symm), he⟩⟩⟩
end ProPGrothendieck.CurveTowers.V
