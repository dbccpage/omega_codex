import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Part01.Part14
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part24.Lemmas.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section15.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part38
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part17

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open Multiplicative ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.V ProPGrothendieck.CurveTowers.T.B PadicInt Filter AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM
open AbsoluteGrothendieck.L0 (Qb)
set_option maxHeartbeats 800000 in
theorem auxiliary_reduction_of (lu : CurveTowers.T.K.SmoothLayersFormModPower) : X.TwoTowersOverClassLemma := by
  rintro p hp Y T v D s - na vc - dx ζ A₁ B₁ W hζ sf fu sm dk N n ⟨⟨_, hN⟩, hL, nm⟩ ⟨nu, -, kd⟩ ⟨y, y₀, ym, ym₀, w1, w0, ab⟩
  let Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨Y.Q, Y.g, A₁, B₁, Y.odd, Y.pro, sf⟩
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
  have : IsGalois N T.KK := {}
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (hζ 1).1
  let ψ := AddChar.zmodChar p z1.pow_eq_one
  have ij : ∀ {y : T.KK} (a b : ZMod p), y ≠ 0 → ψ a • y = ψ b • y → a = b := fun a b y0 e => ZMod.val_injective _ (z1.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (smul_left_injective _ y0 e))
  have km : ∀ r : ℤ_[p], ζ 1 ^ r.appr 1 = ψ (toZMod r) := fun r => by
    rw [← AddChar.zmodChar_apply' z1.pow_eq_one, ← map_natCast (toZMod (p := p)), sub_eq_zero.1 ((map_sub toZMod r (r.appr 1)).symm.trans ((FreeQuotientUniqueCurveFinGen.a2_z _).2 (by simpa using Ideal.mem_span_singleton.1 (appr_spec 1 r))))]
  have cj : ∀ (g d : Y.Q) y, T.af d (T.af g y) = T.af g (T.af (g⁻¹ * d * g) y) := fun g d y => by simp only [← RingAut.mul_apply, ← map_mul]; congr 2; group
  have ψ0 : ∀ a, algebraMap _ T.KK (ψ a) ≠ 0 := fun a => (map_ne_zero _).2 (pow_ne_zero _ (z1.ne_zero hp.1.ne_zero))
  have ch : ∀ (O : Subgroup Y.Q) y, y ≠ 0 → y ^ p ∈ fx (Qb p) T.af O → ∃ β : O →* Multiplicative (ZMod p), IsLocallyConstant β ∧ ∀ d, T.af d.1 y = ψ (toAdd (β d)) • y := fun O y y0 ym => by
    choose i _ hi using fun d : O => (z1.map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af d y / y) (by rw [div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 ym d d.2, div_self (pow_ne_zero _ y0)])
    replace hi : ∀ d, T.af d.1 y = ψ (i d) • y := fun d => by rw [AddChar.zmodChar_apply', Algebra.smul_def, map_pow, hi, div_mul_cancel₀ _ y0]
    exact ⟨.mk' (fun d => ofAdd (i d : ZMod p)) fun a b => ij _ (i a + i b) y0 (by rw [AddChar.map_add_eq_mul, mul_comm, mul_smul, ← hi, ← fieldAction_smul, ← hi]; exact (hi _).symm.trans (by rw [Subgroup.coe_mul, map_mul]; rfl)),
      C.c1_lc _ (Subgroup.isOpen_mono (H₁ := ((MulAction.stabilizer _ y).comap T.af).subgroupOf O) (fun d o => ij _ 0 y0 ((hi d).symm.trans (o.trans (by simp)))) ((T.lin.2 y).preimage continuous_subtype_val)), hi⟩
  have cl : ∀ y, y ≠ 0 → y ^ p ∈ fx (Qb p) T.af ⊤ → ∃ l, IsHom p ⊤ l ∧ ∀ d, T.af d y = ψ (toZMod (l d)) • y := fun y y0 ym => let ⟨β, a, b⟩ := ch ⊤ y y0 ym
    (C.c1_lift (isProPSurfaceGroup_surfaceSystem_top sf) β a).imp fun l o => ⟨o.1, fun d => (b ⟨d, trivial⟩).trans (by rw [← o.2])⟩
  have vp : v p < 1 := by rw [s0_nat vc]; exact Padic.norm_p_lt_one
  have ku : ∀ (O : OpenSubgroup Y.Q), A.P.DistinguishedElements T v ⊆ O → ∀ e : O.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∃ y, y ≠ 0 ∧ ∀ d, T.af d.1 y = ψ (toZMod (e d).toAdd) • y) ∧ ∀ y ≠ 0, (∀ d, T.af d.1 y = ψ (toZMod (e d).toAdd) • y) →
      IsLeadApproximation T v D ζ e (lg T D y) 1 ∧ lg T D y ∈ fx (Qb p) T.af O ∧ v (lg T D y) ≤ 1 := fun O o e c => by
    have a := ((lu p Y T v D ζ ⊤ s na vc hζ sm).2.2.1 O le_top).2 (Set.inter_subset_left.trans o)
    have b := (lu p Y T v D ζ O s na vc hζ a).2.2.2 e 1 c
    simp only [← km]
    exact ⟨b.1, fun y y0 k => by simpa [lg, dx] using And.intro (b.2 1 y ⟨y0, k⟩ (by simpa [dx] using vp)) (CurveTowers.W.logDeriv_kummerRoot_mem_and_abv_le hζ a ⟨y0, k⟩)⟩
  have kt := fun {l} (hl : IsHom p ⊤ l) => ku ⊤ (Set.subset_univ _) (C.c1M hl) (continuous_ofAdd.comp hl.1.domRestrict)
  have y0 : y ≠ 0 := fun o => by simp [lg, o] at w1
  obtain ⟨l, hl, hy⟩ := cl y y0 ym
  obtain ⟨g, σ₀, κ, ov, gz, rs⟩ := exists_inertial_map_moving_root_of_unity (Y := Y') na vc z1 hL (fun c => hN.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩))) nu fun τ => (kd τ).2
  obtain ⟨f₀, w₀, hf, ⟨f1, f2⟩, f3, w, hw⟩ := exists_smaller_class_isUnit_pairing (Y := Y') fu na vc hζ sm dx ov gz rs (fun _ _ => .rfl) (fun l o => (kt o).1.imp fun y k => ⟨k.1, fun d => k.2 ⟨d, trivial⟩⟩) hl ⟨y0, hy⟩ (a1_unit dk.1 w1)
  let τ : Y.Q →* Multiplicative ℤ_[p] := (C.c1M hl).comp Subgroup.topEquiv.symm.toMonoidHom
  have cτ : Continuous τ := continuousOn_univ.1 hl.1
  have on : ∀ O : OpenSubgroup Y.Q, y ∉ fx (Qb p) T.af O → ∀ r, ∃ d ∈ O, τ d = ofAdd r := fun O o r => by
    obtain ⟨d, d1, d2⟩ : ∃ d ∈ O, IsUnit (l d) := by_contra fun u => o ((tower_mem_fixedField_iff T _ _).2 fun d m => by rw [hy, show toZMod (l d) = 0 from ker_toZMod.ge fun w => u ⟨d, m, w⟩]; simp)
    change r ∈ l '' O
    simpa only [← mul_assoc, d2.mul_val_inv, one_mul] using denseRange_natCast.induction_on (p := fun r => l d * r ∈ l '' O) ((d2.unit⁻¹ :).1 * r) ((O.isClosed.isCompact.image (continuousOn_univ.1 hl.1)).isClosed.preimage (continuous_const_mul _))
      fun j => ⟨d ^ j, pow_mem d1 j, (isHom_map_pow₂ p hl trivial j).trans (mul_comm _ _)⟩
  obtain ⟨T₀, -, t2⟩ := on ⊤ (fun o => (abv_mul_lt_of_lt_of_le_one vp (show v (D y / y) ≤ 1 by rw [map_div₀, div_le_one (v.pos y0)]; simpa [dx] using (sm.2.2.2.2 y o).2)).ne (mul_div_assoc _ _ y ▸ a1_unit dk.1 w1)) 1
  have tw : ∀ z ≠ 0, z ^ p ∈ fx (Qb p) T.af ⊤ → X.ClassWithFormAndTowers T v D ζ (wholeGroupClassDatum τ cτ) ⊤ (lg T D z) := fun z z0 zm => by
    obtain ⟨l', hl', hz⟩ := cl z z0 zm
    obtain ⟨c, hc⟩ : ∃ c, SecondMomentModules.om p (tp A₁) (tp B₁) (fun d => l' d + c * f₀ d) l = 0 := ⟨-SecondMomentModules.om p (tp A₁) (tp B₁) l' l * ↑w⁻¹, Eq.trans (by
      simp only [hw, SecondMomentModules.om, Finset.mul_sum _ _ (_ * _), ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun i _ => by simp only [Y']; ring).trans Finset.sum_add_distrib) (show SecondMomentModules.om p (tp A₁) (tp B₁) l' l + -SecondMomentModules.om p (tp A₁) (tp B₁) l' l * ↑w⁻¹ * w = 0 by rw [Units.inv_mul_cancel_right, add_neg_cancel])⟩
    obtain ⟨f, e1, f1'⟩ := C.exists_characters_eq_prod_conj_level_succ (Y := Y') cτ t2 (C.c1_lin hl' hf c) hc
    have k := ((kt (C.c1_lin hl' hf c)).2 _ (mul_ne_zero z0 (pow_ne_zero (toZMod c).val f1)) fun d => by
      rw [map_mul, map_pow, hz, f2, smul_pow, ← AddChar.map_nsmul_eq_pow, smul_mul_smul_comm, ← AddChar.map_add_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val, ← map_mul, ← map_add]; rfl).1
    have i0 : (⊤ : Subgroup Y.Q) ≤ C.CyclicTowerLevel (Y := Y') τ 0 := fun d _ => Ideal.mem_span_singleton.2 (by simp)
    have lk : ∀ {k d}, d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ cτ).τ k → d ∈ C.CyclicTowerLevel (Y := Y') τ k := fun o => Ideal.mem_span_singleton.2 ((mem_Lk_wholeGroupClassDatum_iff_pow_dvd τ cτ _ _).1 o)
    have gl := fun k => (k1_gl (Y := Y) (K := ⊥) (O := CurveTowers.T.B.CharacterLevelSubgroup₂ (wholeGroupClassDatum τ cτ).τ k) (f := fun d => toAdd (f k d)) 1 (f1' k).1 (fun _ => lk) (fun a b _ => map_mul (f k) a b) fun d o => by
      obtain rfl : d = 1 := o; exact ⟨one_mem _, one_mem _, (f k).map_one⟩).2.1
    have bc := fun k (g : Y.Q) {d} => conj_mem_characterLevelSubgroup (wholeGroupClassDatum τ cτ).τ k (d := d) (u := g) trivial
    refine ⟨Set.subset_univ _, ((kt hl').2 z z0 fun d => hz d).2.1, ((kt hl').2 z z0 fun d => hz d).2.2, (f 0).comp (Subgroup.inclusion i0), (show C.c1M (C.c1_lin hl' hf c) = (f 0).comp (Subgroup.inclusion i0) from MonoidHom.ext fun d => (e1 ⟨d, i0 d.2⟩).symm) ▸
      ⟨k.1, k.2.mono fun j o u q => by
        convert abv_add_lt_of_lt_of_lt na (o u q) (abv_mul_lt_of_lt_of_le_one f3 (b := ((toZMod c).val : T.KK)) (CompatibilityTheory.IsNonarchimedean.apply_natCast_le_one na)) using 2
        simp only [lg, mul_div_assoc, derivation_mul_div_mul_eq_add D z0 (pow_ne_zero _ f1), g2_dp D f1]; ring⟩, fun d o _ => ⟨_, fun k x => _ - _, layer_condition_congr (l := wholeGroupClassDatum τ cτ) (d := ⟨T₀, trivial⟩) (fun k => ⟨characterKernel_gl ((gl k).1.mono Set.inter_subset_left) fun x u y u' => (gl k).2 x u.1 y u'.1,
      characterKernel_gl (((gl k).1.comp (f := fun d => T₀⁻¹ * d * T₀) (by fun_prop) fun _ => bc k T₀).sub (gl k).1) fun x u y u' => ?_, fun x _ => ⟨fun _ => (dvd_zero _).trans (sub_self _).symm.dvd, fun u => ?_⟩⟩) trivial trivial (o.trans t2.symm),
      fun c => ((k1_x _ (Subgroup.inclusion i0 c)).trans (one_mul _)).symm⟩⟩
    · simp only [Function.comp]
      rw [show T₀⁻¹ * (x * y) * T₀ = T₀⁻¹ * x * T₀ * (T₀⁻¹ * y * T₀) by group, (gl k).2 _ (bc k T₀ u) _ (bc k T₀ u'), (gl k).2 x u y u']; ring
    have u' : x ∈ C.CyclicTowerLevel (Y := Y') τ k := Ideal.mem_span_singleton.2 ((pow_dvd_pow _ k.le_succ).trans ((mem_Lk_wholeGroupClassDatum_iff_pow_dvd τ cτ _ _).1 u))
    rw [Finset.sum_range]
    exact ((k1_x _ (⟨x, u'⟩ : C.CyclicTowerLevel (Y := Y') τ k)).trans (one_mul _)).trans ((congrArg toAdd ((f1' k).2 ⟨x, u'⟩ (fun i => ⟨_, lk (bc _ (T₀ ^ (i.1 * p ^ k)) u)⟩) fun _ => rfl)).trans ((toAdd_prod ..).trans
      (Finset.sum_congr rfl fun i _ => ((k1_x _ (⟨_, lk (bc _ _ u)⟩ : C.CyclicTowerLevel (Y := Y') τ (k + 1))).trans (one_mul _)).symm)))
  have ld := (kt hl).2 y y0 fun d => hy d
  suffices ∃ V m', X.ClassWithFormAndTowers T v D ζ (wholeGroupClassDatum τ cτ) V m' ∧ W.valuation (D (m' / lg T D y)) = 1 from let ⟨V, m', h⟩ := this
    ⟨_, _, _, V, m', ⟨rfl, rfl, ld.2.1, ld.1, by rwa [dx, div_one]⟩, tw y₀ (fun o => pow_ne_zero n ((map_ne_zero W.valuation).2 fun o : s = 0 => by simp [o] at dx) (by simpa [lg, o] using w0.symm)) ym₀, w0, h⟩
  obtain ⟨z, zm, cd⟩ | ⟨V, σ₁, _, ix, nσ, iV, rfl, ⟨z, z0, zm, zσ⟩, cd⟩ := ab
  · exact ⟨⊤, _, tw z (fun o => by simp [FormRatioIsCoordinate, lg, o] at cd) zm, cd⟩
  replace on := on V fun o => by simpa [FormRatioIsCoordinate, lg] using cd 1 ⟨one_ne_zero, by simp, by simpa using inv_mem o⟩
  obtain ⟨χ, lc, eV, c1⟩ : ∃ χ : Y.Q →* Multiplicative (ZMod p), IsLocallyConstant χ ∧ V.toSubgroup = χ.ker ∧ χ σ₁ = ofAdd 1 := by
    obtain ⟨χ, a, b, c⟩ := CurveTowers.W.exists_zmod_hom_le_ker_ne_top V.toSubgroup V.isOpen fun o => nσ (o.ge trivial)
    have e : V.toSubgroup = χ.ker := le_antisymm b (Subgroup.relIndex_eq_one.1 ((hp.out.eq_one_or_self_of_dvd _ ⟨_, ix.symm.trans (Subgroup.relIndex_mul_index b).symm⟩).resolve_right fun o => c (id
      (Subgroup.index_eq_one.1 (mul_left_cancel₀ hp.out.ne_zero ((congrArg (· * _) o.symm).trans ((Subgroup.relIndex_mul_index b).trans (ix.trans (mul_one p).symm))))))))
    have u : toAdd (χ σ₁) ≠ 0 := fun o => nσ (e.ge o)
    exact ⟨(AddMonoidHom.mulLeft (toAdd (χ σ₁))⁻¹).toMultiplicative.comp χ, ((IsLocallyConstant.iff_continuous _).2 a).comp _, e.trans (Subgroup.ext fun x => (mul_eq_zero_iff_left (inv_ne_zero u)).symm), congrArg ofAdd (inv_mul_cancel₀ u)⟩
  obtain ⟨V, oV⟩ := V
  subst eV
  obtain ⟨d₀, d1, d2⟩ := on 1
  obtain ⟨d, d3, d4⟩ := on (-l σ₁)
  have mv : ∀ (z) (β : χ.ker → ZMod p), z ≠ 0 → (∀ x, T.af x.1 z = ψ (β x) • z) → (T.af σ₁ z / (z * y) ∈ fx (Qb p) T.af χ.ker ↔ ∀ x, β (MulAut.conjNormal (σ₁ * d)⁻¹ x) = β x + toZMod (l x)) := fun z β z0 h => by
    have s0 := div_ne_zero ((map_ne_zero (T.af σ₁)).2 z0) (mul_ne_zero z0 y0)
    have q : ∀ x : χ.ker, T.af x.1 (T.af σ₁ z / (z * y)) = ψ (β (MulAut.conjNormal (σ₁ * d)⁻¹ x) - (β x + toZMod (l x))) • (T.af σ₁ z / (z * y)) := fun x => by
      have := (cj (σ₁ * d) x z).trans (congrArg _ ((congrArg (T.af · z) (by simp [mul_assoc])).trans (h (MulAut.conjNormal (σ₁ * d)⁻¹ x))))
      rw [fieldAction_smul, map_mul, RingAut.mul_apply, h ⟨d, d3⟩, fieldAction_smul, fieldAction_smul, smul_comm] at this
      rw [map_div₀, map_mul, smul_right_injective _ (by simpa using ψ0 _) this, h, hy, AddChar.map_sub_eq_div, AddChar.map_add_eq_mul]
      simp only [Algebra.smul_def, map_div₀, map_mul]; rw [mul_mul_mul_comm, mul_div_mul_comm]
    exact (tower_mem_fixedField_iff T _ _).trans ⟨fun o x => sub_eq_zero.1 (ij _ 0 s0 ((q x).symm.trans ((o x x.2).trans (by simp)))), fun o x m => (q ⟨x, m⟩).trans (by rw [o]; simp)⟩
  obtain ⟨β, -, hβ⟩ := ch _ z z0 zm
  obtain ⟨f, g', nc, fσ⟩ := exists_Nc_wholeGroupClassDatum_dvd_conj_sub sf cτ lc (σ := σ₁ * d) (by rw [map_mul, c1, show χ d = 1 from d3, mul_one]) (by rw [map_mul, d4]; exact add_neg_cancel (l σ₁)) d2 d1 β ((mv z _ z0 hβ).1 zσ)
  obtain ⟨h, hh⟩ := (A.P.padicInt_isUnit_of_not_prime_dvd (x := (2 : ℤ_[p])) fun o => prime_p.not_dvd_one (A.P.k1_2 Y (by simpa using o))).exists_left_inv
  have gs : ∀ {H E}, IsClassKillingSubgroup (Y := Y) ⊥ H E → IsClassKillingSubgroup ⊥ H fun x => h * E x := fun a => characterKernel_gl (continuousOn_const.mul a.2.1.1) fun x u y u' => by rw [a.2.1.2 x u y u', mul_add]
  replace nc : (wholeGroupClassDatum τ cτ).IsNormCompatibleCuspidalFamily χ.ker d₀ (fun k x => h * f k x) fun k x => h * g' k x := fun k => ⟨gs (nc k).1, gs (nc k).2.1, fun x u => ⟨fun o => by simpa only [mul_sub] using (((nc k).2.2 x u).1 o).mul_left h,
    fun o => (congrArg _ (((nc k).2.2 x u).2 o)).trans (Finset.mul_sum ..)⟩⟩
  obtain ⟨e₀, ce, he⟩ := CurveTowers.W.exists_continuousHom_toAdd_eq (V := ⟨_, oV⟩) (nc 0).1
  obtain ⟨⟨y₁, k1, k2⟩, k3⟩ := ku ⟨_, oV⟩ iV e₀ ce
  exact ⟨_, _, ⟨iV, (k3 _ k1 k2).2.1, (k3 _ k1 k2).2.2, e₀, (k3 _ k1 k2).1, fun d o u => ⟨_, _, layer_condition_congr (l := wholeGroupClassDatum τ cτ) (d := ⟨d₀, trivial⟩) nc d1 u (o.trans d2.symm), he⟩⟩, cd y₁ ⟨k1, (tower_mem_fixedField_iff T _ _).2 fun d o => by
    rw [map_pow, k2 ⟨d, o⟩, smul_pow, ← AddChar.map_nsmul_eq_pow]; simp, (mv y₁ _ k1 k2).2 fun x => by
      rw [he, he, ← map_add, ← sub_eq_zero, ← map_sub, FreeQuotientUniqueCurveFinGen.a2_z]
      convert (fσ x x.2).mul_left h using 1
      rw [MulAut.conjNormal_apply, inv_inv]
      change _ = h * (_ - (_ + 2 * l x))
      linear_combination (l x) * hh⟩⟩
end ProPGrothendieck.CurveTowers.X
