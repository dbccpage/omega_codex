import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LubinTateFrobenius
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisCrystallinePeriods
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedDescent
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open scoped TensorProduct Classical
open Ideal PadicHodge PadicHodge.O
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : OE E} {f : ℕ}
def Fr (i : ℕ) : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) (φA ^ i)).toRingHom
def al : OE E →+* IntegersTensorAinf E := algebraMap _ _
theorem algebraMap_eq_al (a : OE E) : algebraMap _ (IntegersTensorAinf E) a = al a := rfl
theorem eT_mor (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) (r) : m.R (eT E r) = eT E (coeffTensorMap _ m.f r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => exact (m.R_tmul a b).trans (by rw [h]; rfl)
theorem Fr_tmul (i) (a : OE E) (b) : Fr i (a ⊗ₜ b) = a ⊗ₜ (φA ^ i) b := rfl
theorem coefficientFrobeniusPow_al (i) (a : OE E) : Fr i (al a) = al a := (coeffTensorMap (OE E) (φA ^ i)).commutes a
theorem Fr_add (i j) (r : IntegersTensorAinf E) : Fr (i + j) r = Fr i (Fr j r) :=
  (coeffTensorMap_comm (f := φA ^ i) (g := φA ^ j) (f' := φA ^ (i + j)) (g' := AlgHom.id _ _)
    (fun y => by rw [pow_add]; rfl) r).symm ▸ by simp [coeffTensorMap, Fr]
theorem Fr_zero (r : IntegersTensorAinf E) : Fr 0 r = r := by
  rw [Fr, pow_zero, show coeffTensorMap (OE E) (1 : Ainf p →ₐ[ℤ_[p]] Ainf p) = _ from Algebra.TensorProduct.map_id]; rfl
theorem Fr_one (r : IntegersTensorAinf E) : Fr 1 r = coeffTensorMap _ φA r := by rw [Fr, pow_one]; rfl
theorem red_Fr {ψ ψ' : SpecialFibreComponents E} {i} (h : ∀ a, ψ a = ψ' a ^ p ^ i) (r) : red ψ (Fr i r) = red ψ' r ^ p ^ i := by
  induction r using TensorProduct.induction_on with
  | zero => simp [(Fact.out : p.Prime).ne_zero]
  | add x y a b => simp only [map_add, a, b, add_pow_char_pow]
  | tmul a b => rw [Fr_tmul, red_tmul, red_tmul, mul_pow, h]; exact congrArg _ (frobenius_pow_coeff i b 0)
theorem ex_prev (ψ : SpecialFibreComponents E) (i) : ∃ ψ' : SpecialFibreComponents E, ∀ a, ψ a = ψ' a ^ p ^ i := by
  induction i with
  | zero => exact ⟨ψ, by simp⟩
  | succ i ih =>
    obtain ⟨ψ', h⟩ := ih
    exact ⟨frobeniusInvComponent ψ', fun a => by
      rw [h, pow_succ', pow_mul]; congr 1; exact ((frobeniusEquiv (Fl p) p).apply_symm_apply (ψ' a)).symm⟩
theorem pow_prime_pow_injective (i : ℕ) {x y : Fl p} (h : x ^ p ^ i = y ^ p ^ i) : x = y :=
  sub_eq_zero.1 (pow_eq_zero_iff'.1 ((sub_pow_char_pow x y i).trans (sub_eq_zero.2 h))).1
theorem red_Fr_e (j ψ : SpecialFibreComponents E) (i) : red ψ (Fr i (eps j)) = if ∀ a, ψ a = j a ^ p ^ i then 1 else 0 := by
  obtain ⟨ψ', h⟩ := ex_prev ψ i
  rw [red_Fr h, red_eps]
  have : ψ' = j ↔ ∀ a, ψ a = j a ^ p ^ i :=
    ⟨fun e => e ▸ h, fun e => AlgHom.ext fun a => pow_prime_pow_injective i ((h a).symm.trans (e a))⟩
  simp only [this]
  split_ifs <;> simp [(Fact.out : p.Prime).ne_zero]
theorem orbit_abs {k F : Type} [Field k] [Finite k] [CharP k p] [CommRing F] [IsDomain F] [CharP F p]
    (hc : Nat.card k = p ^ f) (b b' : k →+* F) : ∃! i : Fin f, ∀ a, b' a = b a ^ p ^ i.val := by
  let _ := ZMod.algebra k p
  let _ := ZMod.algebra F p
  let c : (k →+* F) → (k →ₐ[ZMod p] F) := fun ψ => ⟨ψ, RingHom.congr_fun (RingHom.ext_zmod
      (ψ.comp (algebraMap (ZMod p) k)) _)⟩
  obtain rfl : f = Module.finrank (ZMod p) k := Nat.pow_right_injective (Fact.out : p.Prime).two_le (by
    simpa [hc] using (hc.symm.trans (Module.natCard_eq_pow_finrank (K := ZMod p) (V := k))))
  have h1 := FiniteField.bijective_frobeniusAlgHom_pow (ZMod p) k
  have h2 : Function.Injective fun i : Fin (Module.finrank (ZMod p) k) =>
      (c b).comp (FiniteField.frobeniusAlgHom (ZMod p) k ^ i.val) := fun i i' e => h1.1 (AlgHom.ext fun x =>
    b.injective (DFunLike.congr_fun e x))
  have : Finite {y : F | y ^ Nat.card k = y} := (fin_fix Finite.one_lt_card).to_subtype
  have : Finite (k →ₐ[ZMod p] F) := Finite.of_injective (fun g : k →ₐ[ZMod p] F => fun x => (⟨g x, show
      g x ^ Nat.card k = g x by
        have := Fintype.ofFinite k
        rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]⟩ : {y : F | y ^ Nat.card k = y}))
    fun g g' e => AlgHom.ext fun x => congrArg Subtype.val (congrFun e x)
  have h3 := h2.bijective_of_nat_card_le (by simpa using card_algHom_le_finrank (ZMod p) k F)
  have key : ∀ i : Fin (Module.finrank (ZMod p) k), (c b).comp (FiniteField.frobeniusAlgHom (ZMod p) k ^ i.val) = c b' ↔
      ∀ a, b' a = b a ^ p ^ i.val := fun i => by
    have : ∀ a, (c b).comp (FiniteField.frobeniusAlgHom (ZMod p) k ^ i.val) a = b a ^ p ^ i.val :=
      fun a => by
        rw [AlgHom.comp_apply, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card, map_pow]; rfl
    exact ⟨fun e a => by rw [← this, e]; rfl, fun e => AlgHom.ext fun x => by rw [this, ← e]; rfl⟩
  simpa only [key] using h3.existsUnique (c b')
theorem orbit (hϖ : IsUnif E ϖ) (hc : Nat.card (OE E ⧸ span {ϖ}) = p ^ f) (j ψ : SpecialFibreComponents E) :
    ∃! i : Fin f, ∀ a, ψ a = j a ^ p ^ i.val := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (OE E ⧸ span {ϖ}) := Ideal.Quotient.field _
  have : CharP (OE E ⧸ span {ϖ}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk (span {ϖ})), Ideal.Quotient.eq_zero_iff_mem, mem_span_singleton]
    exact u_dvd_p hϖ)
  let b : SpecialFibreComponents E → (OE E ⧸ span {ϖ} →+* Fl p) := fun ψ => Ideal.Quotient.lift _ ψ.toRingHom fun a ha =>
    J_small ψ ((u_dvd hϖ a).1 (mem_span_singleton.1 ha))
  have := orbit_abs hc (b j) (b ψ)
  simp only [Ideal.Quotient.mk_surjective.forall] at this
  exact this
theorem prod_abs {R I : Type} [CommRing R] {n : ℕ} [Fintype I] (e : I → R) (h : ∑ i, e i = 1) (x : Fin n → R) (a : R)
    (k : ∀ ψ, ∃ i, ∀ m, e ψ * x m = if m = i then e ψ else 0) : ∏ m, (1 - x m + x m * a) = a := by
  suffices (∑ i, e i) * ∏ m, (1 - x m + x m * a) = (∑ i, e i) * a by simpa [h] using this
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  obtain ⟨i, k⟩ := k ψ
  have g : ∀ s : Finset (Fin n), e ψ * ∏ m ∈ s, (1 - x m + x m * a) = e ψ * ∏ m ∈ s, if m = i then a else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert m s hm ih =>
      rw [Finset.prod_insert hm, Finset.prod_insert hm, mul_left_comm, ih, mul_left_comm, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_add, mul_sub, ← mul_assoc, k]
      split_ifs <;> simp
  rw [g]; simp
theorem prod_e (hϖ : IsUnif E ϖ) (hc : Nat.card (OE E ⧸ span {ϖ}) = p ^ f) (j : SpecialFibreComponents E) (a : OE E) :
    ∏ i ∈ Finset.range f, Fr (E := E) i (1 - eps j + eps j * al a) = al a := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  rw [Finset.prod_range fun i => Fr (E := E) i (1 - eps j + eps j * al a)]
  simp only [map_add, map_sub, map_mul, map_one, coefficientFrobeniusPow_al]
  refine prod_abs _ (V.completeOrthogonalIdempotents_specialFibre (E := E)).complete _ _ fun ψ => ?_
  obtain ⟨i, h1, h2⟩ := orbit hϖ hc j ψ
  exact ⟨i, fun m => idem_eq ((eps_idem ψ).mul ((eps_idem j).map _)) (by split_ifs; exacts [eps_idem ψ, .zero]) fun ψ' => by
      rw [map_mul, red_eps, red_Fr_e]
      by_cases e : ψ' = ψ
      · subst e
        by_cases e' : m = i
        · subst e'; simp [h1, red_eps]
        · rw [if_neg e', if_neg (mt (h2 m) e')]; simp
      · rw [if_neg e, zero_mul]
        split_ifs
        · rw [red_eps, if_neg e]
        · rw [map_zero]⟩
theorem eq_zero_of_al_mul_eq_zero (hϖ : IsUnif E ϖ) (x : IntegersTensorAinf E) (h : al ϖ * x = 0) : x = 0 := by
  obtain ⟨d, hd⟩ := uniformizer_dvd_p_tensor hϖ
  exact coeffAinf_eq_zero_of_p_mul_eq_zero x (by rw [hd, mul_right_comm, algebraMap_eq_al, h, zero_mul])
theorem isAdicComplete_map_J0 : IsAdicComplete ((J0 p).map (O.iT E)) (IntegersTensorAinf E) := by
  have := isAdicComplete_completedAinfIdeal (p := p) (A := OE E)
  have e : ∀ n x, x ∈ (J0 p).map (O.iT E) ^ n ↔ eT E x ∈ CompletedAinfIdeal p (OE E) ^ n := fun n x => by
    rw [show CompletedAinfIdeal p (OE E) = ((J0 p).map (O.iT E)).map (eT E) from
      (Ideal.map_map (O.iT E) (eT E).toRingHom).symm, ← Ideal.map_pow (eT E), apply_mem_of_equiv_iff]
  refine complete_of _ (fun x hx => (eT E).injective ((haus_eq (CompletedAinfIdeal p (OE E)) fun n => (e n x).1 (hx n)).trans
    (map_zero _).symm)) fun x hx => ?_
  obtain ⟨L, hL⟩ := prec_seq (CompletedAinfIdeal p (OE E)) (fun n => eT E (x n)) fun n => by
    simpa using neg_mem ((e n _).1 (hx n _ n.le_succ))
  exact ⟨(eT E).symm L, fun n => (e n _).2 (by simpa using neg_mem (hL n))⟩
def UniformizerTeichmullerIdeal (ϖ : OE E) : Ideal (IntegersTensorAinf E) := span {al ϖ, O.iT E (tm (xS ϖ E.val))}
theorem u_lt (hϖ : IsUnif E ϖ) : nF (xS ϖ E.val) < 1 := by rw [tiltNorm_uniformizerFlat]; exact hϖ.2.2.1
theorem al_mem_uniformizerTeichmullerIdeal : al ϖ ∈ UniformizerTeichmullerIdeal ϖ := subset_span (by simp)
theorem p_mem (hϖ : IsUnif E ϖ) : (p : IntegersTensorAinf E) ∈ UniformizerTeichmullerIdeal ϖ := mem_of_dvd _ (uniformizer_dvd_p_tensor hϖ) al_mem_uniformizerTeichmullerIdeal
theorem uniformizerTeichmullerIdeal_pow_le (hϖ : IsUnif E ϖ) : ∃ N, UniformizerTeichmullerIdeal ϖ ^ N ≤ (J0 p).map (O.iT E) := by
  refine exists_pow_le_of_le_radical_of_fg (span_le.2 ?_) (Submodule.fg_span (Set.toFinite _))
  rintro _ (rfl | rfl)
  · obtain ⟨m, hm⟩ := p_dvd_pow hϖ.2.2.1
    refine ⟨m, mem_of_dvd _ (a := (p : IntegersTensorAinf E)) (by simpa using map_dvd al hm) ?_⟩
    rw [← map_natCast (O.iT E)]
    exact mem_map_of_mem _ (mem_sup_left (mem_span_singleton_self _))
  · obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (tiltNorm_pos (pFlat_ne_zero₇ (p := p))) (u_lt hϖ)
    refine ⟨m, ?_⟩
    rw [← map_pow, ← map_pow]
    refine mem_map_of_mem _ (mem_of_dvd _ (map_dvd (WittVector.teichmuller p) ((tilt_dvd_iff_nF_le (pb p) _).2 (by rw [tiltNorm_pow₃]; exact hm.le))) ?_)
    rw [J0_eq]; exact subset_span (by simp)
theorem u_mem : O.iT E (tm (xS ϖ E.val)) ∈ UniformizerTeichmullerIdeal ϖ := subset_span (.inr rfl)
theorem teichmuller_pb_mem_uniformizerTeichmullerIdeal (hϖ : IsUnif E ϖ) : O.iT E (tm (pb p)) ∈ UniformizerTeichmullerIdeal ϖ := by
  obtain ⟨c, hc⟩ := (tilt_dvd_iff_nF_le (xS ϖ E.val) (pb p)).2 (by
    rw [tiltNorm_uniformizerFlat, tiltNorm_pFlat₄, ← npQ]
    exact hϖ.2.2.2 _ (natCast_mem _ _) (by rw [npQ]; exact norm_p_lt))
  rw [hc, tiltTeichmuller_mul, map_mul]; exact mul_mem_right _ _ u_mem
theorem J_le (hϖ : IsUnif E ϖ) : (J0 p).map (O.iT E) ≤ UniformizerTeichmullerIdeal ϖ := by
  refine map_le_iff_le_comap.2 fun x hx => ?_
  rw [J0_eq] at hx
  obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hx
  rw [mem_comap, map_add, map_mul, map_mul, map_natCast]
  exact add_mem (mul_mem_left _ _ (p_mem hϖ)) (mul_mem_left _ _ (teichmuller_pb_mem_uniformizerTeichmullerIdeal hϖ))
theorem isAdicComplete_II_of_isUnif (hϖ : IsUnif E ϖ) : IsAdicComplete (R := IntegersTensorAinf E) (UniformizerTeichmullerIdeal ϖ) (IntegersTensorAinf E) :=
  @isAdicComplete_of_le_of_pow_le _ _ _ _ isAdicComplete_map_J0 (J_le hϖ) _ (uniformizerTeichmullerIdeal_pow_le hϖ).choose_spec
theorem mem_uniformizerTeichmullerIdeal_of_theta_eq_zero (hϖ : IsUnif E ϖ) {r : IntegersTensorAinf E} (h : eps (jS E.val) * r = r) (h' : thS E.val r = 0) : r ∈ UniformizerTeichmullerIdeal ϖ := by
  obtain ⟨c, hc⟩ := (thetaEmbedding_eq_zero_iff_dvd hϖ _ _).1 h'
  have : r = (al ϖ - O.iT E (tm (xS ϖ E.val))) * (eps (jS E.val) * c) := by
    rw [← h, hc, xiEmbedding, algebraMap_eq_al]; linear_combination (c * (al ϖ - O.iT E (tm (xS ϖ E.val)) - 1)) * (eps_idem (jS E.val)).eq
  exact this ▸ mul_mem_right _ _ (sub_mem al_mem_uniformizerTeichmullerIdeal (subset_span (.inr rfl)))
theorem mu_dvd (hϖ : IsUnif E ϖ) {β : Ainf p} (hβ : φA (mu1 p) = mu1 p * β) (r : IntegersTensorAinf E)
    (hr : Fr 1 r = O.iT E β * r) : ∃ a, r = O.iT E (mu1 p) * al a := by
  obtain ⟨I, c, hc⟩ := exists_completedAinf_tilt_coordinates (integers_isCoefficientRing (E := E)) ϖ (u_dvd_p hϖ)
  have : IsAdicComplete (span {al ϖ}) (IntegersTensorAinf E) := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
  have cA : IsAdicComplete (span {ϖ}) (OE E) :=
    have := (integers_isCoefficientRing (E := E)).2
    z_complete (u_dvd_p hϖ) (p_dvd_pow hϖ.2.2.1).choose_spec
  have m0 : c0 (mu1 p) ≠ 0 := by
    rw [mu1, coeffZero_teichmuller_sub_one]; exact sub_ne_zero.2 fun e => fl1.ep.2 (by rw [e, map_one])
  have b0 : c0 β = c0 (mu1 p) ^ (p - 1) := mul_left_cancel₀ m0 (by
    rw [← map_mul, ← hβ, mul_comm, ← integerTilt_pow_p_eq_pow_pred_mul]; rfl)
  have ea : ∀ a, eT E (al a) = aR p _ a := fun _ => rfl
  refine z_surj ϖ (al ϖ) ((AddMonoidHom.mulLeft (O.iT E (mu1 p))).comp al.toAddMonoidHom)
    (fun x => (congrArg _ (map_mul al ϖ x)).trans (mul_left_comm _ _ _)) (fun r => Fr 1 r = O.iT E β * r) (fun s hs => ?_) r hr
  have e1 : ∀ i, c (eT E s) i ^ p = c0 (mu1 p) ^ (p - 1) * c (eT E s) i := fun i => by
    rw [← hc.phi, ← b0, show (mφ p _).R (eT E s) = eT E (Fr 1 s) by
      rw [Fr_one]; exact eT_mor (mφ p _) (fun _ => rfl) s, hs, map_mul, tensorEquiv_ainfInclusion, hc.lin]
    rfl
  have e2 : ∀ i, ∃ ζ, c (eT E s) i = c0 (mu1 p) * ζ := fun i => (tilt_dvd_iff_nF_le _ _).2 (by
    by_cases z : c (eT E s) i = 0
    · rw [z, tiltNorm_zero]; exact (tiltNorm_pos m0).le
    have := congrArg nF (mul_right_cancel₀ z ((integerTilt_pow_p_eq_pow_pred_mul _).symm.trans (e1 i)))
    rw [tiltNorm_pow₃, tiltNorm_pow₃] at this
    exact ((pow_left_inj₀ (tiltNorm_pos z).le (tiltNorm_pos m0).le (by have := (Fact.out : p.Prime).two_le; omega)).1 this).le)
  choose ζ hζ using e2
  obtain ⟨K, d, hd⟩ := exists_dvd_pFlat_pow_of_ne_zero m0
  obtain ⟨t, ht⟩ := hc.surj ζ fun k => (hc.null (eT E s) (K + k)).subset fun i hi h => hi (by
    rw [pow_add, hd, hζ, mul_assoc, mul_dvd_mul_iff_left m0] at h
    exact (dvd_mul_left _ _).trans h)
  obtain ⟨a, ha⟩ := hc.coef t fun i => by
    have := e1 i
    rw [hζ, mul_pow, integerTilt_pow_p_eq_pow_pred_mul (c0 _), ← mul_assoc] at this
    rw [ht]; exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ m0) m0) this
  have h1 : aR p _ ϖ ∣ eT E s - iR p _ (mu1 p) * t := (hc.ker _).1 (funext fun i => by
    rw [map_sub, Pi.sub_apply, hc.lin, ht, hζ]; exact sub_self _)
  obtain ⟨s', e⟩ : al ϖ ∣ s - O.iT E (mu1 p) * al a := (map_dvd_iff (eT E)).1 (by
    rw [map_sub, map_mul, tensorEquiv_ainfInclusion, ea, ea]
    convert h1.add (ha.mul_left (iR p _ (mu1 p))) using 1; ring)
  refine ⟨a, s', sub_eq_zero.1 (eq_zero_of_al_mul_eq_zero hϖ _ ?_), sub_eq_iff_eq_add'.1 e⟩
  have e' := congrArg (Fr 1) e
  rw [map_sub, map_mul, map_mul, coefficientFrobeniusPow_al, coefficientFrobeniusPow_al, hs, Fr_one, cmap_iT_eq_iT_map, hβ, map_mul] at e'
  linear_combination O.iT E β * e - e'
end LocalCoefficients.Gal
end
end
section
open scoped TensorProduct Classical
open Ideal PadicHodge PadicHodge.O
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : OE E} {f : ℕ}
def e0 (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : IntegersTensorAinf E := eps (jS E.val)
theorem e0_idem : IsIdempotentElem (e0 E) := eps_idem _
theorem thS_al (a : OE E) : thS E.val (al a) = ((a : Qp p) : ℂ_[p]) := thetaEmbedding_algebraMap _ _
theorem th_e0 : thS E.val (e0 E) = 1 := by rw [e0, thetaEmbedding_idempotent, if_pos rfl]
theorem q_dvd (hϖ : IsUnif E ϖ) (hf : 0 < f) : al ϖ ∣ ((p ^ f : ℕ) : IntegersTensorAinf E) := by
  rw [Nat.cast_pow]; exact (uniformizer_dvd_p_tensor hϖ).trans (dvd_pow_self _ hf.ne')
theorem two_q (hf : 0 < f) : 2 ≤ p ^ f := Nat.one_lt_pow hf.ne' (Fact.out : p.Prime).one_lt
theorem lubinTateFrobeniusData_of_isUnif (hϖ : IsUnif E ϖ) (hf : 0 < f) : LubinTateFrobeniusData (R := IntegersTensorAinf E) (F := ℂ_[p]) al (thS E.val) (UniformizerTeichmullerIdeal ϖ) ϖ (p ^ f) (e0 E) where
  cpl := isAdicComplete_II_of_isUnif hϖ
  h1 := al_mem_uniformizerTeichmullerIdeal
  hq := mem_of_dvd _ (q_dvd hϖ hf) al_mem_uniformizerTeichmullerIdeal
  h2 := two_q hf
  he := e0_idem
  θe := th_e0
  le := norm_thetaEmbedding_le_one _
  ker _ := mem_uniformizerTeichmullerIdeal_of_theta_eq_zero hϖ
  sm := ⟨‖(ϖ : Qp p)‖, hϖ.2.2.1, fun r hr => by
    obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hr
    rw [map_add, map_mul, map_mul]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul] <;>
      refine (mul_le_of_le_one_left (norm_nonneg _) (norm_thetaEmbedding_le_one _ _)).trans_eq ?_
    · rw [thS_al, PadicComplex.norm_extends]
    · rw [thetaEmbedding_ainfInclusion, theta_teichmuller_eq_untilt₂]; exact tiltNorm_uniformizerFlat _⟩
  surj a h := (th_surj E.val ⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 h⟩ 0).imp fun _ h => h.2.1
theorem T_red (hϖ : IsUnif E ϖ) (r : IntegersTensorAinf E) (n) (h : al ϖ ∣ r ^ n) : al ϖ ∣ r :=
  (red_ker' hϖ _).1 fun ψ => eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow]; exact (red_ker' hϖ _).2 h ψ)
theorem isAdicComplete_span_al (hϖ : IsUnif E ϖ) : IsAdicComplete (span {al ϖ}) (IntegersTensorAinf E) := isAdicComplete_TO_span_of_dvd_p (u_dvd_p hϖ) hϖ.2.2.1
variable (hϖ : IsUnif E ϖ) (hc : Nat.card (OE E ⧸ span {ϖ}) = p ^ f)
include hϖ hc
theorem J_q (ψ : SpecialFibreComponents E) (a) : ψ a = ψ a ^ p ^ f := by
  have := u_max hϖ
  have := k_fin hϖ
  let _ : Field (OE E ⧸ span {ϖ}) := Ideal.Quotient.field _
  have := Fintype.ofFinite (OE E ⧸ span {ϖ})
  have := FiniteField.pow_card (Ideal.Quotient.mk (span {ϖ}) a)
  rw [← Nat.card_eq_fintype_card, hc, ← map_pow, Ideal.Quotient.eq, mem_span_singleton, u_dvd hϖ] at this
  have := J_small ψ this
  rw [map_sub, map_pow, sub_eq_zero] at this
  exact this.symm
theorem Fr_q (r : IntegersTensorAinf E) : al ϖ ∣ Fr f r - r ^ p ^ f := (red_ker' hϖ _).1 fun ψ => by
  rw [map_sub, map_pow, red_Fr (J_q hϖ hc ψ), sub_self]
theorem Fr_e0 : Fr f (e0 E) = e0 E := idem_eq (e0_idem.map _) e0_idem fun ψ => by
  rw [red_Fr (J_q hϖ hc ψ), e0, red_eps]
  split_ifs
  · exact one_pow _
  · exact zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
omit hc in
theorem A_dvd (hf : 0 < f) {Z} (h1 : Cpt (al ϖ) (p ^ f) Z) (h2 : Z 0 ∈ UniformizerTeichmullerIdeal ϖ) (h3 : thS E.val (Z 0) = 0)
    (h4 : thS E.val (Z 1) ≠ 0) : (1 - e0 E + e0 E * (al ϖ + Z 1 ^ (p ^ f - 1))) ∣ O.iT E (xi p) := by
  have q2 := two_q (p := p) hf
  have := isAdicComplete_span_al hϖ
  obtain ⟨c, hc⟩ := (thetaEmbedding_eq_zero_iff_dvd hϖ E.val (1 - e0 E + e0 E * (al ϖ + Z 1 ^ (p ^ f - 1)))).1 (by
    rw [← h1 0, show ff (al ϖ) (p ^ f) (Z (0 + 1)) = (al ϖ + Z 1 ^ (p ^ f - 1)) * Z 1 by
      rw [add_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]; rfl, map_mul] at h3
    rw [map_add, map_sub, map_mul, th_e0, map_one, (mul_eq_zero.1 h3).resolve_right h4]; simp)
  let π : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) (piA p)).toRingHom
  have a1 : π (al ϖ) = al ϖ := cmap_algebraMap_TO _ _
  have a2 : π (e0 E) = e0 E := π_eps _
  have a3 : π (O.iT E (tm (xS ϖ E.val))) = 0 := π_small (u_lt hϖ)
  have a4 := Cpt.zero q2 (q_dvd hϖ hf) (T_red hϖ) (a1 ▸ h1.map π) (by
    obtain ⟨a, b, e⟩ := mem_span_pair.1 h2
    rw [← e, map_add, map_mul, map_mul, a1, a3, mul_zero, add_zero]; exact dvd_mul_left _ _) 1
  have a5 := congrArg π hc
  rw [show xiEmbedding ϖ E.val = 1 - e0 E + e0 E * (al ϖ - O.iT E (tm (xS ϖ E.val))) from rfl] at a5
  simp only [map_add, map_sub, map_mul, map_pow, map_one, a1, a2, a3, a4, zero_pow (show p ^ f - 1 ≠ 0 by omega),
    add_zero, sub_zero] at a5
  have a6 : π c = 1 := sub_eq_zero.1 (eq_zero_of_al_mul_eq_zero hϖ _ (by
    have := (e0_idem (E := E)).eq
    generalize e0 E = e, al ϖ = w, π c = x at *
    linear_combination (-((1 - e) * w + e)) * a5 + (x - 1) * (w - 1) ^ 2 * this))
  have u : IsUnit c := unit_of_red _ fun ψ => (integerTilt_isUnit_iff_tiltNorm_eq_one _).2 ((tiltNorm_le_one₃ _).antisymm (not_lt.1 fun h => by
    have := (red_π ψ c).symm.trans ((congrArg (red ψ) a6).trans (map_one _))
    rw [pi0_small.2 h] at this
    exact zero_ne_one this))
  rw [hc, u.mul_right_dvd, ← thetaEmbedding_eq_zero_iff_dvd hϖ, thetaEmbedding_ainfInclusion, θ_xi]; rfl
theorem Fr_Z (hf : 0 < f) {Z} (h1 : Cpt (al ϖ) (p ^ f) Z) (n) : Fr f (Z (n + 1)) = Z n :=
  have S := lubinTateFrobeniusData_of_isUnif hϖ hf
  have := S.cpl
  h1.frob S.h1 S.hq (Fr f) (coefficientFrobeniusPow_al _ _) (fun r => mem_of_dvd _ (Fr_q hϖ hc r) S.h1) n
omit hc
theorem red_z (hf : 0 < f) {Z} (h1 : Cpt (al ϖ) (p ^ f) Z) (h2 : e0 E * Z 1 = Z 1)
    (h4 : thS E.val (Z 1) ≠ 0) (ψ) : red ψ (1 - e0 E + Z 1) ≠ 0 := fun h => by
  have := isAdicComplete_span_al hϖ
  rw [map_add, map_sub, map_one, e0, red_eps] at h
  have k : ∀ ψ', ψ' ≠ jS E.val → red ψ' (Z 1) = 0 := fun ψ' e => by
    rw [← h2, map_mul, e0, red_eps, if_neg e, zero_mul]
  split_ifs at h with e
  · subst e
    have : al ϖ ∣ Z 1 := (red_ker' hϖ _).1 fun ψ' => by
      by_cases e : ψ' = jS E.val
      · rw [e]; rwa [sub_self, zero_add] at h
      · exact k _ e
    exact h4 ((congrArg _ (Cpt.zero (two_q hf) (q_dvd hϖ hf) (T_red hϖ) (a := fun n => Z (n + 1)) (fun n => h1 _)
      this 0)).trans (map_zero _))
  · rw [k _ e, sub_zero, add_zero] at h; exact one_ne_zero h
theorem red_nz (x : IntegersTensorAinf E) (h : ∀ ψ, red ψ x ≠ 0) (y) (e : x * y = 0) : y = 0 := by
  have := isAdicComplete_span_al hϖ
  have nz : ∀ n (d : IntegersTensorAinf E), al ϖ ^ n * d = 0 → d = 0 := fun n => by
    induction n with
    | zero => exact fun d e => by rwa [pow_zero, one_mul] at e
    | succ n ih => exact fun d e => ih d (eq_zero_of_al_mul_eq_zero hϖ _ (by rwa [pow_succ', mul_assoc] at e))
  refine haus_dvd (al ϖ) fun n => ?_
  induction n with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨d, rfl⟩ := ih
    have : x * d = 0 := nz n _ ((mul_left_comm _ _ _).trans e)
    rw [pow_succ]
    exact mul_dvd_mul_left _ ((red_ker' hϖ _).1 fun ψ => (mul_eq_zero.1 ((map_mul _ _ _).symm.trans
      ((congrArg (red ψ) this).trans (map_zero _)))).resolve_left (h ψ))
theorem zl {A B W : IntegersTensorAinf E} (hB : O.iT E (xi p) = A * B) (f2 : Fr 1 W = A * W) (r2 : ∀ ψ, red ψ W ≠ 0) :
    ∃ v y, Fr 1 v = v * A ∧ v * y = O.iT E (mu1 p) ∧ al ϖ ∣ v - W := by
  have := Fintype.ofFinite (SpecialFibreComponents E)
  choose N d hd using fun ψ => exists_dvd_pFlat_pow_of_ne_zero (r2 ψ)
  obtain ⟨Y₀, hY⟩ := red_surj fun ψ => d ψ * pb p ^ (∑ ψ, N ψ - N ψ)
  have f3 : al ϖ ∣ W * Y₀ - O.iT E (tm (pb p)) ^ ∑ ψ, N ψ := (red_ker' hϖ _).1 fun ψ => by
    rw [map_sub, map_mul, map_pow, reduction_ainfInclusion, coeffZero_teichmuller, hY, ← mul_assoc, ← hd, ← pow_add, Nat.add_sub_cancel'
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ ψ)), sub_self]
  have φe : ∀ s, (mφ p _).R (eT E s) = eT E (Fr 1 s) := fun s => by rw [Fr_one]; exact eT_mor (mφ p _) (fun _ => rfl) s
  have ea : ∀ a, aR p _ a = eT E (al a) := fun _ => rfl
  obtain ⟨V, Y, g1, g2, g3⟩ := zlift (OE E) (integers_isCoefficientRing E) 1 1 (∑ ψ, N ψ) ϖ (.of fun _ _ => eT E A) (.of fun _ _ => eT E B)
    (.of fun _ _ => eT E W) (.of fun _ _ => eT E Y₀) (u_dvd_p hϖ) (p_dvd_pow hϖ.2.2.1) (by
      ext i j
      rw [Subsingleton.elim i j, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, pow_one, ← tensorEquiv_ainfInclusion, hB, map_mul]; rfl) (fun i j => by
      rw [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
        Matrix.of_apply, φe, f2, map_mul, mul_comm, sub_self]; exact dvd_zero _) fun i j => by
      rw [Subsingleton.elim i j, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, ← tensorEquiv_ainfInclusion, ea, Matrix.of_apply, Matrix.of_apply, ← map_mul, ← map_pow,
        ← map_sub]
      exact map_dvd _ f3
  obtain ⟨v, hv⟩ := (eT E).surjective (V 0 0)
  obtain ⟨y, hy⟩ := (eT E).surjective (Y 0 0)
  replace g1 := congrFun (congrFun g1 0) 0
  replace g2 := congrFun (congrFun g2 0) 0
  replace g3 := g3 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply, ← hv, φe, ← map_mul] at g1
  rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one, pow_one, ← tensorEquiv_ainfInclusion, ← hv, ← hy, ← map_mul] at g2
  rw [Matrix.sub_apply, Matrix.of_apply, ← hv, ea, ← map_sub, map_dvd_iff] at g3
  exact ⟨v, y, (eT E).injective g1, (eT E).injective g2, g3⟩
theorem frobenius_solution_dvd_mu_mul {A W : IntegersTensorAinf E} (hB : A ∣ O.iT E (xi p)) (f2 : Fr 1 W = A * W) (r2 : ∀ ψ, red ψ W ≠ 0) :
    ∃ a ≠ 0, W ∣ O.iT E (mu1 p) * al a := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨v, y, g1, g2, g3⟩ := zl hϖ hB f2 r2
  have m0 : c0 (mu1 p) ≠ 0 := by
    rw [mu1, coeffZero_teichmuller_sub_one]; exact sub_ne_zero.2 fun e => untilt_epsilonRoot_pow_eq_one_and_ne_one.2 (by rw [e, map_one])
  have hβ : φA (mu1 p) = mu1 p * xt (ep p) := by
    rw [← mu_eq]; simp [mu, mu1, φA, WittVector.map_teichmuller, frobenius_def]
  have g4 := congrArg (Fr 1) g2
  rw [map_mul, g1, Fr_one (O.iT E _), cmap_iT_eq_iT_map, hβ, map_mul, ← g2] at g4
  obtain ⟨a, ha⟩ := mu_dvd hϖ hβ (W * y) (sub_eq_zero.1 (coeffAinf_eq_zero_of_mul_eq_zero m0 _ (by
    rw [map_mul, f2, ← g2]
    generalize Fr 1 y = y', O.iT E (xt (ep p)) = b at *
    linear_combination W * y * g4)))
  refine ⟨a, ?_, ha ▸ dvd_mul_right _ _⟩
  rintro rfl
  rw [map_zero, mul_zero] at ha
  have := (red_ker' hϖ _).2 (show al ϖ ∣ O.iT E (mu1 p) by
    rw [← g2, show v * y = (v - W) * y by rw [sub_mul, ha, sub_zero]]; exact g3.mul_right _) (jS E.val)
  rw [reduction_ainfInclusion] at this
  exact m0 this
theorem exists_dvd_of_frobenius_eigen (hf : 0 < f) {z A : IntegersTensorAinf E} (a1 : A ∣ O.iT E (xi p)) (f1 : Fr f z = A * z) (r1 : ∀ ψ, red ψ z ≠ 0) :
    ∃ a ≠ 0, z ∣ O.iT E (mu1 p) * al a := by
  have a2 := prod_shift (R := IntegersTensorAinf E) Fr Fr_add Fr_zero f f1 (red_nz hϖ _ r1)
  have a3 : ∀ ψ, red ψ (∏ i ∈ Finset.range f, Fr (E := E) i z) ≠ 0 := fun ψ => by
    rw [map_prod, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨ψ', h⟩ := ex_prev ψ i
    rw [red_Fr h]; exact pow_ne_zero _ (r1 _)
  obtain ⟨a, a0, h⟩ := frobenius_solution_dvd_mu_mul hϖ a1 a2 a3
  refine ⟨a, a0, Dvd.dvd.trans ?_ h⟩
  have := Finset.dvd_prod_of_mem (fun i => Fr (E := E) i z) (Finset.mem_range.2 hf)
  rwa [Fr_zero] at this
include hc in
theorem compatible_system_dvd_mu_mul (hf : 0 < f) {Z} (h1 : Cpt (al ϖ) (p ^ f) Z) (h2 : ∀ n, e0 E * Z n = Z n) (h3 : thS E.val (Z 0) = 0)
    (h4 : thS E.val (Z 1) ≠ 0) : ∃ a ≠ 0, (1 - e0 E + Z 1) ∣ O.iT E (mu1 p) * al a := by
  have a1 := A_dvd hϖ hf h1 (mem_uniformizerTeichmullerIdeal_of_theta_eq_zero hϖ (h2 0) h3) h3 h4
  have a2 : Fr f (Z 1) = ff (al ϖ) (p ^ f) (Z 1) := (Fr_Z hϖ hc hf h1 0).trans (h1 0).symm
  have a3 := frob_z (R := IntegersTensorAinf E) e0_idem (two_q hf) (Fr f) (h2 1) (Fr_e0 hϖ hc) a2
  have a4 := red_z hϖ hf h1 (h2 1) h4
  exact exists_dvd_of_frobenius_eigen hϖ hf a1 a3 a4
end LocalCoefficients.Gal
end
end
section
open scoped TensorProduct Classical
open Ideal PadicHodge PadicHodge.O
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
theorem twist_abs {R T : Type} [CommRing R] [CommRing T] (β : R →+* T) (Φ : ℕ → R →+* R) (φ : ℕ → T →+* T)
    (c : ∀ i r, β (Φ i r) = φ i (β r)) {e a : R} (he : IsIdempotentElem e) {f : ℕ}
    (pe : ∏ i ∈ Finset.range f, Φ i (1 - e + e * a) = a) {x : T} (hx : β e * x = x) (s : T →+* T)
    (s1 : ∀ i y, s (φ i y) = φ i (s y)) (s2 : s (β e) = β e) (s3 : s x = β a * x) :
    s (∏ i ∈ Finset.range f, φ i (1 - β e + x)) = β a * ∏ i ∈ Finset.range f, φ i (1 - β e + x) := by
  rw [← pe, map_prod, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [s1, c, ← map_mul, map_add s, map_sub s, map_one, s2, s3, map_add β, map_sub β, map_mul β, map_one,
    idem_mul (he.map β) hx]
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {ϖ : OE E} {f : ℕ}
def sT (g : Γ p) : IntegersTensorAinf E →+* IntegersTensorAinf E := (coeffTensorMap (OE E) (σA g)).toRingHom
theorem th_sT {g : Γ p} (h : ∀ b : OE E, g b = b) (r) : thS E.val (sT g r) = σC g (thS E.val r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | tmul a b =>
    rw [show sT g (a ⊗ₜ b) = a ⊗ₜ σA g b from rfl, isTheta_thetaEmbedding, isTheta_thetaEmbedding, map_mul, σC_coe, θ_σA]
    exact congrArg₂ _ (congrArg _ (h a).symm) rfl
theorem sT_e0 {g : Γ p} (h : ∀ b : OE E, g b = b) : sT g (e0 E) = e0 E := by
  have e : sT g (e0 E) = eps (g • jS E.val) := V.σ_eps g _
  have := th_sT h (e0 E)
  rw [th_e0, map_one, e, thetaEmbedding_idempotent] at this
  rw [e, ← (ite_eq_left_iff.1 this · |> zero_ne_one |> False.elim : ¬ _ → False) |> not_not.1]; rfl
theorem sT_Fr (g : Γ p) (i) (r : IntegersTensorAinf E) : sT g (Fr i r) = Fr i (sT g r) := by
  induction i with
  | zero => rw [Fr_zero, Fr_zero]
  | succ i ih => rw [add_comm, Fr_add, Fr_add, ← ih, Fr_one, Fr_one]; exact coeffTensorMap_comm (σA_φA g) _
def αM (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : IntegersTensorAinf E →+* AmaxWithCoefficients p (OE E) := (aM p _).comp (eT E).toRingHom
theorem αM_mor (m : Mor p (OE E) (OE E)) (h : ∀ a, m.x a = a) (r) : m.M (αM E r) = αM E (coeffTensorMap _ m.f r) :=
  (m.M_alg _).trans (congrArg (aM p _) (eT_mor m h r))
theorem αM_Fr (i) (r) : ((mφ p _).M ^ i) (αM E r) = αM E (Fr i r) := by
  induction i with
  | zero => rw [Fr_zero]; rfl
  | succ i ih => rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, ih, add_comm, Fr_add, Fr_one]; exact αM_mor _ (fun _ => rfl) _
theorem αM_J {x : IntegersTensorAinf E} (h : x ∈ (J0 p).map (O.iT E) ^ 2) : (p : AmaxWithCoefficients p (OE E)) ^ 2 ∣ αM E x := by
  have : ((J0 p).map (O.iT E)).map (αM E) ≤ span {(p : AmaxWithCoefficients p (OE E))} := by
    rw [map_map, map_le_iff_le_comap]
    exact fun b hb => mem_span_singleton.2 (iM_dvd hb)
  have := pow_right_mono this 2 (Ideal.map_pow (αM E) _ 2 ▸ mem_map_of_mem (αM E) h)
  rwa [span_singleton_pow, mem_span_singleton] at this
theorem sg_fr_comm (g : Γ p) (i) (x : TT p) : sg g (fr i x) = fr i (sg g x) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : ∀ x : TT p, fr (i + 1) x = algClosureTensorMap φB (fr i x) := fun x => by rw [fr, pow_succ', AlgHom.mul_apply]
    rw [e, e, ← ih]
    generalize fr i x = y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y a b => simp only [map_add, a, b]
    | tmul a b => exact congrArg (a ⊗ₜ ·) (W.galois_frobenius_comm_bcris g b)
variable (hϖ : IsUnif E ϖ) (hc : Nat.card (OE E ⧸ span {ϖ}) = p ^ f)
include hϖ hc
theorem exists_log_frobenius_eigenvector (hf : 0 < f) {Z} (h1 : Cpt (al ϖ) (p ^ f) Z) (h0 : Z 0 ∈ UniformizerTeichmullerIdeal ϖ) : ∃ (k : ℕ) (y : AmaxWithCoefficients p (OE E)) (U : (AmaxWithCoefficients p (OE E))ˣ),
    αM E (Fr (f * k) (Z 0)) * U = αM E (al ϖ) ^ 2 * y ∧ ((mφ p _).M ^ f) y = αM E (al ϖ) * y ∧
    ∀ g a h, sT g (Z 0) = al a * Z 0 + Z 0 ^ 2 * h → (mσ _ g).M y = αM E (al a) * y := by
  obtain ⟨N, hN⟩ := uniformizerTeichmullerIdeal_pow_le hϖ
  have S := lubinTateFrobeniusData_of_isUnif hϖ hf
  have z : Fr f (Z 0) = ff (al ϖ) (p ^ f) (Z 0) := by
    conv_lhs => rw [← h1 0, map_lubinTatePoly, coefficientFrobeniusPow_al, Fr_Z hϖ hc hf h1]
  have z' : ∀ k, Fr f (Fr (f * k) (Z 0)) = ff (al ϖ) (p ^ f) (Fr (f * k) (Z 0)) := fun k => by
    rw [← Fr_add, add_comm, Fr_add, z, map_lubinTatePoly, coefficientFrobeniusPow_al]
  have m : ∀ k, Fr (f * k) (Z 0) ∈ UniformizerTeichmullerIdeal ϖ ^ (k + 1) := fun k => by
    induction k with
    | zero => rw [mul_zero, Fr_zero, zero_add]; exact (Submodule.pow_one _).ge h0
    | succ k ih => rw [mul_add, mul_one, add_comm (f * k), Fr_add, z']; exact lubinTatePoly_mem_pow_succ S.h1 S.h2 ih
  have d : αM E (al ϖ) ∣ p := by
    have := map_dvd (αM E) (uniformizer_dvd_p_tensor hϖ)
    rwa [map_natCast] at this
  obtain ⟨y, hy⟩ := (pow_dvd_pow_of_dvd d 2).trans (αM_J (pow_right_mono hN 2
    (pow_mul (UniformizerTeichmullerIdeal ϖ) N 2 ▸ pow_le_pow_right (N * 2).le_succ (m (N * 2)))))
  have := isAdicComplete_MA_span_p (p := p) (A := OE E)
  have : IsAdicComplete (span {αM E (al ϖ)}) (AmaxWithCoefficients p (OE E)) := by
    obtain ⟨n, hn⟩ := p_dvd_pow hϖ.2.2.1
    have := map_dvd ((αM E).comp al) hn
    rw [map_natCast, map_pow] at this
    exact z_complete d this
  have fa : ∀ a, ((mφ p _).M ^ f) (αM E (al a)) = αM E (al a) := fun a => by rw [αM_Fr, coefficientFrobeniusPow_al]
  obtain ⟨U, u1, u2⟩ := limit (q := p ^ f) (fun x e => by
    obtain ⟨c, hc⟩ := d
    exact amax_eq_zero_of_p_mul_eq_zero₃ x (by rw [hc, mul_right_comm, e, zero_mul])) S.h2 ((mφ p _).M ^ f) (fa ϖ) y (by
      rw [← hy, αM_Fr, z', map_lubinTatePoly])
  refine ⟨N * 2, y * U, U, by rw [hy, mul_assoc], u1, fun g a h e => u2 _ _ (αM E (Fr (f * (N * 2)) h)) (fun x => ?_)
    ((αM_mor _ (fun _ => rfl) _).trans (congrArg _ (cmap_algebraMap_TO _ _))) (fa a) ?_⟩
  · clear * -
    induction f with
    | zero => rfl
    | succ f ih =>
      rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, ← ih]
      exact (Mor.sq (mφ p _) (mσ _ g) (mσ _ g) (mφ p _) (fun _ => rfl) (σA_φA g)).2.1 _
  · rw [← hy, αM_mor _ (fun _ => rfl), ← map_pow, ← map_mul, ← map_mul, ← map_add]
    refine congrArg _ ((sT_Fr g _ _).trans ?_)
    rw [e, map_add, map_mul, map_mul, map_pow, coefficientFrobeniusPow_al]
theorem period (hf : 0 < f) {t : ℕ → ℂ_[p]} (T : ClassFieldsTheory.LT.Tow ((thS E.val).comp al ϖ) (p ^ f) t) (ht : ∀ n, ‖t n‖ < 1) :
    ∃ w : (TT p)ˣ, fr f w.val = (ϖ : Qp p) • w.val ∧ ∀ (g : Γ p) (a : OE E) c, (∀ b : OE E, g b = b) →
      ClassFieldsTheory.LT.Br ϖ (p ^ f) a c →
      (∀ n, σC g (t n) = ClassFieldsTheory.LT.E (ι := (thS E.val).comp al) (fun a => norm_thetaEmbedding_le_one E.val (al a)) (ht n) c) →
      sg g w.val = (a : Qp p) • w.val := by
  have S := lubinTateFrobeniusData_of_isUnif hϖ hf
  obtain ⟨Z, h1, h2⟩ := S.lift T.2.2 ht
  have h3 := (h2 0).2.trans T.1
  obtain ⟨b, b0, hb⟩ := compatible_system_dvd_mu_mul hϖ hc hf h1 (fun n => (h2 n).1) h3 ((h2 1).2.trans_ne T.2.1)
  obtain ⟨k, y, U, y1, y2, y3⟩ := exists_log_frobenius_eigenvector hϖ hc hf h1 (mem_uniformizerTeichmullerIdeal_of_theta_eq_zero hϖ (h2 0).1 h3)
  obtain ⟨G, g1, g2, g3, g4⟩ := ex_G E
  let γ : AmaxWithCoefficients p (OE E) →+* TT p := G.comp (mB p _)
  let β : IntegersTensorAinf E →+* TT p := γ.comp (αM E)
  have c1 : ∀ i z, γ (((mφ p _).M ^ i) z) = fr i (γ z) := fun i z => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [fr, pow_succ', pow_succ', RingHom.mul_def, RingHom.comp_apply, AlgHom.mul_apply, ← ih]
      exact (congrArg G (Mor.B_alg _ _).symm).trans (g4 _)
  have c2 : ∀ g z, γ ((mσ _ g).M z) = sg g (γ z) := fun g z => (congrArg G (Mor.B_alg _ _).symm).trans (g3 _ _)
  have c3 : ∀ i r, β (Fr i r) = fr i (β r) := fun i r => (congrArg γ (αM_Fr i r).symm).trans (c1 _ _)
  have c4 : ∀ a, β (al a) = algebraMap (Qp p) _ a := g1
  have un : ∀ a : OE E, a ≠ 0 → IsUnit (β (al a)) := fun a h => by
    rw [c4]; exact (IsUnit.mk0 (a : Qp p) fun e => h (Subtype.ext e)).map _
  have u1 : IsUnit (β (1 - e0 E + Z 1)) := isUnit_of_dvd_unit (map_dvd β hb) (by
    rw [map_mul]
    refine IsUnit.mul (isUnit_of_mul_isUnit_left (y := β (O.iT E (xt (ep p)))) ?_) (un b b0)
    rw [← map_mul, ← map_mul, ← mu_eq]
    exact ((t_mu (A := OE E)).map G).isUnit_iff.1 g2)
  have fe : ∀ k, Fr (f * k) (e0 E) = e0 E := fun k => by
    induction k with
    | zero => exact Fr_zero _
    | succ k ih => rw [mul_add, mul_one, Fr_add, Fr_e0 hϖ hc, ih]
  have u2 := u1.map (fr (f * (k + 1)))
  rw [← c3, map_add, map_sub, map_one, fe, mul_add, mul_one, Fr_add, Fr_Z hϖ hc hf h1, map_add, map_sub, map_one] at u2
  have ex : β (e0 E) * β (Fr (f * k) (Z 0)) = β (Fr (f * k) (Z 0)) := by
    conv_lhs => rw [← map_mul, ← fe k, ← map_mul, (h2 0).1]
  obtain ⟨v, hv⟩ := (un ϖ (u_ne hϖ)).pow 2
  have y4 : γ y = (v⁻¹.val * γ U) * β (Fr (f * k) (Z 0)) := by
    have := congrArg γ y1
    rw [map_mul, map_mul, map_pow] at this
    rw [mul_assoc, mul_comm (γ _), show β (Fr (f * k) (Z 0)) * γ U = _ from this, show γ (αM E (al ϖ)) ^ 2 = _ from hv.symm,
      Units.inv_mul_cancel_left]
  have he := (e0_idem (E := E)).map β
  have ey : β (e0 E) * γ y = γ y := by rw [y4, mul_left_comm, ex]
  have u3 : IsUnit (1 - β (e0 E) + γ y) := by
    rw [y4, ← idem_mul he ex]
    exact (idem_unit he (v⁻¹.isUnit.mul (U.isUnit.map γ))).mul u2
  have key := fun a => twist_abs β Fr (fun i => (fr i).toRingHom) c3 e0_idem (prod_e hϖ hc (jS E.val) a) ey
  refine ⟨(IsUnit.prod_iff.2 fun i (_ : i ∈ Finset.range f) => u3.map (fr i)).unit, ?_, fun g a c e br k => ?_⟩
  · rw [IsUnit.unit_spec, Algebra.smul_def, ← c4]
    refine key ϖ (fr f).toRingHom (fun i y => ?_) ((c3 _ _).symm.trans (congrArg β (Fr_e0 hϖ hc)))
      ((c1 _ _).symm.trans ((congrArg γ y2).trans (map_mul _ _ _)))
    exact (AlgHom.mul_apply _ _ _).symm.trans ((DFunLike.congr_fun (pow_mul_comm _ _ _) y).trans (AlgHom.mul_apply _ _ _))
  · rw [IsUnit.unit_spec, Algebra.smul_def, ← c4]
    obtain ⟨h, hh⟩ := S.gal ht T.1 h1 h2 (sT g) (σC g) (cmap_algebraMap_TO _) (sT_e0 e) (th_sT e) br k
    exact key a (sg g).toRingHom (sg_fr_comm g) ((c2 _ _).symm.trans (congrArg γ ((αM_mor _ (fun _ => rfl) _).trans
      (congrArg _ (sT_e0 e))))) ((c2 _ _).symm.trans ((congrArg γ (y3 g a h hh)).trans (map_mul _ _ _)))
end LocalCoefficients.Gal
end
end
section
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain PowerSeries WithZero ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l} {p : O x}
theorem card_quot {A B k : Type} [CommRing A] [CommRing B] [CommRing k] (S : A ≃+* B) (r : A →+* k)
    (h : Function.Surjective r) {a : A} (e : ∀ b, a ∣ b ↔ r b = 0) : Nat.card (B ⧸ Ideal.span {S a}) = Nat.card k := by
  let φ := r.comp S.symm.toRingHom
  have : RingHom.ker φ = Ideal.span {S a} := Ideal.ext fun b => by
    obtain ⟨r, rfl⟩ := S.surjective b
    rw [RingHom.mem_ker, Ideal.mem_span_singleton, map_dvd_iff, e]
    simp [φ]
  rw [← this]
  exact Nat.card_congr (RingHom.quotientKerEquivOfSurjective (f := φ) (h.comp S.symm.surjective)).toEquiv
theorem per_O (h : T.Emb x j e) (hp : x.Unif (inO x p)) {t : ℕ → ℂ_[l]} (T : Tow (io e p) x.q t) (ht : ∀ n, ‖t n‖ < 1) :
    ∃ (f : ℕ) (w : (TT l)ˣ), x.q = l ^ f ∧ fr f w.val = e (inO x p) • w.val ∧ ∀ g ∈ PadicHodge.localGaloisComap j x.k x.P, ∀ a c,
      Br p x.q a c → (∀ n, PadicHodge.σC g (t n) = E (norm_integerEmbedding_le_one h.2.1) (ht n) c) → sg g w.val = e (inO x a) • w.val := by
  obtain ⟨M, _, F, hF⟩ := ex_M h
  have le : ∀ r, ‖e (inO x r)‖ ≤ 1 := fun r => (norm_integerEmbedding_eq r).symm.trans_le (norm_integerEmbedding_le_one h.2.1 r)
  let s : O x →+* PadicHodge.OE M := (e.comp (inO x)).codRestrict (PadicHodge.OE M) fun r => ⟨hF _ ▸ (F _).2, le r⟩
  have sv : ∀ r, (s r : Ql l) = e (inO x r) := fun _ => rfl
  have ex : ∀ b ∈ M, ‖b‖ ≤ 1 → ∃ r, e (inO x r) = b := fun b hb h1 => by
    have e1 : e (F.symm ⟨b, hb⟩) = b := by rw [← hF, F.apply_symm_apply]
    obtain ⟨r, hr⟩ := exO (le_of h.2.1 (e1.symm ▸ h1))
    exact ⟨r, hr ▸ e1⟩
  let S : O x ≃+* PadicHodge.OE M := RingEquiv.ofBijective s ⟨fun a b H => integerInclusion_injective (e.injective (congrArg Subtype.val H)),
    fun b => (ex b b.2.1 b.2.2).imp fun _ => Subtype.ext⟩
  have u : PadicHodge.IsUnif M (s p) := ⟨(s p).2.1, (map_ne_zero e).2 (p_ne hp), (norm_integerEmbedding_eq p).symm.trans_lt (norm_io_lt_one_of_unif h.2.1 hp),
    fun b hb h1 => by
      obtain ⟨r, rfl⟩ := ex b hb h1.le
      rw [sv, ← norm_integerEmbedding_eq, ← norm_integerEmbedding_eq]
      exact (dvd_le h.2.1 (n := 1) ((pow_one p).symm ▸
        (dvd_iff_nu hp).2 fun a => h1.ne ((norm_integerEmbedding_eq r).symm.trans ((unit_of h.2.1).1 a)))).trans_eq (pow_one _)⟩
  have c1 : Nat.card (PadicHodge.OE M ⧸ Ideal.span {s p}) = x.q :=
    (card_quot S _ IsLocalRing.residue_surjective fun _ => dvd_iff_res hp).trans (card_q x)
  obtain ⟨f, hf⟩ : ∃ f, x.q = l ^ f := by
    let k := IsLocalRing.ResidueField (O x)
    have : Finite k := Nat.finite_of_card_ne_zero (by rw [card_q]; have := two_le x; omega)
    have : CharP k l := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
      simpa using (dvd_iff_res hp).1 (frob_rel h.2.1 hp (RingHom.id _) dvd_rfl).1)
    have := Fintype.ofFinite k
    obtain ⟨n, -, hn⟩ := FiniteField.card k l
    exact ⟨n, by rw [← card_q, Nat.card_eq_fintype_card, hn]⟩
  have f0 : 0 < f := Nat.pos_of_ne_zero (by rintro rfl; have := two_le x; rw [pow_zero] at hf; omega)
  have i : ∀ r, (PadicHodge.O.thS M.val).comp al (s r) = io e r := fun r => thS_al _
  obtain ⟨w, w1, w2⟩ := period u (c1.trans hf) f0 (t := t) (by rw [i, ← hf]; exact T) ht
  refine ⟨f, w, hf, w1, fun g hg a c b k => w2 g (s a) (c.map s) (fun b => ?_) (hf ▸ b.map s (two_le x)) fun n =>
    (k n).trans (LocalFieldAnalysis.E_comp _ s _ i _ _).symm⟩
  obtain ⟨r, rfl⟩ := S.surjective b
  exact (mem_decompositionSubgroup_iff_fixes h).1 hg _
theorem lt_char (h : T.Emb x j e) : ∃ (π : x.Kˣ) (ψ : PadicHodge.Γ l → x.K) (f : ℕ) (w : (TT l)ˣ),
    (Ch (PadicHodge.localGaloisComap j x.k x.P) fun γ => e (ψ γ)) ∧
    (∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → ψ γ = weilReciprocityMap x w * π ^ deg x.k x.P w) ∧ x.q = l ^ f ∧
    fr f w.val = e π • w.val ∧ ∀ g ∈ PadicHodge.localGaloisComap j x.k x.P, sg g w.val = e (ψ g) • w.val := by
  have hc := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨p, hp⟩ := ex_unif x
  obtain ⟨t, ht⟩ := ex_tow (e := e) hp
  have L := lr hp
  have T := tow ht
  have hz := T.lt (norm_io_lt_one_of_unif h.2.1 hp) (two_le x)
  obtain ⟨f, W, w1, w2, w3⟩ := per_O h hp T hz
  set H := PadicHodge.localGaloisComap j x.k x.P
  have fx : ∀ γ ∈ H, ∀ r, PadicHodge.σC γ (io e r) = io e r := fun γ => galois_fixes_integerEmbedding h
  have : ∀ γ, ∃ a c, Br p x.q a c ∧ (γ ∈ H → ∀ n, PadicHodge.σC γ (cC l (t n)) = E (norm_integerEmbedding_le_one h.2.1) (hz n) c) := fun γ => by
    by_cases m : γ ∈ H
    · obtain ⟨a, c, h1, h2⟩ := exists_lubinTateEndomorphism_tower_eq h.2.1 hp T hz (s := fun n => PadicHodge.σC γ (cC l (t n)))
        ⟨by simp [ht.1], by simpa using T.2.1, fun n => by
          have := congrArg (PadicHodge.σC γ) (T.2.2 n)
          rwa [map_add, map_mul, map_pow, fx γ m] at this⟩
      exact ⟨a, c, h1, fun _ => h2⟩
    · exact ⟨_, _, isLubinTateEndomorphism_one_X L.two, fun a => (m a).elim⟩
  choose a c hb act using this
  have one' : ∀ γ ∈ H, (∀ n, γ (t n) = t n) → a γ = 1 := fun γ m k => eq_of_dvd h.2.1 hp fun n =>
    (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb γ) (isLubinTateEndomorphism_one_X L.two)).1 (by
      rw [← act γ m, E_X]; exact (PadicHodge.σC_coe _ _).trans (congrArg (cC l) (k n)))
  have one : a 1 = 1 := one' 1 H.one_mem fun _ => rfl
  have mul : ∀ γ ∈ H, ∀ δ ∈ H, a (γ * δ) = a γ * a δ := fun γ h1 δ h2 => by
    obtain ⟨d, hd⟩ := L.ex (a δ * a γ)
    rw [mul_comm (a γ)]
    refine eq_of_dvd h.2.1 hp fun n => (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb _) hd).1 ?_
    rw [← act _ (mul_mem h1 h2), PadicHodge.σC_mul, act δ h2, E_map _ _ _ (PadicHodge.norm_σC γ) (fx γ h1),
      (hb δ).ev_mul (norm_integerEmbedding_le_one h.2.1) L (hb γ) hd]
    exact E_congr _ (act γ h1 n) _ _ _
  have mem : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → γ ∈ H := fun γ w h1 =>
    show PadicHodge.res j γ ∈ x.D from h1 ▸ (weil.le x).2 w.2
  have rc : ∀ γ (w : x.W), (w : G) = PadicHodge.res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → inO x (a γ) = weilReciprocityMap x w :=
    fun γ w h1 h2 => lubinTateAction_eq_reciprocity hc h hp ht hz h1 h2 (hb γ) (act γ (mem γ w h1))
  let π : x.Kˣ := Units.mk0 _ (p_ne hp)
  refine ⟨π, fun γ => inO x (a γ), f, W, ⟨by simp [one], fun γ h1 δ h2 => by
      simp [mul γ h1 δ h2], fun γ m => Metric.tendsto_nhds.2 fun ε h0 => ?_⟩, fun γ w hw => ?_, w1, w2,
      fun g m => w3 g m _ _ (hb g) (act g m)⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h0 (norm_io_lt_one_of_unif h.2.1 hp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul γ⁻¹).tendsto' γ 1
      (inv_mul_cancel γ)).eventually (ev_fix (t n)))] with g h1 h2
    have := (T.inj (norm_integerEmbedding_le_one h.2.1) L hz n (hb g) (hb γ)).1 (by
      rw [← act g h1, ← act γ m]
      exact (PadicHodge.σC_coe _ _).trans ((congrArg (cC l) (γ.symm_apply_eq.1 h2)).trans (PadicHodge.σC_coe _ _).symm))
    rw [dist_eq_norm, ← map_sub, ← map_sub, ← norm_integerEmbedding_eq]
    exact (dvd_le h.2.1 this).trans_lt hn
  obtain ⟨w0, h0⟩ := rec_surj hc x π
  obtain ⟨γ0, g0⟩ := LarsenPink.res_surj x.max h.1 ((weil.le x).2 w0.2).1
  have m0 := mem γ0 w0 g0.symm
  have k0 : ∀ n, γ0⁻¹ (t n) = t n := LocalFieldAnalysis.fixes hc h (π := π) hp ht (g := (weilGroupInclusion x w0)⁻¹)
    (by rw [map_inv, g0]; rfl) (h0 ▸ localArtinMap_weilReciprocityMap hc x w0)
  have k1 : ∀ d : ℤ, ∀ n, (γ0 ^ d) (t n) = t n := fun d n =>
    zpow_mem (S := Subgroup _) (K := MulAction.stabilizer (PadicHodge.Γ l) (t n)) (inv_mem_iff.1 (k0 n)) d
  set d := deg x.k x.P w
  have r1 : weilReciprocityMap x (w * w0 ^ d) = weilReciprocityMap x w * π ^ d := by rw [map_mul, map_zpow, h0]
  have := rc (γ * γ0 ^ d) (w * w0 ^ d) (by rw [map_mul, map_zpow, g0, ← hw]; rfl)
    (((weil.ker x _ (w * w0 ^ d).2).1).1 (exp_injective (by
      rw [← rec_val hc, r1, Units.val_mul, map_mul, rec_val hc, Units.val_zpow_eq_zpow_val, map_zpow₀,
        show Valued.v (π : x.K) = _ from hp, ← exp_zsmul, ← exp_add]
      simp [d])))
  rw [mul _ (mem γ w hw) _ (zpow_mem m0 _), one' _ (zpow_mem m0 _) (k1 d), mul_one, r1] at this
  simpa using this
theorem conj_emb (h : T.Emb x j e) {τ : x.K →+* Ql l} (c : Continuous τ) : ∃ δ : PadicHodge.Γ l, ∀ a, τ a = δ (e a) := by
  have h1 : ∀ r : ℤ_[l], (algebraMap ℚ_[l] (Ql l) r, algebraMap ℚ_[l] (Ql l) r) ∈
      (fun a => (e a, τ a)) '' {a | Valued.v a ≤ 1} := fun r =>
    have k : Continuous fun r : ℤ_[l] => algebraMap ℚ_[l] (Ql l) r :=
      (continuous_algebraMap _ _).comp continuous_subtype_val
    PadicInt.denseRange_natCast.induction_on r
      (((compact_O x.v).image (h.2.1.prodMk c)).isClosed.preimage (k.prodMk k))
      fun n => ⟨n, by simpa using valued_integerInclusion_le_one (x := x) n, by simp⟩
  refine ext_emb h τ fun z r hz => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[l]) r
  obtain ⟨a', -, ha⟩ := h1 a
  obtain ⟨b', -, hb⟩ := h1 b
  obtain ⟨a1, a2⟩ := Prod.ext_iff.1 ha
  obtain ⟨b1, b2⟩ := Prod.ext_iff.1 hb
  obtain rfl : z = a' / b' := e.injective (by rw [hz, map_div₀, map_div₀]; exact congrArg₂ _ a1.symm b1.symm)
  rw [map_div₀, map_div₀]; exact congrArg₂ _ (a2.trans a1.symm) (b2.trans b1.symm)
end LocalCoefficients.Gal
end
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL PadicHodge ClassFieldsTheory ClassFieldsTheory.LA
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Gal
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}
def dT (δ : Γ l) : TT l →+* TT l :=
  (Algebra.TensorProduct.map ((δ : Qp l →ₐ[ℚ_[l]] Qp l).restrictScalars ℤ_[l]) (AlgHom.id ℤ_[l] (Bcris l))).toRingHom
theorem tmap_dT_comm (δ : Γ l) (f : Bcris l →ₐ[ℤ_[l]] Bcris l) (y) : algClosureTensorMap f (dT δ y) = dT δ (algClosureTensorMap f y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y a b => simp only [map_add, a, b]
  | tmul a b => rfl
theorem dT_smul_eq_semilinear (δ : Γ l) (c : Qp l) (y) : dT δ (c • y) = δ c • dT δ y := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl
theorem fr_dT_comm (δ : Γ l) (i) (y) : fr i (dT δ y) = dT δ (fr i y) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e : ∀ x : TT l, fr (i + 1) x = algClosureTensorMap φB (fr i x) := fun x => by rw [fr, pow_succ', AlgHom.mul_apply]
    rw [e, e, ih, tmap_dT_comm]
theorem fr_per {f : ℕ} {c : Qp l} {w : TT l} (h : fr f w = c • w) (b n : ℕ) : fr (b + f * n) w = c ^ n • fr b w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mul_add, mul_one, ← add_assoc, fr, pow_add, AlgHom.mul_apply, show (algClosureTensorMap φB ^ f) w = _ from h, map_smul,
      show (algClosureTensorMap φB ^ (b + f * n)) w = _ from ih, smul_smul, pow_succ']
theorem fr_per' {f : ℕ} {c : Qp l} (c0 : c ≠ 0) {w : TT l} (h : fr f w = c • w) {a b : ℕ} {d : ℤ} (e : f * d + b = a) :
    fr b w = (c ^ d)⁻¹ • fr a w := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · obtain rfl : a = b + f * n := by omega
    rw [fr_per h, zpow_natCast, inv_smul_smul₀ (pow_ne_zero _ c0)]
  · obtain rfl : b = a + f * n := by
      have : (b : ℤ) = a + f * n := by linear_combination e
      exact_mod_cast this
    rw [fr_per h, _root_.zpow_neg, inv_inv, zpow_natCast]
theorem eq_zero_of_per_ep_zpow {i : ℤ} (h : Per fun g : Γ l => ep g ^ i) : i = 0 := by
  by_contra n
  obtain ⟨t, t0, h⟩ := h
  obtain ⟨U, h1, h2⟩ := ex_open h
  exact t0 ((tate U h1 t).2 i n fun g hg => (h2 g hg).trans (by rw [Units.val_zpow_eq_zpow_val]; rfl))
theorem blk_conj (hl : (l : Zb) ∈ x.P) (h : T.Emb x j e) (δ : Γ l) :
    HasBlk x j (fun u => δ (e u)) (if ∀ a, δ (e a) = e a then -1 else 0) := by
  obtain ⟨π, ψ, f, w, c, rc, hq, w1, w2⟩ := lt_char h
  have o := opH h
  have c' := c.gal δ
  let L : Γ l → (Ql l)ˣ := fun γ => if z : δ (e (ψ γ)) = 0 then 1 else Units.mk0 _ z
  have hL : ∀ γ ∈ localGaloisComap j x.k x.P, (L γ : Ql l) = δ (e (ψ γ)) := fun γ m => by
    simp only [L, dif_neg (c'.ne m), Units.val_mk0]
  have rep : IsRepL (localGaloisComap j x.k x.P) (c1 L) := isLocalRep_diagonal_iff.2 ⟨o, fun _ => ⟨fun a ha b hb => Units.ext (by
    rw [Units.val_mul, hL _ (mul_mem ha hb), hL a ha, hL b hb, c'.mul a ha b hb]), c'.cont.congr hL⟩⟩
  have π0 : δ (e π) ≠ 0 := by simp
  have s : ∀ g ∈ localGaloisComap j x.k x.P, (δ (e (ψ g)))⁻¹ • sg g (dT δ w.val) = dT δ w.val := fun g m => by
    rw [sg, tmap_dT_comm, show algClosureTensorMap (σB g) w.val = _ from w2 g m, dT_smul_eq_semilinear, inv_smul_smul₀ (c'.ne m)]
  have wp : IsPotCrystallineWeilAction (localGaloisComap j x.k x.P) (fun g => (δ (e (ψ g)))⁻¹) fun g => (δ (e π) ^ deg x.k x.P (res j g))⁻¹ :=
    ⟨_, Units.map (dT δ).toMonoidHom w, o, le_rfl, s, fun g m a b d => by
      change _ • fr b (sg g (dT δ w.val)) = _ • fr a (dT δ w.val)
      rw [← map_smul, s g m]
      refine fr_per' (f := f) π0 (by rw [fr_dT_comm, w1, dT_smul_eq_semilinear]) ?_
      have := (deg_W hl h.1 m d).2
      have l0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
      rw [hq, Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ l0] at this
      have := congrArg Norm.norm this
      rw [norm_zpow, norm_zpow] at this
      exact zpow_right_injective₀ (norm_pos_iff.2 l0) norm_l_lt.ne this⟩
  have wp' : IsPotCrystallineWeilAction (localGaloisComap j x.k x.P) (fun g => L g) fun g => δ (e π) ^ deg x.k x.P (res j g) :=
    (wp.inv fun g m => inv_ne_zero (c'.ne m)).congr (fun g m => by rw [inv_inv, hL g m]) fun _ _ _ _ _ => (inv_inv _).symm
  have wd := wp'.isWD_of_character rep (by simp [dgL]) (R := fun g => Matrix.scalar _ (δ (e π) ^ deg x.k x.P (res j g))) (by simp)
  obtain ⟨V, v1, v2⟩ := ((weilDeligneProperties_holds l).cris _ _ _ _ _ wd).1.2 rfl
  have ht := (local_admissibility_laws l).hodgeTateOfDeRham _ _ _ (((local_admissibility_laws l).desc _ _ _ _ v1 rep).1 ((local_admissibility_laws l).cris_dR _ _ _ v2))
  have rc' : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w := fun γ w a b => by
    rw [rc γ w a, ((weil.ker x w w.2).1).2 b, zpow_zero, mul_one]
  refine ⟨L, _, rep, wp', ⟨ht, ?_⟩, fun γ w a => ?_, fun γ m d => ?_⟩
  · obtain ⟨M, m1, m2⟩ := ht.2 1
    obtain ⟨i, hi, P⟩ := per_ht o m2 m1
    obtain ⟨i', rfl⟩ := Multiset.card_eq_one.1 m1
    obtain rfl := Multiset.mem_singleton.1 hi
    replace P : Per fun g => δ (e (ψ g)) * ep g ^ i := P.congr ((ev_open o).mono fun g m => by simp [dgL, hL g m])
    convert m2
    split_ifs with k
    · have := eq_zero_of_per_ep_zpow (i := 2 + 2 * i) (((per_eps ClassFieldsTheory.classFieldTheory_of_reciprocity h c rc').mul (P.mul P)).congr ((ev_open o).mono fun g m => by
        have := c.ne m
        have n : ep g ≠ 0 := (epsL g).ne_zero
        simp only [k, zpow_add₀ n, two_mul]
        field_simp))
      omega
    · exact (eq_zero_of_per_ep_zpow (((per_tau ClassFieldsTheory.classFieldTheory_of_reciprocity h c rc' δ k).inv.mul P).congr ((ev_open o).mono fun g m =>
        inv_mul_cancel_left₀ (c'.ne m) _))).symm
  · rw [hL γ (show res j γ ∈ x.D from a ▸ (weil.le x).2 w.2), rc γ w a, a]; simp
  · obtain ⟨w, a, b⟩ := ine h m d
    rw [← a, ((weil.ker x w w.2).1).2 b, zpow_zero]
theorem hasLocalBlocksAboveEll_all (ι : Ql l ≃+* ℂ) (k : Fld) [NumberField k] (a) : HasLocalBlocksAboveEll ι k a := fun P hP j hl hj => by
  obtain ⟨e, h⟩ := LT.exists_emb (y := ptk k P hP) hj
  let τ0 := ι.toRingHom.comp (j.comp (algebraMap k Qb))
  have ex : ExtendsEmbeddingToCompletion (ι.symm.toRingHom.comp τ0) (v := (ptk k P hP).v) e := ⟨h.2.1, RingHom.ext fun a => (h.2.2 a).trans
    (ι.symm_apply_apply _).symm⟩
  have B : ∀ τ : k →+* ℂ, HasBlk (ptk k P hP) j (fun u => (lAt (ι.symm.toRingHom.comp τ) (localIdeleEmbedding₂ (ptk k P hP).v u) : Ql l))
      (if τ = τ0 then -1 else 0) := fun τ => by
    obtain ⟨v, σ, hσ⟩ := exists_ellAdicCharacterLocal (ι.symm.toRingHom.comp τ)
    simp only [ideleEmbedding_eq]
    by_cases c : v = (ptk k P hP).v
    · subst c
      obtain ⟨δ, hδ⟩ := conj_emb h hσ.1
      convert blk_conj (x := ptk k P hP) hl h δ using 2 with u
      · erw [hσ.lAt, (localIdele_spec (k := k) _ u).self, hδ]
      · refine ⟨?_, fun H => RingHom.ext fun b => ι.symm.injective ?_⟩
        · rintro rfl
          exact fun b => (hδ b).symm.trans (dense_ext hσ.1 ex.1 (fun a => DFunLike.congr_fun (hσ.2.trans ex.2.symm) a) b)
        · exact (DFunLike.congr_fun hσ.2 b).symm.trans ((hδ _).trans ((H _).trans (DFunLike.congr_fun ex.2 b)))
    · rw [if_neg]
      · convert HasBlk.one (x := ptk k P hP) hj using 2 with u
        erw [hσ.lAt, (localIdele_spec (k := k) _ u).ne c, Units.val_one, map_one]
      · rintro rfl
        obtain ⟨u, hu⟩ := ex_pi (ptk k P hP).v
        have := hσ.uniq ex (atF _ u)
        erw [(localIdele_spec (k := k) _ u).ne c, (localIdele_spec (k := k) _ u).self, Units.val_one, map_one, eq_comm, map_eq_one_iff _ e.injective] at this
        rw [show u = 1 from Units.ext this] at hu
        have := F.completion_ord_mul (1 : (FinitePlaceCompletion (ptk k P hP).v)ˣ) 1
        rw [mul_one, hu] at this
        omega
  convert HasBlk.prod hj Finset.univ fun τ => (B τ).zpow hj (-a τ) using 1
  simp [τ0]
theorem loc_all : RankOneLocalBlocksAboveEll fun _ => True := fun π _ _ _ ι _ _ => hasLocalBlocksAboveEll_all ι π.k _
end LocalCoefficients.Gal
end
end
section
open NumberField
namespace LocalCoefficients
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]
theorem rChar (χ : Hecke k) (a) (h : Alg χ a) (ι : Ql l ≃+* ℂ) : ∃ ν, IsRChar ι χ a ν := Gal.rChar χ a h ι
theorem alg_of_wt {χ : Hecke k} {a} (h : χ.cusp.Wt a) : Alg χ fun τ => a τ 0 := Gal.alg_of_wt h
theorem r_abs (ι : Ql l ≃+* ℂ) (e : ℤ) : Alg (Hecke.abs k e) (fun _ => -e) ∧
    (IsGaloisCharacterOfHecke ι (Hecke.abs k e) fun g => eps l g ^ e) ∧ ∃ ν : G → (Ol l)ˣ, (∀ g ∈ Gal k, ((ν g : Ol l) : Ql l) = eps l g ^ e) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 ν) fun _ => {-e} :=
  have ⟨ν, h⟩ := rChar _ _ (Gal.alg_norm k e) ι
  ⟨Gal.alg_norm k e, Gal.rc_abs e, ν, Gal.rc_uniq h.rc (Gal.rc_abs e),
    fun P hP hl => (Gal.at_l h (Gal.hasLocalBlocksAboveEll_parallel ι k _) P hP hl).1⟩
theorem polarizedGaloisRepFamily_one_parallelWeight (S : SupercuspidalCorrespondenceExists) : PolarizedGaloisRepFamily 1 HasParallelWeight := Gal.bl S Gal.loc_par
theorem BA_one_hasParallelWeight (S : SupercuspidalCorrespondenceExists) : PolarizedGaloisRepRankFamily 1 HasParallelWeight := Gal.ba S Gal.loc_par
theorem polarizedGaloisRepFamily_one_totallyReal (S : SupercuspidalCorrespondenceExists) : PolarizedGaloisRepFamily 1 TRe := fun π F _ χ l _ ι t o r =>
  polarizedGaloisRepFamily_one_parallelWeight S π F χ l ι (Gal.par_of_tr π t r) o r
theorem BA_one_totallyReal (S : SupercuspidalCorrespondenceExists) : PolarizedGaloisRepRankFamily 1 TRe := fun π F _ χ l _ ι a ρ t o w =>
  BA_one_hasParallelWeight S π F χ l ι a ρ (Gal.par_of_tr π t ⟨a, w⟩) o w
theorem exists_isGal0_of_hasParallelWeight (S : SupercuspidalCorrespondenceExists) (π : FC 1) (l : ℕ) [Fact l.Prime] (ι) (c : HasParallelWeight π) (r : π.π.IsRegularAlgebraic) :
    ∃ ρ, IsGal0 π l ι ρ := Gal.gal1 S Gal.loc_par π l ι c r
theorem polarizedGaloisRepAllRankOne_of_correspondence (S : SupercuspidalCorrespondenceExists) : PolarizedGaloisRepAllRankOne := Gal.bl S Gal.loc_all
theorem BA_rankOne_holds (S : SupercuspidalCorrespondenceExists) : BARankOne := Gal.ba S Gal.loc_all
theorem gal1 (S : SupercuspidalCorrespondenceExists) (π : FC 1) (l : ℕ) [Fact l.Prime] (ι) (r : π.π.IsRegularAlgebraic) : ∃ ρ, IsGal0 π l ι ρ :=
  Gal.gal1 S Gal.loc_all π l ι trivial r
theorem rChar_at_l {ι : Ql l ≃+* ℂ} {χ : Hecke k} {a ν} (h : IsRChar ι χ a ν) (P hP) (hl : (l : Zb) ∈ P) :
    PadicHodge.deRhamWithHodgeTateWeights 1 l k P (r1 ν) (fun j => {a (ι.toRingHom.comp (j.comp (algebraMap k Qb)))}) ∧
    WDl ι (ptk k P hP) (r1 ν) (parameterOfQuasicharacter (ptk k P hP) (χ.loc _)) ∧
    ((∀ u ∈ F.CompletionUnits (ptk k P hP).v, χ.loc _ u = 1) → PadicHodge.sst 1 l k P (r1 ν) ∧ PadicHodge.cris 1 l k P (r1 ν)) :=
  Gal.at_l h (Gal.hasLocalBlocksAboveEll_all ι k a) P hP hl
end LocalCoefficients
end
section
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter Topology WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A AutomorphicRepresentationsGL Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalCoefficients.Det
open AutomorphicRepresentationsGL.Loc SymplecticTransfer
variable {n : ℕ}
theorem std_exp (β : SymplecticTransfer.Blocks n) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim)
    (t : ℝ) : ∏ i, realInducingCharacter β a ε i (Real.exp t) = Complex.exp (t * (pz (restrictRealParameterToComplex (Finset.univ.val.map a))).sum) := by
  have m : ∀ e u, chR e u (Real.exp t) = Complex.exp (t * u) := fun e u => by
    rw [chR, sign_pos (Real.exp_pos t), abs_of_pos (Real.exp_pos t),
      Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp]; simp
  rw [pz, restrictRealParameterToComplex, Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum, Finset.mul_sum,
    Complex.exp_sum, ← Fintype.prod_fiberwise β.blk]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := a0 i
  rcases e : a i with ⟨c | c, y⟩ <;> rw [e] at this
  · rw [Finset.prod_congr rfl (g := fun _ => Complex.exp (t * (y + c.2 * Complex.I))) fun x _ => by
      simp only [realInducingCharacter, x.2, e, m], Finset.prod_const, Finset.card_univ, this]; simp [SymmetricPowerDeduction.RI.dim]
  · obtain ⟨x, y, h1, h2⟩ := two this
    rw [Fintype.prod_eq_mul x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [realInducingCharacter, x.2, y.2, e, hx, hy, if_true, if_false, m, ← Complex.exp_add]
    congr 1; simp; ring
theorem parR_pos {H : Type} [Group H] {V : Submodule ℂ (H → ℂ)} {j : GL (Fin n) ℝ →* H} {φ} (om : ℝˣ →* ℂ)
    (hV : ∀ φ ∈ V, ∀ z g, φ (g * j (GeneralLinearGroup.scalar _ z)) = om z * φ g) (h : HasRealParameter j V φ) (t : ℝ) :
    om (Units.mk0 (Real.exp t) (Real.exp_ne_zero t)) = Complex.exp (t * (pz (restrictRealParameterToComplex φ)).sum) := by
  obtain ⟨β, a, ε, a0, -, rfl, T, t1, f, hf, t2⟩ := h
  obtain ⟨g, hg⟩ := Function.ne_iff.1 t2
  let u : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero _)
  have u1 : ∀ s t, u (s + t) = u s * u t := fun s t => Units.ext (by simp [u, Real.exp_add])
  have u0 : u 0 = 1 := Units.ext (by simp [u])
  have e : ∀ t, matrixExpGL (diagonal fun _ : Fin n => (1 : ℝ)) t = GeneralLinearGroup.scalar _ (u t) := fun t => Units.ext (by
    rw [expG_val, ← diagonal_smul, exp_diagonal]
    ext i k; simp [u, GeneralLinearGroup.scalar, diagonal_apply, Pi.exp_def, Real.exp_eq_exp_ℝ])
  generalize hs : (pz (restrictRealParameterToComplex (Finset.univ.val.map a))).sum = s
  have cd : HasDerivAt (fun t : ℝ => Complex.exp (t * s)) s 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const s).cexp
  have fs : ∀ x t, f (x * matrixExpGL (diagonal fun _ : Fin n => (1 : ℝ)) t) = Complex.exp (t * s) * f x := fun x t => by
    rw [realStandardModule_eq_span] at hf
    rw [e, span_scalar (fun _ h => h.1) hf, ← hs, ← std_exp β a ε a0]; rfl
  have d := (t1 f hf).2.2 (diagonal fun _ => 1) g
  rw [show lieDerivativeAlong _ _ f = s • f from funext fun x => lD_eq_of_hasDerivAt (by
    simp only [fs]; exact cd.mul_const _), map_smul] at d
  simp only [e, hV _ (t1 f hf).1] at d
  exact hom_eq (h := fun t => om (u t)) (by simp [u1]) (by simp [add_mul, Complex.exp_add]) (by simp [u0]) (by simp)
    (by simpa [mul_assoc, show T f g ≠ 0 from hg] using d.mul_const (T f g)⁻¹) cd t
theorem sum_wt (a : Fin n → ℤ) :
    (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)).sum = -(∑ i, a i : ℤ) := by
  have := sum_neg_weight_add_rho_eq_zero (m := n) (a := 0) (by simp)
  rw [← Finset.sum_eq_multiset_sum] at this ⊢
  simp only [Pi.zero_apply, Int.cast_zero, zero_add, Finset.sum_neg_distrib, neg_eq_zero] at this
  simp [Finset.sum_add_distrib, this]
variable {k : Type} [Field k] [NumberField k] {π : Cusp k (Fin n)} {ω : Hecke k}
theorem dR1 (w : RP k) (z : ℝˣ) : adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) z)) = ((Pi.mulSingle w z, 1), 1) := by
  refine Prod.ext (Prod.ext (funext fun v => ?_) (by simp [adelicDet, jR]; rfl)) (by simp [adelicDet, jR])
  by_cases e : v = w
  · subst e; simp [adelicDet, jR]
  · simp [adelicDet, jR, e]
theorem dC1 (w : CP k) (z : ℂˣ) : adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) z)) = ((1, Pi.mulSingle w z), 1) := by
  refine Prod.ext (Prod.ext (by simp [adelicDet, jC]; rfl) (funext fun v => ?_)) (by simp [adelicDet, jC])
  by_cases e : v = w
  · subst e; simp [adelicDet, jC]
  · simp [adelicDet, jC, e]
theorem cc_re {a} (h : π.Wt a) (c : π.IsCC ω) (w : RP k) (y : ℝˣ) (hy : 0 < (y : ℝ)) :
    (ω.re w y : ℂ) = ((y : ℝ) : ℂ) ^ (-∑ i, a w.1.embedding i) := by
  have := congrArg Multiset.sum (h w.1.embedding).2
  rw [Cusp.inf, dif_pos (by simpa using w.2), sum_wt] at this
  simp only [InfinitePlace.mk_embedding, Subtype.coe_eta] at this
  have e := parR_pos ((Units.coeHom ℂ).comp (ω.re w)) (fun φ h z g => by
    rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, c φ h]
    rw [dR1]; rfl) ((((LocalCoefficients.locInf k n π).1 w).1 _).2 rfl) (Real.log y)
  rw [show Units.mk0 (Real.exp (Real.log y)) (Real.exp_ne_zero _) = y from Units.ext (Real.exp_log hy), this] at e
  refine e.trans ?_
  rw [← Complex.cpow_intCast, Complex.cpow_def_of_ne_zero (by simp), Complex.ofReal_log hy.le]; simp
theorem chC_eq_zpow_mul_conj_zpow {m : ℤ} {u : ℂ} {A B : ℤ} (h1 : u + m / 2 = -A) (h2 : u - m / 2 = -B) (z : ℂˣ) :
    chC m u z = (z : ℂ) ^ (-A) * (starRingEnd ℂ) z ^ (-B) := by
  obtain rfl : m = B - A := by
    have : (m : ℂ) = (B - A : ℤ) := by push_cast; linear_combination h1 - h2
    exact_mod_cast this
  have h3 : 2 * u = (-A - B : ℤ) := by push_cast; linear_combination h1 + h2
  have z0 : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by simp
  have c : (starRingEnd ℂ) z = (‖(z : ℂ)‖ : ℂ) ^ (2 : ℤ) / z := by
    rw [eq_div_iff z.ne_zero, Complex.conj_mul']; norm_cast
  rw [chC, h3, Complex.cpow_intCast, c, div_zpow, div_zpow, ← _root_.zpow_mul, div_mul_eq_mul_div, mul_div_assoc,
    ← zpow_sub₀ z0, mul_div_left_comm, ← zpow_sub₀ z.ne_zero, mul_comm]
  congr 2 <;> ring
theorem cc_co {a} (h : π.Wt a) (c : π.IsCC ω) (w : CP k) (z : ℂˣ) : (ω.co w z : ℂ) =
    (z : ℂ) ^ (-∑ i, a w.1.embedding i) * (starRingEnd ℂ) z ^ (-∑ i, a (ComplexEmbedding.conjugate w.1.embedding) i) := by
  have m := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have h1 := congrArg Multiset.sum (h w.1.embedding).2
  have h2 := congrArg Multiset.sum (h (ComplexEmbedding.conjugate w.1.embedding)).2
  rw [Cusp.inf, dif_neg (by simpa using m), if_pos (by simp), sum_wt] at h1
  rw [Cusp.inf, dif_neg (by simpa using m), if_neg (by simpa using Gal.emb_ne w), sum_wt] at h2
  simp only [InfinitePlace.mk_embedding, InfinitePlace.mk_conjugate_eq, Subtype.coe_eta, pz, antiholomorphicExponents,
    Multiset.sum_map_add, Multiset.sum_map_sub, Multiset.sum_map_div] at h1 h2
  rw [← chC_eq_zpow_mul_conj_zpow (m := ((π.parC w).map (·.1)).sum) (u := ((π.parC w).map (·.2)).sum)
    (by rw [← h1, Int.cast_multiset_sum, Multiset.map_map]; rfl)
    (by rw [← h2, Int.cast_multiset_sum, Multiset.map_map]; rfl), ← ((LocalCoefficients.locInf k n π).2 w).2.2.2 ω c]
  rw [dC1]; rfl
theorem alg_cc {a} (h : π.Wt a) (c : π.IsCC ω) : Alg ω fun τ => ∑ i, a τ i := Gal.alg_of_loc (cc_re h c) (cc_co h c)
theorem alg_mul {χ η : Hecke k} {a b} (h : Alg χ a) (h' : Alg η b) : Alg (χ.mul η) fun τ => a τ + b τ :=
  fun x x1 x2 => by
    change χ.χ x * η.χ x = _
    rw [h x x1 x2, h' x x1 x2, ← Finset.prod_mul_distrib]
    simp only [neg_add, _root_.zpow_add]
end LocalCoefficients.Det
end
end
