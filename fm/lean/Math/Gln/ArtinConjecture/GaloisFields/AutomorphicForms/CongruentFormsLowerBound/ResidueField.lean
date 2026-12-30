import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CongruentFormsLowerBound.SplitPlaces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryGeometricSide.CoefficientContinuity
set_option autoImplicit false
open scoped Classical Pointwise NumberField
open NumberField DworkFamily.St ArtinGalois.Data

namespace ArtinGaloisProofs.B3low
open ArtinGaloisProofs.InducedHodgeTateWeightStep (trans_F gal_iff gal_sup mem_gal_sqrtField_iff₃ sq_sq cc_inv cc_pos cc_neg)

section resid
variable {K : Fld} [NumberField K]

instance intZb : Algebra.IsIntegral (𝓞 K) Zb :=
  ⟨fun x => (NumberField.RingOfIntegers.isIntegral (K := Qb) x).tower_top⟩

theorem under_max {P : Ideal Zb} (hP : P.IsMaximal) : (P.under (𝓞 K)).IsMaximal :=
  CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P

theorem under_facts {P : Ideal Zb} (hP : P.IsMaximal) :
    Finite (𝓞 K ⧸ P.under (𝓞 K)) ∧ 1 < qN K P := by
  have hm := under_max (K := K) hP
  have hne : P.under (𝓞 K) ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)
  have hc : qN K P = Ideal.absNorm (P.under (𝓞 K)) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have h0 : Ideal.absNorm (P.under (𝓞 K)) ≠ 0 := fun h => hne (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm (P.under (𝓞 K)) ≠ 1 := fun h => hm.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  refine ⟨Nat.finite_of_card_ne_zero (by rw [← qN, hc]; exact h0), by rw [hc]; omega⟩

end resid

theorem bot_le_fld (k : Fld) : (⊥ : Fld) ≤ k := bot_le

theorem frob_bot {k : Fld} [NumberField k] [NumberField (⊥ : Fld)] {P : Ideal Zb} (hP : P.IsMaximal) {φ : AbsGaloisRat}
    (hφ : IsFrob (⊥ : Fld) P φ) (hk : φ ∈ Gal k) :
    IsFrob k P φ ∧ ∀ x : 𝓞 k, ∃ z : 𝓞 (⊥ : Fld), algebraMap (𝓞 k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z ∈ P := by
  obtain ⟨hfb, hq0⟩ := under_facts (K := (⊥ : Fld)) hP
  obtain ⟨hfk, -⟩ := under_facts (K := k) hP
  have hle : qN k P ≤ qN (⊥ : Fld) P := PolarisedDeformation.ke.qq_le_of_smul_sub_pow_mem hk hφ.2 hq0
  let ι : 𝓞 (⊥ : Fld) →+* 𝓞 k := RingOfIntegers.mapRingHom (IntermediateField.inclusion (bot_le_fld k)).toRingHom
  have hι : ∀ z, algebraMap (𝓞 k) Zb (ι z) = algebraMap (𝓞 (⊥ : Fld)) Zb z := fun z => RingOfIntegers.ext rfl
  have hcomap : (P.under (𝓞 k)).comap ι = P.under (𝓞 (⊥ : Fld)) := by
    ext z; simp only [Ideal.under_def, Ideal.mem_comap, hι]
  let qm := Ideal.quotientMap (P.under (𝓞 k)) ι le_rfl
  have hinj : Function.Injective qm := Ideal.quotientMap_injective
  have hcard : Nat.card (𝓞 (⊥ : Fld) ⧸ (P.under (𝓞 k)).comap ι) = qN (⊥ : Fld) P := by
    rw [hcomap]; rfl
  have hbij := hinj.bijective_of_nat_card_le (by rw [hcard]; exact hle)
  have heq : qN k P = qN (⊥ : Fld) P := by
    have := Nat.card_congr (Equiv.ofBijective qm hbij)
    rw [hcard] at this; exact this.symm
  refine ⟨⟨hk, fun x => by rw [heq]; exact hφ.2 x⟩, fun x => ?_⟩
  obtain ⟨z', hz'⟩ := hbij.2 (Ideal.Quotient.mk _ x)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z'
  refine ⟨z, ?_⟩
  rw [Ideal.quotientMap_mk, Ideal.Quotient.eq] at hz'
  have := hz'
  rw [Ideal.under_def, Ideal.mem_comap, map_sub, hι] at this
  rw [← neg_sub, neg_mem_iff]
  exact this

section SplitRestriction
variable {d1 : I1} {d2 : I2 d1}

theorem sq_q1_int (d2 : I2 d1) : IsIntegral ℤ (⟨ArtinGalois.Data.sq (-(d2.q1 : ℚ)), mem_k_q1 d2⟩ : d2.k) := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C (d2.q1 : ℤ), ?_, ?_⟩
  · exact Polynomial.monic_X_pow_add_C _ two_ne_zero
  · apply Subtype.ext
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    push_cast
    rw [sq_sq]; simp

theorem split_of_resid [IsCMField d2.k] {P : Ideal Zb} (hP : P.IsMaximal) (h2 : (2 : Zb) ∉ P)
    (hq : (d2.q1 : Zb) ∉ P)
    (hres : ∀ x : 𝓞 d2.k, ∃ z : 𝓞 (⊥ : Fld), algebraMap (𝓞 d2.k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z ∈ P)
    {w : RamanujanSelberg.Pl d2.k} (hw : w.asIdeal = P.under (𝓞 d2.k)) : ArtinGalois.FieldTowers.IsSplitPlace d2.k w := by
  intro w' h hw'
  rw [hw'] at h
  have := hP.isPrime
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedHodgeTateWeightStep.exists_cc
  obtain ⟨h', hh', hd⟩ := dec_of_same (F := d2.k) ((conj_under hc h hw.symm).trans hw)
  let x : 𝓞 d2.k := ⟨⟨ArtinGalois.Data.sq (-(d2.q1 : ℚ)), mem_k_q1 d2⟩, sq_q1_int d2⟩
  obtain ⟨z, hz⟩ := hres x
  have hneg : -(d2.q1 : ℚ) < 0 := by
    have : (0 : ℚ) < d2.q1 := by exact_mod_cast d2.prime.1.pos
    linarith
  have hgx : (h' * c) • algebraMap (𝓞 d2.k) Zb x = -algebraMap (𝓞 d2.k) Zb x := by
    apply RingOfIntegers.ext
    show (h' * c) (ArtinGalois.Data.sq (-(d2.q1 : ℚ))) = -ArtinGalois.Data.sq (-(d2.q1 : ℚ))
    rw [AlgEquiv.mul_apply, cc_neg hc hneg, map_neg, gal_iff.1 hh' _ (mem_k_q1 d2)]
  have hgz : (h' * c) • algebraMap (𝓞 (⊥ : Fld)) Zb z = algebraMap (𝓞 (⊥ : Fld)) Zb z := by
    apply RingOfIntegers.ext
    show (h' * c) (((z : (⊥ : Fld)) : Qb)) = (((z : (⊥ : Fld)) : Qb))
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 (z : (⊥ : Fld)).2
    rw [← hr, AlgEquiv.commutes]
  have h1 : (h' * c) • (algebraMap (𝓞 d2.k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z) ∈ P := by
    have := Ideal.smul_mem_pointwise_smul (h' * c) _ P hz
    rwa [show (h' * c) • P = P from hd] at this
  rw [smul_sub, hgx, hgz] at h1
  have h2x : (2 : Zb) * algebraMap (𝓞 d2.k) Zb x ∈ P := by
    have := P.sub_mem hz h1
    have e : algebraMap (𝓞 d2.k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z -
        (-algebraMap (𝓞 d2.k) Zb x - algebraMap (𝓞 (⊥ : Fld)) Zb z) = 2 * algebraMap (𝓞 d2.k) Zb x := by ring
    rwa [e] at this
  have hsq : algebraMap (𝓞 d2.k) Zb x ^ 2 = -(d2.q1 : Zb) := by
    apply RingOfIntegers.ext
    push_cast
    show ArtinGalois.Data.sq (-(d2.q1 : ℚ)) ^ 2 = _
    rw [sq_sq]; push_cast; rfl
  have h4 : (2 : Zb) * 2 * (d2.q1 : Zb) ∈ P := by
    have := P.mul_mem_left (2 * algebraMap (𝓞 d2.k) Zb x) h2x
    have e : 2 * algebraMap (𝓞 d2.k) Zb x * (2 * algebraMap (𝓞 d2.k) Zb x) = -(2 * 2 * (d2.q1 : Zb)) := by
      rw [show 2 * algebraMap (𝓞 d2.k) Zb x * (2 * algebraMap (𝓞 d2.k) Zb x) =
        4 * algebraMap (𝓞 d2.k) Zb x ^ 2 by ring, hsq]; ring
    rw [e, neg_mem_iff] at this; exact this
  rcases this.mem_or_mem h4 with h5 | h5
  · rcases this.mem_or_mem h5 with h6 | h6 <;> exact h2 h6
  · exact hq h5

end SplitRestriction

theorem exists_place_under_of_isMaximal (K : Fld) [NumberField K] {P : Ideal Zb} (hP : P.IsMaximal) :
    ∃ w : RamanujanSelberg.Pl K, w.asIdeal = P.under (𝓞 K) := by
  have hm := under_max (K := K) hP
  exact ⟨⟨P.under (𝓞 K), hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem ultra_lt {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem ultra_le {p : ℕ} [Fact p.Prime] {a b : Ql p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  le_trans (IsUltrametricDist.norm_add_le_max a b) (max_le ha hb)

theorem red_of_cong (hcheb : CharactersWithLocalConditions.Chebotarev) {p n : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} [IsCMField d2.k]
    {m : ℕ} {r : Rep p n} {r₀ : Rep p m} (hr : IsRep d2.k r) (hr0 : IsRep d2.k r₀) {Qc : AbsGaloisRat → Polynomial (Ql p)} (h0 : RedIs d2.k r₀ Qc)
    (B : Finset ℕ) (hBp : ∀ l ∈ B, l.Prime) (h2B : 2 ∈ B) (hqB : d2.q1 ∈ B)
    (hcong : ∀ (P : Ideal Zb) (φ : AbsGaloisRat) (w : RamanujanSelberg.Pl d2.k), P.IsMaximal → Off B P → IsFrob d2.k P φ →
      w.asIdeal = P.under (𝓞 d2.k) → ArtinGalois.FieldTowers.IsSplitPlace d2.k w →
      ∀ i, ‖((r φ⁻¹).val.charpoly - (r₀ φ⁻¹).val.charpoly).coeff i‖ < 1) : RedIs d2.k r Qc := by
  intro g hg i
  haveI : NumberField (⊥ : Fld) := {}
  have hc : ContinuousWithinAt (fun h => (r h).val.charpoly.coeff i) (Gal d2.k) g :=
    (UnitaryBaseChange.UnitaryGeometricSide.continuous_matrix_charpoly_coeff i).continuousAt.comp_continuousWithinAt (hr.2 g hg)
  have hc0 : ContinuousWithinAt (fun h => (r₀ h).val.charpoly.coeff i) (Gal d2.k) g :=
    (UnitaryBaseChange.UnitaryGeometricSide.continuous_matrix_charpoly_coeff i).continuousAt.comp_continuousWithinAt (hr0.2 g hg)
  have hS : {h : AbsGaloisRat | ‖(r h).val.charpoly.coeff i - (r g).val.charpoly.coeff i‖ < 1 ∧
      ‖(r₀ h).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i‖ < 1} ∈ nhdsWithin g (Gal d2.k : Set AbsGaloisRat) := by
    have t1 := (hc.sub continuousWithinAt_const).norm.eventually (gt_mem_nhds (show
      ‖(r g).val.charpoly.coeff i - (r g).val.charpoly.coeff i‖ < 1 by simp))
    have t2 := (hc0.sub continuousWithinAt_const).norm.eventually (gt_mem_nhds (show
      ‖(r₀ g).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i‖ < 1 by simp))
    exact t1.and t2
  obtain ⟨U, hU, hgU, hUs⟩ := mem_nhdsWithin.1 hS
  have hV : IsOpen ((fun h => g * h) ⁻¹' U) := hU.preimage (continuous_const.mul continuous_id)
  have hV1 : (1 : AbsGaloisRat) ∈ (fun h => g * h) ⁻¹' U := by simpa using hgU
  obtain ⟨E₀, hE₀, hE₀U⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 (hV.mem_nhds hV1)
  haveI := hE₀
  let M : Fld := d2.k ⊔ E₀
  let N : Fld := IntermediateField.normalClosure ℚ M Qb
  haveI : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup d2.k E₀
  have hMN : M ≤ N := IntermediateField.le_normalClosure M
  have hN : CharactersWithLocalConditions.GalOver (⊥ : Fld) N := ⟨bot_le, fun g' _ h hh => gal_iff.2 fun x hx => by
    show g' (h (g'⁻¹ x)) = x
    have : g'⁻¹ x ∈ N := (IntermediateField.normal_iff_forall_map_le'.1 inferInstance g'⁻¹) ⟨x, hx, rfl⟩
    rw [gal_iff.1 hh _ this]
    exact g'.apply_symm_apply x⟩
  have hgbot : g⁻¹ ∈ CharactersWithLocalConditions.Gal (⊥ : Fld) := gal_iff.2 fun x hx => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact AlgEquiv.commutes _ q
  obtain ⟨P, hPm, hPB, -, φ, hφ, hd⟩ := hcheb ⊥ N inferInstance hN g⁻¹ hgbot B hBp
  have hh : g⁻¹ * φ⁻¹ ∈ Gal N := by
    have := hN.2 g⁻¹ hgbot _ hd
    rwa [inv_inv, mul_assoc, mul_assoc, inv_mul_cancel, mul_one] at this
  have hhk : g⁻¹ * φ⁻¹ ∈ Gal d2.k := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ((le_sup_left : d2.k ≤ M).trans hMN) hh
  have hhE : g⁻¹ * φ⁻¹ ∈ E₀.fixingSubgroup := ArtinGaloisProofs.InducedHodgeTateWeightStep.gal_le ((le_sup_right : E₀ ≤ M).trans hMN) hh
  have hφ' : φ⁻¹ = g * (g⁻¹ * φ⁻¹) := by group
  have hφk' : φ⁻¹ ∈ Gal d2.k := by rw [hφ']; exact mul_mem hg hhk
  have hφk : φ ∈ Gal d2.k := by simpa using inv_mem hφk'
  have hmemU : φ⁻¹ ∈ U := by
    have := hE₀U hhE
    simp only [Set.mem_preimage] at this
    rwa [← hφ'] at this
  have hnear : ‖(r φ⁻¹).val.charpoly.coeff i - (r g).val.charpoly.coeff i‖ < 1 ∧
      ‖(r₀ φ⁻¹).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i‖ < 1 := hUs ⟨hmemU, hφk'⟩
  obtain ⟨hfrob, hres⟩ := frob_bot hPm hφ hφk
  obtain ⟨w, hw⟩ := exists_place_under_of_isMaximal d2.k hPm
  have h2P : (2 : Zb) ∉ P := by exact_mod_cast hPB 2 h2B
  have hqP : (d2.q1 : Zb) ∉ P := hPB _ hqB
  have hcg := hcong P φ w hPm (fun l hl _ => hPB l hl) hfrob hw (split_of_resid hPm h2P hqP hres hw) i
  rw [Polynomial.coeff_sub] at hcg
  obtain ⟨h01, h02⟩ := h0 g hg i
  rw [Polynomial.coeff_sub] at h02 ⊢
  have hdiff : ‖(r g).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i‖ < 1 := by
    have e : (r g).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i =
        -((r φ⁻¹).val.charpoly.coeff i - (r g).val.charpoly.coeff i) +
        ((r φ⁻¹).val.charpoly.coeff i - (r₀ φ⁻¹).val.charpoly.coeff i) +
        ((r₀ φ⁻¹).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i) := by ring
    rw [e]
    exact ultra_lt (ultra_lt (by rw [norm_neg]; exact hnear.1) hcg) hnear.2
  refine ⟨?_, ?_⟩
  · have e : (r g).val.charpoly.coeff i = ((r g).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i) +
        (r₀ g).val.charpoly.coeff i := by ring
    rw [e]; exact ultra_le hdiff.le h01
  · have e : (r g).val.charpoly.coeff i - (Qc g).coeff i = ((r g).val.charpoly.coeff i - (r₀ g).val.charpoly.coeff i) +
        ((r₀ g).val.charpoly.coeff i - (Qc g).coeff i) := by ring
    rw [e]; exact ultra_lt hdiff h02

end ArtinGaloisProofs.B3low
