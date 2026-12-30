import Gln.AnabelianGeometry.TeichmullerForms.Theta.Height.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open MeasureTheory Filter Topology Transfer

namespace Embedding

theorem hom_bijective : Function.Bijective hom := by
  refine ⟨fun σ τ h => galois.injective <| AlgEquiv.ext fun a =>
    (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).injective congr($h a), fun φ => ?_⟩
  let := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  have : IsScalarTower ℚ Qbar ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  let ψ : Qbar →ₐ[ℚ] ℂ := ⟨φ, fun q => by simp⟩
  exact ⟨galois.symm (ψ.restrictNormal' Qbar), RingHom.ext (ψ.restrictNormal_commutes Qbar)⟩

theorem isLocallyConstant_galois (a : Qbar) : IsLocallyConstant fun σ => galois σ a := by
  refine (IsLocallyConstant.iff_exists_open _).2 fun σ => ?_
  have : IsOpen {τ : Embedding | galois τ a = a} := stabilizer_isOpen_of_isIntegral (K := ℚ) a
  exact ⟨(σ⁻¹ * ·) ⁻¹' _, this.preimage (by fun_prop), by simp, fun τ h =>
    (galois σ).symm_apply_eq.1 h⟩

@[fun_prop] theorem measurable_apply (a : Qbar) : Measurable fun σ : Embedding => σ a :=
  ((isLocallyConstant_galois a).comp (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ)).continuous.measurable

instance instIsMulRightInvariantVolume : (volume : Measure Embedding).IsMulRightInvariant := ⟨fun τ =>
  have : IsProbabilityMeasure (volume.map (· * τ)) :=
    ⟨by rw [Measure.map_apply (by fun_prop) .univ]; simp⟩
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

def placeOver (v : Option Nat.Primes) (σ : Embedding) : Place := (v, galois σ)

theorem abs_placeOver (v : Option Nat.Primes) (σ : Embedding) (a : Qbar) :
    (placeOver v σ).abs a = chosenAbs v (galois σ a) := rfl

theorem measurableEmbedding_placeOver (v : Option Nat.Primes) : MeasurableEmbedding (placeOver v) :=
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  measurableEmbedding_prodMk_left (β := Embedding) v

theorem volume_place : (volume : Measure Place) = .sum fun v => volume.map (placeOver v) := by
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  have : (Measure.count : Measure (Option Nat.Primes)).prod (volume : Measure Embedding) =
      .sum fun v => volume.map (Prod.mk v) := by
    simp only [Measure.count, Measure.prod_sum_left, Measure.dirac_prod]
  exact this

theorem ae_place_iff {P : Place → Prop} : (∀ᵐ w, P w) ↔ ∀ v, ∀ᵐ σ, P (placeOver v σ) := by
  rw [volume_place, Measure.ae_sum_iff]
  exact forall_congr' fun v => (measurableEmbedding_placeOver v).ae_map_iff

theorem ae_place {P : Place → Prop} (h : ∀ᵐ w, P w) : ∀ᵐ σ : Embedding, P σ.place :=
  ae_place_iff.1 h none

variable {c : Place → ℝ}

theorem integrable_place (h : Integrable c) : Integrable fun σ : Embedding => c σ.place :=
  (measurableEmbedding_placeOver none).integrable_map_iff.1 <|
    h.mono_measure (volume_place ▸ Measure.le_sum (fun v => volume.map (placeOver v)) none)

theorem hasSum_integral_placeOver (h : Integrable c) :
    HasSum (fun v => ∫ σ, c (placeOver v σ)) (∫ w, c w) := by
  simp only [← (measurableEmbedding_placeOver _).integral_map]
  rw [volume_place] at h ⊢
  exact hasSum_integral_measure h

theorem integral_place_le (h : Integrable c) (h0 : 0 ≤ c) : ∫ σ : Embedding, c σ.place ≤ ∫ w, c w :=
  le_hasSum (hasSum_integral_placeOver h) none fun _ _ => integral_nonneg fun _ => h0 _

theorem integrable_of_placeOver (h : ∀ v, Integrable fun σ => c (placeOver v σ))
    (s : Finset (Option Nat.Primes)) (h0 : ∀ v ∉ s, ∀ σ, c (placeOver v σ) = 0) : Integrable c := by
  rw [volume_place]
  refine integrable_sum_measure (fun v => (measurableEmbedding_placeOver v).integrable_map_iff.2 (h v))
    (summable_of_ne_finset_zero (s := s) fun v hv => ?_)
  simp [(measurableEmbedding_placeOver v).integral_map, h0 v hv]

end Embedding
open Theta.Embedding

@[fun_prop] theorem measurable_abs (a : Qbar) : Measurable fun w : Place => w.abs a :=
  let : MeasurableSpace (Option Nat.Primes) := ⊤
  measurable_from_prod_countable_right
    (f := fun w : Option Nat.Primes × Embedding => chosenAbs w.1 (galois w.2 a)) fun v =>
    ((isLocallyConstant_galois a).comp (chosenAbs v)).continuous.measurable

theorem exists_chosenAbs_eq (ℓ : Nat.Primes) [Fact ℓ.1.Prime] :
    ∃ (K : Type) (_ : NormedField K) (_ : NormedAlgebra ℚ_[ℓ.1] K) (ι : Qbar →+* K),
      IsUltrametricDist K ∧ chosenAbs (some ℓ) = NumberField.place ι :=
  have ⟨ι, h⟩ : ∃ ι : Qbar →+* ℂ_[ℓ.1], chosenAbs (some ℓ) = NumberField.place ι := ⟨_, rfl⟩
  ⟨_, _, inferInstance, ι, inferInstance, h⟩

theorem abs_eq_chosenAbs (w : Place) (a : Qbar) : w.abs a = chosenAbs w.1 (w.2 a) := rfl

theorem isNonarchimedean_abs {w : Place} (hw : w.1 ≠ none) : IsNonarchimedean w.abs := by
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hw
  have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  obtain ⟨K, _, _, ι, _, h⟩ := exists_chosenAbs_eq ℓ
  intro a b
  rw [abs_eq_chosenAbs, abs_eq_chosenAbs, abs_eq_chosenAbs, hℓ, h]
  simpa using IsUltrametricDist.norm_add_le_max (ι (w.2 a)) (ι (w.2 b))

theorem chosenAbs_intCast (ℓ : Nat.Primes) (n : ℤ) : chosenAbs (some ℓ) n = padicNorm ℓ n := by
  have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  obtain ⟨K, _, _, ι, _, h⟩ := exists_chosenAbs_eq ℓ
  rw [h, ← Padic.eq_padicNorm, ← norm_algebraMap' K]
  simp only [NumberField.place_apply, map_intCast, Rat.cast_intCast]

theorem chosenAbs_le_one (ℓ : Nat.Primes) {a : Qbar} (ha : IsIntegral ℤ a) : chosenAbs (some ℓ) a ≤ 1 := by
  have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  obtain ⟨K, _, _, ι, _, h⟩ := exists_chosenAbs_eq ℓ
  rw [h, NumberField.place_apply]
  exact (Valuation.integer.integers (NormedField.valuation (K := K))).mem_of_integral
    (map_isIntegral_int ι ha).tower_top

theorem integrable_posLog_abs (a : Qbar) : Integrable fun w : Place => Real.posLog (w.abs a) := by
  classical
  obtain ⟨n, hn, ha⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2
    (Algebra.IsAlgebraic.isAlgebraic a)).exists_integral_multiple
  have hs : {ℓ : Nat.Primes | ℓ.1 ≤ n.natAbs}.Finite :=
    (Set.finite_le_nat _).preimage Nat.Primes.coe_nat_injective.injOn
  refine integrable_of_placeOver (fun v => ?_) hs.toFinset.insertNone ?_
  · exact ((isLocallyConstant_galois a).comp fun b => Real.posLog (chosenAbs v b)
      ).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rintro (_ | ℓ) hℓ σ
  · simp at hℓ
  have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
  have h := chosenAbs_le_one ℓ (map_isIntegral_int (galois σ) ha)
  rw [map_zsmul, zsmul_eq_mul, map_mul, chosenAbs_intCast, (padicNorm.int_eq_one_iff n).2 fun h =>
    hℓ (by simpa using Nat.le_of_dvd (Int.natAbs_pos.2 hn) (Int.natCast_dvd.1 h))] at h
  rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _), abs_placeOver]
  simpa using h

theorem integrable_log_abs (a : Qbar) : Integrable fun w : Place => Real.log (w.abs a) := by
  simpa [Pi.sub_def, Real.posLog_sub_posLog_inv] using
    (integrable_posLog_abs a).sub (integrable_posLog_abs a⁻¹)

theorem integral_log_abs (a : Qbar) : ∫ w : Place, Real.log (w.abs a) = 0 := by
  classical
  let L (a : Qbar) : ℝ := ∫ w : Place, Real.log (w.abs a)
  have hsum (a : Qbar) : L a = ∑' v, ∫ σ, Real.log (chosenAbs v (galois σ a)) :=
    (hasSum_integral_placeOver (integrable_log_abs a)).tsum_eq.symm
  have hmul {a b : Qbar} (ha : a ≠ 0) (hb : b ≠ 0) : L (a * b) = L a + L b := by
    simp [L, Real.log_mul, ha, hb, integral_add, integrable_log_abs]
  have hconj (τ : Embedding) : L (galois τ a) = L a := by
    rw [hsum, hsum]
    exact tsum_congr fun v =>
      integral_mul_right_eq_self (fun σ => Real.log (chosenAbs v (galois σ a))) τ
  have hprime (ℓ : Nat.Primes) : L ℓ.1 = 0 := by
    have : Fact ℓ.1.Prime := ⟨ℓ.2⟩
    have h (q : Nat.Primes) : chosenAbs (some q) ℓ.1 = padicNorm q ℓ.1 := by
      simpa using chosenAbs_intCast q ℓ.1
    have h' : chosenAbs none ℓ.1 = ℓ.1 := by simp [chosenAbs]
    rw [hsum, tsum_eq_sum (s := {none, some ℓ})]
    · simp [h, h']
    rintro (_ | q) hq
    · simp at hq
    have : Fact q.1.Prime := ⟨q.2⟩
    have hq : q.1 ≠ ℓ.1 := fun h => hq (by simp [Nat.Primes.coe_nat_injective h])
    simp [h, padicNorm.padicNorm_of_prime_of_ne hq]
  have hnat (n : ℕ) : L n = 0 := by
    induction n using induction_on_primes with
    | zero => simp [L]
    | one => simp [L]
    | prime_mul ℓ n hℓ ih =>
      obtain rfl | hn := eq_or_ne n 0
      · simp [L]
      rw [Nat.cast_mul, hmul (mod_cast hℓ.ne_zero) (mod_cast hn), ih, add_zero]
      exact hprime ⟨ℓ, hℓ⟩
  have hrat (q : ℚ) (hq : (q : Qbar) ≠ 0) : L q = 0 := by
    have := hmul hq (b := q.den) (by simp)
    rw [hnat, add_zero, show (q * q.den : Qbar) = q.num from mod_cast q.mul_den_eq_num] at this
    obtain ⟨n, hn | hn⟩ := q.num.eq_nat_or_neg <;> rw [← this, hn] <;> simpa [L] using hnat n
  obtain rfl | ha := eq_or_ne a 0
  · simp
  have hprod (m : Multiset Qbar) (hm : ∀ b ∈ m, ∃ τ, galois τ a = b) :
      (m.map (0 - ·)).prod ≠ 0 ∧ L (m.map (0 - ·)).prod = m.card * L a := by
    induction m using Multiset.induction with
    | empty => simp [L]
    | cons b m ih =>
      rw [Multiset.forall_mem_cons] at hm
      obtain ⟨⟨τ, rfl⟩, hm⟩ := hm
      have hb : 0 - galois τ a ≠ 0 := by simpa
      rw [Multiset.map_cons, Multiset.prod_cons, hmul hb (ih hm).1, (ih hm).2,
        show L (0 - galois τ a) = L a by simpa [L] using hconj τ, Multiset.card_cons]
      exact ⟨mul_ne_zero hb (ih hm).1, by push_cast; ring⟩
  have hi := Algebra.IsIntegral.isIntegral (R := ℚ) a
  have hs := IsAlgClosed.splits ((minpoly ℚ a).map (algebraMap ℚ Qbar))
  have := hprod ((minpoly ℚ a).aroots Qbar) fun b hb =>
    minpoly.exists_algEquiv_of_root' hi.isAlgebraic (Polynomial.mem_aroots.1 hb).2
  rw [← hs.eval_eq_prod_roots_of_monic ((minpoly.monic hi).map _), ← hs.natDegree_eq_card_roots,
    Polynomial.eval_zero_map, eq_ratCast, Polynomial.natDegree_map] at this
  simpa [(minpoly.natDegree_pos hi).ne'] using this.2.symm.trans (hrat _ this.1)

end MainClauses.AnabelianReciprocity.Forms.Theta
