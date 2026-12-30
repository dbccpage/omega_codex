import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.InducingCharacter
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnramifiedTrace
open LocalCorrespondence LocalCorrespondence.LF

variable {x y : LocalCorrespondence.LF}

theorem le_one (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} (h : ‖a‖ ≤ 1) : ‖f a‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := ((SymplecticTransfer.isCompact_int x.v).image hf).isBounded.exists_norm_le
  by_contra l
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (not_le.1 l)
  have := hC (f (a ^ k)) ⟨a ^ k, (by
    show ‖a ^ k‖ ≤ 1
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h), rfl⟩
  rw [map_pow, norm_pow] at this
  exact absurd this (not_le.2 hk)

theorem lt_one (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} (h : ‖a‖ < 1) : ‖f a‖ < 1 := by
  have t := (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
  rw [map_zero] at t
  obtain ⟨k, hk⟩ := ((tendsto_zero_iff_norm_tendsto_zero.1 t).eventually (gt_mem_nhds zero_lt_one)).exists
  simp only [Function.comp_apply, map_pow, norm_pow] at hk
  by_contra l
  exact absurd hk (not_lt.2 (one_le_pow₀ (not_lt.1 l)))

theorem le_iff (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} : ‖f a‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  refine ⟨fun h => ?_, le_one f hf⟩
  by_contra h3
  have h0 : a ≠ 0 := fun e => by simp [e] at h3
  have := lt_one f hf (a := a⁻¹) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (not_le.1 h3))
  rw [map_inv₀, norm_inv, inv_lt_one₀ (norm_pos_iff.2 ((map_ne_zero f).2 h0))] at this
  exact absurd h (not_le.2 this)

theorem lt_iff (f : x.K →+* y.K) (hf : Continuous f) {a : x.K} : ‖f a‖ < 1 ↔ ‖a‖ < 1 := by
  refine ⟨fun h => ?_, lt_one f hf⟩
  by_contra h3
  have h0 : a ≠ 0 := fun e => by simp [e] at h3
  have h4 := le_one f hf (a := a⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 h3))
  rw [map_inv₀, norm_inv] at h4
  exact absurd ((one_lt_inv₀ (norm_pos_iff.2 ((map_ne_zero f).2 h0))).2 h) (not_lt.2 h4)

abbrev LocalIntegerRing₂ (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F
abbrev LocalResidueField₄ (x : LocalCorrespondence.LF) := IsLocalRing.ResidueField (LocalIntegerRing₂ x)

theorem mem_localIntegerRing_iff_norm_le_one {a : x.K} : a ∈ LocalIntegerRing₂ x ↔ ‖a‖ ≤ 1 := SymplecticTransfer.mem_int_iff a

theorem isUnit_localIntegerRing_iff_norm_eq_one {r : LocalIntegerRing₂ x} : IsUnit r ↔ ‖(r : x.K)‖ = 1 := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h.exists_left_inv
    have h1 : ‖(s : x.K)‖ * ‖(r : x.K)‖ = 1 := by
      rw [← norm_mul, ← MulMemClass.coe_mul, hs]; simp
    have := mem_localIntegerRing_iff_norm_le_one.1 r.2
    have := mem_localIntegerRing_iff_norm_le_one.1 s.2
    nlinarith [norm_nonneg (r : x.K), norm_nonneg (s : x.K)]
  · intro h
    have h0 : (r : x.K) ≠ 0 := fun e => by simp [e] at h
    exact IsUnit.of_mul_eq_one ⟨(r : x.K)⁻¹, mem_localIntegerRing_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])⟩
      (Subtype.ext (mul_inv_cancel₀ h0))

theorem res_zero {r : LocalIntegerRing₂ x} : IsLocalRing.residue (LocalIntegerRing₂ x) r = 0 ↔ ‖(r : x.K)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_localIntegerRing_iff_norm_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (mem_localIntegerRing_iff_norm_le_one.1 r.2) h, fun h => h.ne⟩

theorem card_residueField_eq_q₂ (x : LocalCorrespondence.LF) : Nat.card (LocalResidueField₄ x) = x.q := by
  obtain ⟨R, hc, hR, hi, hs⟩ := SymplecticTransfer.exists_reps x.v
  have hc' : R.card = x.q := by
    have : (R.card : ℝ) = (x.q : ℝ) := hc
    exact_mod_cast this
  rw [← hc', ← Nat.card_eq_finsetCard]
  refine (Nat.card_eq_of_bijective
    (fun r : R => IsLocalRing.residue (LocalIntegerRing₂ x) ⟨r.1, mem_localIntegerRing_iff_norm_le_one.2 (hR _ r.2)⟩) ⟨fun r s h => ?_, fun c => ?_⟩).symm
  · rw [← sub_eq_zero, ← map_sub, res_zero] at h
    exact Subtype.ext (hi _ r.2 _ s.2 h)
  · obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
    obtain ⟨r, hr, h⟩ := hs _ (mem_localIntegerRing_iff_norm_le_one.1 z.2)
    refine ⟨⟨r, hr⟩, ?_⟩
    rw [← sub_eq_zero, ← map_sub, res_zero]
    show ‖r - (z : x.K)‖ < 1
    rwa [norm_sub_rev]

theorem finite_localResidueField (x : LocalCorrespondence.LF) : Finite (LocalResidueField₄ x) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_residueField_eq_q₂, LocalCorrespondence.LF.q, Ne, Ideal.absNorm_eq_zero_iff]
  exact x.v.ne_bot

def intHom (j : LocalCorrespondence.Ext x y) : LocalIntegerRing₂ x →+* LocalIntegerRing₂ y :=
  (j.f.comp (LocalIntegerRing₂ x).subtype).codRestrict (LocalIntegerRing₂ y).toSubring
    fun a => mem_localIntegerRing_iff_norm_le_one.2 (le_one j.f j.cont (mem_localIntegerRing_iff_norm_le_one.1 a.2))

theorem intHom_coe (j : LocalCorrespondence.Ext x y) (a : LocalIntegerRing₂ x) : (intHom j a : y.K) = j.f a := rfl

theorem intHom_local (j : LocalCorrespondence.Ext x y) : IsLocalHom (intHom j) := by
  constructor
  intro a h
  have h2 : ‖(intHom j a : y.K)‖ = 1 := isUnit_localIntegerRing_iff_norm_eq_one.1 h
  rw [intHom_coe j a] at h2
  have h3 : ‖(a : x.K)‖ = 1 := by
    refine le_antisymm (mem_localIntegerRing_iff_norm_le_one.1 a.2) (le_of_not_gt fun h1 => ?_)
    exact (lt_one j.f j.cont h1).ne h2
  exact isUnit_localIntegerRing_iff_norm_eq_one.2 h3

set_option maxHeartbeats 800000 in
theorem struct (j : LocalCorrespondence.Ext x y) (n : ℕ) (h : ArtinGalois.EllipticWhittakerLocal.UnrExt j n) :
    (∀ z : y.K, ‖z‖ ≤ 1 → ‖j.tr z‖ ≤ 1) ∧ (∃ z : y.K, ‖z‖ ≤ 1 ∧ ‖j.tr z‖ = 1) ∧
      ∀ z : y.K, z ≠ 0 → ∃ a : x.K, ‖z‖ = ‖j.f a‖ := by
  obtain ⟨hd, hn, hq⟩ := h
  let : Algebra x.K y.K := j.f.toAlgebra
  have hfr : Module.finrank x.K y.K = n := hd
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := intHom_local j
  have := finite_localResidueField x
  have := finite_localResidueField y
  let : Algebra (LocalResidueField₄ x) (LocalResidueField₄ y) := (IsLocalRing.ResidueField.map (intHom j)).toAlgebra
  have : Module.Finite (LocalResidueField₄ x) (LocalResidueField₄ y) := Module.Finite.of_finite
  have hrk : Module.finrank (LocalResidueField₄ x) (LocalResidueField₄ y) = n := by
    have h1 : Nat.card (LocalResidueField₄ y) = Nat.card (LocalResidueField₄ x) ^ Module.finrank (LocalResidueField₄ x) (LocalResidueField₄ y) := Module.natCard_eq_pow_finrank
    rw [card_residueField_eq_q₂, card_residueField_eq_q₂, hq] at h1
    have hx : 1 < x.q := by
      have : (1 : ℝ) < (x.q : ℝ) := SymplecticTransfer.one_lt_residueCard₇ (v := x.v)
      exact_mod_cast this
    exact (Nat.pow_right_injective hx h1).symm
  let b : Module.Basis (Fin n) (LocalResidueField₄ x) (LocalResidueField₄ y) := Module.finBasisOfFinrankEq (LocalResidueField₄ x) (LocalResidueField₄ y) hrk
  choose u hu using fun i => IsLocalRing.residue_surjective (b i)
  have res : ∀ c : Fin n → LocalIntegerRing₂ x, IsLocalRing.residue (LocalIntegerRing₂ y) (∑ i, intHom j (c i) * u i)
      = ∑ i, IsLocalRing.residue (LocalIntegerRing₂ x) (c i) • b i := fun c => by
    simp only [map_sum, map_mul, hu, Algebra.smul_def]
    rfl
  have val : ∀ c : Fin n → LocalIntegerRing₂ x,
      ((∑ i, intHom j (c i) * u i : LocalIntegerRing₂ y) : y.K) = ∑ i, j.f (c i) * (u i : y.K) := fun c => by
    push_cast; rfl
  have unit : ∀ a : Fin n → x.K, (∀ i, ‖a i‖ ≤ 1) → ∀ k, ‖a k‖ = 1 → ‖∑ i, j.f (a i) * (u i : y.K)‖ = 1 := by
    intro a ha k hk
    let c : Fin n → LocalIntegerRing₂ x := fun i => ⟨a i, mem_localIntegerRing_iff_norm_le_one.2 (ha i)⟩
    have hv := val c
    refine Eq.trans (congrArg norm hv.symm) (isUnit_localIntegerRing_iff_norm_eq_one.1 ?_)
    by_contra hu'
    have h0 : IsLocalRing.residue (LocalIntegerRing₂ y) (∑ i, intHom j (c i) * u i) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 hu'
    rw [res] at h0
    have := res_zero.1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h0 k)
    exact this.ne hk
  have nrm : ∀ a : Fin n → x.K, a ≠ 0 → ∃ k, (∀ i, ‖a i‖ ≤ ‖a k‖) ∧ 0 < ‖a k‖ ∧
      ‖∑ i, j.f (a i) * (u i : y.K)‖ = ‖j.f (a k)‖ := by
    intro a ha
    obtain ⟨k, hk⟩ := Finite.exists_max fun i => ‖a i‖
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
    have hp : 0 < ‖a k‖ := (norm_pos_iff.2 hi).trans_le (hk i)
    refine ⟨k, hk, hp, ?_⟩
    have h0 : a k ≠ 0 := norm_pos_iff.1 hp
    have e : ∑ i, j.f (a i) * (u i : y.K) = j.f (a k) * ∑ i, j.f (a i / a k) * (u i : y.K) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ h0]
    rw [e, norm_mul, unit (fun i => a i / a k) (fun i => by rw [norm_div, div_le_one hp]; exact hk i) k
      (by rw [norm_div, div_self hp.ne']), mul_one]
  have li : LinearIndependent x.K fun i => (u i : y.K) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hi
    obtain ⟨k, -, hp, hk⟩ := nrm g fun e => hi (congrFun e i)
    have : (0 : ℝ) = ‖j.f (g k)‖ := by
      rw [← hk]
      simp only [Algebra.smul_def] at hg
      erw [hg]
      simp
    exact norm_pos_iff.1 hp ((map_eq_zero j.f).1 (norm_eq_zero.1 this.symm))
  let B : Module.Basis (Fin n) x.K y.K :=
    basisOfLinearIndependentOfCardEqFinrank li (by rw [Fintype.card_fin, hfr])
  have hB : ∀ i, B i = (u i : y.K) := fun i => by simp [B]
  have exp : ∀ z : y.K, ∑ i, j.f (B.repr z i) * (u i : y.K) = z := fun z => by
    conv_rhs => rw [← B.sum_repr z]
    simp only [hB, Algebra.smul_def]
    rfl
  have coef : ∀ z : y.K, ‖z‖ ≤ 1 → ∀ i, ‖B.repr z i‖ ≤ 1 := by
    intro z hz i
    by_cases hzero : B.repr z i = 0
    · simp [hzero]
    · obtain ⟨k, hk, -, he⟩ := nrm (fun i => B.repr z i) fun e => hzero (congrFun e i)
      rw [exp] at he
      exact (hk i).trans ((le_iff j.f j.cont).1 (he ▸ hz))
  have prod : ∀ z : LocalIntegerRing₂ y, ∀ i, ‖(z : y.K) * B i‖ ≤ 1 := fun z i => by
    rw [hB, norm_mul]; exact mul_le_one₀ (mem_localIntegerRing_iff_norm_le_one.1 z.2) (norm_nonneg _) (mem_localIntegerRing_iff_norm_le_one.1 (u i).2)
  let d : LocalIntegerRing₂ y → Fin n → LocalIntegerRing₂ x := fun z i => ⟨B.repr ((z : y.K) * B i) i, mem_localIntegerRing_iff_norm_le_one.2 (coef _ (prod z i) i)⟩
  have trv : ∀ z : LocalIntegerRing₂ y, j.tr z = ((∑ i, d z i : LocalIntegerRing₂ x) : x.K) := fun z => by
    show Algebra.trace x.K y.K (z : y.K) = _
    rw [Algebra.trace_eq_matrix_trace B, Matrix.trace]
    push_cast
    simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, d]
  refine ⟨fun z hz => ?_, ?_, fun z hz => ?_⟩
  · rw [trv ⟨z, mem_localIntegerRing_iff_norm_le_one.2 hz⟩]; exact mem_localIntegerRing_iff_norm_le_one.1 (∑ i, d ⟨z, mem_localIntegerRing_iff_norm_le_one.2 hz⟩ i).2
  · obtain ⟨w, hw⟩ := Algebra.trace_surjective (LocalResidueField₄ x) (LocalResidueField₄ y) 1
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective w
    refine ⟨z, mem_localIntegerRing_iff_norm_le_one.1 z.2, ?_⟩
    rw [trv z, ← isUnit_localIntegerRing_iff_norm_eq_one]
    have e : IsLocalRing.residue (LocalIntegerRing₂ x) (∑ i, d z i) = 1 := by
      rw [← hw, Algebra.trace_eq_matrix_trace b, Matrix.trace, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      let c : Fin n → LocalIntegerRing₂ x := fun k => ⟨B.repr ((z : y.K) * B i) k, mem_localIntegerRing_iff_norm_le_one.2 (coef _ (prod z i) k)⟩
      have hz : (∑ k, intHom j (c k) * u k) = z * u i := Subtype.ext (by
        rw [val]; exact (exp _).trans (by rw [hB]; rfl))
      have h1 := res c
      rw [hz, map_mul, hu] at h1
      rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, h1, b.repr_sum_self]
    by_contra hn'
    rw [(IsLocalRing.residue_eq_zero_iff _).2 hn'] at e
    exact zero_ne_one e
  · obtain ⟨k, -, -, he⟩ := nrm (fun i => B.repr z i) fun e => hz (by
      rw [← exp z]; simp [fun i => congrFun e i])
    exact ⟨_, by rw [← exp z]; exact he⟩

end ArtinGaloisProofs.UnramifiedTrace
