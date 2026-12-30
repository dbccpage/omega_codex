import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Gauss

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open IsLocalRing

namespace Unramified
open MvPolynomial

theorem exists_smooth_relation {p : ℕ} [hp : Fact p.Prime] {ι R : Type} [Field R] [Algebra (ZMod p) R]
    {a : ι → R} (h : ∃ Q : MvPolynomial ι (ZMod p), Q ≠ 0 ∧ aeval a Q = 0) :
    ∃ Q : MvPolynomial ι (ZMod p), aeval a Q = 0 ∧ ∃ i, aeval a (pderiv i Q) ≠ 0 := by
  have : CharP R p := charP_of_injective_algebraMap (algebraMap (ZMod p) R).injective p
  obtain ⟨Q, ⟨h₀, hQ⟩, hmin⟩ := (measure (totalDegree (σ := ι) (R := ZMod p))).wf.has_min
    {Q | Q ≠ 0 ∧ aeval a Q = 0} h
  obtain ⟨i, m, hm, hi⟩ := exists_mem_support_not_dvd_of_forall_totalDegree_le p hp.out
    (fun s hs => by
      apply hs.map_of_injective_injective id (frobenius R p).toAddMonoidHom <;>
        simp [frobenius_def, smul_pow, hp.out.ne_zero])
    (fun P h₁ h₂ => not_lt.1 (hmin P ⟨h₁, h₂⟩)) h₀ hQ
  have hne : pderiv i Q ≠ 0 := by
    obtain ⟨m, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2
      (Nat.one_le_iff_ne_zero.2 fun h : m i = 0 => hi (h ▸ dvd_zero p)))
    refine ne_zero_iff.2 ⟨m, ?_⟩
    rw [coeff_pderiv, add_comm m]
    refine mul_ne_zero (mem_support_iff.1 hm) fun h => hi ((ZMod.natCast_eq_zero_iff _ _).1 ?_)
    simpa [add_comm] using h
  refine ⟨Q, hQ, i, fun h => hmin _ ⟨hne, h⟩ ?_⟩
  obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hne) fun s => s.sum fun _ e => e
  rw [mem_support_iff, coeff_pderiv] at hn
  refine e.trans_lt (lt_of_lt_of_le ?_ (le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hn))))
  simp [Finsupp.sum_add_index']

section Ring
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℤ R] [Algebra ℤ S]

theorem map_aeval_pair (φ : R →+* S) (t x : R) (Q : MvPolynomial (Fin 2) ℤ) :
    φ (aeval ![t, x] Q) = aeval ![φ t, φ x] Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => fin_cases i <;> simp only [map_mul, hP] <;> simp

theorem aeval_pair_mem (A : Subring R) {t x : R} (ht : t ∈ A) (hx : x ∈ A)
    (Q : MvPolynomial (Fin 2) ℤ) : aeval ![t, x] Q ∈ A :=
  map_aeval_pair A.subtype ⟨t, ht⟩ ⟨x, hx⟩ Q ▸ Subtype.property _

theorem exists_aeval_pair_eq (A : Subring R) {t x y : R} (ht : t ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (Q : MvPolynomial (Fin 2) ℤ) : ∃ r ∈ A, aeval ![t, y] Q =
      aeval ![t, x] Q + (aeval ![t, x] (pderiv 1 Q) + r * (y - x)) * (y - x) := by
  induction Q using MvPolynomial.induction_on with
  | C n => exact ⟨0, zero_mem _, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨r, hr, hP⟩ := hP
    obtain ⟨s, hs, hQ⟩ := hQ
    exact ⟨r + s, add_mem hr hs, by simp only [map_add, hP, hQ]; ring⟩
  | mul_X P i hP =>
    obtain ⟨r, hr, hP⟩ := hP
    fin_cases i
    · exact ⟨r * t, mul_mem hr ht, by simp [hP]; ring⟩
    · exact ⟨r * y + aeval ![t, x] (pderiv 1 P), add_mem (mul_mem hr hy) (aeval_pair_mem A ht hx _),
        by simp [hP]; ring⟩

theorem derivation_aeval_pair {k : Type} [CommRing k] [Algebra k R] (d : Derivation k R R) (t x : R)
    (Q : MvPolynomial (Fin 2) ℤ) : d (aeval ![t, x] Q) =
      aeval ![t, x] (pderiv 0 Q) * d t + aeval ![t, x] (pderiv 1 Q) * d x := by
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]; ring
  | mul_X P i hP => fin_cases i <;> simp [hP] <;> ring

end Ring

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {z v : ValuationSubring X.Ω} {t x : X.Ω}

theorem not_algebraicIndependent (a : Fin 2 → X.Ω) : ¬ AlgebraicIndependent X.k a := fun h => by
  obtain ⟨t, -, _⟩ := X.isCurve.finite
  have : Algebra.IsAlgebraic (Algebra.adjoin X.k {t}) X.F :=
    IntermediateField.isAlgebraic_adjoin_iff_top.1 inferInstance
  have h := h.cardinalMk_le_trdeg
  rw [← trdeg_add_eq X.k X.F, trdeg_eq_zero (R := X.F), add_zero] at h
  simpa using h.trans (Algebra.IsAlgebraic.trdeg_le_cardinalMk X.k {t})

theorem exists_residue_relation (hv : X.IsPadic v) [Algebra (ZMod p) (ResidueField v)] (a : Fin 2 → v) :
    ∃ Q : MvPolynomial (Fin 2) (ZMod p), Q ≠ 0 ∧ aeval (residue v ∘ a) Q = 0 := by
  have := hv.charP
  let _ : Algebra ℤ_[p] X.k := ((algebraMap ℚ_[p] X.k).comp (algebraMap _ _)).toAlgebra
  let _ : Algebra ℤ_[p] X.Ω := ((algebraMap X.k X.Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℤ_[p] ℚ_[p] X.k := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic ℤ_[p] X.k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ_[p])).2 inferInstance
  have h : ¬ AlgebraicIndependent ℤ_[p] (v.subtype ∘ a) := fun h =>
    not_algebraicIndependent _ (h.extendScalars X.k)
  simp only [algebraicIndependent_iff, not_forall] at h
  obtain ⟨P, hP, h₀⟩ := h
  obtain ⟨n, Q, hQ, rfl⟩ := WfDvdMonoid.max_power_factor' (x := C (p : ℤ_[p])) h₀ fun h =>
    PadicInt.p_nonunit (p := p) (by simpa using h.map constantCoeff)
  have hker (r : ℤ_[p]) : PadicInt.toZMod r = 0 ↔ (p : ℤ_[p]) ∣ r := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  refine ⟨map PadicInt.toZMod Q, mt (C_dvd_iff_map_hom_eq_zero _ _ hker Q).2 hQ, ?_⟩
  let φ : ℤ_[p] →+* v := (algebraMap ℤ_[p] X.Ω).codRestrict v fun r => (hv r).2 r.2
  have hφ : (algebraMap (ZMod p) (ResidueField v)).comp PadicInt.toZMod = (residue v).comp φ := by
    ext r
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective (PadicInt.toZMod r)
    obtain ⟨s, hs⟩ := (hker (r - m)).1 (by simp [hm])
    simp [eq_add_of_sub_eq hs]
  have hQa : eval₂ φ a Q = 0 := v.subtype_injective <| by
    rw [eval₂_comp_left, map_zero]
    rw [map_mul] at hP
    exact (mul_eq_zero.1 hP).resolve_left (by simp [(Fact.out : p.Prime).ne_zero])
  rw [aeval_def, eval₂_map, hφ, ← eval₂_comp_left, hQa, map_zero]

theorem exists_separable_relation {ht : IsParameter z t} (hv : IsGaussPoint ht v) (htv : t ∈ v)
    (hx : x ∈ ht.bounded) (hxv : x ∈ v) : ∃ Q : MvPolynomial (Fin 2) ℤ,
      v.valuation (aeval ![t, x] Q) < 1 ∧ v.valuation (aeval ![t, x] (pderiv 1 Q)) = 1 := by
  have := hv.isPadic.charP
  let _ := ZMod.algebra (ResidueField v) p
  obtain ⟨Q, hQ, i, hi⟩ :=
    exists_smooth_relation (exists_residue_relation hv.isPadic ![⟨t, htv⟩, ⟨x, hxv⟩])
  obtain ⟨Q, rfl⟩ := map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q
  have key (P : MvPolynomial (Fin 2) ℤ) :
      aeval (residue v ∘ ![⟨t, htv⟩, ⟨x, hxv⟩]) (map (Int.castRingHom (ZMod p)) P) = 0 ↔
        v.valuation (aeval ![t, x] P) < 1 := by
    rw [aeval_def, eval₂_map, Subsingleton.elim (RingHom.comp _ _) ((residue v).comp (algebraMap ℤ v)),
      ← eval₂_comp_left, residue_eq_zero_iff, v.valuation_lt_one_iff]
    exact (congrArg (v.valuation · < 1) (map_aeval_pair v.subtype ⟨t, htv⟩ ⟨x, hxv⟩ P)).to_iff
  rw [key] at hQ
  rw [pderiv_map, Ne, key] at hi
  refine ⟨Q, hQ, ((v.valuation_le_one_iff _).2 (aeval_pair_mem v.toSubring htv hxv _)).eq_of_not_lt
    fun h => ?_⟩
  fin_cases i
  · have e := derivation_aeval_pair (derivation t) t x Q
    rw [derivation_self ht.transcendental, mul_one] at e
    refine hi ((congrArg v.valuation (eq_sub_of_add_eq e.symm)).trans_lt (v.valuation.map_sub_lt ?_ ?_))
    · exact (hv.valuation_derivation_le
        (Subfield.subset_closure (aeval_pair_mem _ ht.self_mem_bounded hx Q))).trans_lt hQ
    · rw [map_mul]
      exact mul_lt_one_of_lt_of_le h ((hv.valuation_derivation_le (Subfield.subset_closure hx)).trans
        ((v.valuation_le_one_iff _).2 hxv))
  · exact hi h

theorem exists_subring (ht : IsParameter z t) (K : IntermediateField X.k X.constants) :
    ∃ A : Subring X.Ω, (∀ f, f ∈ A ↔ f ∈ ht.bounded ∧ ∀ i, taylorCoeff z t f i ∈ K) ∧ t ∈ A ∧
      ∀ a ∈ K, (a : X.Ω) ∈ A := by
  let φ : K →+* ℂ_[p] := (toComplex X).comp (algebraMap K X.constants)
  let B := ((PowerSeries.map φ).range.comap ht.expansionHom).map (germs z).subtype
  have hB {f} (hf : f ∈ ht.bounded) (P) (h : PowerSeries.map φ P = expansion z t f) :
      f ∈ ht.bounded ⊓ B := ⟨hf, ⟨f, hf.1⟩, ⟨P, h⟩, rfl⟩
  refine ⟨ht.bounded ⊓ B, fun f => ⟨?_, fun h => hB h.1 (.mk fun i => ⟨_, h.2 i⟩) ?_⟩,
    hB ht.self_mem_bounded .X ?_, fun a ha => hB (ht.constant_mem_bounded a) (.C ⟨a, ha⟩) ?_⟩
  · rintro ⟨hf, f, ⟨P, hP⟩, rfl⟩
    refine ⟨hf, fun i => ?_⟩
    have e := congrArg (PowerSeries.coeff i) hP
    rw [PowerSeries.coeff_map, ht.expansionHom_apply, coeff_expansion] at e
    exact (toComplex X).injective e ▸ (PowerSeries.coeff i P).2
  · ext i
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, coeff_expansion]
    rfl
  · rw [PowerSeries.map_X, ht.expansion_self]
  · rw [PowerSeries.map_C, ht.expansion_constant]
    rfl

end Unramified

open Unramified in
theorem IsGaussPoint.apply_eq_of_inertial {p : ℕ} [Fact p.Prime] {X : Curve p}
    {z v : ValuationSubring X.Ω} {t s : X.Ω} {ht : IsParameter z t} (hv : IsGaussPoint ht v)
    {σ : X.Galois} (hσ : Inertial v σ) (hc : ∀ a : X.constants, σ a = a) (hσt : σ t = t)
    (hs : s ∈ ht.bounded) (hσs : σ s ∈ ht.bounded) (hsv : s ∈ v) : σ s = s := by
  have htv : t ∈ v := (hv.mem_iff ht.self_mem_bounded).2 fun i => by
    rw [ht.expansion_self, PowerSeries.coeff_X]
    split_ifs <;> simp
  have : FiniteDimensional X.F (IntermediateField.adjoin X.F {s, σ s}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨K, _, hK⟩ := exists_taylorCoeff_mem ht.isPlace t (IntermediateField.adjoin X.F {s, σ s})
  obtain ⟨A, hA, htA, hKA⟩ := exists_subring ht K
  have hval {f} (hf : f ∈ A) : ∃ a ∈ K, v.valuation a = v.valuation f := by
    obtain ⟨i, hi⟩ := (hv.isGreatest f ((hA f).1 hf).1).1
    exact ⟨_, ((hA f).1 hf).2 i, hi⟩
  let I := {f // f ∈ A ∧ σ f ∈ A ∧ f ∈ v}
  let s' : I := ⟨s, (hA _).2 ⟨hs, hK _ (IntermediateField.subset_adjoin _ _ (by simp))⟩,
    (hA _).2 ⟨hσs, hK _ (IntermediateField.subset_adjoin _ _ (by simp))⟩, hsv⟩
  have : Nonempty I := ⟨s'⟩
  obtain ⟨⟨x, hx, hσx, hxv⟩, hmax⟩ :
      ∃ x : I, ∀ y : I, v.valuation (σ y.1 - y.1) ≤ v.valuation (σ x.1 - x.1) := by
    choose a ha e using fun f : I => hval (sub_mem f.2.2.1 f.2.1)
    obtain ⟨x, hx⟩ := exists_norm_max K ha (M := 1) fun f =>
      ((mem_nonunits_iff_norm_lt hv.isPadic _).1 ((e f).trans_lt (hσ.2 _ f.2.2.2))).le
    exact ⟨x, fun y => by rw [← e, ← e]; exact (valuation_le_iff_norm_le hv.isPadic _ _).2 (hx y)⟩
  by_contra hne
  have hpos : 0 < v.valuation (σ x - x) :=
    (v.valuation.pos_iff.2 (sub_ne_zero.2 hne)).trans_le (hmax s')
  obtain ⟨y, hy, hσy, hlt, he⟩ : ∃ y ∈ A, σ y ∈ A ∧ v.valuation y < 1 ∧
      v.valuation (σ y - y) = v.valuation (σ x - x) := by
    obtain ⟨Q, hQ, hQ'⟩ := exists_separable_relation hv htv ((hA x).1 hx).1 hxv
    have e : σ (MvPolynomial.aeval ![t, x] Q) = MvPolynomial.aeval ![σ t, σ x] Q :=
      map_aeval_pair (σ : X.Ω →+* X.Ω) t x Q
    rw [hσt] at e
    obtain ⟨r, hr, e'⟩ := exists_aeval_pair_eq v.toSubring htv hxv ((hσ.1 x).2 hxv) Q
    refine ⟨_, aeval_pair_mem A htA hx Q, e ▸ aeval_pair_mem A htA hσx Q, hQ, ?_⟩
    rw [e, e', add_sub_cancel_left, map_mul, v.valuation.map_add_eq_of_lt_left, hQ', one_mul]
    rw [hQ', mul_comm, map_mul]
    exact mul_lt_one_of_lt_of_le (hσ.2 x hxv) ((v.valuation_le_one_iff _).2 hr)
  have hy₀ : 0 < v.valuation y := v.valuation.pos_iff.2 fun h => hpos.ne (by simpa [h] using he)
  obtain ⟨a, ha, hay⟩ := hval hy
  have hinv : (a : X.Ω)⁻¹ ∈ A := hKA _ (inv_mem ha)
  have e : σ (y * (a : X.Ω)⁻¹) = σ y * (a : X.Ω)⁻¹ := by rw [map_mul, map_inv₀, hc]
  have h := hmax ⟨y * (a : X.Ω)⁻¹, mul_mem hy hinv, e ▸ mul_mem hσy hinv,
    (v.valuation_le_one_iff _).1 (by rw [map_mul, map_inv₀, hay, mul_inv_cancel₀ hy₀.ne'])⟩
  dsimp only at h
  rw [e, ← sub_mul, map_mul, map_inv₀, hay, he, mul_inv_le_iff₀ hy₀] at h
  exact h.not_gt (mul_lt_of_lt_one_right hpos hlt)

end MainClauses.AnabelianReciprocity.PadicSection.Forms
