import Gln.AnabelianGeometry.PadicSection.Excision.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal

namespace TypeTwo
open IsLocalRing
open Polynomial (aeval)

section General
variable {E Ω K : Type} [Field E] [Field Ω] [Algebra E Ω] [Field K] {v : ValuationSubring Ω}

theorem residue_eq_iff {a b : v} : residue v a = residue v b ↔ v.valuation (a.1 - b.1) < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, v.valuation_lt_one_iff]
  rfl

theorem residue_ne_zero_iff {a : v} : residue v a ≠ 0 ↔ v.valuation a.1 = 1 := by
  rw [residue_ne_zero_iff_isUnit, v.valuation_eq_one_iff]

theorem exists_valuation_aeval_eq [Algebra K (ResidueField v)]
    (hK : ∀ (a : E) (h : algebraMap E Ω a ∈ v), ∃ b : K, algebraMap K _ b = residue v ⟨_, h⟩) {t : v}
    (ht : Transcendental K (residue v t)) {P : Polynomial E} (hP : P ≠ 0) :
    ∃ c : E, c ≠ 0 ∧ v.valuation (aeval t.1 P) = v.valuation (algebraMap E Ω c) := by
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image
    (fun i => v.valuation (algebraMap E Ω (P.coeff i))) (Polynomial.support_nonempty.2 hP)
  have hc := Polynomial.mem_support_iff.1 hj
  have hmem (i : ℕ) : algebraMap E Ω (P.coeff i / P.coeff j) ∈ v := by
    by_cases hi : P.coeff i = 0
    · simp [hi]
    rw [← v.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax i (Polynomial.mem_support_iff.2 hi)) zero_le
  choose b hb using fun i => hK _ (hmem i)
  have hunit : residue v (∑ i ∈ P.support, ⟨_, hmem i⟩ * t ^ i) ≠ 0 := fun h => by
    refine ht ⟨∑ i ∈ P.support, .monomial i (b i), fun h0 => ?_, by simpa [hb] using h⟩
    have hbj : b j = 0 := by simpa [Polynomial.coeff_monomial, hc] using congrArg (·.coeff j) h0
    refine (residue_ne_zero_iff (a := ⟨_, hmem j⟩)).2 (by simp [hc]) ?_
    rw [← hb, hbj, map_zero]
  refine ⟨_, hc, eq_of_div_eq_one ?_⟩
  rw [← residue_ne_zero_iff.1 hunit, ← map_div₀]
  congr 1
  simp [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_div,
    div_mul_eq_mul_div]

theorem exists_pow_eq_zpow {A : Type} [CommRing A] [Algebra A Ω] {g : v.ValueGroup} (hg : g ≠ 0)
    (hA : ∀ a : A, a ≠ 0 → ∃ m : ℤ, v.valuation (algebraMap A Ω a) = g ^ m) {f : Ω} (h0 : f ≠ 0)
    (hf : IsAlgebraic A f) : ∃ (n : ℕ) (m : ℤ), n ≠ 0 ∧ v.valuation f ^ n = g ^ m := by
  obtain ⟨P, hP, hroot⟩ := hf
  by_contra! h
  have hf0 : v.valuation f ≠ 0 := by simpa using h0
  choose! m hm using fun i (hi : i ∈ P.support) => hA _ (Polynomial.mem_support_iff.1 hi)
  have hne {i j : ℕ} (hij : i < j) : g ^ m i * v.valuation f ^ i ≠ g ^ m j * v.valuation f ^ j := by
    refine fun e => h (j - i) (m i - m j) (by omega) ?_
    rw [pow_sub₀ _ hf0 hij.le, zpow_sub₀ hg, ← div_eq_mul_inv,
      div_eq_div_iff (pow_ne_zero _ hf0) (zpow_ne_zero _ hg), e, mul_comm]
  obtain ⟨j, hj, hmax⟩ := P.support.exists_max_image (fun i => g ^ m i * v.valuation f ^ i)
    (Polynomial.support_nonempty.2 hP)
  have hsum := congrArg v.valuation hroot
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum,
    v.valuation.map_sum_eq_of_lt hj, map_mul, map_pow, hm j hj, map_zero] at hsum
  · exact mul_ne_zero (zpow_ne_zero _ hg) (pow_ne_zero _ hf0) hsum
  intro i hi
  obtain ⟨hi, hij⟩ := Finset.mem_sdiff.1 hi
  simp only [map_mul, map_pow, hm i hi, hm j hj]
  exact (hmax i hi).lt_of_ne
    ((lt_or_gt_of_ne (Finset.notMem_singleton.1 hij)).elim hne fun h => (hne h).symm)

variable (E v) in
def residueSubfield : Subfield (ResidueField v) where
  toSubring := ((algebraMap E Ω).range.comap v.subtype).map (residue v)
  inv_mem' := by
    rintro _ ⟨a, ⟨e, he⟩, rfl⟩
    by_cases h : residue v a = 0
    · exact ⟨a, ⟨e, he⟩, by simp [h]⟩
    obtain ⟨b, hb⟩ := ((residue_ne_zero_iff_isUnit a).1 h).exists_right_inv
    refine ⟨b, ⟨e⁻¹, ?_⟩, eq_inv_of_mul_eq_one_right (by rw [← map_mul, hb, map_one])⟩
    rw [map_inv₀, he]
    exact inv_eq_of_mul_eq_one_right (congrArg Subtype.val hb)

theorem residue_mem_residueSubfield {a : v} :
    residue v a ∈ residueSubfield E v ↔ ∃ e : E, v.valuation (a.1 - algebraMap E Ω e) < 1 := by
  constructor
  · rintro ⟨b, ⟨e, he⟩, h⟩
    exact ⟨e, he ▸ residue_eq_iff.1 h.symm⟩
  · rintro ⟨e, he⟩
    have : algebraMap E Ω e ∈ v := by simpa using sub_mem a.2 (v.mem_of_valuation_le_one _ he.le)
    exact ⟨⟨_, this⟩, ⟨e, rfl⟩, (residue_eq_iff.2 he).symm⟩

theorem residue_algebraMap_mem (a : E) (h : algebraMap E Ω a ∈ v) :
    residue v ⟨_, h⟩ ∈ residueSubfield E v := ⟨_, ⟨a, rfl⟩, rfl⟩

instance instIsAlgebraicSubtypeResidueFieldMemValuationSubringSubfieldResidueSubfield [Algebra.IsAlgebraic E Ω] : Algebra.IsAlgebraic (residueSubfield E v) (ResidueField v) := by
  refine ⟨residue_surjective.forall.2 fun t => by_contra fun ht => ?_⟩
  obtain ⟨P, hP, h⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) t.1
  obtain ⟨c, hc, e⟩ := exists_valuation_aeval_eq
    (fun a h => ⟨⟨_, residue_algebraMap_mem a h⟩, rfl⟩) ht hP
  exact hc (by simpa [h] using e.symm)

theorem exists_pow_mem_residueSubfield [Normal E Ω] (p : ℕ) [Fact p.Prime] [CharP (ResidueField v) p]
    {a : v} (ha : ∀ σ : Ω ≃ₐ[E] Ω, (∀ x, σ x ∈ v ↔ x ∈ v) → σ a = a) :
    ∃ e : ℕ, residue v a ^ p ^ e ∈ residueSubfield E v := by
  classical
  let L := AlgebraicClosure (ResidueField v)
  have key (θ θ' : ResidueField v →ₐ[residueSubfield E v] L) : θ' (residue v a) = θ (residue v a) := by
    obtain ⟨σ, hσ, h⟩ := exists_conj_residue (F := E) (w := v) (fun _ => Iff.rfl)
      (θ.toRingHom.comp (residue v)) (θ'.toRingHom.comp (residue v)) fun b hb =>
        (θ.commutes ⟨_, residue_algebraMap_mem b hb⟩).trans (θ'.commutes _).symm
    simpa [ha σ hσ] using h a
  have hroots := Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := residueSubfield E v) L
    (residue v a)
  have : (minpoly (residueSubfield E v) (residue v a)).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed L, Finset.card_eq_one]
    refine ⟨IsScalarTower.toAlgHom (residueSubfield E v) _ L (residue v a), ?_⟩
    rw [← Finset.coe_eq_singleton, ← Polynomial.rootSet_def, ← hroots]
    exact Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, rfl⟩, Set.forall_mem_range.2 (key _)⟩
  obtain ⟨e, b, hb⟩ := (minpoly.natSepDegree_eq_one_iff_pow_mem p).1 this
  exact ⟨e, hb ▸ b.2⟩

theorem exists_root_near [IsAlgClosed Ω] {n : ℕ} (hn : n ≠ 0) {s u : Ω}
    (h : v.valuation (s ^ n - u) < 1) : ∃ r, r ^ n = u ∧ v.valuation (s - r) < 1 := by
  by_contra! hr
  have e := (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C u hn) s
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at e
  rw [e, map_multiset_prod, Multiset.map_map] at h
  exact h.not_ge (Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 fun r hm =>
    hr r ((Polynomial.mem_nthRoots hn.bot_lt).1 hm)))

end General

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W : X.Cover} {v : ValuationSubring X.Ω}

theorem valuation_padic (hv : X.IsPadic v) {c : ℚ_[p]} (hc : c ≠ 0) :
    v.valuation (algebraMap X.k X.Ω (algebraMap ℚ_[p] X.k c)) = v.valuation (p : X.Ω) ^ c.valuation := by
  let φ := (algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)
  have hp : (p : ℚ_[p]) ^ c.valuation ≠ 0 := zpow_ne_zero _ (NeZero.ne _)
  have key {a b : ℚ_[p]} (hb : b ≠ 0) (h : ‖a‖ = ‖b‖) : v.valuation (φ a) ≤ v.valuation (φ b) := by
    rw [← div_le_one₀ (v.valuation.pos_iff.2 (by simpa using hb)), ← map_div₀, ← map_div₀,
      v.valuation_le_one_iff]
    exact (hv _).2 (by simp [h, hb])
  have h : ‖c‖ = ‖(p : ℚ_[p]) ^ c.valuation‖ := by
    rw [Padic.norm_eq_zpow_neg_valuation hc, Padic.norm_p_zpow]
  simpa [φ] using (key hp h).antisymm (key hc h.symm)

theorem exists_pow_mem (hv : X.IsPadic v) {a : v} (ha : ∀ σ ∈ decomposition W v, σ a = a) :
    ∃ e : ℕ, residue v a ^ p ^ e ∈ residueSubfield W v := by
  have := hv.charP
  exact exists_pow_mem_residueSubfield p fun σ hσ =>
    ha (σ.restrictScalars X.F) ⟨fun x => σ.commutes x, smul_eq_iff_forall.2 hσ⟩

end TypeTwo

open TypeTwo IsLocalRing

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W : X.Cover} {v : ValuationSubring X.Ω} {f s : X.Ω}
  {n : ℕ}

theorem exists_pow_valuation_eq (hv : X.IsTypeTwo v) (hf : f ≠ 0) :
    ∃ (n : ℕ) (m : ℤ), n ≠ 0 ∧ v.valuation f ^ n = v.valuation (p : X.Ω) ^ m := by
  obtain ⟨t, ht⟩ := hv.transcendental
  lift t to v using v.mem_of_valuation_le_one _ (by simpa using (ht _ Polynomial.monic_X).le)
  have := hv.isPadic.charP
  let := ZMod.algebra (ResidueField v) p
  let := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  have hres : Transcendental (ZMod p) (residue v t) := fun h => by
    obtain ⟨Q, hQ, h0⟩ := h.isIntegral
    obtain ⟨P, rfl, -, hP⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective Q) hQ
    rw [Polynomial.eval₂_map] at h0
    refine (residue_ne_zero_iff (a := Polynomial.aeval t P)).2 ?_ ?_
    · exact (congrArg _ (Polynomial.aeval_algHom_apply v.subtype.toIntAlgHom t P).symm).trans (ht P hP)
    · rw [Polynomial.aeval_def, Polynomial.hom_eval₂, ← h0]
      exact congrArg (P.eval₂ · _) (RingHom.ext_int _ _)
  have hK (a : ℚ_[p]) (h : algebraMap ℚ_[p] X.Ω a ∈ v) :
      ∃ b : ZMod p, algebraMap _ _ b = residue v ⟨_, h⟩ := by
    let a' : ℤ_[p] := ⟨a, (hv.isPadic a).1 h⟩
    let φ : ℤ_[p] →+* ResidueField v := (residue v).comp
      (((algebraMap ℚ_[p] X.Ω).comp PadicInt.Coe.ringHom).codRestrict v fun b => (hv.isPadic _).2 b.2)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (a'.appr_spec 1)
    have : φ a' = a'.appr 1 := by simpa [sub_eq_zero] using congrArg φ hb
    exact ⟨a'.appr 1, (map_natCast _ _).trans this.symm⟩
  have htr : Transcendental ℚ_[p] t.1 := fun ⟨P, hP, h⟩ => by
    obtain ⟨c, hc, e⟩ := exists_valuation_aeval_eq hK hres hP
    exact hc (by simpa [h] using e.symm)
  have hk := htr.extendScalars X.k
  have hbasis : IsTranscendenceBasis X.k fun _ : Unit => t.1 := by
    rw [(algebraicIndependent_unique_type_iff.2 hk).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact X.isCurve.isAlgebraic_adjoin hk
  have halg := ((Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ_[p] X.k).2 hbasis).isAlgebraic
  refine exists_pow_eq_zpow (by simpa using NeZero.ne p) (fun ⟨a, ha⟩ h0 => ?_) hf (halg.isAlgebraic f)
  have ha' := ha
  rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at ha'
  obtain ⟨P, rfl⟩ := ha'
  obtain ⟨c, hc, e⟩ := exists_valuation_aeval_eq hK hres (P := P)
    fun h => h0 (Subtype.ext (by simp [h]))
  exact ⟨_, e.trans (valuation_padic hv.isPadic hc)⟩

theorem exists_constant_valuation_eq (hv : X.IsTypeTwo v) (f : X.Ω) :
    ∃ c, IsAlgebraic X.k c ∧ v.valuation f = v.valuation c := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, isAlgebraic_zero, rfl⟩
  obtain ⟨n, m, hn, h⟩ := exists_pow_valuation_eq hv hf
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap X.k X.Ω (p ^ m)) hn.bot_lt
  refine ⟨c, .of_pow hn.bot_lt (hc ▸ isAlgebraic_algebraMap _), (pow_left_inj₀ zero_le zero_le hn).1 ?_⟩
  rw [h, ← map_pow, hc]
  simp

theorem eq_of_pow_eq_of_valuation_lt (hv : X.IsPadic v) (hn : ¬ p ∣ n) (h : f ^ n = s ^ n)
    (hlt : v.valuation (f - s) < v.valuation s) : f = s := by
  have := hv.charP
  have h0 : s ≠ 0 := by rintro rfl; simp at hlt
  have h1 : v.valuation (f / s - 1) < 1 := by
    rwa [div_sub_one h0, map_div₀, div_lt_one₀ (v.valuation.pos_iff.2 h0)]
  let ζ : v := ⟨f / s, by simpa using add_mem (v.mem_of_valuation_le_one _ h1.le) v.one_mem⟩
  have hres : residue v ζ = residue v 1 := residue_eq_iff.2 h1
  have hpow : ζ ^ n = 1 := Subtype.ext (by simp [ζ, div_pow, h, h0])
  have e := geom_sum_mul ζ n
  rw [hpow, sub_self, mul_eq_zero, sub_eq_zero] at e
  refine eq_of_div_eq_one (congrArg Subtype.val (e.resolve_left fun e => hn ?_))
  simpa [hres, CharP.cast_eq_zero_iff _ p] using congrArg (residue v) e

theorem TypeTwo.apply_eq_mul (hv : X.IsPadic v) (hn : ¬ p ∣ n) (hs : s ^ n ∈ W) {σ : X.Galois}
    (hσ : σ ∈ decomposition W v) {ζ : X.Ω} (hζ : ζ ^ n = 1) (hf : σ f = ζ * f)
    (h : v.valuation (s - f) < v.valuation s) : σ s = ζ * s := by
  have h1 : v.valuation ζ = 1 :=
    (pow_left_inj₀ zero_le zero_le (n := n) (by rintro rfl; simp at hn)).1 (by simp [← map_pow, hζ])
  refine eq_of_pow_eq_of_valuation_lt hv hn ?_ ?_
  · rw [mul_pow, hζ, one_mul, ← map_pow]
    exact hσ.1 ⟨_, hs⟩
  · rw [show σ s - ζ * s = σ (s - f) - ζ * (s - f) by rw [map_sub, hf]; ring, map_mul, h1, one_mul]
    exact v.valuation.map_sub_lt (by rwa [valuation_apply_of_smul_eq hσ.2]) (by simpa [h1] using h)

theorem forall_apply_eq_iff (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n) (h0 : s ≠ 0)
    (hs : s ^ n ∈ W) :
    (∀ σ ∈ decomposition W v, σ s = s) ↔ ∃ h ∈ W, v.valuation (s - h) < v.valuation s := by
  refine ⟨fun hfix => ?_, fun ⟨h, hh, hlt⟩ σ hσ => (apply_eq_mul hv.isPadic hn hs hσ (one_pow n)
    ((hσ.1 ⟨h, hh⟩).trans (one_mul _).symm) hlt).trans (one_mul _)⟩
  obtain ⟨c, hc, hsc⟩ := exists_constant_valuation_eq hv s
  have hcW := hW (mem_geometric_of_isAlgebraic hc)
  have hc0 : c ≠ 0 := by rintro rfl; simp [h0] at hsc
  have h1 : v.valuation (s / c) = 1 := by simp [hsc, hc0]
  let a : v := ⟨s / c, v.mem_of_valuation_le_one _ h1.le⟩
  obtain ⟨e, he⟩ := exists_pow_mem (W := W) hv.isPadic (a := a) fun σ hσ =>
    (map_div₀ σ s c).trans (congrArg₂ _ (hfix σ hσ) (hσ.1 ⟨c, hcW⟩))
  have hpow : residue v a ^ n ∈ residueSubfield W v :=
    ⟨a ^ n, ⟨⟨_, div_mem hs (pow_mem hcW n)⟩, (div_pow s c n).symm⟩, map_pow _ _ _⟩
  obtain ⟨i, j, hij⟩ := (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn).pow_left e).isCoprime
  have hmem := mul_mem (zpow_mem he i) (zpow_mem hpow j)
  rw [← zpow_natCast, ← zpow_natCast _ n, ← zpow_mul', ← zpow_mul',
    ← zpow_add₀ (residue_ne_zero_iff.2 h1), hij, zpow_one] at hmem
  obtain ⟨h, hh⟩ := residue_mem_residueSubfield.1 hmem
  refine ⟨c * h, mul_mem hcW h.2, ?_⟩
  rwa [hsc, ← div_lt_one₀ (v.valuation.pos_iff.2 hc0), ← map_div₀, ← div_sub' hc0]

theorem exists_eigenvector {D : Subgroup X.Galois} (hD : IsClosed (D : Set X.Galois))
    (hg : D ≤ X.geometric.fixingSubgroup) (χ : D →* X.Ω) (hχ : IsLocallyConstant χ) :
    ∃ s : X.Ω, s ≠ 0 ∧ ∀ σ : D, σ.1 s = χ σ * s := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have : Finite (D ⧸ χ.ker) := χ.ker.quotient_finite_of_isOpen (hχ.isOpen_fiber 1)
  let := Fintype.ofFinite (D ⧸ χ.ker)
  have hne (σ : D) : χ σ ≠ 0 := ((Group.isUnit σ).map χ).ne_zero
  have hconst (σ τ : D) : σ.1 (χ τ) = χ τ := mem_fixingSubgroup_geometric.1 (hg σ.2) _
    (isAlgebraic_of_pow_eq_one χ.ker.index_ne_zero_of_finite
      ((map_pow χ τ _).symm.trans (χ.ker.pow_index_mem τ)))
  let N : ClosedSubgroup X.Galois :=
    ⟨χ.ker.map D.subtype, hD.isClosedMap_subtype_val _ (hχ.isClosed_fiber 1)⟩
  let M : X.Cover := .fixedField N.1
  let ι (q : D ⧸ χ.ker) : M →* X.Ω := (q.out.1 : X.Ω →* X.Ω).comp (algebraMap M X.Ω : M →* X.Ω)
  have hι : Function.Injective ι := fun q q' h => by
    rw [← q.out_eq, ← q'.out_eq]
    refine QuotientGroup.eq.2 ((Subgroup.mem_map_iff_mem D.subtype_injective).1
      ((InfiniteGalois.fixingSubgroup_fixedField N).le fun x => ?_))
    exact q.out.1.symm_apply_eq.2 (DFunLike.congr_fun h x).symm
  obtain ⟨θ, hθ⟩ : ∃ θ : M, ∑ q : D ⧸ χ.ker, (χ q.out)⁻¹ * q.out.1 θ ≠ 0 := by
    by_contra! h
    exact inv_ne_zero (hne _) (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom M X.Ω).comp ι hι) (fun q => (χ q.out)⁻¹)
      (funext fun θ => by simpa [ι] using h θ) 1)
  refine ⟨_, hθ, fun σ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft (σ : D ⧸ χ.ker)) _ _ fun q => ?_
  obtain ⟨τ, hτ⟩ := QuotientGroup.mk_out_eq_mul χ.ker (σ * q.out)
  rw [QuotientGroup.mk_mul, QuotientGroup.out_eq'] at hτ
  have hτθ : τ.1.1 θ = θ := θ.2 ⟨_, τ.1, τ.2, rfl⟩
  simp only [Equiv.coe_mulLeft, hτ, map_mul, map_inv₀, hconst, show χ τ = 1 from τ.2,
    Subgroup.coe_mul, AlgEquiv.mul_apply, hτθ]
  field_simp [hne σ]

theorem exists_kummer_unit (hv : X.IsTypeTwo v) (hW : X.geometric ≤ W) (hn : ¬ p ∣ n)
    (χ : decomposition W v →* X.Ω) (hχ : IsLocallyConstant χ) (h : ∀ σ, χ σ ^ n = 1) :
    ∃ s : X.Ω, v.valuation s = 1 ∧ s ^ n ∈ W ∧ ∀ σ : decomposition W v, σ.1 s = χ σ * s := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨s, h0, hs⟩ := exists_eigenvector (D := decomposition W v)
    ((InfiniteGalois.fixingSubgroup_isClosed W).inter (isClosed_stabilizer v))
    (inf_le_left.trans (le_iff_fixingSubgroup_le.1 hW)) χ hχ
  obtain ⟨c, hc, hsc⟩ := exists_constant_valuation_eq hv s
  obtain ⟨a, h1, ha⟩ : ∃ a : v, v.valuation a.1 = 1 ∧ ∀ σ : decomposition W v, σ.1 a = χ σ * a := by
    have h1 : v.valuation (s / c) = 1 := by simp [← hsc, h0]
    refine ⟨⟨_, v.mem_of_valuation_le_one _ h1.le⟩, h1, fun σ => ?_⟩
    have : σ.1 c = c := σ.2.1 ⟨c, hW (mem_geometric_of_isAlgebraic hc)⟩
    simp [hs, this, mul_div_assoc]
  obtain ⟨e, he⟩ := exists_pow_mem (W := W) hv.isPadic (a := a ^ n) fun σ hσ => by
    simp [ha ⟨σ, hσ⟩, mul_pow, h]
  obtain ⟨j, -, hj⟩ := Nat.exists_mul_mod_eq_of_coprime 1
    (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hn).pow_left e) hn0
  obtain ⟨u, hu⟩ := (residue_mem_residueSubfield (E := W) (a := (a ^ (p ^ e * j)) ^ n)).1 (by
    convert pow_mem he j using 1
    simp only [map_pow]
    ring)
  obtain ⟨r, hr, hlt⟩ := exists_root_near (s := a.1 ^ (p ^ e * j)) hn0 hu
  rw [Valuation.map_sub_swap] at hlt
  have hr1 : v.valuation r = 1 := by
    simpa [h1] using v.valuation.map_eq_of_sub_lt (hlt.trans_eq (by simp [h1]))
  have hrW : r ^ n ∈ W := hr ▸ u.2
  refine ⟨r, hr1, hrW, fun σ => apply_eq_mul hv.isPadic hn hrW σ.2 (h σ) ?_ (hr1 ▸ hlt)⟩
  rw [map_pow, ha, mul_pow, pow_eq_pow_of_modEq hj (h σ), pow_one]

end MainClauses.AnabelianReciprocity.PadicSection.Excision
