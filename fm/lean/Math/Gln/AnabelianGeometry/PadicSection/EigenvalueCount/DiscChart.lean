import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.DiscDefs
import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.Basic.Padic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count.Disc
open SectionsAndComplements.FunctionField₂ Curve Polynomial
open scoped IntermediateField

section Algebra
variable {k L : Type} [Field k] [Field L] [Algebra k L] {A B : Subalgebra k L} {t f h : L}

theorem aeval_mem (hAB : A ≤ B) (Φ : A[X]) (hf : f ∈ B) : aeval f Φ ∈ B := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hAB (Φ.coeff i).2) (pow_mem hf i)

theorem exists_taylor (hAB : A ≤ B) (Φ : A[X]) (hf : f ∈ B) (hh : h ∈ B) :
    ∃ Q ∈ B, aeval (f + h) Φ = aeval f Φ + aeval f (derivative Φ) * h + Q * h ^ 2 := by
  obtain ⟨Q, hQ⟩ := (Φ.map (Subalgebra.inclusion hAB).toRingHom).binomExpansion ⟨f, hf⟩ ⟨h, hh⟩
  have := congrArg (algebraMap B L) hQ
  simp only [derivative_map, eval_map, map_add, map_mul, map_pow, hom_eval₂] at this
  exact ⟨Q, Q.2, this⟩

theorem exists_simple_root [CharZero L] (hf : IsAlgebraic A f) :
    ∃ Φ : A[X], aeval f Φ = 0 ∧ aeval f (derivative Φ) ≠ 0 := by
  obtain ⟨Φ, h0, hΦ⟩ := hf
  induction hn : Φ.natDegree using Nat.strong_induction_on generalizing Φ with | _ n ih
  have hd := (natDegree_pos_of_aeval_root h0 hΦ fun _ h => Subtype.ext h).ne'
  by_cases h : aeval f (derivative Φ) = 0
  · exact ih _ (hn ▸ natDegree_derivative_lt hd) _ (derivative_ne_zero.2 hd) h rfl
  · exact ⟨Φ, hΦ, h⟩

theorem exists_eq_const_add_mul (hf : f ∈ Algebra.adjoin k {t}) :
    ∃ a : k, ∃ g ∈ Algebra.adjoin k {t}, f = algebraMap k L a + t * g := by
  obtain ⟨P, rfl⟩ := Algebra.adjoin_mem_exists_aeval k t hf
  refine ⟨P.coeff 0, aeval t P.divX, aeval_mem_adjoin_singleton k t, ?_⟩
  rw [add_comm, ← congrArg (aeval t) (X_mul_divX_add P), map_add, map_mul, aeval_X, aeval_C]

variable (B t) in
structure IsLocalParameter : Prop where
  mem : t ∈ B
  inv_notMem : t⁻¹ ∉ B
  residue : ∀ f ∈ B, ∃ a : k, ∃ g ∈ B, f = algebraMap k L a + t * g
  order : ∀ f ∈ B, f ≠ 0 → ∃ e : ℕ, ∃ u ∈ B, u / t ∉ B ∧ f = t ^ e * u

namespace IsLocalParameter
variable (ht : IsLocalParameter B t)
include ht

theorem ne_zero : t ≠ 0 := fun h => ht.inv_notMem (by simp [h])

theorem adjoin_le : Algebra.adjoin k {t} ≤ B := Algebra.adjoin_singleton_le ht.mem

theorem mem_adjoin (n : ℕ) (hf : f ∈ B) (h : t ^ n * f ∈ Algebra.adjoin k {t}) :
    f ∈ Algebra.adjoin k {t} := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨a, g, hg, e⟩ := exists_eq_const_add_mul h
    have e : t * (t ^ n * f - g) = algebraMap k L a := by linear_combination e
    by_cases ha : a = 0
    · exact ih ((by simpa [ha, ht.ne_zero, sub_eq_zero] using e : t ^ n * f = g) ▸ hg)
    refine (ht.inv_notMem ?_).elim
    rw [inv_eq_of_mul_eq_one_right (b := (t ^ n * f - g) * algebraMap k L a⁻¹)
      (by simp [← mul_assoc, e, ha])]
    exact mul_mem (sub_mem (mul_mem (pow_mem ht.mem n) hf) (ht.adjoin_le hg)) (B.algebraMap_mem _)

theorem exists_expansion (hf : f ∈ B) (n : ℕ) :
    ∃ P ∈ Algebra.adjoin k {t}, ∃ g ∈ B, f = P + t ^ n * g := by
  induction n with
  | zero => exact ⟨0, zero_mem _, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨P, hP, h, hh, rfl⟩ := ih
    obtain ⟨a, g, hg, rfl⟩ := ht.residue h hh
    exact ⟨P + t ^ n * algebraMap k L a, add_mem hP (mul_mem
      (pow_mem (Algebra.self_mem_adjoin_singleton k t) n) (algebraMap_mem _ a)), g, hg, by ring⟩

theorem exists_equation [CharZero L] (hf : f ∈ B) (ha : IsAlgebraic (Algebra.adjoin k {t}) f) :
    ∃ g ∈ B, f ∈ Algebra.adjoin k {t, t * g} ∧ g ∈ Algebra.adjoin k {t, t * g} := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_simple_root ha
  obtain ⟨e, u, hu, hu', he⟩ := ht.order _ (aeval_mem ht.adjoin_le _ hf) hΦ'
  obtain ⟨P, hP, g, hg, rfl⟩ := ht.exists_expansion hf (e + 2)
  have hA : Algebra.adjoin k {t} ≤ Algebra.adjoin k {t, t * g} := Algebra.adjoin_mono (by simp)
  have hB : Algebra.adjoin k {t, t * g} ≤ B :=
    Algebra.adjoin_le (Set.pair_subset ht.mem (mul_mem ht.mem hg))
  have hx : t * g ∈ Algebra.adjoin k {t, t * g} := Algebra.subset_adjoin (by simp)
  have hh : t ^ (e + 2) * g ∈ Algebra.adjoin k {t, t * g} := by
    rw [pow_succ, mul_assoc]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _) hx
  refine ⟨g, hg, add_mem (hA hP) hh, ?_⟩
  obtain ⟨s, hs, hs'⟩ : ∃ s ∈ B, aeval P (derivative Φ) = t ^ e * (u - t * s) := by
    obtain ⟨Q, hQ, h⟩ := exists_taylor hA (derivative Φ) (hA hP) hh
    exact ⟨_, hB (mul_mem hx (add_mem (aeval_mem hA (derivative (derivative Φ)) (hA hP))
      (mul_mem hQ hh))), by linear_combination he - h⟩
  have hU := sub_mem hu (mul_mem ht.mem hs)
  obtain ⟨a, U, hU', hUa⟩ :=
    exists_eq_const_add_mul (ht.mem_adjoin e hU (hs' ▸ aeval_mem le_rfl _ hP))
  have ha : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at hUa
    rw [show u = t * (s + U) by linear_combination hUa, mul_div_cancel_left₀ _ ht.ne_zero] at hu'
    exact hu' (add_mem hs (ht.adjoin_le hU'))
  obtain ⟨Q, hQ, h⟩ := exists_taylor hA Φ (hA hP) hh
  have hQ := mul_mem hQ (pow_mem hx 2)
  have hV := ht.mem_adjoin (2 * e + 2) (add_mem (mul_mem hU hg) (hB hQ)) (by
    convert neg_mem (aeval_mem le_rfl Φ hP) using 1
    rw [hΦ, hs'] at h
    linear_combination -h)
  convert Subalgebra.smul_mem _ (sub_mem (sub_mem (hA hV) hQ) (mul_mem (hA hU') hx)) a⁻¹ using 1
  rw [eq_inv_smul_iff₀ ha, Algebra.smul_def, hUa]
  ring

end IsLocalParameter

theorem exists_adjoin_pair_eq_top [CharZero k] {F : Type} [Field F] [Algebra k F] [Algebra F L]
    [IsScalarTower k F L] [FiniteDimensional F L] (hF : IsCurve k F) (ht : Transcendental k t) :
    ∃ x, k⟮t, x⟯ = ⊤ := by
  obtain ⟨s, -, _⟩ := hF.finite
  have : Algebra.EssFiniteType k k⟮s⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (by simp))
  have := Algebra.EssFiniteType.comp k k⟮s⟯ F
  have := Algebra.EssFiniteType.comp k F L
  have := Algebra.EssFiniteType.of_comp k k⟮t⟯ L
  have := hF.isAlgebraic_adjoin ht
  have : FiniteDimensional k⟮t⟯ L := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨x, hx⟩ := Field.exists_primitive_element k⟮t⟯ L
  exact ⟨x, by rw [← IntermediateField.adjoin_simple_adjoin_simple, hx]; rfl⟩

end Algebra

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Z : X.Cover} {v z : ValuationSubring X.Ω} {t : X.Ω}

def localRing (Z : X.Cover) (hz : IsPlace X.k z) : Subalgebra X.k X.Ω where
  __ := Z.toSubring ⊓ z.toSubring
  algebraMap_mem' a := ⟨algebraMap_mem_cover Z a, hz.mem a⟩

theorem isLocalParameter (hZ : X.IsEtale Z) (hc : Z ⊓ X.geometric = ⊥) (hz : X.IsRational Z z)
    (htZ : t ∈ Z) (ht : X.HasOrder z t 1) : IsLocalParameter (localRing Z hz.isPlace) t := by
  have hp := hz.isPlace
  have h0 := ht.ne_zero hp
  refine ⟨⟨htZ, (ht.mem_iff hp).2 zero_le_one⟩, fun h => by simpa using (ht.inv.mem_iff hp).1 h.2,
    fun f hf => ?_, fun f hf hf0 => ?_⟩
  · obtain ⟨a, haZ, ha, h⟩ := hz.value f hf.1 hf.2
    obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_mem_bot (inf_geometric_le_iff.1 hc.le a haZ ha) ha
    have hfa : f - a ∈ Z := Z.sub_mem hf.1 haZ
    refine ⟨c, (f - a) / t, ⟨Z.div_mem hfa htZ, ?_⟩, by rw [hc]; field⟩
    by_cases e : f - a = 0
    · simp [e]
    obtain ⟨m, hm⟩ := exists_hasOrder hp (hZ.le hfa) e
    exact ((hm.div ht hp).mem_iff hp).2 (by have := (hm.mem_nonunits_iff hp).1 h; omega)
  · obtain ⟨m, hm⟩ := exists_hasOrder hp (hZ.le hf.1) hf0
    lift m to ℕ using (hm.mem_iff hp).1 hf.2
    have hu := hm.div (ht.pow m) hp
    exact ⟨m, f / t ^ m, ⟨Z.div_mem hf.1 (pow_mem htZ m), (hu.mem_iff hp).2 (by simp)⟩,
      fun h => by simpa using ((hu.div ht hp).mem_iff hp).1 h.2, by field⟩

theorem exists_generator (Z : X.Cover) [FiniteDimensional X.F Z] (z : ValuationSubring X.Ω)
    (htZ : t ∈ Z) (ht : Transcendental X.k t) : ∃ x ∈ Z, x ∈ z ∧ ∀ f ∈ Z, f ∈ X.k⟮t, x⟯ := by
  let j := Z.val.restrictScalars X.k
  obtain ⟨x, hx⟩ := exists_adjoin_pair_eq_top X.isCurve (t := (⟨t, htZ⟩ : Z)) fun h => ht (h.algHom j)
  have h : ∀ f ∈ Z, f ∈ X.k⟮t, x.1⟯ := fun f hf => by
    have : f ∈ (⊤ : IntermediateField X.k Z).map j := ⟨⟨f, hf⟩, trivial, rfl⟩
    rwa [← hx, IntermediateField.adjoin_map, Set.image_pair] at this
  obtain hz | hz := z.mem_or_inv_mem x
  · exact ⟨x, x.2, hz, h⟩
  refine ⟨_, inv_mem x.2, hz, fun f hf => IntermediateField.adjoin_le_iff.2 ?_ (h f hf)⟩
  exact Set.pair_subset (IntermediateField.mem_adjoin_pair_left _ _ _)
    (inv_mem_iff.1 (IntermediateField.mem_adjoin_pair_right _ _ _))

abbrev integers (v : ValuationSubring X.Ω) : ValuationSubring X.constants :=
  v.comap (algebraMap X.constants X.Ω)

theorem isAlgebraic_constant (a : X.constants) : IsAlgebraic X.k (a : X.Ω) :=
  mem_algebraicClosure_iff.1 a.2

theorem exists_pow_mul_mem_integers (hv : X.IsPadic v) (a : X.constants) :
    ∃ n : ℕ, (p : X.constants) ^ n * a ∈ integers v := by
  let j := (algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)
  let _ := j.toAlgebra
  let _ := (j.comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra
  let _ := ((algebraMap ℤ_[p] X.Ω).codRestrict v fun c => (hv c).2 c.2).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] ℚ_[p] X.Ω := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] v X.Ω := .of_algebraMap_eq' rfl
  obtain ⟨c, hc, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] X.Ω).2
    ((isAlgebraic_constant a).restrictScalars ℚ_[p])).exists_integral_multiple
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc PadicInt.irreducible_p
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((h.smul u.1).tower_top (A := v))
  rw [smul_smul, mul_comm, hu, Algebra.smul_def, map_pow, map_natCast] at hb
  exact ⟨n, by simp [← hb]⟩

theorem exists_pow_mul_mem_adjoin (hv : X.IsPadic v) {s : Set X.Ω} {f : X.Ω}
    (hf : f ∈ Algebra.adjoin X.k s) :
    ∃ n : ℕ, (p : X.Ω) ^ n * f ∈ Algebra.adjoin (integers v) s := by
  have hp (n : ℕ) : (p : X.Ω) ^ n ∈ Algebra.adjoin (integers v) s := pow_mem (natCast_mem _ p) n
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact ⟨0, mul_mem (hp 0) (Algebra.subset_adjoin hf)⟩
  | algebraMap a =>
    obtain ⟨n, hn⟩ := exists_pow_mul_mem_integers hv (algebraMap _ _ a)
    exact ⟨n, (Algebra.adjoin (integers v) s).algebraMap_mem ⟨_, hn⟩⟩
  | add f g _ _ hf hg =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hf hg
    exact ⟨m + n, by convert add_mem (mul_mem (hp n) hm) (mul_mem (hp m) hn) using 1; ring⟩
  | mul f g _ _ hf hg =>
    obtain ⟨⟨m, hm⟩, n, hn⟩ := And.intro hf hg
    exact ⟨m + n, by convert mul_mem hm hn using 1; ring⟩

variable (Z) in
structure AreCoordinates (t x : X.Ω) : Prop where
  left_mem : t ∈ (⊥ : X.Cover)
  right_mem : x ∈ Z
  transcendental : Transcendental X.k t
  generate : ∀ f ∈ Z ⊔ X.geometric, f ∈ X.constants⟮t, x⟯

theorem mem_of_mem_sup_geometric {M : IntermediateField X.constants X.Ω} (h : ∀ f ∈ Z, f ∈ M)
    (f : X.Ω) (hf : f ∈ Z ⊔ X.geometric) : f ∈ M :=
  sup_le (c := M.toSubfield.toIntermediateField fun a => h _ (Z.algebraMap_mem a)) h
    (IntermediateField.adjoin_le_iff.2 fun a ha =>
      M.algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩) hf

theorem exists_isDiscChart (hZ : X.IsEtale Z) (hc : Z ⊓ X.geometric = ⊥) (hz : X.IsRational Z z)
    (hv : X.IsPadic v) : ∃ t x, AreCoordinates Z t x ∧ IsDiscChart (integers v) t x := by
  have := hZ.finite
  have hp := hz.isPlace
  have htr {t} (ht : X.HasOrder z t 1) : Transcendental X.k t := fun h =>
    one_ne_zero (ht.unique (hasOrder_of_isAlgebraic hp h (ht.ne_zero hp)) hp)
  obtain ⟨s, hsF, hs⟩ := exists_uniformizer hp
  have hsZ : s ∈ Z := bot_le (a := Z) hsF
  obtain ⟨x, hxZ, hxz, hgen⟩ := exists_generator Z z hsZ (htr hs)
  obtain ⟨g, ⟨hgZ, hgz⟩, hx, hg⟩ := (isLocalParameter hZ hc hz hsZ hs).exists_equation ⟨hxZ, hxz⟩
    (IntermediateField.isAlgebraic_adjoin_iff.1 ((X.isCurve.isAlgebraic_adjoin (htr hs)).1 x))
  obtain ⟨n, hn⟩ := exists_pow_mul_mem_adjoin hv hg
  have hp0 : (p : X.Ω) ^ (n + 1) ≠ 0 := NeZero.ne _
  obtain ⟨t, htF, ht, hst⟩ : ∃ t ∈ (⊥ : X.Cover), X.HasOrder z t 1 ∧ s = p ^ (n + 1) * t :=
    ⟨_, div_mem hsF (pow_mem (natCast_mem _ p) _),
      hs.div (hasOrder_of_isAlgebraic hp ((isAlgebraic_natCast p).pow _) hp0) hp,
      (mul_div_cancel₀ _ hp0).symm⟩
  refine ⟨t, s * g, ⟨htF, Z.mul_mem hsZ hgZ, htr ht, mem_of_mem_sup_geometric fun f hf => ?_⟩,
    ht.ne_zero hp, ⟨z, fun c => hp.mem_of_isAlgebraic (isAlgebraic_constant c), ?_, 0, ?_⟩,
    p, ?_, exists_pow_mul_mem_integers hv, p ^ n * g, Algebra.adjoin_le (Set.pair_subset ?_ ?_) hn, ?_⟩
  · let M := X.constants⟮t, s * g⟯.restrictScalars X.k
    have hsM : s ∈ M := hst.symm ▸ M.mul_mem (pow_mem (natCast_mem _ p) _)
      (IntermediateField.mem_adjoin_pair_left X.constants t (s * g))
    have hxM : x ∈ M := Algebra.adjoin_le (S := M.toSubalgebra)
      (Set.pair_subset hsM (IntermediateField.mem_adjoin_pair_right X.constants t (s * g))) hx
    exact IntermediateField.adjoin_le_iff (T := M).2 (Set.pair_subset hsM hxM) (hgen f hf)
  · simpa using (ht.mem_nonunits_iff hp).2 one_pos
  · simpa using mul_mem_nonunits ((hs.mem_nonunits_iff hp).2 one_pos) hgz
  · simpa [ValuationSubring.mem_nonunits_iff_or] using hv.natCast_mem_nonunits.2 dvd_rfl
  · rw [hst]
    exact Subalgebra.mul_mem _ (pow_mem (natCast_mem _ p) _) (Algebra.subset_adjoin (by simp))
  · exact Algebra.subset_adjoin (by simp)
  · rw [hst, map_natCast]
    ring

end MainClauses.AnabelianReciprocity.PadicSection.Count.Disc
