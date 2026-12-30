import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPathDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LiftingRingQuotient.Quot
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] {E : PField p}

theorem norm_le_of_mem (o : LocalLiftingRing.OE E) : ‖(o : PadicAlgCl p)‖ ≤ 1 := by
  have h := o.2.2
  change Valued.v (o : PadicAlgCl p) ≤ 1 at h
  simpa [PadicAlgCl.valuation_def, ← NNReal.coe_le_one] using h

def oe (E : PField p) : LocalLiftingRing.OE E ≃+* IntegerSubring₂ E where
  toFun o := ⟨(o : PadicAlgCl p), o.2.1, norm_le_of_mem o⟩
  invFun a := ⟨(a : PadicAlgCl p), a.2.1, by
    have h := a.2.2
    change Valued.v (a : PadicAlgCl p) ≤ 1
    simpa [PadicAlgCl.valuation_def, ← NNReal.coe_le_one] using h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem alg_ne_zero (Z : Dom E) {a : IntegerSubring₂ E} (ha : a ≠ 0) : algebraMap (IntegerSubring₂ E) Z a ≠ 0 := by
  intro h0
  have ha' : (a : PadicAlgCl p) ≠ 0 := fun h => ha (Subtype.ext h)
  have hp : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 ha') hp
  have hb : (p : PadicAlgCl p) ^ m / (a : PadicAlgCl p) ∈ IntegerSubring₂ E :=
    ⟨div_mem (pow_mem (natCast_mem E p) m) a.2.1, by
      rw [norm_div, norm_pow, div_le_one (norm_pos_iff.2 ha')]
      exact hm.le⟩
  have e : a * ⟨_, hb⟩ = (p : IntegerSubring₂ E) ^ m := by
    apply Subtype.ext
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, Subring.coe_natCast]
    field_simp
  have := congrArg (algebraMap (IntegerSubring₂ E) Z) e
  rw [map_mul, h0, zero_mul, map_pow, map_natCast] at this
  exact pow_ne_zero m (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) this.symm

theorem res_of_gen (Z : Dom E) {S : Set Z} (hS : S ⊆ (IsLocalRing.maximalIdeal Z : Set Z))
    (gen : ∀ (a : Z) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, a - q ∈ IsLocalRing.maximalIdeal Z ^ k) (a : Z) :
    ∃ o : IntegerSubring₂ E, a - algebraMap (IntegerSubring₂ E) Z o ∈ IsLocalRing.maximalIdeal Z := by
  obtain ⟨q, hq, hk⟩ := gen a 1
  rw [pow_one] at hk
  suffices ∃ o : IntegerSubring₂ E, q - algebraMap (IntegerSubring₂ E) Z o ∈ IsLocalRing.maximalIdeal Z by
    obtain ⟨o, ho⟩ := this
    exact ⟨o, by simpa using add_mem hk ho⟩
  clear hk
  induction hq using Algebra.adjoin_induction with
  | mem x hx => exact ⟨0, by simpa using hS hx⟩
  | algebraMap r => exact ⟨r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨o, ho⟩ := hx
    obtain ⟨o', ho'⟩ := hy
    refine ⟨o + o', ?_⟩
    have := add_mem ho ho'
    rw [map_add]
    convert this using 1
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨o, ho⟩ := hx
    obtain ⟨o', ho'⟩ := hy
    refine ⟨o * o', ?_⟩
    have := add_mem (Ideal.mul_mem_right y _ ho) (Ideal.mul_mem_left _ (algebraMap (IntegerSubring₂ E) Z o) ho')
    rw [map_mul]
    convert this using 1
    ring

def domainAsCompleteLocalRing (Z : Dom E) (hres : ∀ a : Z, ∃ o : IntegerSubring₂ E, a - algebraMap (IntegerSubring₂ E) Z o ∈ IsLocalRing.maximalIdeal Z) :
    LocalLiftingRing.CompleteNoetherianLocalAlgebra E :=
  { R := Z.R
    cr := Z.ring
    alg := ((algebraMap (IntegerSubring₂ E) Z).comp (oe E).toRingHom).toAlgebra
    noeth := inferInstance
    lr := inferInstance
    complete := inferInstance
    lam := fun o ho => by
      change algebraMap (IntegerSubring₂ E) Z (oe E o) ∈ IsLocalRing.maximalIdeal Z
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 (IsUnit.of_map _ _ hu)
      have h1 : (o : PadicAlgCl p) * (b : PadicAlgCl p) = 1 := congrArg Subtype.val hb
      have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      exact (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) ho b.2.2).ne h2
    res := fun r => by
      obtain ⟨o, ho⟩ := hres r
      refine ⟨(oe E).symm o, ?_⟩
      change r - algebraMap (IntegerSubring₂ E) Z (oe E ((oe E).symm o)) ∈ IsLocalRing.maximalIdeal Z
      rw [RingEquiv.apply_symm_apply]
      exact ho }

theorem surj {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E} {Z : Dom E} {S : Set Z} (hS : S ⊆ (IsLocalRing.maximalIdeal Z : Set Z))
    (gen : ∀ (a : Z) (k : ℕ), ∃ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, a - q ∈ IsLocalRing.maximalIdeal Z ^ k)
    (f : R.R →+* Z) (hf : ∀ o : LocalLiftingRing.OE E, f (algebraMap (LocalLiftingRing.OE E) R.R o) = algebraMap (IntegerSubring₂ E) Z (oe E o))
    (hr : ∀ c ∈ S, ∃ r, f r = c) : Function.Surjective f := by
  have hq : ∀ q ∈ Algebra.adjoin (IntegerSubring₂ E) S, ∃ r, f r = q := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx => exact hr x hx
    | algebraMap a => exact ⟨algebraMap (LocalLiftingRing.OE E) R.R ((oe E).symm a), by rw [hf, RingEquiv.apply_symm_apply]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add f a b⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul f a b⟩
  have hloc : ∀ r ∈ IsLocalRing.maximalIdeal R.R, f r ∈ IsLocalRing.maximalIdeal Z := by
    intro r hr'
    by_contra hu
    obtain ⟨o, ho⟩ := res_of_gen Z hS gen (f r)
    have ho' : IsUnit (algebraMap (IntegerSubring₂ E) Z o) := by
      by_contra hn
      exact hu (by simpa using add_mem ho ((IsLocalRing.mem_maximalIdeal _).2 hn))
    have h1 : IsUnit (algebraMap (LocalLiftingRing.OE E) R.R ((oe E).symm o)) :=
      ((IsUnit.of_map _ _ ho').map (oe E).symm.toRingHom).map _
    have h2 : IsUnit (r - algebraMap (LocalLiftingRing.OE E) R.R ((oe E).symm o)) := by
      by_contra hn
      exact (IsLocalRing.mem_maximalIdeal _).1 (by simpa using sub_mem hr' ((IsLocalRing.mem_maximalIdeal _).2 hn)) h1
    have h3 := h2.map f
    rw [map_sub, hf, RingEquiv.apply_symm_apply] at h3
    exact (IsLocalRing.mem_maximalIdeal _).1 ho h3
  have hmap : (IsLocalRing.maximalIdeal R.R).map f = IsLocalRing.maximalIdeal Z := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 hloc) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.maximalIdeal_le_jacobson _) ?_
    intro a ha
    obtain ⟨q, hqm, hk⟩ := gen a 2
    obtain ⟨r, rfl⟩ := hq q hqm
    have hk1 : a - f r ∈ IsLocalRing.maximalIdeal Z := Ideal.pow_le_self two_ne_zero hk
    have hfr : f r ∈ IsLocalRing.maximalIdeal Z := by simpa using sub_mem ha hk1
    have hrm : r ∈ IsLocalRing.maximalIdeal R.R :=
      (IsLocalRing.mem_maximalIdeal _).2 fun h => (IsLocalRing.mem_maximalIdeal _).1 hfr (h.map f)
    refine Submodule.mem_sup.2 ⟨f r, Ideal.mem_map_of_mem f hrm, a - f r, ?_, by ring⟩
    rw [smul_eq_mul, ← pow_two]
    exact hk
  have : IsHausdorff ((IsLocalRing.maximalIdeal R.R).map f) Z := by
    rw [hmap]
    infer_instance
  have : IsPrecomplete (IsLocalRing.maximalIdeal R.R) R.R := R.complete.toIsPrecomplete
  refine surjective_of_mk_map_comp_surjective (I := IsLocalRing.maximalIdeal R.R) f fun x => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hqm, hk⟩ := gen a 1
  obtain ⟨r, rfl⟩ := hq q hqm
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply, eq_comm, Ideal.Quotient.eq, hmap]
  simpa using hk

end ArtinAllFieldsProofs.LiftingRingQuotient.Quot
