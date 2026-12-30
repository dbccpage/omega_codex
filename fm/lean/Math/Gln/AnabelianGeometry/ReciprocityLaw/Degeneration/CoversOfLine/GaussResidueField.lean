import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.TameGaloisAction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
open Pointwise IntermediateField IsLocalRing Polynomial

variable {q : ℕ} [Fact q.Prime]

theorem residue_integers_eq {a b : integers q} : residue _ a = residue _ b ↔ ‖a.1 - b.1‖ < 1 :=
  Ideal.Quotient.eq.trans mem_maximalIdeal_integers

theorem isAlgClosed_residueField : IsAlgClosed (ResidueField (integers q)) := by
  refine IsAlgClosed.of_exists_root _ fun p hp irr => ?_
  obtain ⟨r, rfl, deg, hr⟩ := lifts_and_degree_eq_and_monic
    ((mem_lifts p).2 (map_surjective (residue (integers q)) residue_surjective p)) hp
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_aeval_eq_zero (PadicAlgCl q) r
    (deg ▸ (degree_pos_of_irreducible irr).ne')
  obtain ⟨c, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := integers q)).1 ⟨r, hr, hc⟩
  rw [aeval_algebraMap_apply, FaithfulSMul.algebraMap_eq_zero_iff] at hc
  exact ⟨residue _ c, IsRoot.map hc⟩

theorem charP_residueField : CharP (ResidueField (integers q)) q := by
  rw [CharP.charP_iff_prime_eq_zero Fact.out, ← map_natCast (residue _), residue_eq_zero_iff,
    mem_maximalIdeal_integers]
  have := (norm_algebraMap' (PadicAlgCl q) (q : ℚ_[q])).trans_lt Padic.norm_p_lt_one
  rwa [map_natCast] at this

theorem exists_pow_eq_self (c : ResidueField (integers q)) : ∃ n > 0, c ^ q ^ n = c := by
  obtain ⟨c, rfl⟩ := residue_surjective c
  have := charP_residueField (q := q)
  let A := Subalgebra.toSubmodule (Algebra.adjoin ℚ_[q] {c.1})
  have : FiniteDimensional ℚ_[q] A :=
    Module.Finite.iff_fg.2 (Algebra.IsIntegral.isIntegral c.1).fg_adjoin_singleton
  have := FiniteDimensional.proper ℚ_[q] A
  obtain ⟨_, -, φ, mono, lim⟩ := (isCompact_closedBall (0 : A) 1).tendsto_subseq
    (x := fun n => ⟨c.1 ^ q ^ n, Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) _⟩)
    fun n => mem_closedBall_zero_iff.2 (mem_integers.1 (c ^ q ^ n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq 1 one_pos
  have lt := mono N.lt_add_one
  refine ⟨φ (N + 1) - φ N, by omega, (iterateFrobenius _ q (φ N)).injective ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel lt.le,
    ← map_pow, ← map_pow, residue_integers_eq]
  simpa [Subtype.dist_eq, dist_eq_norm] using hN (N + 1) N.le_succ

variable {G Ω : Type} [Group G] [Field Ω] [MulSemiringAction G Ω] {R V : ValuationSubring Ω}

theorem residue_eq_iff {a b : R} : residue R a = residue R b ↔ R.valuation (a - b : Ω) < 1 :=
  Ideal.Quotient.eq.trans (R.valuation_lt_one_iff _)

theorem composite_injective : Function.Injective (composite R) := fun W W' e =>
  SetLike.ext (residue_surjective.forall.2 fun a => by simp only [← coe_mem_composite, e])

theorem composite_top : composite R ⊤ = R :=
  (composite_le _).antisymm fun a ha => (coe_mem_composite ⟨a, ha⟩).2 trivial

theorem exists_composite_eq (le : V ≤ R) : ∃ W, composite R W = V := by
  refine ⟨⟨(V.toSubring.comap R.subtype).map (residue R), residue_surjective.forall.2 fun a => ?_⟩,
    le_antisymm ?_ fun a ha => (coe_mem_composite ⟨a, le ha⟩).2 (by exact ⟨_, ha, rfl⟩)⟩
  · by_cases ha : a.1 ∈ V
    · exact .inl ⟨a, ha, rfl⟩
    have inv := (V.mem_or_inv_mem a).resolve_left ha
    refine .inr ⟨⟨_, le inv⟩, inv, eq_inv_of_mul_eq_one_left ?_⟩
    rw [← map_mul, ← map_one (residue R)]
    exact congrArg _ (Subtype.ext (inv_mul_cancel₀ fun e => ha (e ▸ V.zero_mem)))
  · rintro _ ⟨a, ⟨b, hb, e⟩, rfl⟩
    simpa using add_mem (V.mem_of_valuation_le_one _
      (valuation_lt_one_of_le le (residue_eq_iff.1 e.symm)).le) (show b.1 ∈ V from hb)

abbrev restrictedAction (D : Subgroup G) (h : D ≤ MulAction.stabilizer G R) : MulSemiringAction D R where
  smul g a := ⟨g.1 • a.1, (show g.1 • R = R from h g.2).le (R.smul_mem_pointwise_smul _ _ a.2)⟩
  one_smul a := Subtype.ext (one_smul G a.1)
  mul_smul g k a := Subtype.ext (mul_smul g.1 k.1 a.1)
  smul_zero g := Subtype.ext (smul_zero g.1)
  smul_add g a b := Subtype.ext (smul_add g.1 a.1 b.1)
  smul_one g := Subtype.ext (smul_one g.1)
  smul_mul g a b := Subtype.ext (smul_mul' g.1 a.1 b.1)

theorem composite_smul {D : Subgroup G} (h : D ≤ MulAction.stabilizer G R) (d : D)
    (W : ValuationSubring (ResidueField R)) :
    letI := restrictedAction D h
    composite R (d • W) = d.1 • composite R W := by
  let _ := restrictedAction D h
  ext a
  by_cases ha : a ∈ R
  · rw [coe_mem_composite ⟨a, ha⟩]
    simp only [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    exact (coe_mem_composite (d⁻¹ • (⟨a, ha⟩ : R))).symm
  · exact iff_of_false (mt (composite_le _ ·) ha) fun k => ha ((show d.1 • R = R from h d.2).le
      (ValuationSubring.pointwise_smul_le_pointwise_smul_iff.2 (composite_le W) k))

variable [Algebra (PadicAlgCl q) Ω]

def Extends.const (h : Extends q R) : integers q →+* R :=
  ((algebraMap _ Ω).comp (integers q).subtype).codRestrict R fun c => (h c).2 (mem_integers.1 c.2)

@[simp] theorem Extends.coe_const (h : Extends q R) (c : integers q) :
    (h.const c : Ω) = algebraMap _ Ω c.1 := rfl

theorem Extends.exists_algebra (h : Extends q R) :
    ∃ _ : Algebra (ResidueField (integers q)) (ResidueField R), ∀ c : integers q,
      algebraMap _ (ResidueField R) (residue _ c) = residue R (h.const c) :=
  ⟨RingHom.toAlgebra (R := ResidueField (integers q)) (Ideal.Quotient.lift _ ((residue R).comp h.const)
    fun _ hc => (residue_eq_zero _).2 (h.lt_one.2 (mem_maximalIdeal_integers.1 hc))), fun _ => rfl⟩

variable [Algebra (ResidueField (integers q)) (ResidueField R)] {t : Ω} (h : IsGauss q t R)
  (hκ : ∀ c : integers q, algebraMap _ (ResidueField R) (residue _ c) = residue R (h.constants.const c))
include hκ

theorem isPlace_iff {W} :
    IsPlace (ResidueField (integers q)) W ↔ composite R W ≠ R ∧ Extends q (composite R W) := by
  refine and_congr (composite_injective.ne_iff' composite_top).symm ?_
  simp only [residue_surjective.forall, hκ, ← coe_mem_composite]
  exact ⟨fun k => .of_mem (fun c hc => k ⟨c, mem_integers.2 hc⟩)
    fun c hc => valuation_lt_one_of_le (composite_le W) (h.constants.lt_one.2 hc),
    fun k c => (k c).2 (mem_integers.1 c.2)⟩

theorem transcendental_residue : Transcendental (ResidueField (integers q)) (residue R ⟨t, h.mem⟩) :=
  have := isAlgClosed_residueField (q := q)
  transcendental_iff_ne.2 (residue_surjective.forall.2 fun c e =>
    (residue_eq_iff.1 (e.trans (hκ c))).ne (h.unit c (mem_integers.1 c.2)))

theorem residue_mem_adjoin (f : R) (hf : f.1 ∈ adjoin (PadicAlgCl q) {t}) :
    residue R f ∈ adjoin (ResidueField (integers q)) {residue R ⟨t, h.mem⟩} := by
  set F := adjoin (ResidueField (integers q)) {residue R ⟨t, h.mem⟩}
  let A := (F.toSubring.comap (residue R)).map R.subtype
  have const (c : PadicAlgCl q) (hc : ‖c‖ ≤ 1) : algebraMap _ Ω c ∈ A :=
    ⟨h.constants.const ⟨c, mem_integers.2 hc⟩, show residue R _ ∈ F from hκ _ ▸ F.algebraMap_mem _, rfl⟩
  have self : t ∈ A := ⟨⟨t, h.mem⟩, mem_adjoin_simple_self _ _, rfl⟩
  obtain ⟨c, u, hu, one, e⟩ :
      ∃ c : PadicAlgCl q, ∃ u ∈ A, R.valuation u = 1 ∧ f.1 = algebraMap _ Ω c * u := by
    refine rational_induction hf (fun c => ⟨c, 1, A.one_mem, by simp⟩) (fun a => ?_) ?_ ?_
    · rcases le_or_gt ‖a‖ 1 with ha | ha
      · exact ⟨1, _, sub_mem self (const a ha), h.unit a ha, by simp⟩
      have lt : ‖a⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ ha
      refine ⟨-a, _, sub_mem A.one_mem (mul_mem (const a⁻¹ lt.le) self),
        R.valuation.map_one_sub_of_lt (by rwa [map_mul, h.eq_one, mul_one, h.constants.lt_one]), ?_⟩
      simp [mul_sub, norm_pos_iff.1 (one_pos.trans ha), neg_add_eq_sub]
    · rintro _ _ ⟨c, u, hu, one, rfl⟩ ⟨d, w, hw, one', rfl⟩
      exact ⟨c * d, u * w, mul_mem hu hw, by simp [one, one'], by rw [map_mul]; ring⟩
    · rintro _ ⟨c, _, ⟨u, hu, rfl⟩, one, rfl⟩
      obtain ⟨u, rfl⟩ := (R.valuation_eq_one_iff u).2 one
      refine ⟨c⁻¹, _, ⟨↑u⁻¹, ?_, rfl⟩, R.valuation_unit _, by rw [map_units_inv, mul_inv, map_inv₀]⟩
      exact show residue R _ ∈ F from map_units_inv (residue R) u ▸ F.inv_mem hu
  obtain ⟨w, hw, e'⟩ := A.mul_mem
    (const c (by simpa [e, one, h.constants.le_one] using R.valuation_le_one f)) hu
  rwa [← Subtype.ext (e'.trans e.symm)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line
