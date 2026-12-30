import Gln.AnabelianGeometry.PadicSection.Excision.ResidueDegree

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Excision
open SectionsAndComplements.FunctionField₂ Curve Filter Topology
open scoped Pointwise IntermediateField ENNReal NNReal
open IsLocalRing ResidueDegree
open TypeTwo (residue_eq_iff residue_ne_zero_iff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W : X.Cover} {v : ValuationSubring X.Ω}

theorem Residue.exists_algebraMap_eq {κ R : Type} [Field κ] [IsAlgClosed κ] [Field R] [Algebra κ R]
    {a : R} (h : IsAlgebraic κ a) : ∃ c, algebraMap κ R c = a :=
  minpoly.mem_range_of_degree_eq_one _ a
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral))

theorem Residue.isIntegral_iff {R : Type} [Field R] [Algebra (AlgebraicClosure (ZMod p)) R] {a : R} :
    IsIntegral ℤ a ↔ ∃ c : AlgebraicClosure (ZMod p), algebraMap _ R c = a := by
  refine ⟨fun h => ?_, ?_⟩
  · exact Residue.exists_algebraMap_eq h.tower_top.isAlgebraic
  · rintro ⟨c, rfl⟩
    exact (isIntegral_trans (R := ℤ) c (Algebra.IsIntegral.isIntegral (R := ZMod p) c)).map_of_comp_eq
      (.id ℤ) _ (Subsingleton.elim _ _)

theorem Residue.algebraMap_mem {R : Type} [Field R] [Algebra (AlgebraicClosure (ZMod p)) R]
    (O : ValuationSubring R) (a : AlgebraicClosure (ZMod p)) : algebraMap _ R a ∈ O := by
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    ((Residue.isIntegral_iff (R := R)).2 ⟨a, rfl⟩).tower_top
  exact hc ▸ c.2

theorem nonempty_algebra_residueField (hv : X.IsPadic v) :
    Nonempty (Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)) := by
  have := hv.charP
  let := ZMod.algebra (ResidueField v) p
  have : IsAlgClosed (ResidueField v) := .of_exists_root _ fun P hm hP => by
    obtain ⟨Q, rfl, hd, hQ⟩ := Polynomial.lifts_and_degree_eq_and_monic
      (Polynomial.map_surjective (residue v) residue_surjective P) hm
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero X.Ω Q
      (hd ▸ (Polynomial.degree_pos_of_irreducible hP).ne')
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v) (x := x) ⟨Q, hQ, hx⟩
    rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at hx
    exact ⟨residue v y, Polynomial.IsRoot.map (Subtype.ext hx)⟩
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure (ZMod p) →ₐ[ZMod p] ResidueField v).toAlgebra⟩

theorem exists_residue_valuationSubring {w : ValuationSubring X.Ω} (hw : w ≤ v) :
    ∃ O : ValuationSubring (ResidueField v), ∀ f : v, residue v f ∈ O ↔ f.1 ∈ w := by
  refine ⟨⟨(w.toSubring.comap v.subtype).map (residue v), fun a => ?_⟩,
    fun f => ⟨?_, fun h => ⟨f, h, rfl⟩⟩⟩
  · obtain ⟨f, rfl⟩ := residue_surjective a
    by_cases h0 : residue v f = 0
    · exact .inl ⟨0, w.zero_mem, by rw [h0, map_zero]⟩
    obtain ⟨q, hq, hr⟩ := exists_div 1 h0
    exact (w.mem_or_inv_mem f).imp (fun h => ⟨f, h, rfl⟩) fun h =>
      ⟨q, show q.1 ∈ w by simpa [hq] using h, by simpa using hr⟩
  · rintro ⟨g, hg : g.1 ∈ w, e⟩
    simpa using sub_mem hg
      (w.nonunits_subset (ValuationSubring.nonunits_le_nonunits.2 hw (residue_eq_iff.1 e)))

theorem exists_composite_valuationSubring (O : ValuationSubring (ResidueField v)) :
    ∃ w ≤ v, ∀ f : v, residue v f ∈ O ↔ f.1 ∈ w := by
  let S := (O.toSubring.comap (residue v)).map v.subtype
  have key (f : v) : f.1 ∈ S ∨ f.1⁻¹ ∈ S := by
    by_cases h0 : residue v f = 0
    · exact .inl ⟨f, show residue v f ∈ O from h0 ▸ zero_mem _, rfl⟩
    obtain ⟨q, hq, hr⟩ := exists_div 1 h0
    exact (O.mem_or_inv_mem (residue v f)).imp (fun h => ⟨f, h, rfl⟩) fun h =>
      ⟨q, show residue v q ∈ O by simpa [hr] using h, by simpa using hq⟩
  refine ⟨⟨S, fun f => (v.mem_or_inv_mem f).elim (fun h => key ⟨f, h⟩) fun h => ?_⟩, ?_,
    fun f => ⟨fun h => ⟨f, h, rfl⟩, ?_⟩⟩
  · simpa using (key ⟨_, h⟩).symm
  · rintro _ ⟨f, -, rfl⟩
    exact f.2
  · rintro ⟨g, hg, e⟩
    exact Subtype.ext e ▸ hg

variable [Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)]

variable (W v) in
def residueCurve : IntermediateField (AlgebraicClosure (ZMod p)) (ResidueField v) :=
  .adjoin _ (residue v '' {f | f.1 ∈ W})

theorem Residue.residue_mem {f : v} (h : f.1 ∈ W) : residue v f ∈ residueCurve W v :=
  IntermediateField.subset_adjoin _ _ ⟨f, h, rfl⟩

variable (W v) in
theorem Residue.reducesInto : ReducesInto v W (residueCurve W v) :=
  fun a _ h => ⟨⟨_, Residue.residue_mem (h ▸ a.2)⟩, rfl⟩

theorem exists_teichmuller {a : AlgebraicClosure (ZMod p)} (ha : a ≠ 0) :
    ∃ (ζ : v) (n : ℕ), ¬ p ∣ n ∧ ζ.1 ^ n = 1 ∧ residue v ζ = algebraMap _ _ a := by
  obtain ⟨n, hn, h1⟩ : ∃ n, ¬ p ∣ n ∧ a ^ n = 1 := by
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ZMod p) a)
    have : Finite (ZMod p)⟮a⟯ := Module.finite_of_finite (ZMod p)
    let := Fintype.ofFinite (ZMod p)⟮a⟯
    refine ⟨_, fun h => ?_, congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one
      (IntermediateField.AdjoinSimple.gen (ZMod p) a) fun e => ha (congrArg Subtype.val e))⟩
    simpa [Nat.cast_sub Fintype.card_pos] using (CharP.cast_eq_zero_iff (ZMod p)⟮a⟯ p _).2 h
  have h0 : 0 < n := Nat.pos_of_ne_zero fun e => hn (by simp [e])
  have : NeZero n := ⟨h0.ne'⟩
  obtain ⟨f, hf⟩ := residue_surjective (algebraMap _ (ResidueField v) a)
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω n
  obtain ⟨ξ, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := v) (hξ.isIntegral h0).tower_top
  have e := congrArg (residue v)
    ((hξ.of_map_of_injective Subtype.val_injective).pow_sub_pow_eq_prod_sub_mul f 1 h0)
  rw [map_sub, map_pow, hf, ← map_pow, h1, one_pow, map_one, map_one, sub_self, map_prod] at e
  obtain ⟨ζ, hζ, e⟩ := Finset.prod_eq_zero_iff.1 e.symm
  rw [mul_one, map_sub, sub_eq_zero, hf] at e
  exact ⟨ζ, n, hn, congrArg Subtype.val ((Polynomial.mem_nthRootsFinset h0 _).1 hζ), e.symm⟩

theorem mem_residueCurve (hW : X.geometric ≤ W) {a : ResidueField v} :
    a ∈ residueCurve W v ↔ ∃ f : v, f.1 ∈ W ∧ residue v f = a := by
  refine ⟨fun h => ?_, fun ⟨f, hf, e⟩ => e ▸ Residue.residue_mem hf⟩
  induction h using IntermediateField.adjoin_induction with
  | mem _ h => exact h
  | algebraMap a =>
    rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, zero_mem _, by simp⟩
    obtain ⟨ζ, n, hn, h1, e⟩ := exists_teichmuller (v := v) ha
    exact ⟨ζ, hW (mem_geometric_of_isAlgebraic
      (isAlgebraic_of_pow_eq_one (fun e => hn (by simp [e])) h1)), e⟩
  | add _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, rfl⟩, g, hg, rfl⟩ := And.intro h h'
    exact ⟨f + g, add_mem hf hg, map_add _ _ _⟩
  | mul _ _ _ _ h h' =>
    obtain ⟨⟨f, hf, rfl⟩, g, hg, rfl⟩ := And.intro h h'
    exact ⟨f * g, mul_mem hf hg, map_mul _ _ _⟩
  | inv _ _ h =>
    obtain ⟨f, hf, rfl⟩ := h
    by_cases h0 : residue v f = 0
    · exact ⟨f, hf, by rw [h0, inv_zero]⟩
    obtain ⟨q, hq, hr⟩ := exists_div 1 h0
    exact ⟨q, hq ▸ div_mem (one_mem _) hf, by simpa using hr⟩

theorem Residue.reducesInto_constants (hv : X.IsPadic v) :
    ReducesInto v X.constants (AlgebraicClosure (ZMod p)) := by
  let := ((algebraMap X.k X.Ω).comp (algebraMap ℚ_[p] X.k)).toAlgebra
  have : IsScalarTower ℚ_[p] X.k X.Ω := .of_algebraMap_eq fun _ => rfl
  have h : ReducesInto v ℚ_[p] (AlgebraicClosure (ZMod p)) := fun a f e => by
    have := hv.charP
    let φ : ℤ_[p] →+* v :=
      ((algebraMap ℚ_[p] X.Ω).comp PadicInt.Coe.ringHom).codRestrict v fun a => (hv a).2 a.2
    obtain ⟨b, rfl⟩ : ∃ b, φ b = f :=
      ⟨⟨a, (hv a).1 (show algebraMap ℚ_[p] X.Ω a ∈ v from e ▸ f.2)⟩, Subtype.ext e.symm⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (b.appr_spec 1)
    refine ⟨b.appr 1, (sub_eq_zero.1 ?_).symm⟩
    simpa using congrArg (fun x => residue v (φ x)) hc
  exact fun a f e => Residue.exists_algebraMap_eq
    (h.isAlgebraic (e ▸ (mem_algebraicClosure_iff.1 a.2).restrictScalars ℚ_[p]))

variable (W) in
theorem Residue.exists_transcendental (hv : X.IsTypeTwo v) :
    ∃ t : residueCurve W v, Transcendental (AlgebraicClosure (ZMod p)) t := by
  by_contra! h
  have : Algebra.IsAlgebraic (AlgebraicClosure (ZMod p)) (residueCurve W v) := ⟨fun t => not_not.1 (h t)⟩
  obtain ⟨t, ht⟩ := hv.transcendental
  lift t to v using v.mem_of_valuation_le_one t (by simpa using (ht .X Polynomial.monic_X).le)
  obtain ⟨P, hP, e⟩ := Residue.isIntegral_iff.2 (Residue.exists_algebraMap_eq
    (((Residue.reducesInto W v).isAlgebraic (Algebra.IsAlgebraic.isAlgebraic t.1)).restrictScalars
      (AlgebraicClosure (ZMod p))))
  refine (residue_ne_zero_iff (a := P.aeval t)).2 ?_ ?_
  · exact (congrArg _ (Polynomial.aeval_algHom_apply v.subtype.toIntAlgHom t P).symm).trans (ht P hP)
  · exact (Polynomial.aeval_algHom_apply (residue v).toIntAlgHom t P).symm.trans e

omit [Algebra (AlgebraicClosure (ZMod p)) (ResidueField v)] in
theorem Residue.exists_finiteDimensional (Z : X.Cover) [FiniteDimensional X.F Z] {t : X.Ω}
    (ht : Transcendental X.k t) : ∃ M : IntermediateField X.constants⟮t⟯ X.Ω,
      FiniteDimensional X.constants⟮t⟯ M ∧ ∀ f ∈ Z ⊔ X.geometric, f ∈ M := by
  obtain ⟨t₀, -, _⟩ := X.isCurve.finite
  have : Algebra.EssFiniteType X.k X.k⟮t₀⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (by simp))
  have : Algebra.EssFiniteType X.k X.F := .comp _ X.k⟮t₀⟯ _
  obtain ⟨S, hS⟩ := (IntermediateField.essFiniteType_iff (K := Z.restrictScalars X.k)).1
    (Algebra.EssFiniteType.comp X.k X.F Z)
  let M := IntermediateField.adjoin X.constants⟮t⟯ (S : Set X.Ω)
  have hc (a : X.Ω) (ha : IsAlgebraic X.k a) : a ∈ M :=
    M.algebraMap_mem (algebraMap X.constants _ ⟨a, mem_algebraicClosure_iff.2 ha⟩)
  have hZ : Z.restrictScalars X.k ≤ M.toSubfield.toIntermediateField
      fun a => hc _ (isAlgebraic_algebraMap a) :=
    hS ▸ IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin X.constants⟮t⟯ _)
  have hW : Z ⊔ X.geometric ≤ M.toSubfield.toIntermediateField fun a => hZ (Z.algebraMap_mem a) :=
    sup_le (fun _ h => hZ h) (IntermediateField.adjoin_le_iff.2 hc)
  have hle : X.k⟮t⟯ ≤ X.constants⟮t⟯.restrictScalars X.k :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self X.constants t)
  have := X.isCurve.isAlgebraic_adjoin ht
  exact ⟨M, IntermediateField.finiteDimensional_adjoin fun x _ =>
    (Algebra.IsIntegral.isIntegral (R := X.k⟮t⟯) x).map_of_comp_eq
      ((algebraMap X.k⟮t⟯ X.Ω).codRestrict X.constants⟮t⟯ fun a => hle a.2) (.id X.Ω) rfl,
    fun _ h => hW h⟩

theorem isCurve_residueCurve (Z : X.Cover) [FiniteDimensional X.F Z] (hv : X.IsTypeTwo v) :
    IsCurve (AlgebraicClosure (ZMod p)) (residueCurve (Z ⊔ X.geometric) v) := by
  refine ⟨?_, fun _ => Residue.exists_algebraMap_eq⟩
  obtain ⟨t, ht⟩ := Residue.exists_transcendental (Z ⊔ X.geometric) hv
  refine ⟨t, ht, ?_⟩
  choose f hf hres using fun a : residueCurve (Z ⊔ X.geometric) v =>
    (mem_residueCurve le_sup_right).1 a.2
  generalize residueCurve (Z ⊔ X.geometric) v = R at *
  have ht' : Transcendental (AlgebraicClosure (ZMod p)) (residue v (f t)) :=
    hres t ▸ (transcendental_algebraMap_iff (algebraMap R (ResidueField v)).injective).2 ht
  have hc := Residue.reducesInto_constants hv.isPadic
  obtain ⟨M, _, hM⟩ := Residue.exists_finiteDimensional Z (t := f t)
    fun h => ht' (hc.isAlgebraic (h.tower_top _))
  have h : ReducesInto v X.constants⟮(f t).1⟯ (AlgebraicClosure (ZMod p))⟮t⟯ := fun a g e => by
    have hg := hc.mem_adjoin_of_transcendental ht' (x := g) (e ▸ a.2)
    rw [hres, ← IntermediateField.lift_adjoin_simple] at hg
    obtain ⟨b, hb, e⟩ := hg
    exact ⟨⟨b, hb⟩, e⟩
  let b := Module.Basis.ofVectorSpace (AlgebraicClosure (ZMod p))⟮t⟯ R
  have hli := h.linearIndependent (f := fun i => f (b i)) (by
    simp only [hres]
    exact b.linearIndependent.map' (IsScalarTower.toAlgHom _ R (ResidueField v)).toLinearMap
      (LinearMap.ker_eq_bot.2 Subtype.val_injective))
  have := (LinearIndependent.of_comp (v := fun i => (⟨f (b i), hM _ (hf _)⟩ : M))
    M.val.toLinearMap hli).finite
  exact .of_basis b

theorem Residue.genus_eq {R R' : Type} [Field R] [Field R'] [Algebra (AlgebraicClosure (ZMod p)) R]
    (f : R ≃+* R') :
    genus (AlgebraicClosure (ZMod p)) R = genus (algebraicClosure (⊥ : Subfield R') R') R' := by
  let := (f.toRingHom.comp (algebraMap (AlgebraicClosure (ZMod p)) R)).toAlgebra
  let i := algebraMap (AlgebraicClosure (ZMod p)) R'
  have : Algebra.IsIntegral ℤ (⊥ : Subfield R') := ⟨fun a =>
    (Residue.isIntegral_iff.2 ((bot_le : ⊥ ≤ i.fieldRange) a.2)).tower_bot_of_field⟩
  let e := i.codRestrict (algebraicClosure (⊥ : Subfield R') R') fun a =>
    mem_algebraicClosure_iff'.2 (Residue.isIntegral_iff.2 ⟨a, rfl⟩).tower_top
  refine genus_congr (.ofBijective e ⟨e.injective, fun a => ?_⟩) f fun _ => rfl
  exact ((Residue.isIntegral_iff (p := p)).1
    (isIntegral_trans _ (mem_algebraicClosure_iff'.1 a.2))).imp fun _ h => Subtype.ext h

theorem genusAt_eq (hW : X.geometric ≤ W) :
    X.genusAt W v = genus (AlgebraicClosure (ZMod p)) (residueCurve W v) := by
  let V := v.comap (algebraMap W X.Ω)
  let φ : V →+* residueCurve W v := ((residue v).comp (((algebraMap W X.Ω).comp V.subtype).codRestrict v
    fun f => f.2)).codRestrict _ fun f => Residue.residue_mem f.1.2
  have hφ : Function.Surjective φ := fun a => by
    obtain ⟨f, hf, e⟩ := (mem_residueCurve hW).1 a.2
    exact ⟨⟨⟨f, hf⟩, f.2⟩, Subtype.ext e⟩
  have := IsLocalHom.of_surjective φ hφ
  exact (Residue.genus_eq (RingEquiv.ofBijective (ResidueField.lift φ)
    ⟨RingHom.injective _, .of_comp (g := residue V) hφ⟩).symm).symm

theorem Residue.valuation_eq_iff {w : ValuationSubring X.Ω} {O : ValuationSubring (ResidueField v)}
    (hO : ∀ f : v, residue v f ∈ O ↔ f.1 ∈ w) {f g : v} {a b : residueCurve W v}
    (hf : a.1 = residue v f) (hg : b.1 = residue v g) (ha : a ≠ 0) (hb : b ≠ 0) :
    (O.comap (algebraMap (residueCurve W v) _)).valuation a =
      (O.comap (algebraMap (residueCurve W v) _)).valuation b ↔ w.valuation f = w.valuation g := by
  have key {f g : v} {a b : residueCurve W v} (hf : a.1 = residue v f) (hg : b.1 = residue v g)
      (hb : b ≠ 0) : (O.comap (algebraMap (residueCurve W v) _)).valuation a ≤
        (O.comap (algebraMap (residueCurve W v) _)).valuation b ↔ w.valuation f ≤ w.valuation g := by
    have h0 : residue v g ≠ 0 := fun e => hb (Subtype.ext (hg.trans e))
    obtain ⟨q, hq, hr⟩ := exists_div f h0
    rw [← div_mem_iff hb, ← div_mem_iff (coe_ne_zero h0), ← hq, ← hO, hr, ← hf, ← hg]
    rfl
  rw [le_antisymm_iff, le_antisymm_iff, key hf hg hb, key hg hf ha]

theorem isUnramifiedAt_iff (hW : X.geometric ≤ W) {n : ℕ} (hn : n ≠ 0) {s : v} (h1 : v.valuation s = 1)
    (hs : s.1 ^ n ∈ W) {u : residueCurve W v} (hu : u.1 = residue v s ^ n) :
    IsUnramifiedAt W v n s ↔ ∀ O : ValuationSubring (residueCurve W v),
      IsPlace (AlgebraicClosure (ZMod p)) O → ∃ h, O.valuation u = O.valuation h ^ n := by
  have s0 := residue_ne_zero_iff.2 h1
  have u0 : u ≠ 0 := fun e => pow_ne_zero n s0 (by rw [← hu, e]; rfl)
  have key {w : ValuationSubring X.Ω} {O : ValuationSubring (ResidueField v)}
      (hO : ∀ f : v, residue v f ∈ O ↔ f.1 ∈ w) {g : v} {b : residueCurve W v}
      (hg : b.1 = residue v g) (hb : b ≠ 0) : (O.comap (algebraMap (residueCurve W v) _)).valuation u =
        (O.comap (algebraMap (residueCurve W v) _)).valuation b ^ n ↔
          w.valuation s = w.valuation g := by
    rw [← map_pow, Residue.valuation_eq_iff hO (f := s ^ n) (g := g ^ n) (by simp [hu]) (by simp [hg]) u0
      (pow_ne_zero n hb)]
    simp [pow_left_inj₀ zero_le zero_le hn]
  refine ⟨fun H O _ => ?_, fun H => ⟨coe_ne_zero s0, hs, fun w hw => ?_⟩⟩
  · obtain ⟨O, rfl⟩ := exists_comap_eq (E := ResidueField v) O
    obtain ⟨w, hw, hO⟩ := exists_composite_valuationSubring O
    obtain ⟨h, hh, e⟩ := H.valuation w hw
    have e1 : v.valuation h = 1 := (congrArg (w.mapOfLE v hw) e).symm.trans h1
    lift h to v using v.mem_of_valuation_le_one h e1.le
    exact ⟨⟨_, Residue.residue_mem hh⟩,
      (key hO rfl fun z => residue_ne_zero_iff.2 e1 (congrArg Subtype.val z)).2 e⟩
  · have H' (O : ValuationSubring (residueCurve W v)) : ∃ h, O.valuation u = O.valuation h ^ n := by
      rcases eq_or_ne O ⊤ with rfl | hne
      · refine ⟨1, ?_⟩
        rw [← map_pow, one_pow]
        exact le_antisymm ((div_mem_iff one_ne_zero).1 trivial) ((div_mem_iff u0).1 trivial)
      exact H O ⟨hne, Residue.algebraMap_mem O⟩
    obtain ⟨O, hO⟩ := exists_residue_valuationSubring hw
    obtain ⟨b, e⟩ := H' (O.comap (algebraMap _ _))
    obtain ⟨g, hg, hres⟩ := (mem_residueCurve hW).1 b.2
    exact ⟨g, hg, (key hO hres.symm fun z => u0 (by simpa [z, hn] using e)).1 e⟩

end MainClauses.AnabelianReciprocity.PadicSection.Excision
