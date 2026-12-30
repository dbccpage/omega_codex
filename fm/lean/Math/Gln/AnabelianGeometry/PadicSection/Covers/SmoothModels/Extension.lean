import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.SmoothModels.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Sublemmas.Part17
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GoodReduction.ReductionBases.SimpleExtensionIndependence

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
open IsLocalRing Module Forms ProPGrothendieck.MotivicMarkedExtensions.T1
open SectionsAndComplements.FunctionField₂ (genus)
open scoped IntermediateField

namespace Extension

theorem exists_lift {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {r : A →+* B}
    (hr : Function.Surjective r) (f : A →+* C) (h : ∀ a, r a = 0 → f a = 0) :
    ∃ φ : B →+* C, ∀ a, φ (r a) = f a :=
  ⟨r.liftOfSurjective hr ⟨f, h⟩, r.liftOfSurjective_comp_apply hr _⟩

section UnitBall
variable {A Ω : Type} [Field A] [Field Ω] {abs : AbsoluteValue Ω ℝ} (f : A →+* Ω)

theorem residue_eq_zero_iff_lt {U : ValuationSubring A} (h : ∀ a, a ∈ U ↔ abs (f a) ≤ 1) (a : U) :
    residue U a = 0 ↔ abs (f a) < 1 := by
  rw [residue_eq_zero_iff, ← ValuationSubring.coe_mem_nonunits_iff, U.mem_nonunits_iff_or, h]
  rcases eq_or_ne (a : A) 0 with h0 | h0
  · simp [h0]
  · rw [or_iff_right h0, not_le, map_inv₀, map_inv₀, one_lt_inv₀ (abs.pos (by simpa only [map_ne_zero]))]

theorem exists_residue (h : IsNonarchimedean abs) :
    ∃ (U : ValuationSubring A) (R : Type) (_ : Field R) (r : U →+* R), Function.Surjective r ∧
      (∀ a, a ∈ U ↔ abs (f a) ≤ 1) ∧ ∀ a, r a = 0 ↔ abs (f a) < 1 := by
  let w : Valuation Ω NNReal :=
    { toFun a := ⟨abs a, abs.nonneg a⟩
      map_zero' := Subtype.ext abs.map_zero
      map_one' := Subtype.ext abs.map_one
      map_mul' a b := Subtype.ext (abs.map_mul a b)
      map_add_le_max' := h }
  exact ⟨(w.comap f).valuationSubring, _, _, residue _, residue_surjective, fun _ => .rfl,
    residue_eq_zero_iff_lt f fun _ => .rfl⟩

end UnitBall

theorem exists_residue_constants (p : ℕ) [hp : Fact p.Prime] :
    ∃ (O : ValuationSubring (PadicAlgCl p)) (κ : Type) (_ : Field κ) (r : O →+* κ),
      Function.Surjective r ∧ (∀ c, c ∈ O ↔ ‖c‖ ≤ 1) ∧ (∀ c, r c = 0 ↔ ‖c.1‖ < 1) ∧
        IsAlgClosed κ ∧ CharP κ p ∧ ∀ a : κ, IsIntegral ℤ a := by
  obtain ⟨O, κ, _, r, hr, hO, h0⟩ := exists_residue (abs := NormedField.toAbsoluteValue _)
    (.id _) (PadicAlgCl.isNonarchimedean p)
  obtain ⟨ρ, e⟩ : ∃ ρ : PadicAlgCl p → κ, ∀ a : O, ρ a = r a :=
    ⟨_, Subtype.val_injective.extend_apply r 0⟩
  have hρ : CurvesPositiveChar.IsConstantResidueMap ρ := by
    refine ⟨fun a b ha hb => ?_, hr.forall.2 fun a => ⟨a, (hO _).1 a.2, e a⟩⟩
    lift a to O using (hO _).2 ha
    lift b to O using (hO _).2 hb
    rw [e, e, ← map_add, ← map_mul]
    exact ⟨e (a + b), e (a * b), h0 a⟩
  obtain ⟨hκ, hchar, hpow⟩ := (CurvesPositiveChar.rc_holds p).2 κ ρ hρ
  refine ⟨O, κ, _, r, hr, hO, h0, hκ, hchar, fun a => ?_⟩
  obtain ⟨n, hn, ha⟩ := hpow a
  refine ⟨.X ^ p ^ n - .X, Polynomial.monic_X_pow_sub ?_, by simp [ha]⟩
  rw [Polynomial.degree_X]
  exact_mod_cast Nat.one_lt_pow hn hp.out.one_lt

theorem finrank_le_of_generate {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F]
    [Algebra K L] (f : F →+* L) (t : F) [FiniteDimensional k⟮t⟯ F] [FiniteDimensional K⟮f t⟯ L]
    (hk : ∀ a, ∃ c, algebraMap K L c = f (algebraMap k F a))
    (hL : ∀ E : IntermediateField K L, (∀ a, f a ∈ E) → ∀ a, a ∈ E) :
    finrank K⟮f t⟯ L ≤ finrank k⟮t⟯ F := by
  have hle : k⟮t⟯.toSubfield ≤ K⟮f t⟯.toSubfield.comap f := by
    refine IntermediateField.adjoin_le_subfield k _ ?_ ?_
    · rintro _ ⟨a, rfl⟩
      obtain ⟨c, hc⟩ := hk a
      exact show f _ ∈ K⟮f t⟯ from hc ▸ K⟮f t⟯.algebraMap_mem c
    · exact Set.singleton_subset_iff.2 (IntermediateField.mem_adjoin_simple_self K (f t))
  have b := finBasis k⟮t⟯ F
  refine (finrank_le_of_span_eq_top (R := K⟮f t⟯) (v := fun i => f (b i)) (top_unique fun a _ => ?_)).trans
    (Fintype.card_fin _).le
  have ha : a ∈ (IntermediateField.adjoin K⟮f t⟯ (f.range.toSubmonoid : Set L)).toSubalgebra :=
    hL ((IntermediateField.adjoin K⟮f t⟯ (f.range.toSubmonoid : Set L)).restrictScalars K)
      (fun a => IntermediateField.subset_adjoin K⟮f t⟯ (f.range.toSubmonoid : Set L) ⟨a, rfl⟩) a
  rw [IntermediateField.adjoin_toSubalgebra, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
    Submonoid.closure_eq] at ha
  refine Submodule.span_le.2 ?_ ha
  rintro _ ⟨c, rfl⟩
  rw [← b.sum_repr c, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  generalize b.repr c i = u
  rw [Algebra.smul_def, map_mul]
  exact Submodule.smul_mem (Submodule.span K⟮f t⟯ (Set.range fun i => f (b i))) (x := f (b i))
    ⟨f u, hle u.2⟩ (Submodule.subset_span ⟨i, rfl⟩)

theorem rank_residue_le {K κ L R : Type} [Field K] [Field κ] [Field L] [Field R] [Algebra K L]
    [Algebra κ R] {O : ValuationSubring K} {ρ : O →+* κ} {U : ValuationSubring L} {r : U →+* R}
    (hU : ∀ c, algebraMap K L c ∈ U ↔ c ∈ O)
    (hρ : ∀ (c : O) h, r ⟨algebraMap K L c, h⟩ = algebraMap κ R (ρ c)) (hr : Function.Surjective r)
    {s : U} (hs : Transcendental κ (r s)) [FiniteDimensional K⟮s.1⟯ L] :
    Module.rank κ⟮r s⟯ R ≤ finrank K⟮s.1⟯ L := by
  refine rank_le fun T hT => ?_
  choose u hu using fun a : T => hr a
  have : LinearIndependent K⟮s.1⟯ fun i => (u i).1 := Fintype.linearIndependent_iff.2 fun c hc i => by
    have h := ProPGrothendieck.PlaceModelReduction.L.K.d3_on hU hρ (.of_surjective r hr) s.2 hs u (by simpa only [hu] using hT) c i
    rw [show ∑ j, (c j : L) * u j = 0 from hc] at h
    simpa using h
  simpa using this.fintype_card_le_finrank

theorem finrank_le_of_constants {κ₀ R₀ κ R : Type} [Field κ₀] [Field R₀] [Field κ] [Field R]
    [PerfectField κ₀] [IsAlgClosed κ] [Algebra κ₀ R₀] [Algebra κ R] (hκ₀ : ∀ a : κ₀, IsIntegral ℤ a)
    (hκ : ∀ a : κ, IsIntegral ℤ a) (hconst : ∀ a : R₀, IsAlgebraic κ₀ a → a ∈ (algebraMap κ₀ R₀).range)
    (φ : R₀ →+* R) {t : R₀} {s : R} (e : φ t = s) (hs : Transcendental κ s) [FiniteDimensional κ⟮s⟯ R] :
    finrank κ₀⟮t⟯ R₀ ≤ finrank κ⟮s⟯ R := by
  subst e
  let j := φ.comp (algebraMap κ₀ R₀)
  have hj (a : κ₀) : j a ∈ (algebraMap κ R).fieldRange :=
    minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _
      (minpoly.irreducible ((hκ₀ a).map j.toIntAlgHom).tower_top))
  let _ := φ.toAlgebra
  let _ := j.toAlgebra
  let _ := ((algebraMap κ R).rangeRestrictFieldEquiv.symm.toRingHom.comp (j.codRestrict _ hj)).toAlgebra
  have : IsScalarTower κ₀ R₀ R := .of_algebraMap_eq' rfl
  have : IsScalarTower κ₀ κ R := .of_algebraMap_eq fun a =>
    congrArg Subtype.val ((algebraMap κ R).rangeRestrictFieldEquiv.apply_symm_apply ⟨j a, hj a⟩).symm
  have : Algebra.IsIntegral κ₀ κ := ⟨fun a => (hκ a).tower_top⟩
  have ht : Transcendental κ₀ t := fun h => hs ((h.algebraMap (A := R)).tower_top κ)
  obtain ⟨b, hb⟩ := exists_linearIndependent_of_le_finrank (R := κ₀⟮t⟯) (M := R₀) le_rfl
  have h := GenusBound.linearIndependent_algebraMap (κ := κ) (R := R) hconst (AbsoluteGrothendieck.ReductionOfPlaces.on_pow_mul ht b hb)
  simp only [map_mul, map_pow] at h
  simpa using (AbsoluteGrothendieck.ReductionOfPlaces.on_of_pow (φ t) (fun i => φ (b i)) h).fintype_card_le_finrank

theorem primeClosure_spec (p : ℕ) [Fact p.Prime] (R : Type) [Field R] [CharP R p] :
    PerfectField (primeClosure R) ∧ (∀ a : primeClosure R, IsIntegral ℤ a) ∧
      ∀ a : R, IsAlgebraic (primeClosure R) a → a ∈ (algebraMap (primeClosure R) R).range :=
  have := Subfield.fintypeBot R p
  ⟨Algebra.IsAlgebraic.perfectField (⊥ : Subfield R),
    fun a => isIntegral_trans (A := (⊥ : Subfield R)) a (Algebra.IsIntegral.isIntegral a),
    fun a ha => ⟨⟨a, mem_algebraicClosure_iff.2 (ha.restrictScalars _)⟩, rfl⟩⟩

theorem genus_le_and_finrank_le (p : ℕ) [Fact p.Prime] {κ R₀ : Type} [Field κ] [IsAlgClosed κ]
    [CharP κ p] [Field R₀] (hκ : ∀ a : κ, IsIntegral ℤ a) (C : CurvesPositiveChar.Fn κ) (φ : R₀ →+* C.F) {t : R₀}
    {s : C.F} (e : φ t = s) (hs : Transcendental κ s) :
    (∃ g : ℕ, genus (primeClosure R₀) R₀ ≤ g ∧ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.IsRiemannGenus κ C.F g) ∧
      finrank (primeClosure R₀)⟮t⟯ R₀ ≤ finrank κ⟮s⟯ C.F := by
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap κ C.F).injective p
  have : CharP R₀ p := φ.charP φ.injective p
  have := AbsoluteGrothendieck.ClassGroupPTorsion.C.finiteDimensional_adjoin_of_transcendental₅ hs
  obtain ⟨_, hκ₀, hconst⟩ := primeClosure_spec p R₀
  obtain ⟨d, x, hx⟩ := Canonical.exists_derivation C
  obtain ⟨g, hg, hG⟩ := (canonicalStep p κ C).2.1
  exact ⟨⟨g, (GenusBound.genus_le p hx hκ₀ hκ hconst φ).trans hg.le, hG⟩,
    finrank_le_of_constants hκ₀ hκ hconst φ e hs⟩

end Extension

open Extension in
theorem constantExtensionStep : ConstantExtensionStep := by
  intro p _ X _ L _ _ _ v t abs g halg hL habs hv hg _ hdeg
  obtain ⟨O, κ, _, ρ, hρ, hO, hρ0, _, _, hκ⟩ := exists_residue_constants p
  obtain ⟨U, R, _, r, hr, hU, hr0⟩ := exists_residue (algebraMap L X.Ω) habs.isNonarchimedean
  let ι : X.F →+* L :=
    (algebraMap X.F X.Ω).codRestrict L fun a => (hL _).2 (X.geometric.algebraMap_mem a)
  let i : v →+* U := ι.restrict v U fun a ha => (hU _).2 ((hv a).1 ha)
  have hOU (c) : algebraMap (PadicAlgCl p) L c ∈ U ↔ c ∈ O := by
    rw [hU, hO, ← habs.algebraMap_eq]
    rfl
  let j : O →+* U := (algebraMap (PadicAlgCl p) L).restrict O U fun c => (hOU c).2
  obtain ⟨φ, hφ⟩ := exists_lift residue_surjective (r.comp i) fun a ha =>
    (hr0 _).2 ((residue_eq_zero_iff_lt _ hv a).1 ha)
  obtain ⟨ψ, hψ⟩ := exists_lift hρ (r.comp j) fun c hc =>
    (hr0 _).2 ((habs.algebraMap_eq c).trans_lt ((hρ0 c).1 hc))
  let _ := ψ.toAlgebra
  have hconst (a : R) (ha : IsAlgebraic κ a) : a ∈ (algebraMap κ R).range :=
    minpoly.mem_range_of_degree_eq_one _ _
      (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))
  have hs : Transcendental κ (r (i t)) := fun h => by
    obtain ⟨c, hc⟩ := hρ.exists.1 (hconst _ h)
    have := (hr0 (i t - j c)).1 (by rw [map_sub, ← hc]; exact sub_eq_zero.2 (hψ c))
    exact this.not_ge ((le_max_left _ _).trans (habs.sub_eq c).ge)
  have ht : Transcendental (PadicAlgCl p) (ι t) := fun h => by
    obtain ⟨P, hP, h0⟩ := (h.algebraMap (A := X.Ω)).isIntegral
    exact (habs.one_le P hP).not_gt ((abs.eq_zero.2 h0).trans_lt one_pos)
  obtain ⟨hfin, hpoles⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.finrank_eq_deg_poleDivisor₂ ht
  have hup : finrank (PadicAlgCl p)⟮ι t⟯ L ≤ finrank X.k⟮t.1⟯ X.F := by
    refine finrank_le_of_generate ι t.1 (fun a => ?_) fun E hE a => ?_
    · exact ((halg _).1 (isAlgebraic_algebraMap a)).imp fun c hc =>
        Subtype.ext (hc.trans (IsScalarTower.algebraMap_apply X.k X.F X.Ω a))
    refine (IntermediateField.mem_lift a).1 (IntermediateField.adjoin_le_subfield X.F _
      (K := (IntermediateField.lift E).toSubfield) ?_ (fun b hb => ?_) ((hL a).1 a.2))
    · rintro _ ⟨b, rfl⟩
      exact ⟨ι b, hE b, rfl⟩
    · obtain ⟨c, rfl⟩ := (halg b).1 hb
      exact (IntermediateField.lift E).algebraMap_mem c
  have : FiniteDimensional (PadicAlgCl p)⟮(i t).1⟯ L := hfin
  have hrank := rank_residue_le hOU (fun c _ => (hψ c).symm) hr hs
  obtain ⟨_, _, _, -⟩ := coordinateStep κ R
    ⟨⟨_, hs, rank_lt_aleph0_iff.1 (hrank.trans_lt Cardinal.natCast_lt_aleph0)⟩, hconst⟩
  obtain ⟨⟨g', hg', hG⟩, hdown⟩ := genus_le_and_finrank_le p hκ { F := R } φ (hφ t) hs
  refine ⟨κ, _, ‹_›, ‹_›, { F := R },
    ⟨U, r, hr, fun c hc => ⟨_, (hψ ⟨c, (hOU c).1 hc⟩).symm⟩,
      hρ.forall.2 fun c => ⟨c, (j c).2, (hψ c).symm⟩⟩,
    i t, g', hU, rfl, ⟨hs, ?_⟩, by exact_mod_cast hg.trans hg', hG⟩
  refine (AbsoluteGrothendieck.ClassGroupPTorsion.C.finrank_eq_deg_poleDivisor₂ hs).2.symm.trans (.trans ?_ hpoles)
  exact congrArg _ ((finrank_le_of_rank_le hrank).antisymm (hup.trans (hdeg.trans hdown)))

end MainClauses.AnabelianReciprocity.PadicSection.Covers.Model
