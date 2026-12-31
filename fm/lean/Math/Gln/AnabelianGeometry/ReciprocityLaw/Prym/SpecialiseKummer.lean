import Gln.AnabelianGeometry.ReciprocityLaw.Prym.SpecialiseTorsion
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.FieldMapAsAlgebra
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverReduction.Genus
import Gln.AnabelianGeometry.Foundations.Curves.Shafarevich.Part02
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionSpreading.GaussValuation
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.CyclicCoverGenus
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.DegreeOverSimpleSubfield
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.KummerValuation
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.KummerCover.GaussRing

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise.Kummer
open PadicSections.B PadicSections.V PadicSections.K PadicSections.Z PadicSections.G.FunctionFieldLanglands IsLocalRing Module Polynomial Specialise.Torsion

variable {E F F' : Type} [Field E] [Field F] [Algebra E F] [Field F'] [Algebra E F'] [Algebra F F']
  [IsScalarTower E F F'] {O : ValuationSubring E} {ℓ : ℕ}

def IsGoodReduction (O : ValuationSubring E) (B : ValuationSubring F) : Prop :=
  ∃ (Fb : Type) (_ : Field Fb) (_ : Algebra (ResidueField O) Fb) (G : GoodRed E O F Fb),
    G.NoDefect ∧ G.A = B

theorem exists_finset_goodReduction [IsAlgClosed E] (hF : IsFunField E F) :
    ∃ (x : F) (c : Finset E), Transcendental E x ∧
      ∀ (O : ValuationSubring E) (B : ValuationSubring F), (c : Set E) ⊆ O →
        (∀ a, algebraMap E F a ∈ B ↔ a ∈ O) → (∀ a ∈ O, B.valuation (x - algebraMap E F a) = 1) →
        IsGoodReduction O B := by
  classical
  obtain ⟨D⟩ := nonempty_degreeOnePlaceMulTable hF ∅ (by simp)
  refine ⟨D.x, D.Z ∪ D.Z.image (·⁻¹), fun hx => ?_, fun O B hc h1 h2 => ?_⟩
  · obtain ⟨a, ha⟩ := hF.2.2 _ hx
    have := D.indep.eq_of_smul_apply_eq_smul_apply 1 a (1, 0) (0, 0) one_ne_zero
      (by simp [Algebra.smul_def, ha])
    simp at this
  · obtain ⟨Fb, _, _, G, -, hG, -⟩ := PadicSections.G.GoodReductionExistence.exists_goodRed_labelledCurveModuli D O
      (Subring.closure_le.2 (by rwa [Finset.coe_union, Finset.coe_image] at hc))
    exact ⟨Fb, _, _, G, ⟨_, hG⟩, ((eq_reductionRing_iff_gauss_valuation G _ hG B).2 ⟨h1, h2⟩).symm⟩

theorem exists_isDivOf_nsmul [IsAlgClosed E] (hF : IsFunField E F) {f : F} (hf : f ≠ 0) {n : ℕ}
    (hn : n ≠ 0) (h : ∀ V : HPlace E F, ∃ g, V.1.valuation f = V.1.valuation g ^ n) :
    ∃ D, IsDivOf E F f (n • D) := by
  obtain ⟨hunif, hdiv⟩ := exists_isUnif_and_exists_isDivOf₂ hF
  obtain ⟨D, hD⟩ := hdiv f hf
  refine ⟨D.mapRange (· / (n : ℤ)) (by simp), fun V t ht => ?_⟩
  obtain ⟨g, hg⟩ := h V
  obtain ⟨S, hS⟩ := hdiv g (by rintro rfl; simp [hn, hf] at hg)
  rw [hD V t ht, hS V t ht, ← zpow_natCast, ← zpow_mul',
    zpow_right_inj₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.ne] at hg
  rw [hD V t ht, Finsupp.smul_apply, Finsupp.mapRange_apply, nsmul_eq_mul,
    Int.mul_ediv_cancel' ⟨_, hg⟩]

theorem exists_goodReduction_of_unit {Fb : Type} [Field Fb] [Algebra (ResidueField O) Fb]
    (hO : ClosedRk1 E O) (G : GoodRed E O F Fb) (hG : G.NoDefect) (hℓ : ℓ.Prime)
    (hunit : G.A.valuation ℓ = 1) (c : PadicSections.O.CycCov (k := E) (F := F) ℓ F')
    (hv : G.A.valuation c.f = 1) : ∃ B : ValuationSubring F', IsGoodReduction O B ∧
      ∀ B' : ValuationSubring F', (∀ a, algebraMap F F' a ∈ B' ↔ a ∈ G.A) → B' = B := by
  have := hO.2.1
  have hf := (G.A.valuation_le_one_iff _).1 hv.le
  have hres : (ℓ : ResidueField O) ≠ 0 := fun h => hunit.not_lt <| (G.res_eq_zero ℓ).1 (by
    rw [map_natCast, ← map_natCast (algebraMap (ResidueField O) Fb), h, map_zero])
  obtain ⟨r, hr⟩ := exists_isDivisorReduction G hO hG
  have hirr : Irreducible (X ^ ℓ - C (G.res ⟨c.f, hf⟩)) :=
    X_pow_sub_C_irreducible_of_prime hℓ fun b hb => by
      obtain ⟨g, hg⟩ := exists_pow_eq hO hr hunit hG c.div hv (hb.trans (Defs_red_mem G hf).symm)
      exact pow_ne_of_irreducible_X_pow_sub_C (irreducible_X_pow_sub_C_of_finrank_eq₂ hℓ.ne_zero c.pow c.gen c.deg)
        dvd_rfl hℓ.ne_one g hg
  obtain ⟨B, hover, hunique, hvalues, hy, ι, hι, hgen, hdeg⟩ := kummer_gauss_ring_exists F G.A Fb G.res
    G.res_surj G.res_eq_zero F' ℓ c.y c.f hℓ.pos c.pow c.gen c.deg hf hv hirr
  let := (ι.comp (algebraMap (ResidueField O) Fb)).toAlgebra
  let := ι.toAlgebra
  have : IsScalarTower (ResidueField O) Fb (ResidueField B) := .of_algebraMap_eq fun _ => rfl
  obtain ⟨hgen, hdeg⟩ := PadicSections.G.V.fieldMapAsAlgebra_holds Fb (ResidueField B) ι _ ℓ hℓ.pos hgen hdeg
  have hF' := finiteExtensionFunctionField_holds E F F' hO.1 (finite_of_finrank_pos (c.deg.symm ▸ hℓ.pos)) G.fun_F
  have hFb' := finiteExtensionFunctionField_holds _ Fb (ResidueField B) hO.2.2.2.1
    (finite_of_finrank_pos (hdeg.symm ▸ hℓ.pos)) G.isFunField_reduction
  have hpow : residue B ⟨c.y, hy⟩ ^ ℓ = ι (G.red c.f) := by
    rw [Defs_red_mem G hf, hι _ hf ((hover _).2 hf), ← map_pow]
    exact congrArg _ (Subtype.ext c.pow)
  have hurwitz := PadicSections.G.Z.unramifiedKummerCoverGenus_of_hurwitzCyclicCover (hurwitz_cyclic_cover_of_riemannRoch CBaseT_base riemannRoch_algClosed)
  let G' : GoodRed E O F' (ResidueField B) :=
    { A := B
      int_iff e := by rw [IsScalarTower.algebraMap_apply E F F', hover, G.int_iff]
      val_surj a := by
        obtain ⟨b, hb⟩ := hvalues a
        obtain ⟨e, he⟩ := G.val_surj b
        exact ⟨e, by rw [hb, IsScalarTower.algebraMap_apply E F F', valuationEqInExtension_holds F F' _ B hover b _ he]⟩
      res := residue B
      res_surj := residue_surjective
      res_eq_zero a := (residue_eq_zero_iff a).trans (B.valuation_lt_one_iff a)
      res_const e he := by
        change _ = ι (algebraMap _ Fb _)
        rw [← G.res_const e he, hι _ _ ((hover _).2 ((G.int_iff e).2 he))]
        exact congrArg _ (Subtype.ext (IsScalarTower.algebraMap_apply E F F' e))
      genus := ℓ * (G.genus - 1) + 1
      fun_F := hF'
      isFunField_reduction := hFb'
      genus_F := hurwitz E F F' ℓ c.y c.f c.D hO.1 (Nat.cast_ne_zero.2 hℓ.ne_zero) c.pow c.div c.gen
        c.deg G.fun_F hF' _ G.genus_F
      isGenus_reduction := hurwitz _ Fb _ ℓ _ (G.red c.f) (r c.D) hO.2.2.2.1 hres hpow
        (map_nsmul r ℓ c.D ▸ hr.isDivOf hv c.div) hgen hdeg G.isFunField_reduction hFb' _ G.isGenus_reduction }
  obtain ⟨x, hx, htr, hpos, heq⟩ := hG
  refine ⟨B, ⟨_, _, _, G', ⟨algebraMap F F' x, (hover x).2 hx, ?_⟩, rfl⟩, hunique⟩
  have hred : G'.red (algebraMap F F' x) = algebraMap Fb _ (G.red x) := by
    rw [Defs_red_mem G hx, Defs_red_mem G' ((hover x).2 hx)]
    exact (hι _ _ _).symm
  rw [hred, degreeOverSimpleSubfield_holds E F F' ℓ x hℓ.pos c.deg hpos,
    degreeOverSimpleSubfield_holds _ Fb _ ℓ (G.red x) hℓ.pos hdeg (heq ▸ hpos), ← heq]
  exact ⟨(transcendental_algebraMap_iff (RingHom.injective _)).2 htr, Nat.mul_pos hℓ.pos hpos, rfl⟩

theorem IsGoodReduction.exists_extension {A : ValuationSubring F} (hA : IsGoodReduction O A)
    (hO : ClosedRk1 E O) (hℓ : ℓ.Prime) (hunit : A.valuation ℓ = 1) {y : F'} {f : F} (hf : f ≠ 0)
    (hy : y ^ ℓ = algebraMap F F' f) (hgen : Algebra.adjoin F {y} = ⊤) (hdeg : finrank F F' = ℓ)
    (h : ∀ V : HPlace E F, ∃ g, V.1.valuation f = V.1.valuation g ^ ℓ) :
    ∃ B : ValuationSubring F', IsGoodReduction O B ∧
      ∀ B' : ValuationSubring F', (∀ a, algebraMap F F' a ∈ B' ↔ a ∈ A) → B' = B := by
  have := hO.1
  obtain ⟨Fb, _, _, G, hG, rfl⟩ := hA
  obtain ⟨D, hD⟩ := exists_isDivOf_nsmul G.fun_F hf hℓ.ne_zero h
  obtain ⟨c, hc, hv⟩ := exists_smul_unit G hf
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hℓ.pos
  refine exists_goodReduction_of_unit hO G hG hℓ hunit
    ⟨c • y, c ^ ℓ • f, D, ?_, isDivOf_smul hD hc, ?_, hdeg⟩ hv
  · rw [_root_.smul_pow, hy]
    exact (map_smul (IsScalarTower.toAlgHom E F F') _ f).symm
  · rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have := Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton F (c • y)) (algebraMap E F c⁻¹)
    rwa [algebraMap_smul, inv_smul_smul₀ (ne_zero_pow hℓ.ne_zero hc)] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Specialise.Kummer
