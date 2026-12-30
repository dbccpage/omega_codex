import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.LinearFormCoefficients
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.AdequacyIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.AuxiliaryPrimeChoice
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.LocalStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.SchurDensity
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.SpecializationData
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm
noncomputable section
namespace EllipticTateModule.WeierstrassCubicScheme
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (F : MvPolynomial (Fin (2 + 1)) R) {B : CommRingCat.{0}}

def Cub : Prop := ∀ (B : Type) [CommRing B] (φ : R →+* B) (a : Fin (2 + 1) → B) (u : B),
  eval₂Hom φ (fun l => u * a l) F = u ^ 3 * eval₂Hom φ a F
def V (c : ℕ) (φ : R →+* B) (a : Fin (2 + 1) → B) : Fin (3 + 1) → B :=
  Fin.cons (c * eval₂Hom φ a F) fun l => a l ^ 3
def Rel (c : ℕ) (B : CommRingCat.{0}) (g : Spec B ⟶ Proj (HomogeneousGrading₂ R 2)) (h : Spec B ⟶ Proj (HomogeneousGrading₂ R 3)) : Prop :=
  ∃ a, ∃ φ : .of R ⟶ B, IsHomogeneousCoords g a ∧ g ≫ ProjSpace.π R 2 = Spec.map φ ∧ h ≫ ProjSpace.π R 3 = Spec.map φ ∧
    IsHomogeneousCoords h (V F c φ.hom a)

theorem rel_ex (c) {g : Spec B ⟶ Proj (HomogeneousGrading₂ R 2)} {a} {φ : .of R ⟶ B} (h : IsHomogeneousCoords g a) :
    ∃ k, k ≫ ProjSpace.π R 3 = Spec.map φ ∧ IsHomogeneousCoords k (V F c φ.hom a) := by
  obtain ⟨i, hi⟩ := h.unit
  obtain ⟨k, h1, h2⟩ := exists_isHomogeneousCoordsInChart (N := 3) (Spec.map φ) (V F c φ.hom a) i.succ (hi.pow 3)
  exact ⟨k, h2, _, h1⟩

theorem mu_ex (hF : Cub F) (c) : ∃ μ : Proj (HomogeneousGrading₂ R 2) ⟶ Proj (HomogeneousGrading₂ R 3), μ ≫ ProjSpace.π R 3 = ProjSpace.π R 2 ∧
    ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a → g ≫ ProjSpace.π R 2 = Spec.map φ →
      IsHomogeneousCoords (g ≫ μ) (V F c φ.hom a) := by
  have tot : ∀ x, ∃ B g h, IsOpenImmersion g ∧ x ∈ Set.range g ∧ Rel F c B g h := fun x => by
    obtain ⟨i, hi⟩ := exists_mem_range_ch x
    obtain ⟨a, ha⟩ := co_of_range (ch R 2 i) i le_rfl
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (ch R 2 i ≫ ProjSpace.π R 2)
    obtain ⟨k, h1, h2⟩ := rel_ex F c (φ := φ) ha
    exact ⟨_, _, k, inferInstance, hi, a, φ, ha, hφ.symm, h1, h2⟩
  refine (glue_rel (Rel F c) ?_ ?_ tot).elim fun μ hμ => ?_
  rotate_right
  · refine ⟨μ, ext_loc _ _ fun x => ?_, fun B g a φ h e => ?_⟩
    · obtain ⟨B, g, h, h1, h2, r⟩ := tot x
      refine ⟨_, g, h1, h2, ?_⟩
      obtain ⟨a, φ, -, e, e', -⟩ := id r
      rw [← Category.assoc, hμ _ _ _ r, e, e']
    · obtain ⟨k, h1, h2⟩ := rel_ex F c (φ := φ) h
      rwa [hμ _ _ _ ⟨a, φ, h, e, h1, h2⟩]
  · rintro B C ψ g h ⟨a, φ, h1, h2, h3, h4⟩
    refine ⟨_, φ ≫ ψ, h1.nat ψ, by simp [h2], by simp [h3], ?_⟩
    convert h4.nat ψ using 1
    ext l
    cases l using Fin.cases <;> simp [V, eval₂_comp_left, Function.comp_def]
  · rintro B g h h' ⟨a, φ, h1, h2, h3, h4⟩ ⟨a', φ', h1', h2', h3', h4'⟩
    obtain rfl := Spec.map_injective (h2.symm.trans h2')
    obtain ⟨u, hu, e⟩ := h1.conv h1'
    obtain rfl : a' = _ := funext e
    refine (h4.scale (hu.pow 3)).uniq ?_ (h3.trans h3'.symm)
    convert h4' using 1
    ext l
    cases l using Fin.cases
    · simp only [V, Fin.cons_zero, hF _ _ a u]; ring
    · simp [V, mul_pow]

def Hyp {X : Scheme.{0}} (i : X ⟶ Proj (HomogeneousGrading₂ R 2)) : Prop := IsClosedImmersion i ∧
  ∀ (B : CommRingCat.{0}) (g : Spec B ⟶ _) a (φ : .of R ⟶ B), IsHomogeneousCoords g a → g ≫ ProjSpace.π R 2 = Spec.map φ →
    ((∃ z, z ≫ i = g) ↔ eval₂Hom φ.hom a F = 0)

theorem hyp_ex (hF : Cub F) : ∃ X i, Hyp F (X := X) i := by
  obtain ⟨μ, e, h⟩ := mu_ex F hF 0
  obtain ⟨ν, e', h'⟩ := mu_ex F hF 1
  refine ⟨_, pullback.fst (pullback.lift μ ν (e.trans e'.symm)) (pullback.diagonal (ProjSpace.π R 3)),
    inferInstance, fun B g a φ hg eg => ⟨?_, fun h0 => ?_⟩⟩
  · rintro ⟨z, hz⟩
    have c := z ≫= pullback.condition (f := pullback.lift μ ν (e.trans e'.symm))
      (g := pullback.diagonal (ProjSpace.π R 3))
    rw [← Category.assoc, hz] at c
    have c1 := c =≫ pullback.fst _ _
    have c2 := c =≫ pullback.snd _ _
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
      pullback.diagonal_snd] at c1 c2
    obtain ⟨u, -, hu⟩ := (h B g a φ hg eg).conv ((c1.trans c2.symm) ▸ h' B g a φ hg eg)
    simpa [V] using hu 0
  · have : g ≫ μ = g ≫ ν := (h B g a φ hg eg).uniq (by
      convert h' B g a φ hg eg using 1; simp only [V, h0, mul_zero]) (by simp [e, e'])
    exact ⟨pullback.lift g (g ≫ μ) (by
      ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst,
        pullback.diagonal_snd, Category.comp_id, this]), pullback.lift_fst _ _ _⟩

abbrev Ch (j : Fin (2 + 1)) : Type :=
  MvPolynomial (Fin (2 + 1)) R ⧸ Ideal.span (Set.range ![F, X j - 1])

theorem affineChart_mk_relation_eq_zero (j k) : Ideal.Quotient.mk (Ideal.span (Set.range ![F, X j - 1])) (![F, X j - 1] k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, rfl⟩)
theorem affineChart_eval_mk_X_eq_mk (j) (p) : eval₂Hom (algebraMap R (Ch F j)) (fun l => Ideal.Quotient.mk _ (X l)) p =
    Ideal.Quotient.mk _ p := by
  refine DFunLike.congr_fun (?_ : _ = Ideal.Quotient.mk _) p
  ext <;> simp
  rfl

theorem chart {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R 2)} (h : Hyp F i) (j) :
    ∃ g : Spec (.of (Ch F j)) ⟶ X, IsOpenImmersion g ∧ (∀ x, i x ∈ Set.range (ch R 2 j) → x ∈ Set.range g) ∧
      g ≫ i ≫ ProjSpace.π R 2 = Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))) := by
  have := h.1
  have one : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ch F j) = 1 := sub_eq_zero.1 (affineChart_mk_relation_eq_zero F j 1)
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (Ch F j)) (Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))))
    (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) j (one ▸ isUnit_one)
  obtain ⟨g, hg⟩ := (h.2 _ f _ _ ⟨j, hf⟩ ef).2 ((affineChart_eval_mk_X_eq_mk F j F).trans (affineChart_mk_relation_eq_zero F j 0))
  obtain ⟨ψ, eψ, -, hψ⟩ := id hf
  simp only [one, mul_one] at hψ
  rw [eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp] at ef
  have hR := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ef)) r
  let E := eval₂Hom (algebraMap R _) (ProjSpace.ratio R 2 j)
  have hE : ψ.comp E = Ideal.Quotient.mk _ := by
    ext r
    · exact (congrArg ψ (eval₂Hom_C _ _ r)).trans (hR r)
    · simp [E, hψ]
  have hs : Function.Surjective ψ := .of_comp (g := E) (by
    rw [← RingHom.coe_comp, hE]; exact Ideal.Quotient.mk_surjective)
  have sE : Function.Surjective E := fun x => by
    have : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R 2 j)) := by simp [ProjSpace.adjoin_range_ratio]
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  let k := pullback.lift g _ (hg.trans eψ)
  have : IsAffine (pullback i (ch R 2 j)) := isAffine_of_isAffineHom (pullback.snd _ _)
  let t := (pullback i (ch R 2 j)).isoSpec
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (t.inv ≫ pullback.snd i (ch R 2 j))
  have h0 := (h.2 _ (Spec.map χ ≫ ch R 2 j) (fun l => χ.hom (ProjSpace.ratio R 2 j l))
    (CommRingCat.ofHom (algebraMap R _) ≫ χ)
    ⟨j, χ.hom, rfl, by simp [ProjSpace.ratio_self], by simp [ProjSpace.ratio_self]⟩
    (by simp [ProjSpace.awayι_comp_π])).1 ⟨t.inv ≫ pullback.fst _ _, by simp [hχ, pullback.condition]⟩
  replace h0 : χ.hom (E F) = 0 := (map_eval₂Hom _ _ _ _).trans h0
  let κ : Ch F j →+* _ := Ideal.Quotient.lift _ (χ.hom.comp E) fun p hp =>
    (Ideal.span_le (I := RingHom.ker (χ.hom.comp E))).2 (by
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact h0
      · simp [E, ProjSpace.ratio_self]) hp
  have hκ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom κ = χ := by
    ext x
    obtain ⟨p, rfl⟩ := sE x
    exact congrArg κ (DFunLike.congr_fun hE p)
  have e1 : k ≫ pullback.snd _ _ = _ := pullback.lift_snd _ _ _
  have e2 : (t.hom ≫ Spec.map (CommRingCat.ofHom κ)) ≫ Spec.map (CommRingCat.ofHom ψ) = pullback.snd _ _ := by
    rw [Category.assoc, ← Spec.map_comp, hκ, hχ, t.hom_inv_id_assoc]
  have := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom ψ) hs
  have : IsIso k := ⟨t.hom ≫ Spec.map (CommRingCat.ofHom κ), by
    rw [← cancel_mono (Spec.map (CommRingCat.ofHom ψ)), Category.assoc, e2, e1, Category.id_comp], by
    rw [← cancel_mono (pullback.snd _ _), Category.assoc, e1, e2, Category.id_comp]⟩
  have e3 : k ≫ pullback.fst _ _ = g := pullback.lift_fst _ _ _
  refine ⟨g, e3 ▸ inferInstance, fun x hx => ?_, by
    rw [← Category.assoc, hg, eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ef]⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst i (ch R 2 j)) := by rwa [Scheme.Pullback.range_fst]
  exact ⟨inv k y, by rw [← e3, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]⟩
end EllipticTateModule.WeierstrassCubicScheme
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm WeierstrassCurve
noncomputable section
namespace EllipticTateModule.WeierstrassCubicScheme
variable {R : Type} [CommRing R] (F : MvPolynomial (Fin (2 + 1)) R) (W : WeierstrassCurve R)

theorem std (j k : Fin (2 + 1)) (h : k ≠ j) : RingHom.IsStandardSmoothOfRelativeDimension 1
    ((algebraMap (Ch F j) (Localization.Away (Ideal.Quotient.mk _ (pderiv k F) : Ch F j))).comp
      (algebraMap R (Ch F j))) := by
  let d : Ch F j := Ideal.Quotient.mk _ (pderiv k F)
  let P := Algebra.PreSubmersivePresentation.naive (v := ![F, X j - 1]) ![k, j] (by
    intro a b; fin_cases a <;> fin_cases b <;> simp [h, h.symm])
  let Q := Algebra.PreSubmersivePresentation.localizationAway (Localization.Away d) d
  have hP : P.jacobian = d := by
    rw [P.jacobian_eq_jacobiMatrix_det, Matrix.det_fin_two]
    simp only [P.jacobiMatrix_apply]
    change Ideal.Quotient.mk _ (pderiv k F * pderiv j (X j - 1) - pderiv k (X j - 1) * pderiv j F) = _
    simp [h.symm, d]
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  refine Algebra.SubmersivePresentation.isStandardSmoothOfRelativeDimension ⟨Q.comp P, ?_⟩ ?_
  · rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP, Algebra.smul_def,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian]
    exact (IsLocalization.Away.algebraMap_isUnit d).mul (IsLocalization.Away.algebraMap_isUnit d)
  · simp [Algebra.Presentation.dimension]

abbrev weierstrassCubic : MvPolynomial (Fin (2 + 1)) R := W.toProjective.polynomial
theorem eval2Hom_eq_eval_map {B : Type} [CommRing B] (φ : R →+* B) (a) (p : MvPolynomial (Fin (2 + 1)) R) :
    eval₂Hom φ a p = eval a (map φ p) := by simp
theorem eval2Hom_cub_eq_zero_iff_equation {B : Type} [CommRing B] (φ : R →+* B) (a) :
    eval₂Hom φ a (weierstrassCubic W) = 0 ↔ (W.map φ).toProjective.Equation a := by
  rw [eval2Hom_eq_eval_map, ← Projective.map_polynomial]; rfl
theorem Cub_cub_weierstrass : Cub (weierstrassCubic W) := fun B _ φ a u => by
  simp only [eval2Hom_eq_eval_map]
  rw [← Projective.map_polynomial, Projective.eval_polynomial, Projective.eval_polynomial]; ring

def vec {K : Type} [Field K] {W : WeierstrassCurve K} : Pt W → Fin (2 + 1) → K
  | .zero => ![0, 1, 0]
  | .some x y _ => ![x, y, 1]
theorem exists_point_vec_eq_mul_of_equation {K : Type} [Field K] {W : WeierstrassCurve K} : ∀ P : Pt W, W.toProjective.Nonsingular (vec P)
  | .zero => Projective.nonsingular_zero
  | .some x y h => (Projective.nonsingular_some x y).2 h
theorem vec_ex {K : Type} [Field K] {W : WeierstrassCurve K} (hW : W.Δ ≠ 0) {a : Fin (2 + 1) → K}
    (h : W.toProjective.Equation a) {j} (hj : a j ≠ 0) : ∃ (P : Pt W) (u : K), u ≠ 0 ∧ vec P = fun l => u * a l := by
  by_cases hz : a 2 = 0
  · have hx := Projective.X_eq_zero_of_Z_eq_zero h hz
    have hy : a 1 ≠ 0 := fun hy => hj (by fin_cases j <;> assumption)
    exact ⟨.zero, (a 1)⁻¹, inv_ne_zero hy, by ext l; fin_cases l <;> simp [vec, *]⟩
  · exact ⟨.some _ _ ((Affine.equation_iff_nonsingular_of_Δ_ne_zero hW).1
      ((Projective.equation_of_Z_ne_zero hz).1 h)), (a 2)⁻¹, inv_ne_zero hz, by
        ext l; fin_cases l <;> simp [vec, hz, div_eq_inv_mul]⟩
theorem vec_inj {K : Type} [Field K] {W : WeierstrassCurve K} {P Q : Pt W} {u : K}
    (h : ∀ l, vec P l = u * vec Q l) : P = Q := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  cases P <;> cases Q <;> simp [vec] at h0 h1 h2
  · rfl
  · simp [← h2] at h1
  · subst h2; simp at h0 h1; subst h0 h1; rfl

theorem sing {K : Type} [Field K] {W : WeierstrassCurve K} (hW : W.Δ ≠ 0) {a : Fin (2 + 1) → K}
    (hE : W.toProjective.Equation a) {j} (one : a j = 1) : ¬ ∀ k ≠ j, eval a (pderiv k (weierstrassCubic W)) = 0 := fun hd => by
  obtain ⟨P, u, hu, e⟩ := vec_ex hW hE (j := j) (by simp [one])
  have hN := ((Projective.nonsingular_smul a hu.isUnit).1 (by have := exists_point_vec_eq_mul_of_equation P; rw [e] at this; exact this)).2
  have hR : 3 * _ = ∑ l, a l * eval a (pderiv l (weierstrassCubic W)) :=
    (Projective.polynomial_relation (W' := W) a).trans (Fin.sum_univ_three fun l => a l * eval a (pderiv l (weierstrassCubic W))).symm
  rw [hE, Finset.sum_eq_single j (fun k _ hk => by rw [hd k hk, mul_zero]) (by simp), one, one_mul, mul_zero] at hR
  have all := fun k => (eq_or_ne k j).elim (fun e => e ▸ hR.symm) (hd k)
  exact hN.elim (· (all 0)) (·.elim (· (all 1)) (· (all 2)))

theorem loc (hW : IsUnit W.Δ) (j) : RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
    (algebraMap R (Ch (weierstrassCubic W) j)) := by
  refine ⟨{d | ∃ k ≠ j, Ideal.Quotient.mk _ (pderiv k (weierstrassCubic W)) = d}, ?_, by
    rintro _ ⟨k, hk, rfl⟩; exact std _ j k hk⟩
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨K, _, ρ, hρ⟩ : ∃ (K : Type) (_ : Field K) (ρ : Ch (weierstrassCubic W) j →+* K), ∀ x ∈ m, ρ x = 0 :=
    ⟨_, Ideal.Quotient.field m, Ideal.Quotient.mk m, fun _ => Ideal.Quotient.eq_zero_iff_mem.2⟩
  have ev := fun p => (map_eval₂Hom _ _ ρ p).symm.trans (congrArg ρ (affineChart_eval_mk_X_eq_mk (weierstrassCubic W) j p))
  have one : (Ideal.Quotient.mk _ (X j) : Ch (weierstrassCubic W) j) = 1 := sub_eq_zero.1 (affineChart_mk_relation_eq_zero (weierstrassCubic W) j 1)
  refine sing (by rw [map_Δ]; exact (hW.map _).ne_zero) ((eval2Hom_cub_eq_zero_iff_equation W _ _).1 ((ev _).trans
    ((congrArg ρ (affineChart_mk_relation_eq_zero _ j 0)).trans (map_zero ρ)))) (j := j) (by rw [one, map_one]) fun k hk => ?_
  rw [show weierstrassCubic (W.map (ρ.comp (algebraMap R _))) = MvPolynomial.map _ (weierstrassCubic W) from Projective.map_polynomial .., pderiv_map,
    ← eval2Hom_eq_eval_map, ev]
  exact hρ _ (hle (Ideal.subset_span ⟨k, hk, rfl⟩))

theorem root_lift {O K k : Type} [CommRing O] [IsDomain O] [IsIntegrallyClosed O] [Field K] [IsAlgClosed K]
    [Algebra O K] [IsFractionRing O K] [Field k] (ρ : O →+* k) (b c : O) (y : k) (h : y ^ 2 + ρ b * y = ρ c) :
    ∃ t, t ^ 2 + b * t = c ∧ ρ t = y := by
  have hm : (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c).Monic := by monicity!
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_aeval_eq_zero K
    (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X - Polynomial.C c) (by
      rw [show Polynomial.degree _ = 2 by compute_degree!]; decide)
  obtain ⟨t, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨_, hm, hs⟩ : IsIntegral O s)
  rw [Polynomial.aeval_algebraMap_eq_zero_iff] at hs
  have ht : t ^ 2 + b * t = c := by simpa [sub_eq_zero] using hs
  have : (ρ t - y) * (ρ (-b - t) - y) = 0 := by
    rw [← ht] at h; simp only [map_add, map_mul, map_pow, map_sub, map_neg] at h ⊢; linear_combination h
  rcases mul_eq_zero.1 this with h | h
  exacts [⟨t, ht, sub_eq_zero.1 h⟩, ⟨-b - t, by linear_combination ht, sub_eq_zero.1 h⟩]
end EllipticTateModule.WeierstrassCubicScheme
end
end
section
namespace EllipticTateModule.InertiaUnipotent
open Matrix ResidualImage
variable {k : Type} [Field k] {l : ℕ} [Fact l.Prime] [CharP k l]

lemma fq {x : k} (h : x ∈ FrobeniusFixedSubfield₂ k l 1) : ∃ n : ℤ, (n : k) = x := by
  rw [← mem_bot_iff_intCast l k, Subfield.mem_bot_iff_pow_eq_self _ l]
  simpa [mem_frobeniusFixedSubfield₂] using h
omit [Fact l.Prime] in
lemma nz (hl : 5 < l) {n : ℕ} (h0 : 0 < n) (h : n ≤ 5) : (n : k) ≠ 0 := fun e => by
  have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff k l n).1 e); omega
lemma wt (hl : 5 < l) : ∃ t ∈ Tsub (H0 false 2 (iterateFrobenius k l 1)), t.val 0 0 / t.val 1 1 ∈ FrobeniusFixedSubfield₂ k l 1 ∧
    ∀ a b c d : Fin 2, a ≠ b → t.val a a / t.val b b = t.val c c / t.val d d → c = a ∧ d = b := by
  have h2 : (2 : k) ≠ 0 := by simpa using nz (k := k) hl (n := 2) (by omega) (by omega)
  have h3 : (3 : k) ≠ 0 := by simpa using nz (k := k) hl (n := 3) (by omega) (by omega)
  have h5 : (5 : k) ≠ 0 := by simpa using nz (k := k) hl (n := 5) (by omega) (by omega)
  have m2 : (2 : k) ∈ FrobeniusFixedSubfield₂ k l 1 := by simp
  let t : GL (Fin 2) k := GeneralLinearGroup.mkOfDetNeZero !![2, 0; 0, 2⁻¹] (by simp [h2])
  have ht : t.val = !![2, 0; 0, 2⁻¹] := rfl
  have m : ∀ a b, t.val a b ∈ FrobeniusFixedSubfield₂ k l 1 := by simp [Fin.forall_fin_two, ht]
  refine ⟨t, ⟨mem_specialLinear_iff.2 ⟨by simp [ht, h2], m⟩, by simp [IsDiagonalElement, Fin.forall_fin_two, ht]⟩,
    div_mem (m _ _) (m _ _), ?_⟩
  simp only [Fin.forall_fin_two, ht]
  simp [h2]
  and_intros <;> intro e <;> field_simp at e <;> apply mul_ne_zero h3 h5 <;> first
    | linear_combination e | linear_combination -e | linear_combination 5 * e | linear_combination -5 * e

theorem sl2 (hl : 5 < l) : Adequate (H0 false 2 (iterateFrobenius k l 1)) ∧
    SemisimpleSpan (H0 false 2 (iterateFrobenius k l 1)) := by
  obtain ⟨t, ht, m, w⟩ := wt (k := k) hl
  have := (Fq_finite_and_card_le_pow (k := k) (ℓ := l) one_ne_zero).1
  have fin : Finite (H0 false 2 (iterateFrobenius k l 1)) :=
    Finite.of_injective (fun g a b => (⟨g.1.val a b, (mem_specialLinear_iff.1 g.2).2 a b⟩ : FrobeniusFixedSubfield₂ k l 1)) fun g g' e => by
      ext a b; exact congrArg Subtype.val (congrFun (congrFun e a) b)
  have sp : GoodSpan (H0 false 2 (iterateFrobenius k l 1)) := by
    refine goodSpan_of (fun a b c d h e => w a b c d h (DFunLike.congr_fun e ⟨t, ht⟩)) fun i j h => ?_
    let u : GL (Fin 2) k := ⟨!![1, 1; 1, 1 + 1], !![1 + 1, -1; -1, 1], by simp [← one_fin_two], by simp [← one_fin_two]⟩
    have h2 : (1 + 1 : k) ≠ 0 := by simpa [one_add_one_eq_two] using nz (k := k) hl (n := 2) (by omega) (by omega)
    refine ⟨u, mem_specialLinear_iff.2 ⟨by simp [u], by simp [Fin.forall_fin_two, u, add_mem]⟩, ?_⟩
    revert i j
    simp [Fin.forall_fin_two, u, h2]
  have r5 : R5 (H0 false 2 (iterateFrobenius k l 1)) (FrobeniusFixedSubfield₂ k l 1) fun a b x => single a b x := by
    intro c d Φ ha hT
    let φ : FrobeniusFixedSubfield₂ k l 1 →+ k := AddMonoidHom.mk' (fun x => Φ (single 0 1 x.1)) fun x y => ha 0 1 rfl x x.2 y y.2
    have key : ∀ x ∈ FrobeniusFixedSubfield₂ k l 1, Φ (single 0 1 x) = x * Φ (single 0 1 1) := fun x hx => by
      obtain ⟨n, rfl⟩ := fq hx
      simpa [φ] using map_zsmul φ n 1
    refine ⟨Φ (single 0 1 1), fun a b hab x hx => ?_⟩
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 1 := by omega
    have e := hT t ht 0 1 rfl 1 (one_mem _)
    simp only [mul_one] at e
    rw [key _ m] at e
    rw [key x hx]
    by_cases z : Φ (single 0 1 1) = 0
    · simp [z]
    · obtain ⟨rfl, rfl⟩ := w 0 1 c d (by decide) (mul_right_cancel₀ z e)
      simp [mul_comm]
  obtain ⟨h1, h2⟩ := H1_pair l le_rfl le_rfl (by
    rw [Subgroup.relIndex_self, Nat.dvd_one]; omega) rootSL.simple (rootSL.keyHom r5)
  exact ⟨⟨fin, h1, h2, sp.traceCond⟩, sp.semisimpleSpan⟩
end EllipticTateModule.InertiaUnipotent
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain CategoryTheory AlgebraicGeometry
open scoped Classical Matrix
noncomputable section
namespace EllipticTateModule.T
def WeierstrassProjectiveModel : Prop := ∀ (R : Type) [CommRing R] (W : WeierstrassCurve R), IsUnit W.Δ →
  ∃ (X : UnitarySimilitudeShimura.SmallScheme₃) (f : X ⟶ UnitarySimilitudeShimura.Sp R), UnitarySimilitudeShimura.SP 1 f ∧
    ∃ b : ∀ (K : Type) [Field K] (φ : R →+* K), UnitarySimilitudeShimura.Pts f φ ≃ Pt (W.map φ),
      (∀ (K : Type) [Field K] (φ : R →+* K) (σ : K →+* K) (z z' : UnitarySimilitudeShimura.Pts f φ), σ.comp φ = φ →
        (z'.1 = UnitarySimilitudeShimura.spectrumMap₂ σ ≫ z.1 ↔ b K φ z' = pm _ _ σ (b K φ z))) ∧
      ∀ (P : Ideal Zb) [P.IsMaximal] (φ : R →+* UnitarySimilitudeShimura.ClosureValuationRing P)
        (z : UnitarySimilitudeShimura.Pts f ((IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)).comp φ)), ∃ y : UnitarySimilitudeShimura.Pts f φ,
          UnitarySimilitudeShimura.spectrumMap₂ (IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)) ≫ y.1 = z.1
def GoodReductionCrystalline : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (W : WeierstrassCurve Qb) e (ρ : Rep 2 ℤ_[l])
  (P : Ideal Zb) (a : ℤ), IsEllipticCurveOver k W → Tate k W e ρ → Irr (Gal k) (gen (du ρ)) → P.IsMaximal → GoodAt k W P a →
  (l : Zb) ∈ P → UnitarySimilitudeShimura.CrisBox 1 k P (du ρ) ∧ TameTaylorWilesSystems.Box 2 1 k P (du ρ)
def RaynaudInertiaUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep 2 ℤ_[l]) (P : Ideal Zb) (τ : G), l ≠ 2 →
  TameTaylorWilesSystems.Away l k P → IsHom (loc k P) ρ → IsRep (loc k P) (du ρ) → Unram k P (md ρ) → TameTaylorWilesSystems.GeneratesProLInertia l k P τ →
  Unram k P (du ρ) ∨ (TameTaylorWilesSystems.JordanTypeEquations (fun _ : Fin 2 => 1) (fun _ => 1) (gen (du ρ) τ).val ∧
    TameTaylorWilesSystems.Exact (fun _ : Fin 2 => 1) (gen (du ρ) τ).val)
def DualReductionDictionary : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup G) (ρ : Rep 2 ℤ_[l]),
  (∀ g, (gen (du ρ) g⁻¹).val.trace = (zO l ((ρ g⁻¹)⁻¹).val.trace : Ql l) ∧ (md ρ g = 1 ↔ AutomorphyLiftingStatement.red (du ρ) g = 1) ∧
    (ρ g = 1 ↔ du ρ g = 1)) ∧
  (IsHom H ρ → ∀ g ∈ H, ∀ t d : ℤ, (ρ g).val.trace = t → (ρ g).val.det = d →
    (gen (du ρ) g⁻¹).val.charpoly = Polynomial.X ^ 2 - Polynomial.C (t : Ql l) * Polynomial.X + Polynomial.C (d : Ql l)) ∧
  ∀ ρ' : Rep 2 (ZMod l), Iso H (md ρ) ρ' → ∀ ρ₁ : Rep 2 ℤ_[l], Iso H (md ρ₁) ρ' → Iso H (AutomorphyLiftingStatement.red (du ρ)) (AutomorphyLiftingStatement.red (du ρ₁))
def SL2Adequate : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep 2 ℤ_[l]), C < l → IsHom (Gal k) ρ → Full k ρ →
  (∀ g ∈ Gal k ⊓ Gal (cyc l), (md ρ g).val.det = 1) → Irr (Gal k ⊓ Gal (cyc l)) (AutomorphyLiftingStatement.red (du ρ)) ∧
    Adequate (AutomorphyLiftingStatement.red (du ρ) '' (Gal k ⊓ Gal (cyc l) : Subgroup G)) ∧ Irr (Gal k) (gen (du ρ))
end EllipticTateModule.T
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
noncomputable section
namespace EllipticTateModule
namespace T
def InertiaUnipotentOfTrivialModL : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρ : Rep 2 ℤ_[l]) (P : Ideal Zb), l ≠ 2 →
  TameTaylorWilesSystems.Away l k P → IsHom (loc k P) ρ → IsRep (loc k P) (du ρ) → Unram k P (md ρ) →
  ∀ g ∈ Ine P ⊓ Gal k, ((du ρ g).val - 1) ^ 2 = 0
end T
namespace InertiaUnipotent
def ti {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : GL (Fin 2) A →* GL (Fin 2) B where
  toFun g := GeneralLinearGroup.map f
    ⟨(g⁻¹.val)ᵀ, g.valᵀ, by rw [← transpose_mul]; simp, by rw [← transpose_mul]; simp⟩
  map_one' := by ext1; simp
  map_mul' a b := by rw [← map_mul]; congr 1; ext1; simp
section
variable {A B : Type} [CommRing A] [CommRing B] (f : A →+* B)
lemma transposeInverse_val (g : GL (Fin 2) A) : (ti f g).val = (g⁻¹.val)ᵀ.map f := rfl
lemma ti_injective (h : Function.Injective f) : Function.Injective (ti f) := fun _ _ e =>
  inv_injective (Units.ext (transpose_injective (Matrix.map_injective h (congrArg Units.val e))))
lemma det_ti_eq_one {g : GL (Fin 2) A} (h : g.val.det = 1) : (ti f g).val.det = 1 := by
  have : g⁻¹.val.det = 1 := by rw [← mul_one (det _), ← h, ← det_mul, Units.inv_mul, det_one, h]
  rw [transposeInverse_val, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose, this, map_one]
end
variable {l : ℕ} [Fact l.Prime]
abbrev io (l : ℕ) [Fact l.Prime] : ZMod l →+* kl l := ZMod.castHom (dvd_refl l) (kl l)
lemma spl (x : ℤ_[l]) : ∃ y, x = (PadicInt.toZMod x).val + l * y := by
  have := PadicInt.toZMod_spec x
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at this
  obtain ⟨y, e⟩ := this
  exact ⟨y, by rw [← e, ZMod.natCast_val]; ring⟩
lemma res (x : ℤ_[l]) : IsLocalRing.residue (Ol l) (zO l x) = io l (PadicInt.toZMod x) := by
  obtain ⟨y, e⟩ := spl x
  have h : ∀ z : ZMod l, ((z.val : ℕ) : kl l) = io l z := fun z => by simp [ZMod.natCast_val]
  conv_lhs => rw [e]
  rw [map_add, map_mul, map_add, map_mul]
  simp only [map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  exact h _
lemma dualRep_eq_transposeInverse (ρ : Rep 2 ℤ_[l]) (g) : du ρ g = ti (zO l) (ρ g) := rfl
lemma red_eq (ρ : Rep 2 ℤ_[l]) (g) : AutomorphyLiftingStatement.red (du ρ) g = ti (io l) (md ρ g) := by
  ext i j
  rw [transposeInverse_val, md, ← map_inv]
  exact res _
lemma padicIntToIntegers_injective : Function.Injective (zO l) := fun _ _ e => WeilDeligneTheory.rationalEmbedding_injective₅ (congrArg Subtype.val e)
lemma root {m : ℕ} (hl : l ≠ 2) (hm : m ≠ 0) {a : Ql l} (h : ‖a - 1‖ ≤ ‖(l : Ql l)‖) (e : a ^ m = 1) : a = 1 := by
  have p := WeilDeligneTheory.norm_l_pos (l := l)
  have l0 := norm_pos_iff.1 p
  have l1 : ‖(l : Ql l)‖ < 1 := by rw [WeilDeligneTheory.norm_nat]; exact Padic.norm_p_lt_one
  obtain ⟨c, hc⟩ : ∃ c, l = c + 3 := ⟨l - 3, by have := (Fact.out : l.Prime).two_le; omega⟩
  have hp : ∀ y : Ol l, y ^ l = y ^ 3 * y ^ c := fun y => by rw [← pow_add, add_comm, ← hc]
  let z : Ol l := ⟨(a - 1) / l, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_div]; exact div_le_one_of_le₀ h p.le)⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_eq (Fact.out : l.Prime) (u := l * z) (v := (l : Ol l))
    ⟨z, rfl⟩ ⟨z * ((l : Ol l) * z) ^ c * z, by rw [hp]; ring⟩ 1
  have hy : a ^ l - 1 = l * (a - 1) * (1 + l * y) := by
    have := congrArg Subtype.val hy
    simp only [z] at this
    push_cast at this
    rw [mul_div_cancel₀ _ l0] at this
    linear_combination (exp := 1) this + (congrArg (· ^ l) (show a = 1 + (a - 1) * 1 by ring))
  have y1 : ‖(l : Ql l) * y‖ < 1 := by
    rw [norm_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left p.le l1 (mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2)
  have y2 : ‖1 + (l : Ql l) * y‖ = 1 := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact y1.ne'), norm_one,
      max_eq_left y1.le]
  have n : ‖a ^ l - 1‖ = ‖(l : Ql l)‖ * ‖a - 1‖ := by rw [hy, norm_mul, norm_mul, y2, mul_one]
  have e1 : a ^ l = 1 := WeilDeligneTheory.root_one hm (by
    rw [n]
    exact mul_lt_of_lt_one_right p (h.trans_lt l1)) (by rw [← pow_mul, mul_comm, pow_mul, e, one_pow])
  rw [e1] at n
  simpa [l0, sub_eq_zero] using n
end InertiaUnipotent
open InertiaUnipotent

theorem du' : T.DualReductionDictionary := by
  intro l _ H ρ
  refine ⟨fun g => ⟨?_, ?_, ?_⟩, fun h g hg t d ht hd => ?_, ?_⟩
  · rw [← trace_transpose ((ρ g⁻¹)⁻¹).val, AddMonoidHom.map_trace (zO l)]
    exact (AddMonoidHom.map_trace (algebraMap (Ol l) (Ql l)) _).symm
  · rw [red_eq, map_eq_one_iff _ (ti_injective _ (io l).injective)]
  · rw [dualRep_eq_transposeInverse, map_eq_one_iff _ (ti_injective _ padicIntToIntegers_injective)]
  · have h1 : ρ 1 = 1 := by simpa using h 1 H.one_mem 1 H.one_mem
    have : (gen (du ρ) g⁻¹).val = (WeilDeligneTheory.iQ l).mapMatrix (ρ g).valᵀ := by
      rw [← inv_eq_of_mul_eq_one_right (WeilDeligneTheory.hom_inv' h h1 hg)]; rfl
    rw [charpoly_fin_two, this, ← RingHom.map_det, det_transpose, hd, RingHom.mapMatrix_apply,
      ← AddMonoidHom.map_trace (WeilDeligneTheory.iQ l), trace_transpose, ht]
    simp
  · rintro ρ' ⟨X, a⟩ ρ₁ ⟨Y, b⟩
    refine ⟨ti (io l) (Y⁻¹ * X), fun g hg => ?_⟩
    rw [red_eq, red_eq, ← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [show md ρ₁ g = Y⁻¹ * ρ' g * Y by rw [b g hg]; group, a g hg]; group

theorem adequate₂ : T.SL2Adequate := by
  refine ⟨5, fun l _ k ρ hl _ hF hd => ?_⟩
  obtain ⟨h1, h2⟩ := sl2 (k := kl l) hl
  have key : (ResidualImage.H0 false 2 (iterateFrobenius (kl l) l 1) : Set _) =
      AutomorphyLiftingStatement.red (du ρ) '' (Gal k ⊓ Gal (cyc l) : Subgroup G) := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨d, e⟩ := ResidualImage.mem_specialLinear_iff.1 hx
      choose n hn using fun a b => fq (e a b)
      let s : Matrix (Fin 2) (Fin 2) (ZMod l) := of fun a b => n a b
      have hs : (io l).mapMatrix s = x.val := by ext a b; simp [s, hn]
      have ds : s.det = 1 := (io l).injective (by rw [RingHom.map_det, hs, d, map_one])
      let u := GeneralLinearGroup.mkOfDetNeZero s (ds ▸ one_ne_zero)
      obtain ⟨g, hg, e⟩ := hF (ti (RingHom.id _) u) (det_ti_eq_one _ ds)
      refine ⟨g, hg, Units.ext ?_⟩
      rw [red_eq, e, ← hs, transposeInverse_val, ← map_inv]; rfl
    · rintro ⟨g, hg, rfl⟩
      rw [red_eq]
      refine ResidualImage.mem_specialLinear_iff.2 ⟨det_ti_eq_one _ (hd g hg), fun a b => ResidualImage.mem_frobeniusFixedSubfield₂.2 ?_⟩
      rw [transposeInverse_val, map_apply, ← map_pow, pow_one, ZMod.pow_card]
  have ir : Irr (Gal k ⊓ Gal (cyc l)) (AutomorphyLiftingStatement.red (du ρ)) := fun V hV =>
    GaloisComparison.irr_of_span _ h2 V fun g hg v hv => by
      obtain ⟨x, hx, rfl⟩ := key.subset hg
      exact hV x hx v hv
  exact ⟨ir, key ▸ GaloisComparison.adequate_of _ h1, TensorProductLifting.irr_gen (ir.mono inf_le_left)⟩

theorem uni' : T.InertiaUnipotentOfTrivialModL := by
  rintro l _ k ρ P hl ⟨fd, hP, h⟩ - ⟨hr, hc⟩ hu g hg
  have d1 : du ρ 1 = 1 := by simpa using hr 1 (one_mem _) 1 (one_mem _)
  have r1 : (gen (du ρ) 1).val = 1 := by simp [gen, d1]
  have hr' : IsHom (loc k P) fun g => (gen (du ρ) g).val := fun a ha b hb => by simp [gen, hr a ha b hb]
  obtain ⟨t, ht⟩ := WeilDeligneTheory.exists_kummer_character₃ h
  obtain ⟨N, _, a, b, c⟩ := WeilDeligneTheory.exists_normal_field_matrixNorm_sub_one_lt r1 hc (WeilDeligneTheory.norm_l_pos (l := l)) k
  obtain ⟨m, hm, e⟩ := WeilDeligneTheory.exists_pow_Gal N g
  have n := ht.unip h a b hr' r1 hc c (σ := g ^ m) ⟨pow_mem hg.1 m, e⟩
  rw [WeilDeligneTheory.hom_pow hr' r1 (WeilDeligneTheory.localInertiaGroup_le_loc hg)] at n
  have s : WeilDeligneTheory.sn ((gen (du ρ) g).val - 1) ≤ ‖(l : Ql l)‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
    obtain ⟨y, e⟩ := spl (((ρ g)⁻¹.val - 1) j i)
    have : PadicInt.toZMod (((ρ g)⁻¹.val - 1) j i) = 0 := by
      have := congrArg (fun u : GL (Fin 2) (ZMod l) => u⁻¹.val j i) (hu g hg)
      simp only [md, ← map_inv, inv_one] at this
      rw [Matrix.sub_apply, map_sub, sub_eq_zero]
      exact this.trans (by simp [one_apply, apply_ite])
    have e' : ((gen (du ρ) g).val - 1) i j = WeilDeligneTheory.iQ l (((ρ g)⁻¹.val - 1) j i) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub]; congr 1; simp [one_apply, apply_ite, eq_comm]
    rw [e', e, this]
    simp only [ZMod.val_zero, Nat.cast_zero, zero_add, map_mul, map_natCast, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_padicClosureIntegers_iff_norm_le_one₂.1 (zO l y).2)
  have q := WeilDeligneTheory.nil_of_spec fun x hx => root hl hm.ne' ((WeilDeligneTheory.spec_le hx).trans s) (by
    have := spectrum.sub_singleton_eq ((gen (du ρ) g).val ^ m) (1 : Ql l) ▸
      Set.sub_mem_sub (spectrum.pow_mem_pow _ m hx) (Set.mem_singleton (1 : Ql l))
    rw [map_one] at this
    obtain ⟨j, hj⟩ := n
    have := spectrum.pow_mem_pow _ j this
    rw [hj, spectrum.zero_eq] at this
    exact sub_eq_zero.1 (IsNilpotent.eq_zero ⟨j, this⟩))
  have z := aeval_self_charpoly ((gen (du ρ) g).val - 1)
  rw [sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent q).eq_zero] at z
  refine Matrix.map_injective (f := algebraMap (Ol l) (Ql l)) Subtype.val_injective ?_
  change (algebraMap (Ol l) (Ql l)).mapMatrix _ = (algebraMap (Ol l) (Ql l)).mapMatrix _
  rw [map_pow, map_sub, map_one, map_zero]
  have z2 : ((gen (du ρ) g).val - 1) ^ 2 = 0 := by simpa using z
  exact z2
end EllipticTateModule
end
end
section
open WeierstrassCurve Module LinearMap
open scoped Classical Matrix
noncomputable section
namespace EllipticTateModule.Cr
section alg
variable {L A N M U U' : Type} [Field L] [Ring A] [Algebra L A] [AddCommGroup N] [Module L N] [AddCommGroup M]
  [Module L M] [AddCommGroup U] [Module L U] [AddCommGroup U'] [Module L U'] [FiniteDimensional L N]
  [FiniteDimensional L M] [FiniteDimensional L U] [FiniteDimensional L U']
def sp (f : End L N) : Multiset L := f.charpoly.roots.filter (· ≠ 0)
def ps (s : Multiset L) (r : ℕ) : L := (s.map (· ^ r)).sum
lemma ps_add (s t : Multiset L) (r) : ps (s + t) r = ps s r + ps t r := by simp [ps]
lemma sp0 (f : End L N) : (0 : L) ∉ sp f := by simp [sp]
lemma tr_pow [IsAlgClosed L] (f : End L N) {r : ℕ} (hr : 1 ≤ r) : trace L N (f ^ r) = ps (sp f) r := by
  let b := Module.finBasis L N
  have hM : (toMatrix b b f).charpoly = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol f.charpoly.roots := by
    rw [charpoly_toMatrix]; exact (IsAlgClosed.splits _).eq_prod_roots_of_monic f.charpoly_monic
  rw [trace_eq_matrix_trace L b, ← toMatrix_pow, Matrix.trace_eq_sum_roots_charpoly, AutomorphicRepresentationsGL.GaloisRepresentationBasics.charpoly_pow₂ hM, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol,
    Polynomial.roots_multiset_prod_X_sub_C, ← Multiset.filter_add_not (· ≠ 0) f.charpoly.roots,
    Multiset.map_add, Multiset.sum_add, ps, sp, add_eq_left]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  rw [not_not.1 (Multiset.mem_filter.1 hy).2, zero_pow (by omega)]

lemma tr_one [IsAlgClosed L] [CharZero L] (a : End L N) (b : End L U) (b' : End L U') (m : End L M) {d : L}
    (hd : d ≠ 0) (h : ∀ᶠ r in Filter.atTop, trace L _ (b ^ r) + trace L _ (b' ^ r) + trace L _ (m ^ r) =
      trace L _ (a ^ r) + 1 + d ^ r) : trace L _ b + trace L _ b' + trace L _ m = trace L _ a + 1 + d := by
  obtain ⟨r₀, h⟩ := Filter.eventually_atTop.1 h
  have e := UnitarySimilitudeShimura.D.SchurDensity.psum_eq (s := sp b + sp b' + sp m) (t := sp a + {1} + {d}) (by simp [sp0])
    (by simp [sp0, hd.symm]) (r₀ + 1) fun r hr => by
      have := h r (by omega)
      simp only [tr_pow _ (show 1 ≤ r by omega)] at this
      simpa [ps] using this
  have := congrArg (ps · 1) e
  simp only [ps_add, ← tr_pow _ le_rfl] at this
  simpa [ps] using this

def IsIrreducibleAlgebraRep (μ : A →ₐ[L] End L M) : Prop := ∀ V : Submodule L M, (∀ a, ∀ v ∈ V, μ a v ∈ V) → V = ⊥ ∨ V = ⊤
def IsSubquotientAction (α : A →ₐ[L] End L N) (μ : A →ₐ[L] End L M) : Prop := ∃ (S : Submodule L N) (π : S →ₗ[L] M),
  Function.Surjective π ∧ ∀ a (x : S), ∃ h : α a x ∈ S, π ⟨_, h⟩ = μ a (π x)
def ev (μ : A →ₐ[L] End L M) (m : M) : A →ₗ[L] M := applyₗ m ∘ₗ μ.toLinearMap
omit [FiniteDimensional L M] in
lemma gen {μ : A →ₐ[L] End L M} (hi : IsIrreducibleAlgebraRep μ) (T : Submodule L A) (hT : ∀ a, ∀ t ∈ T, a * t ∈ T) {m : M}
    {t} (ht : t ∈ T) (h : μ t m ≠ 0) (y : M) : ∃ t ∈ T, μ t m = y := by
  rcases hi (T.map (ev μ m)) (by rintro a _ ⟨t, ht, rfl⟩; exact ⟨_, hT a t ht, by simp [ev]⟩) with e | e
  · exact absurd (e.le ⟨t, ht, rfl⟩) h
  · exact e.ge (Submodule.mem_top (x := y))
omit [FiniteDimensional L M] [FiniteDimensional L N] in
lemma sq_fin (α : A →ₐ[L] End L N) {μ : A →ₐ[L] End L M} (hi : IsIrreducibleAlgebraRep μ) {m : M} (hm : m ≠ 0) (s : Finset N) :
    (∀ a, (∀ n ∈ s, α a n = 0) → μ a m = 0) → IsSubquotientAction α μ := by
  induction s using Finset.induction_on with
  | empty => exact fun h => absurd (by simpa using h 1) hm
  | insert n s _ ih =>
  intro h
  by_cases h' : ∀ a, (∀ n ∈ s, α a n = 0) → μ a m = 0
  · exact ih h'
  push Not at h'
  obtain ⟨t, ht, h'⟩ := h'
  let T : Submodule L A := ⨅ n ∈ s, ker (ev α n)
  have mT : ∀ a, a ∈ T ↔ ∀ n ∈ s, α a n = 0 := by simp [T, ev]
  have hT : ∀ a, ∀ t ∈ T, a * t ∈ T := fun a t h => (mT _).2 fun n hn => by simp [(mT _).1 h n hn]
  let p := ev α n ∘ₗ T.subtype
  let q := ev μ m ∘ₗ T.subtype
  have k : ker p ≤ ker q := fun a ha => h a (by
    simp only [Finset.forall_mem_insert]; exact ⟨ha, (mT _).1 a.2⟩)
  let π := (ker p).liftQ q k ∘ₗ p.quotKerEquivRange.symm.toLinearMap
  have hπ : ∀ a h, π ⟨p a, h⟩ = q a := fun a h => by simp [π, quotKerEquivRange_symm_apply_image]
  refine ⟨range p, π, fun y => ?_, ?_⟩
  · obtain ⟨u, hu, rfl⟩ := gen hi T hT ((mT _).2 ht) h' y
    exact ⟨_, hπ ⟨u, hu⟩ ⟨_, rfl⟩⟩
  · rintro a ⟨_, u, rfl⟩
    have e : α a (p u) = p ⟨_, hT a u u.2⟩ := by simp [p, ev]
    refine ⟨⟨_, e.symm⟩, ?_⟩
    simp only [e]; rw [hπ, hπ u ⟨u, rfl⟩]; simp [q, ev]

lemma core [IsAlgClosed L] [CharZero L] (α : A →ₐ[L] End L N) (β : A →ₐ[L] End L U) (β' : A →ₐ[L] End L U')
    {μ : A →ₐ[L] End L M} (χ χ' : A →ₐ[L] L) (hi : IsIrreducibleAlgebraRep μ) (h2 : finrank L M = 2)
    (h : ∀ a, trace L _ (β a) + trace L _ (β' a) + trace L _ (μ a) = trace L _ (α a) + χ a + χ' a) : IsSubquotientAction α μ := by
  have : Nontrivial M := finrank_pos_iff.1 (show 0 < finrank L M by omega)
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have J : ∀ (c : A →ₐ[L] L) (y : M), y ≠ 0 → ∀ z, ∃ t, c t = 0 ∧ μ t y = z := fun c y hy z => by
    by_cases e : ∃ t, c t = 0 ∧ μ t y ≠ 0
    · obtain ⟨t, e, e'⟩ := e
      exact gen hi (ker c.toLinearMap) (fun a t h => by simp_all) e e' z
    push Not at e
    have e' : ∀ a, μ a y = c a • y := fun a => by
      simpa [sub_eq_zero, Algebra.algebraMap_eq_smul_one] using e (a - algebraMap L A (c a)) (by simp)
    rcases hi (L ∙ y) (fun a v hv => by
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hv
      rw [map_smul, e']; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)))
      with e | e
    · exact absurd (Submodule.span_singleton_eq_bot.1 e) hy
    · have := finrank_span_singleton (K := L) hy
      rw [e, finrank_top] at this; omega
  obtain ⟨s, hs⟩ := Module.finite_def.1 (inferInstance : Module.Finite L N)
  refine sq_fin α hi hm s fun a ha => by_contra fun h0 => ?_
  have a0 : α a = 0 := ext_on hs ha
  obtain ⟨t, c1, e1⟩ := J χ _ h0 m
  obtain ⟨t', c2, e2⟩ := J χ' _ hm m
  have e := UnitarySimilitudeShimura.D.SchurDensity.psum_eq (s := sp (β (t' * t * a)) + sp (β' (t' * t * a)) + sp (μ (t' * t * a))) (t := 0)
    (by simp [sp0]) (by simp) 1 fun r hr => by
      have := h ((t' * t * a) ^ r)
      simp only [map_pow, tr_pow _ hr] at this
      rw [← tr_pow (α _) hr] at this
      simpa [ps, a0, c1, c2, zero_pow (show r ≠ 0 by omega)] using this
  have : (1 : L) ∈ sp (μ (t' * t * a)) := by
    simp only [sp, Multiset.mem_filter, Polynomial.mem_roots (charpoly_monic _).ne_zero]
    exact ⟨(End.hasEigenvalue_iff_isRoot_charpoly _ _).1 (End.hasEigenvalue_of_hasEigenvector
      ⟨End.mem_eigenspace_iff.2 (by simp [e1, e2]), hm⟩), one_ne_zero⟩
  simp only [add_eq_zero] at e
  rw [e.2] at this; simp at this
end alg

lemma step {R : Type} [Ring R] {x : R} {a q u v : ℤ} {n : ℕ} (h : x * x = a • x - q • 1) (e : x ^ n = u • x + v • 1) :
    x ^ (n + 1) = (u * a + v) • x + (-(u * q)) • 1 := by
  rw [pow_succ, e, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h]; module
variable {K K' : Type} [Field K] [Field K']
lemma pointMap_some_ringHom {W : WeierstrassCurve K} {W' : WeierstrassCurve K'} (σ : K →+* K') (e : W.map σ = W') {x y} (h) :
    ∃ h', pm W W' σ (.some x y h) = .some (σ x) (σ y) h' := by
  subst e
  have := (Affine.map_nonsingular W.toAffine σ.injective x y).2 h
  exact ⟨this, dif_pos this⟩
lemma pointMap_some_eq_self_iff {W : WeierstrassCurve K} (f : K → K) {x y} (h) :
    pm W W f (.some x y h) = .some x y h ↔ f x = x ∧ f y = y := by
  simp only [pm]; split_ifs with h'
  · simp
  · exact ⟨fun e => (by cases e), fun e => absurd (by rw [e.1, e.2]; exact h) h'⟩
lemma traceFrobenius_map_ringEquiv (hP : T.PointMapAdditive) (W : WeierstrassCurve K) (j : K ≃+* K') (q : ℕ) :
    T.trF (W.map j.toRingHom) q = T.trF W q := by
  have s : Function.Surjective (pm W (W.map j.toRingHom) j.toRingHom) := by
    rintro (_ | ⟨x, y, h⟩)
    · exact ⟨0, rfl⟩
    obtain ⟨x, rfl⟩ := j.surjective x
    obtain ⟨y, rfl⟩ := j.surjective y
    exact ⟨.some x y ((Affine.map_nonsingular W.toAffine j.toRingHom.injective x y).1 h), (pointMap_some_ringHom _ rfl _).2⟩
  simp only [T.trF]; congr 2
  refine (Nat.card_congr ((Equiv.ofBijective _ ⟨((hP K K' W).1 _ _ rfl).1, s⟩).subtypeEquiv ?_)).symm
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  obtain ⟨h', e⟩ := pointMap_some_ringHom j.toRingHom rfl h
  erw [Equiv.ofBijective_apply]; rw [e, pointMap_some_eq_self_iff, pointMap_some_eq_self_iff]; simp [← map_pow]
lemma fix_pow (hP : T.PointMapAdditive) (h2 : T.N2) [IsAlgClosed K] {p f q : ℕ} [CharP K p] {W : WeierstrassCurve K}
    {F : K →+* K} (hp : p.Prime) (hf : 0 < f) (hq : q = p ^ f) (hF : ∀ x, F x = x ^ q) (hW : W.map F = W)
    (hΔ : W.Δ ≠ 0) (M : Matrix (Fin 2) (Fin 2) K') (ht : M.trace = T.trF W q) (hd : M.det = q) (r : ℕ) :
    (Nat.card {P // pm W W ⇑(F ^ (r + 1)) P = P} : K') = 1 - (M ^ (r + 1)).trace + M.det ^ (r + 1) := by
  obtain ⟨e, -, c⟩ := h2 K p f q W F _ hp hf hq hF hW hΔ rfl
  set a := T.trF W q
  let Φ : AddMonoid.End (Pt W) := AddMonoidHom.mk' (pm W W F) ((hP K K W).1 F W hW.symm).2.1
  have hΦ : ∀ n P, W.map (F ^ n) = W ∧ pm W W ⇑(F ^ n) P = (Φ ^ n) P := fun n => by
    induction n with
    | zero => rintro (_ | ⟨x, y, h⟩); exacts [⟨W.map_id, rfl⟩, ⟨W.map_id, (pointMap_some_eq_self_iff _ h).2 ⟨rfl, rfl⟩⟩]
    | succ n ih =>
      have w : W.map (F ^ (n + 1)) = W := by rw [pow_succ']; exact (W.map_map _ _).symm.trans (by rw [(ih 0).1, hW])
      rintro (_ | ⟨x, y, h⟩)
      · exact ⟨w, (map_zero _).symm⟩
      refine ⟨w, ?_⟩
      rw [(pointMap_some_ringHom _ w h).2, pow_succ' Φ, AddMonoid.End.coe_mul, Function.comp_apply, ← (ih _).2, (pointMap_some_ringHom _ (ih 0).1 h).2]
      refine Eq.trans ?_ (pointMap_some_ringHom _ hW (pointMap_some_ringHom _ (ih 0).1 h).1).2.symm
      simp [pow_succ']
  rw [Matrix.trace_fin_two] at ht
  have hd' := M.det_fin_two ▸ hd
  have uv : ∃ u v : ℤ, (p : ℤ) ∣ v ∧ Φ ^ (r + 1) = u • Φ + v • 1 ∧ M ^ (r + 1) = u • M + v • 1 := by
    induction r with
    | zero => exact ⟨1, 0, by simp⟩
    | succ n ih =>
      obtain ⟨u, v, -, e1, e2⟩ := ih
      refine ⟨_, _, ?_, step (a := a) (q := q) ?_ e1, step ?_ e2⟩
      · rw [hq]; push_cast; exact ((dvd_pow_self _ hf.ne').mul_left _).neg_right
      · ext P; have := e P
        show pm W W F (pm W W F P) = a • pm W W F P - (q : ℤ) • P
        rw [natCast_zsmul]; linear_combination (norm := module) this
      · rw [← Int.cast_smul_eq_zsmul K', ← Int.cast_smul_eq_zsmul K', Int.cast_natCast, ← ht, ← hd']
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> ring
  obtain ⟨u, v, pv, e1, e2⟩ := uv
  have := (c (1 - v) (-u) fun h => hp.one_lt.ne' (by
    exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) (by simpa using h.add pv))).1
  rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun P => pm W W ⇑(F ^ (r + 1)) P = P) fun P => by
    rw [(hΦ _ P).2, e1]
    show _ ↔ u • pm W W F P + v • P = P
    exact ⟨fun h => by linear_combination (norm := module) -h, fun h => by linear_combination (norm := module) -h⟩)] at this
  have := congrArg (Int.cast : ℤ → K') this
  push_cast [-RingHom.coe_pow] at this
  rw [this, ← Matrix.det_pow, e2, ← Int.cast_smul_eq_zsmul K', ← Int.cast_smul_eq_zsmul K', ← ht, ← hd']; simp [Matrix.trace_fin_two, Matrix.det_fin_two]; ring
end EllipticTateModule.Cr
end
end
section
open CategoryTheory AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm WeierstrassCurve CharactersWithLocalConditions
noncomputable section
namespace EllipticTateModule
namespace WeierstrassCubicScheme
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] {W : WeierstrassCurve R} {X : UnitarySimilitudeShimura.SmallScheme₃} {i : X ⟶ Proj (HomogeneousGrading₂ R 2)}

theorem smooth (hW : IsUnit W.Δ) (h : Hyp (weierstrassCubic W) i) : SmoothOfRelativeDimension 1 (i ≫ ProjSpace.π R 2) := by
  choose g h1 h2 h3 using chart _ h
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) := HasRingHomProperty.instIsZariskiLocalAtSource
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_openCover (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) _ _ g (fun x => by
    obtain ⟨j, hj⟩ := exists_mem_range_ch (i x); obtain ⟨y, hy⟩ := h2 j x hj; exact ⟨j, y, hy⟩) h1) fun j => ?_
  exact (h3 j).symm ▸ (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).2 (loc W hW j)

theorem pt_ex (h : Hyp (weierstrassCubic W) i) {B : Type} [CommRing B] (φ : R →+* B) {a} {j} (hj : IsUnit (a j))
    (e : (W.map φ).toProjective.Equation a) :
    ∃ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R 2) φ, IsHomogeneousCoords (B := .of B) (z.1 ≫ i) a := by
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of B) (UnitarySimilitudeShimura.spectrumMap₂ φ) a j hj
  obtain ⟨z, rfl⟩ := (h.2 _ f a _ ⟨j, hf⟩ ef).2 ((eval2Hom_cub_eq_zero_iff_equation W φ a).2 e)
  exact ⟨⟨z, by simpa using ef⟩, j, hf⟩
theorem pt_eq (h : Hyp (weierstrassCubic W) i) {B : Type} [CommRing B] {z z' : UnitarySimilitudeShimura.Sp B ⟶ X} {a} (c : IsHomogeneousCoords (z ≫ i) a)
    (c' : IsHomogeneousCoords (z' ≫ i) a) (e : z ≫ i ≫ ProjSpace.π R 2 = z' ≫ i ≫ ProjSpace.π R 2) : z = z' := by
  have := h.1
  exact (cancel_mono i).1 (c.uniq c' (by simpa using e))

theorem pts (hW : IsUnit W.Δ) (h : Hyp (weierstrassCubic W) i) (K : Type) [Field K] (φ : R →+* K) :
    ∃ b : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R 2) φ ≃ Pt (W.map φ), ∀ z P, b z = P ↔ IsHomogeneousCoords (z.1 ≫ i) (vec P) := by
  have ex : ∀ z : UnitarySimilitudeShimura.Pts (i ≫ ProjSpace.π R 2) φ, ∃ P : Pt (W.map φ), IsHomogeneousCoords (z.1 ≫ i) (vec P) := fun z => by
    obtain ⟨a, ha⟩ := co_field (z.1 ≫ i)
    obtain ⟨j, hj⟩ := ha.unit
    obtain ⟨P, u, hu, e⟩ := vec_ex (by rw [map_Δ]; exact (hW.map φ).ne_zero) ((eval2Hom_cub_eq_zero_iff_equation W φ a).1
      ((h.2 _ _ a (CommRingCat.ofHom φ) ha ((Category.assoc _ _ _).trans z.2)).1 ⟨_, rfl⟩)) hj.ne_zero
    exact ⟨P, e ▸ ha.scale hu.isUnit⟩
  choose b hb using ex
  have key : ∀ z P, b z = P ↔ IsHomogeneousCoords (z.1 ≫ i) (vec P) := fun z P => ⟨fun e => e ▸ hb z, fun c => by
    obtain ⟨u, -, e⟩ := c.conv (hb z); exact vec_inj e⟩
  refine ⟨.ofBijective b ⟨fun z z' e => Subtype.ext (pt_eq h (hb z) (e ▸ hb z') (z.2.trans z'.2.symm)),
    fun P => ?_⟩, key⟩
  obtain ⟨j, hj⟩ : ∃ j, IsUnit (vec P j) := by cases P; exacts [⟨1, isUnit_one⟩, ⟨2, isUnit_one⟩]
  obtain ⟨z, hz⟩ := pt_ex h φ hj (exists_point_vec_eq_mul_of_equation P).1
  exact ⟨z, (key z P).2 hz⟩

theorem vec_pointMap {K : Type} [Field K] {W : WeierstrassCurve K} (σ : K →+* K) (e : W.map σ = W) (P : Pt W) :
    vec (pm W W σ P) = fun l => σ (vec P l) := by
  rcases P with _ | ⟨x, y, h⟩
  · ext l; fin_cases l <;> simp [pm, vec, Affine.Point.zero_def]
  · have := (Affine.map_nonsingular W σ.injective x y).2 h
    rw [show Affine.map W σ = W from e] at this
    ext l; fin_cases l <;> simp [pm, vec, this]
end WeierstrassCubicScheme
open WeierstrassCubicScheme
attribute [local instance] MvPolynomial.gradedAlgebra
theorem weierstrassProjectiveModel_holds : T.WeierstrassProjectiveModel := by
  intro R _ W hW
  obtain ⟨X, i, h⟩ := hyp_ex _ (Cub_cub_weierstrass W)
  have := h.1
  choose b hb using pts hW h
  refine ⟨X, i ≫ ProjSpace.π R 2, ⟨smooth hW h, 2, i, inferInstance, rfl⟩, b, fun K _ φ σ z z' e => ?_,
    fun P _ φ z => ?_⟩
  · have c := ((hb K φ z _).1 rfl).nat (CommRingCat.ofHom σ)
    rw [hb, vec_pointMap σ (by rw [WeierstrassCurve.map_map, e])]
    exact ⟨fun e' => by rw [e', Category.assoc]; exact c, fun c' => pt_eq h c' (by rw [Category.assoc]; exact c)
      (by rw [z'.2, Category.assoc, z.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e])⟩
  · let ρ := IsLocalRing.residue (UnitarySimilitudeShimura.ClosureValuationRing P)
    obtain ⟨Q, c⟩ : ∃ Q : Pt (W.map (ρ.comp φ)), IsHomogeneousCoords (z.1 ≫ i) (vec Q) := ⟨_, (hb _ _ z _).1 rfl⟩
    obtain ⟨a, j, hj, ha, e⟩ : ∃ (a : Fin (2 + 1) → UnitarySimilitudeShimura.ClosureValuationRing P) (j : _), IsUnit (a j) ∧
        (W.map φ).toProjective.Equation a ∧ vec Q = fun l => ρ (a l) := by
      rcases Q with _ | ⟨x, y, hn⟩
      · exact ⟨![0, 1, 0], 1, isUnit_one, Projective.equation_zero, by ext l; fin_cases l <;> simp [vec]⟩
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
      obtain ⟨t, ht, rfl⟩ := root_lift (K := Qb) ρ (φ W.a₁ * x + φ W.a₃)
        (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) y (by
          have := (Affine.equation_iff _ _).1 hn.1
          simp [ρ] at this ⊢; linear_combination this)
      exact ⟨![x, t, 1], 2, isUnit_one, (Projective.equation_some _ _).2 ((Affine.equation_iff _ _).2 (by
        simp; linear_combination ht)), by ext l; fin_cases l <;> simp [vec, ρ]⟩
    obtain ⟨y, hy⟩ := pt_ex h φ hj ha
    exact ⟨y, pt_eq h (by rw [Category.assoc]; exact hy.nat (CommRingCat.ofHom ρ)) (e ▸ c)
      (by rw [z.2, Category.assoc, y.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp])⟩
end EllipticTateModule
end
end
