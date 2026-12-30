import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.AffineLineHomotopy
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.DworkHypersurface
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.QuadricGenericFibre
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.HypersurfaceSmoothnessAnyRank
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure
attribute [local instance] MvPolynomial.gradedAlgebra

def qF (O : Type) [CommRing O] (m : ℕ) (π : O) : MvPolynomial (Fin (2 * m + 1)) O :=
  ∑ i : Fin (2 * m), X i.castSucc ^ 2 - C π * X (Fin.last _) ^ 2

theorem eval_qF_eq_sum_sq_sub {O : Type} [CommRing O] (m : ℕ) (π : O) {B : Type} [CommRing B] (φ : O →+* B)
    (a : Fin (2 * m + 1) → B) :
    eval₂Hom φ a (qF O m π) = ∑ i : Fin (2 * m), a i.castSucc ^ 2 - φ π * a (Fin.last _) ^ 2 := by
  simp [qF]

theorem frm_two_qF (O : Type) [CommRing O] (m : ℕ) (π : O) : Frm (2 * m) 2 (qF O m π) := by
  intro B _ φ a u
  simp only [eval_qF_eq_sum_sq_sub, mul_pow, mul_sub, Finset.mul_sum]
  ring

variable {R : Type} [CommRing R] {M : ℕ} (F : MvPolynomial (Fin (M + 1)) R)

theorem chart' {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} (h : Hyp M F i) (j) :
    ∃ g : Spec (.of (Ch F j)) ⟶ X, IsOpenImmersion g ∧ (∀ x, i x ∈ Set.range (ch R M j) → x ∈ Set.range g) ∧
      g ≫ i ≫ ProjSpace.π R M = Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))) ∧
      IsHomogeneousCoordsInChart (B := .of (Ch F j)) (g ≫ i) (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) j := by
  have := h.1
  have one : (Ideal.Quotient.mk _ (MvPolynomial.X j) : Ch F j) = 1 := sub_eq_zero.1 (mk_chart_generator_eq_zero F j 1)
  obtain ⟨f, hf, ef⟩ := exists_isHomogeneousCoordsInChart (B := .of (Ch F j)) (Spec.map (CommRingCat.ofHom (algebraMap R (Ch F j))))
    (fun l => Ideal.Quotient.mk _ (MvPolynomial.X l)) j (one ▸ isUnit_one)
  obtain ⟨g, hg⟩ := (h.2 _ f _ _ ⟨j, hf⟩ ef).2 ((eval_chartRing_eq_mk F j F).trans (mk_chart_generator_eq_zero F j 0))
  have hf0 := hf
  obtain ⟨ψ, eψ, -, hψ⟩ := id hf
  simp only [one, mul_one] at hψ
  rw [eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp] at ef
  have hR := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ef)) r
  let E := eval₂Hom (algebraMap R _) (ProjSpace.ratio R M j)
  have hE : ψ.comp E = Ideal.Quotient.mk _ := by
    ext r
    · exact (congrArg ψ (eval₂Hom_C _ _ r)).trans (hR r)
    · simp [E, hψ]
  have hs : Function.Surjective ψ := .of_comp (g := E) (by
    rw [← RingHom.coe_comp, hE]; exact Ideal.Quotient.mk_surjective)
  have sE : Function.Surjective E := fun x => by
    have : x ∈ Algebra.adjoin R (Set.range (ProjSpace.ratio R M j)) := by simp [ProjSpace.adjoin_range_ratio]
    rwa [Algebra.adjoin_range_eq_range_aeval] at this
  let k := pullback.lift g _ (hg.trans eψ)
  have : IsAffine (pullback i (ch R M j)) := isAffine_of_isAffineHom (pullback.snd _ _)
  let t := (pullback i (ch R M j)).isoSpec
  obtain ⟨χ, hχ⟩ := Spec.map_surjective (t.inv ≫ pullback.snd i (ch R M j))
  have h0 := (h.2 _ (Spec.map χ ≫ ch R M j) (fun l => χ.hom (ProjSpace.ratio R M j l))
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
    rw [← Category.assoc, hg, eψ, Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp, ef], hg ▸ hf0⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (pullback.fst i (ch R M j)) := by rwa [Scheme.Pullback.range_fst]
  exact ⟨inv k y, by rw [← e3, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]⟩

variable {N : ℕ} {B : CommRingCat.{0}}

theorem co_mem {f : Spec B ⟶ Proj (HomogeneousGrading₂ R N)} {a : Fin (N + 1) → B} (h : IsHomogeneousCoords f a) (l) (z : Spec B) :
    f z ∈ Set.range (ch R N l) ↔ a l ∉ z.asIdeal := by
  obtain ⟨i, ψ, rfl, hi, ei⟩ := h
  have h0 : Set.range (ch R N l) = (Proj.basicOpen (HomogeneousGrading₂ R N) (X l) : Set _) := by
    rw [← Proj.opensRange_awayι (HomogeneousGrading₂ R N) (X l) (ProjSpace.X_mem_one R N l) one_pos]; rfl
  have h3 : HomogeneousLocalization.Away.isLocalizationElem (ProjSpace.X_mem_one R N i) (ProjSpace.X_mem_one R N l) =
      ProjSpace.ratio R N i l := by
    apply HomogeneousLocalization.val_injective
    simp [ProjSpace.ratio, HomogeneousLocalization.Away.val_mk]
  have h1 : (Spec.map (CommRingCat.ofHom ψ) ≫ ch R N i) z ∈ Set.range (ch R N l) ↔
      Spec.map (CommRingCat.ofHom ψ) z ∈ ch R N i ⁻¹ᵁ Proj.basicOpen (HomogeneousGrading₂ R N) (X l) := by
    rw [h0, Scheme.Hom.comp_apply]; rfl
  rw [h1, Proj.awayι_preimage_basicOpen (HomogeneousGrading₂ R N) (ProjSpace.X_mem_one R N i) one_pos (ProjSpace.X_mem_one R N l)
      one_pos, h3, ← ei l]
  change ψ (ProjSpace.ratio R N i l) ∉ z.asIdeal ↔ _
  refine not_congr ⟨fun h => z.asIdeal.mul_mem_right _ h, fun h => ?_⟩
  exact (z.isPrime.mem_or_mem h).resolve_right fun h' => z.isPrime.ne_top ((Ideal.eq_top_of_isUnit_mem _ h' hi))

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.HypersurfaceSmoothnessAnyRank
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure
attribute [local instance] MvPolynomial.gradedAlgebra

variable {O : Type} [CommRing O] {m : ℕ} {π : O}

abbrev zc (O : Type) [CommRing O] (m : ℕ) (π : O) (a l : Fin (2 * m + 1)) : Ch (qF O m π) a :=
  Ideal.Quotient.mk _ (MvPolynomial.X l)

theorem chartCoordinate_self_eq_one (a : Fin (2 * m + 1)) : zc O m π a a = 1 := sub_eq_zero.1 (mk_chart_generator_eq_zero (qF O m π) a 1)

theorem chartCoordinate_quadric_equation (a : Fin (2 * m + 1)) :
    ∑ i : Fin (2 * m), zc O m π a i.castSucc ^ 2 -
      algebraMap O (Ch (qF O m π) a) π * zc O m π a (Fin.last _) ^ 2 = 0 := by
  rw [← eval_qF_eq_sum_sq_sub m π]
  exact (eval_chartRing_eq_mk (qF O m π) a (qF O m π)).trans (mk_chart_generator_eq_zero (qF O m π) a 0)

def toQuadricChart : affineQuadricFamilyRing O m π →+* Ch (qF O m π) (Fin.last _) :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap O _) fun i : Fin (2 * m) => zc O m π _ i.castSucc) fun p hp => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    have h := chartCoordinate_quadric_equation (O := O) (m := m) (π := π) (Fin.last _)
    rw [chartCoordinate_self_eq_one, one_pow, mul_one] at h
    rw [map_mul]
    simp only [map_sub, map_sum, map_pow, eval₂Hom_X', eval₂Hom_C]
    rw [h, mul_zero]

def chartAtInfinityToQuadric : Ch (qF O m π) (Fin.last _) →+* affineQuadricFamilyRing O m π :=
  Ideal.Quotient.lift _ (eval₂Hom (algebraMap O _) (Fin.lastCases 1 fun i => Ideal.Quotient.mk _ (X i))) fun p hp =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom (algebraMap O (affineQuadricFamilyRing O m π))
      (Fin.lastCases (motive := fun _ => affineQuadricFamilyRing O m π) 1 fun i => Ideal.Quotient.mk _ (X i))))).2 (by
      rintro _ ⟨l, rfl⟩
      have h0 : (Ideal.Quotient.mk (Ideal.span {∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π})
          (∑ i : Fin (2 * m), (MvPolynomial.X i) ^ 2 - MvPolynomial.C π) : affineQuadricFamilyRing O m π) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
      fin_cases l
      · change eval₂Hom _ _ (qF O m π) = 0
        rw [eval_qF_eq_sum_sq_sub]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last, one_pow, mul_one]
        rw [show algebraMap O (affineQuadricFamilyRing O m π) π = Ideal.Quotient.mk _ (C π) from rfl]
        simpa only [map_sub, map_sum, map_pow] using h0
      · change eval₂Hom _ _ (X (Fin.last _) - 1) = 0
        simp) hp

theorem chartAtInfinityToQuadric_alg (r : O) : chartAtInfinityToQuadric (O := O) (m := m) (π := π) (algebraMap O _ r) = algebraMap O _ r := by
  change eval₂Hom _ _ (C r) = _
  simp

theorem toCh_algebraMap (r : O) : toQuadricChart (O := O) (m := m) (π := π) (algebraMap O _ r) = algebraMap O _ r := by
  change eval₂Hom _ _ (C r) = _
  simp

theorem chartAtInfinityToQuadric_zc (i : Fin (2 * m)) : chartAtInfinityToQuadric (O := O) (m := m) (π := π) (zc O m π _ i.castSucc) =
    Ideal.Quotient.mk _ (X i) := by
  change eval₂Hom _ _ (X i.castSucc) = _
  simp

theorem toCh_apply_coordinate (i : Fin (2 * m)) : toQuadricChart (O := O) (m := m) (π := π) (Ideal.Quotient.mk _ (X i)) =
    zc O m π _ i.castSucc := by
  change eval₂Hom _ _ (X i) = _
  simp

theorem chartAtInfinityToQuadric_comp_toCh : (chartAtInfinityToQuadric (O := O) (m := m) (π := π)).comp toQuadricChart = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change chartAtInfinityToQuadric (toQuadricChart (algebraMap O (affineQuadricFamilyRing O m π) r)) = algebraMap O (affineQuadricFamilyRing O m π) r
    rw [toCh_algebraMap, chartAtInfinityToQuadric_alg]
  · intro i
    change chartAtInfinityToQuadric (toQuadricChart (Ideal.Quotient.mk _ (X i))) = Ideal.Quotient.mk _ (X i)
    rw [toCh_apply_coordinate, chartAtInfinityToQuadric_zc]

theorem toCh_comp_chartAtInfinityToQuadric : (toQuadricChart (O := O) (m := m) (π := π)).comp chartAtInfinityToQuadric = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro r
    change toQuadricChart (chartAtInfinityToQuadric (algebraMap O (Ch (qF O m π) (Fin.last _)) r)) = algebraMap O (Ch (qF O m π) (Fin.last _)) r
    rw [chartAtInfinityToQuadric_alg, toCh_algebraMap]
  · intro l
    cases l using Fin.lastCases with
    | last =>
      change toQuadricChart (chartAtInfinityToQuadric (zc O m π _ (Fin.last _))) = zc O m π _ (Fin.last _)
      rw [chartCoordinate_self_eq_one, map_one, map_one]
    | cast i =>
      change toQuadricChart (chartAtInfinityToQuadric (zc O m π _ i.castSucc)) = zc O m π _ i.castSucc
      rw [chartAtInfinityToQuadric_zc, toCh_apply_coordinate]

variable {Z : SmallScheme₂} {i : Z ⟶ Proj (HomogeneousGrading₂ O (2 * m))}

theorem chart2 (h : Hyp (2 * m) (qF O m π) i) (a) :
    ∃ g : Sp (Ch (qF O m π) a) ⟶ Z, IsOpenImmersion g ∧ (∀ x, x ∈ Set.range g ↔ i x ∈ Set.range (ch O (2 * m) a)) ∧
      g ≫ i ≫ ProjSpace.π O (2 * m) = specMapOfRingHom₂ (algebraMap O (Ch (qF O m π) a)) ∧
      IsHomogeneousCoords (B := .of (Ch (qF O m π) a)) (g ≫ i) (zc O m π a) := by
  obtain ⟨g, h1, h2, h3, h4⟩ := chart' (qF O m π) h a
  refine ⟨g, h1, fun x => ⟨?_, h2 x⟩, h3, a, h4⟩
  rintro ⟨y, rfl⟩
  rw [← Scheme.Hom.comp_apply, co_mem (B := .of (Ch (qF O m π) a)) ⟨a, h4⟩ a y]
  change zc O m π a a ∉ _
  rw [chartCoordinate_self_eq_one]
  exact fun h => y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem exists_quadric_affine_chart (h : Hyp (2 * m) (qF O m π) i) :
    ∃ j : Sp (affineQuadricFamilyRing O m π) ⟶ Z, IsOpenImmersion j ∧ j ≫ i ≫ ProjSpace.π O (2 * m) = DworkFamily.DworkPicardLefschetz.Q.qStructMap O m π ∧
      ∀ x, x ∈ Set.range j ↔ i x ∈ Set.range (ch O (2 * m) (Fin.last _)) := by
  obtain ⟨g, h1, h2, h3, -⟩ := chart2 h (Fin.last _)
  have : IsIso (specMapOfRingHom₂ (chartAtInfinityToQuadric (O := O) (m := m) (π := π))) := ⟨specMapOfRingHom₂ toQuadricChart, by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, chartAtInfinityToQuadric_comp_toCh]; simp, by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, toCh_comp_chartAtInfinityToQuadric]; simp⟩
  refine ⟨specMapOfRingHom₂ chartAtInfinityToQuadric ≫ g, inferInstance, ?_, fun x => ?_⟩
  · rw [Category.assoc, h3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    exact chartAtInfinityToQuadric_alg r
  · rw [← h2 x]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨inv (specMapOfRingHom₂ chartAtInfinityToQuadric) y, by rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]⟩

theorem exists_coord (a : Fin (2 * m + 1)) (ha : a ≠ Fin.last _) (y : Sp (Ch (qF O m π) a))
    (hy : zc O m π a (Fin.last _) ∈ y.asIdeal) :
    ∃ b, b ≠ a ∧ b ≠ Fin.last _ ∧ zc O m π a b ∉ y.asIdeal := by
  by_contra hn
  push_neg at hn
  obtain ⟨a0, rfl⟩ : ∃ a0 : Fin (2 * m), a0.castSucc = a := ⟨a.castPred ha, Fin.castSucc_castPred _ _⟩
  have h := chartCoordinate_quadric_equation (O := O) (m := m) (π := π) a0.castSucc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0), chartCoordinate_self_eq_one, one_pow] at h
  have h1 : ∑ c ∈ Finset.univ.erase a0, zc O m π a0.castSucc c.castSucc ^ 2 ∈ y.asIdeal :=
    Ideal.sum_mem _ fun c hc => Ideal.pow_mem_of_mem _ (hn _ (fun e => (Finset.ne_of_mem_erase hc)
      (Fin.castSucc_injective _ e)) (Fin.castSucc_lt_last c).ne) 2 two_pos
  have h2 : algebraMap O _ π * zc O m π a0.castSucc (Fin.last _) ^ 2 ∈ y.asIdeal :=
    Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hy 2 two_pos)
  have h3 : (1 : Ch (qF O m π) a0.castSucc) ∈ y.asIdeal := by
    have : (1 : Ch (qF O m π) a0.castSucc) = _ - _ := eq_sub_of_add_eq (sub_eq_zero.1 h)
    rw [this]
    exact Ideal.sub_mem _ h2 h1
  exact y.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h3)

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.HypersurfaceSmoothnessAnyRank
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure

abbrev Lc (O : Type) [CommRing O] (m : ℕ) (π : O) (a b : Fin (2 * m + 1)) : Type :=
  Localization.Away (zc O m π a b)

variable {O : Type} [CommRing O] {m : ℕ} {π : O}

abbrev ly (a b l : Fin (2 * m + 1)) : Lc O m π a b := algebraMap (Ch (qF O m π) a) (Lc O m π a b) (zc O m π a l)
def wφ (O : Type) [CommRing O] (m : ℕ) (π : O) (a b : Fin (2 * m + 1)) : Polynomial O →+* Lc O m π a b :=
  Polynomial.eval₂RingHom (algebraMap O (Lc O m π a b)) (ly a b (Fin.last _))

theorem lift_unit {C : Type} [CommRing C] (I : Ideal C) (hI : I ^ 2 = ⊥) (u : C)
    (h : IsUnit (Ideal.Quotient.mk I u)) : IsUnit u := by
  obtain ⟨v', hv⟩ := h.exists_right_inv
  obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v'
  have hn : u * v - 1 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hv, map_one, sub_self]
  have hn2 : (u * v - 1) * (u * v - 1) = 0 := by
    have h := Ideal.mul_mem_mul hn hn
    rw [← pow_two, hI] at h
    simpa using h
  exact IsUnit.of_mul_eq_one (v * (1 - (u * v - 1))) (by linear_combination (-1) * hn2)

theorem lift_key (h2 : IsUnit (2 : O)) (a b : Fin (2 * m + 1)) (hba : b ≠ a) (hb : b ≠ Fin.last _)
    (ha : a ≠ Fin.last _) {C : Type} [CommRing C] (ρ : O →+* C) (I : Ideal C) (hI : I ^ 2 = ⊥) (t : C)
    (g : Lc O m π a b →+* C ⧸ I)
    (hgC : ∀ r, g (algebraMap O _ r) = Ideal.Quotient.mk I (ρ r))
    (hgt : g (ly a b (Fin.last _)) = Ideal.Quotient.mk I t) :
    ∃ φ : Lc O m π a b →+* C, (∀ r, φ (algebraMap O _ r) = ρ r) ∧ φ (ly a b (Fin.last _)) = t ∧
      (Ideal.Quotient.mk I).comp φ = g := by
  classical
  have hw : ∀ l, ∃ w, Ideal.Quotient.mk I w = g (ly a b l) := fun l => Ideal.Quotient.mk_surjective _
  choose w hw using hw
  let c : Fin (2 * m + 1) → C := Function.update (Function.update w (Fin.last _) t) a 1
  have c_a : c a = 1 := by simp [c]
  have c_l : c (Fin.last _) = t := by simp [c, ha.symm]
  have hc : ∀ l, Ideal.Quotient.mk I (c l) = g (ly a b l) := by
    intro l
    by_cases h1 : l = a
    · subst h1
      rw [c_a, map_one, ly, chartCoordinate_self_eq_one, map_one, map_one]
    · by_cases h3 : l = Fin.last _
      · subst h3
        rw [c_l]; exact hgt.symm
      · simp only [c, Function.update_of_ne h1, Function.update_of_ne h3, hw]
  have yU : IsUnit (g (ly a b b)) := (IsLocalization.Away.algebraMap_isUnit (zc O m π a b)).map g
  have uU : IsUnit (c b) := lift_unit I hI _ (hc b ▸ yU)
  let ε : C := ∑ i : Fin (2 * m), c i.castSucc ^ 2 - ρ π * c (Fin.last _) ^ 2
  have hrel : ∑ i : Fin (2 * m), ly (O := O) (π := π) a b i.castSucc ^ 2 -
      algebraMap O (Lc O m π a b) π * ly a b (Fin.last _) ^ 2 = 0 := by
    have h := congrArg (algebraMap (Ch (qF O m π) a) (Lc O m π a b)) (chartCoordinate_quadric_equation (O := O) (m := m) (π := π) a)
    simp only [map_sub, map_sum, map_pow, map_mul, map_zero, ← IsScalarTower.algebraMap_apply] at h
    exact h
  have hε : ε ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have h := congrArg g hrel
    simp only [map_sub, map_sum, map_pow, map_mul, map_zero, hgC] at h
    simp only [ε, map_sub, map_sum, map_pow, map_mul, hc]
    exact h
  have hε2 : ε * ε = 0 := by
    have h := Ideal.mul_mem_mul hε hε
    rw [← pow_two, hI] at h
    simpa using h
  obtain ⟨d, hd⟩ : ∃ d, d * (2 * c b) = 1 := by
    have := (h2.map ρ).mul uU
    rw [map_ofNat] at this
    exact this.exists_left_inv
  let δ : C := -(ε * d)
  have hδ : δ ∈ I := neg_mem (Ideal.mul_mem_right _ _ hε)
  let c' : Fin (2 * m + 1) → C := Function.update c b (c b + δ)
  have c'_a : c' a = 1 := by simp [c', hba.symm, c_a]
  have c'_l : c' (Fin.last _) = t := by simp [c', hb.symm, c_l]
  have hc' : ∀ l, Ideal.Quotient.mk I (c' l) = g (ly a b l) := by
    intro l
    by_cases h1 : l = b
    · subst h1
      simp only [c', Function.update_self, map_add, hc, Ideal.Quotient.eq_zero_iff_mem.2 hδ, add_zero]
    · simp only [c', Function.update_of_ne h1, hc]
  obtain ⟨b0, rfl⟩ : ∃ b0 : Fin (2 * m), b0.castSucc = b := ⟨b.castPred hb, Fin.castSucc_castPred _ _⟩
  have hs : ∀ i : Fin (2 * m), c' i.castSucc ^ 2 =
      c i.castSucc ^ 2 + (if i = b0 then 2 * c b0.castSucc * δ + δ ^ 2 else 0) := by
    intro i
    by_cases h : i = b0
    · subst h
      simp only [c', Function.update_self, if_true]; ring
    · have h' : i.castSucc ≠ b0.castSucc := fun e => h (Fin.castSucc_injective _ e)
      simp only [c', Function.update_of_ne h', h, if_false, add_zero]
  have hF : eval₂Hom ρ c' (qF O m π) = 0 := by
    rw [eval_qF_eq_sum_sq_sub]
    simp only [hs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, c'_l, ← c_l]
    simp only [δ]
    simp only [ε] at hε2 hd ⊢
    linear_combination (-(∑ i : Fin (2 * m), c i.castSucc ^ 2 - ρ π * c (Fin.last _) ^ 2)) * hd + (d * d) * hε2
  let h : Ch (qF O m π) a →+* C := Ideal.Quotient.lift _ (eval₂Hom ρ c') fun p hp =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom ρ c'))).2 (by
      rintro _ ⟨l, rfl⟩
      fin_cases l
      · exact hF
      · change eval₂Hom ρ c' (X a - 1) = 0
        simp [c'_a]) hp
  have hz : ∀ l, h (zc O m π a l) = c' l := fun l => by
    change eval₂Hom ρ c' (MvPolynomial.X l) = _
    simp
  have hC : ∀ r, h (algebraMap O _ r) = ρ r := fun r => by
    change eval₂Hom ρ c' (MvPolynomial.C r) = _
    simp
  have hu : IsUnit (h (zc O m π a b0.castSucc)) := lift_unit I hI _ (by rw [hz, hc']; exact yU)
  let φ : Lc O m π a b0.castSucc →+* C := IsLocalization.Away.lift (zc O m π a b0.castSucc) hu
  have hφ : ∀ x, φ (algebraMap _ _ x) = h x := fun x => IsLocalization.Away.lift_eq _ hu x
  refine ⟨φ, fun r => ?_, ?_, ?_⟩
  · rw [IsScalarTower.algebraMap_apply O (Ch (qF O m π) a) (Lc O m π a b0.castSucc), hφ, hC]
  · rw [ly, hφ, hz, c'_l]
  · have hk : (Ideal.Quotient.mk I).comp h =
        g.comp (algebraMap (Ch (qF O m π) a) (Lc O m π a b0.castSucc)) := by
      refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun r => ?_) fun l => ?_)
      · change Ideal.Quotient.mk I (h (algebraMap O (Ch (qF O m π) a) r)) =
          g (algebraMap (Ch (qF O m π) a) (Lc O m π a b0.castSucc) (algebraMap O (Ch (qF O m π) a) r))
        rw [hC, ← IsScalarTower.algebraMap_apply, hgC]
      · change Ideal.Quotient.mk I (h (zc O m π a l)) = g (ly a b0.castSucc l)
        rw [hz, hc']
    refine IsLocalization.ringHom_ext (R := Ch (qF O m π) a) (S := Lc O m π a b0.castSucc)
      (Submonoid.powers (zc O m π a b0.castSucc)) (RingHom.ext fun x => ?_)
    change Ideal.Quotient.mk I (φ (algebraMap _ _ x)) = g (algebraMap _ _ x)
    rw [hφ]
    exact DFunLike.congr_fun hk x

theorem w_smooth (h2 : IsUnit (2 : O)) (a b : Fin (2 * m + 1)) (hba : b ≠ a) (hb : b ≠ Fin.last _)
    (ha : a ≠ Fin.last _) : Smooth (specMapOfRingHom₂ (wφ O m π a b)) := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (wφ O m π a b).Smooth
  let _ : Algebra (Polynomial O) (Lc O m π a b) := (wφ O m π a b).toAlgebra
  have hmap : ∀ p, algebraMap (Polynomial O) (Lc O m π a b) p = wφ O m π a b p := fun _ => rfl
  have hC : ∀ r : O, wφ O m π a b (Polynomial.C r) = algebraMap O _ r := fun r => by
    simp only [wφ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX : wφ O m π a b Polynomial.X = ly a b (Fin.last _) := by
    simp only [wφ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have tower : IsScalarTower O (Polynomial O) (Lc O m π a b) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext r
      simp only [RingHom.comp_apply, hmap, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      rw [hC])
  have fp0 : Algebra.FinitePresentation O (Ch (qF O m π) a) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))
  have fp1 : Algebra.FinitePresentation (Ch (qF O m π) a) (Lc O m π a b) :=
    IsLocalization.Away.finitePresentation (zc O m π a b)
  have fp2 : Algebra.FinitePresentation O (Lc O m π a b) :=
    Algebra.FinitePresentation.trans O (Ch (qF O m π) a) (Lc O m π a b)
  have fp : Algebra.FinitePresentation (Polynomial O) (Lc O m π a b) :=
    Algebra.FinitePresentation.of_restrict_scalars_finitePresentation O (Polynomial O) (Lc O m π a b)
  have fs : Algebra.FormallySmooth (Polynomial O) (Lc O m π a b) := by
    refine Algebra.FormallySmooth.of_comp_surjective ?_
    intro C _ _ I hI g
    let ρ : O →+* C := (algebraMap (Polynomial O) C).comp Polynomial.C
    obtain ⟨φ, h1, h2', h3⟩ := lift_key h2 a b hba hb ha ρ I hI (algebraMap (Polynomial O) C Polynomial.X)
      g.toRingHom
      (fun r => by
        have := g.commutes (Polynomial.C r)
        rw [hmap, hC] at this
        exact this)
      (by
        have := g.commutes Polynomial.X
        rw [hmap, hX] at this
        exact this)
    have hφ : ∀ p, φ (algebraMap (Polynomial O) (Lc O m π a b) p) = algebraMap (Polynomial O) C p := by
      have : φ.comp (algebraMap (Polynomial O) (Lc O m π a b)) = algebraMap (Polynomial O) C := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, hmap, hC, h1, ρ]
        · simp only [RingHom.comp_apply, hmap, hX, h2']
      exact fun p => congrArg (fun f => f p) this
    refine ⟨{ φ with commutes' := hφ }, ?_⟩
    apply AlgHom.coe_ringHom_injective
    exact h3
  exact ⟨fs, fp⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait.QuadricProjectiveClosure
end
end
section

open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory EtaleCohomologyTheory.CoefficientVectorLinearForm DworkFamily.DworkGeometryAllRanks DworkFamily.DworkGeometryAllRanks.HypersurfaceSmoothnessAnyRank
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait
namespace QuadricProjectiveClosure
attribute [local instance] MvPolynomial.gradedAlgebra

variable {O : Type} [CommRing O] {m : ℕ} {π : O} {Z : SmallScheme₂} {i : Z ⟶ Proj (HomogeneousGrading₂ O (2 * m))}

theorem quadric_chart_boundary_aux (h2 : IsUnit (2 : O)) {j : Sp (affineQuadricFamilyRing O m π) ⟶ Z}
    (rj : ∀ x, x ∈ Set.range j ↔ i x ∈ Set.range (ch O (2 * m) (Fin.last _)))
    (a b : Fin (2 * m + 1)) (hba : b ≠ a) (hb : b ≠ Fin.last _) (ha : a ≠ Fin.last _)
    (g : Sp (Ch (qF O m π) a) ⟶ Z) [IsOpenImmersion g]
    (h3 : g ≫ i ≫ ProjSpace.π O (2 * m) = specMapOfRingHom₂ (algebraMap O (Ch (qF O m π) a)))
    (h4 : IsHomogeneousCoords (B := .of (Ch (qF O m π) a)) (g ≫ i) (zc O m π a)) :
    ∃ (V : Z.Opens) (w : V.toScheme ⟶ Sp (Polynomial O)),
      (∀ x : Sp (Ch (qF O m π) a), zc O m π a b ∉ x.asIdeal → g x ∈ V) ∧ Smooth w ∧
      w ≫ specMapOfRingHom₂ (algebraMap O (Polynomial O)) = V.ι ≫ i ≫ ProjSpace.π O (2 * m) ∧
      V.ι.base ⁻¹' Set.range j.base = w.base ⁻¹' Set.range (jR O).base := by
  let e : Sp (Lc O m π a b) ⟶ Z := specMapOfRingHom₂ (algebraMap (Ch (qF O m π) a) (Lc O m π a b)) ≫ g
  let t := e.isoOpensRange
  have ht : t.hom ≫ e.opensRange.ι = e := e.isoOpensRange_hom_ι
  have Ce : IsHomogeneousCoords (B := .of (Lc O m π a b)) (e ≫ i) (ly a b) := by
    have := h4.nat (CommRingCat.ofHom (algebraMap (Ch (qF O m π) a) (Lc O m π a b)))
    rw [← Category.assoc] at this
    exact this
  refine ⟨e.opensRange, t.inv ≫ specMapOfRingHom₂ (wφ O m π a b), fun x hx => ?_, ?_, ?_, ?_⟩
  · have h : x ∈ Set.range (PrimeSpectrum.comap (algebraMap (Ch (qF O m π) a) (Lc O m π a b))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Lc O m π a b) (zc O m π a b)]
      exact hx
    obtain ⟨y, rfl⟩ := h
    exact ⟨y, Scheme.Hom.comp_apply _ _ _⟩
  · have := w_smooth (π := π) h2 a b hba hb ha
    infer_instance
  · rw [← cancel_epi t.hom, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% ht, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, Category.assoc, h3, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r
    simp [wφ, ← IsScalarTower.algebraMap_apply]
  · ext x
    obtain ⟨y, rfl⟩ : ∃ y, t.hom y = x := ⟨t.inv x, by rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl⟩
    have L : e.opensRange.ι (t.hom y) = e y := by rw [← Scheme.Hom.comp_apply, ht]
    have R : (t.inv ≫ specMapOfRingHom₂ (wφ O m π a b)) (t.hom y) = specMapOfRingHom₂ (wφ O m π a b) y := by
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    change e.opensRange.ι (t.hom y) ∈ Set.range j ↔ (t.inv ≫ specMapOfRingHom₂ (wφ O m π a b)) (t.hom y) ∈ Set.range (jR O)
    rw [L, R, rj, ← Scheme.Hom.comp_apply, co_mem Ce]
    have hr : Set.range (jR O) = Set.range (PrimeSpectrum.comap (algebraMap (Polynomial O)
        (Localization.Away (Polynomial.X : Polynomial O)))) := rfl
    rw [hr, PrimeSpectrum.localization_away_comap_range (Localization.Away (Polynomial.X : Polynomial O))
      (Polynomial.X : Polynomial O)]
    have hX : wφ O m π a b Polynomial.X = ly a b (Fin.last _) := by
      simp only [wφ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    change _ ↔ wφ O m π a b Polynomial.X ∉ y.asIdeal
    rw [hX]
end QuadricProjectiveClosure

open QuadricProjectiveClosure in
theorem quadricProjectiveClosureGeometry_holds : QuadricProjectiveClosureGeometry := by
  intro O _ π m h2 _
  obtain ⟨Z, i, h⟩ := DworkFamily.DworkGeometryAllRanks.hyp O (2 * m) 2 (qF O m π) two_pos (frm_two_qF O m π)
  have := h.1
  obtain ⟨j, oj, ej, rj⟩ := exists_quadric_affine_chart h
  refine ⟨Z, i ≫ ProjSpace.π O (2 * m), j, oj, ⟨2 * m, i, inferInstance, rfl⟩, ej, fun z => ?_⟩
  by_cases hz : z ∈ Set.range j.base
  · exact Or.inl hz
  right
  obtain ⟨a, ha⟩ := exists_mem_range_ch (i z)
  have haL : a ≠ Fin.last _ := by
    rintro rfl
    exact hz ((rj z).2 ha)
  obtain ⟨g, og, rg, h3, h4⟩ := chart2 h a
  obtain ⟨y, rfl⟩ := (rg z).2 ha
  have hy : zc O m π a (Fin.last _) ∈ y.asIdeal := by
    by_contra hn
    refine hz ((rj _).2 ?_)
    rw [← Scheme.Hom.comp_apply]
    exact (co_mem (B := .of (Ch (qF O m π) a)) h4 (Fin.last _) y).2 hn
  obtain ⟨b, hba, hb, hyb⟩ := exists_coord a haL y hy
  obtain ⟨V, w, k1, k2, k3, k4⟩ := quadric_chart_boundary_aux h2 rj a b hba hb haL g h3 h4
  exact ⟨V, w, k1 y hyb, k2, k3, k4⟩

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
end
section

namespace DworkFamily.DworkPicardLefschetz.QuadricOverTrait

theorem smoothBoundaryPushforwardBaseChange_holds : SmoothBoundaryPushforwardBaseChange := smoothBoundaryBaseChange_of_traitGm gysin_traitGmPushforwardBaseChange_holds

theorem affineQuadric_cohomology_subsingleton (Λ : Type) [CommRing Λ] (l k : ℕ) [EtaleCohomologyTheory.Coef Λ l k] (O K : Type) [CommRing O] [Field K] [Algebra O K]
    [EtaleCohomologyTheory.Trait O K] (h2 : IsUnit ((2 * l : ℕ) : O)) (π : O) (h1 : ¬ IsUnit π) (m : ℕ) (hm : 1 ≤ m) (n : ℤ)
    (hn : 1 ≤ n) : Subsingleton (EtaleCohomologyTheory.EtaleHypercohomology (EtaleCohomologyTheory.done Λ (EtaleCohomologyTheory.Sp (affineQuadricFamilyRing O m π))) n) :=
  quadric_total_acyclic_of_closure quadricProjectiveClosureGeometry_holds smoothBoundaryPushforwardBaseChange_holds auxiliary_property_holds₂ Λ l k O K h2 π h1 m hm n hn

theorem quadricTotalVanishing_holds : DworkFamily.DworkPicardLefschetz.Q.QuadricTotalSpaceVanishing := quadricTotalVanishing_of_closure quadricProjectiveClosureGeometry_holds smoothBoundaryPushforwardBaseChange_holds auxiliary_property_holds₂

end DworkFamily.DworkPicardLefschetz.QuadricOverTrait

end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory Pretriangulated
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

def QuadricVertexSinglePoint : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K] (π : O), π ≠ 0 → ¬ IsUnit π →
  ∀ m : ℕ, 1 ≤ m → ∃ x : Sp (affineQuadricFamilyRing O m π), (Set.range (puncturedQuadricFamily O m π).ι)ᶜ = {x} ∧
    IsSepClosed ((Sp (affineQuadricFamilyRing O m π)).residueField x)

def QuadricAutPreservesPunctured : Prop := ∀ (O : Type) [CommRing O] (π : O) (m : ℕ) (θ : O ≃+* O) (hθ : θ π = π),
  Set.range ((puncturedQuadricFamily O m π).ι ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ))) ⊆ Set.range (puncturedQuadricFamily O m π).ι

def PuncturedQuadricAutTrivial : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K], IsUnit ((2 * l : ℕ) : O) → ∀ π : O, π ≠ 0 → ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m →
  ∀ (θ : O ≃+* O) (hθ : θ π = π), (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) →
  ∀ (αU : (puncturedQuadricFamily O m π).toScheme ⟶ (puncturedQuadricFamily O m π).toScheme),
    αU ≫ (puncturedQuadricFamily O m π).ι = (puncturedQuadricFamily O m π).ι ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
  ∀ b : EtaleHypercohomology (done Λ (puncturedQuadricFamily O m π).toScheme) ((2 * m - 1 : ℕ) : ℤ),
    ∃ d : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) ((2 * m - 1 : ℕ) : ℤ), puL Λ αU _ b - b = puL Λ (puncturedQuadricFamily O m π).ι _ d

namespace CohomologyClassDecomposition
open DworkFamily.DworkPicardLefschetz.LocalCohomologyExcision DworkFamily.DworkPicardLefschetz.LocalCohomologyExactness DworkFamily.DworkPicardLefschetz.UnitClassPullback

theorem decomp {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k] {X W : SmallScheme₂} {U : X.Opens} (φ : W ⟶ X) [Etale φ]
    {x : X} {w : W} (hx : (Set.range U.ι)ᶜ = {x}) (hw : φ.base ⁻¹' {x} = {w})
    (hk : IsSepClosed (X.residueField x)) (i : ℤ) (hz : Subsingleton (EtaleHypercohomology (done Λ X) (i + 1)))
    (a : EtaleHypercohomology (done Λ (φ ⁻¹ᵁ U).toScheme) i) :
    ∃ (b : EtaleHypercohomology (done Λ U.toScheme) i) (c : EtaleHypercohomology (done Λ W) i), a = puL Λ (φ ∣_ U) i b + puL Λ (φ ⁻¹ᵁ U).ι i c := by
  have hp := isPullback_morphismRestrict φ U
  obtain ⟨g, h, hT⟩ := (lc_ex Λ U.ι).choose_spec
  obtain ⟨g', h', hT'⟩ := (lc_ex Λ (φ ⁻¹ᵁ U).ι).choose_spec
  obtain ⟨θ', hθi, hc, hun⟩ := exists_thetaUnit Λ U.ι (φ ⁻¹ᵁ U).ι φ (φ ∣_ U) hp
  obtain ⟨c, hci, hcc⟩ := exists_coneMor hT hT' θ' hc
  obtain ⟨A, rfl⟩ := (al_bijective Λ (φ ⁻¹ᵁ U).ι i).2 a
  obtain ⟨y, hy⟩ := (pull_bij φ hx hw hk c (i + 1)).2 (con h' A)
  have hgy : g ≫ y = 0 := (DerivedArrowOver.ofD_bijective _ _ _).1 (Subsingleton.elim _ _)
  obtain ⟨B, rfl⟩ := (ex_cone hT y).1 hgy
  have h3 : con h' (pullCl θ' B) = con h' A := (con_pull h h' θ' c hcc B).trans hy
  have hP : con h' (A - pullCl θ' B) = 0 := by
    have e : connectingLinearMap h' i (A - pullCl θ' B) = connectingLinearMap h' i A - connectingLinearMap h' i (pullCl θ' B) := map_sub _ _ _
    exact e.trans (sub_eq_zero.2 h3.symm)
  obtain ⟨x', hx''⟩ := (ex_sub hT' _).1 hP
  refine ⟨al Λ U.ι i B, DerivedArrowOver.ofD x', ?_⟩
  rw [← al_pullCl_eq_puL_al (φ ∣_ U) hp θ' hun B, ← al_jc_comp_eq_puL, ← map_add]
  congr 1
  rw [SH.mk0_comp, ← hx'']
  abel

end CohomologyClassDecomposition

open CohomologyClassDecomposition in
set_option maxHeartbeats 1000000 in
theorem doublePoint_inertia_trivial_of_punctured (ht : QuadricTotalSpaceVanishing) (hpt : QuadricVertexSinglePoint) (har : QuadricAutPreservesPunctured) {Λ : Type} [CommRing Λ] {l k : ℕ} [Coef Λ l k]
    {O K : Type} [CommRing O] [Field K] [Algebra O K] [Trait O K] (h2 : IsUnit ((2 * l : ℕ) : O)) {π : O}
    (h0 : π ≠ 0) (h1 : ¬ IsUnit π) {m : ℕ} (hm : 1 ≤ m) (θ : O ≃+* O) (hθ : θ π = π)
    (hfix : ∀ αU : (puncturedQuadricFamily O m π).toScheme ⟶ (puncturedQuadricFamily O m π).toScheme,
      αU ≫ (puncturedQuadricFamily O m π).ι = (puncturedQuadricFamily O m π).ι ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
      ∀ b : EtaleHypercohomology (done Λ (puncturedQuadricFamily O m π).toScheme) ((2 * m - 1 : ℕ) : ℤ),
        ∃ d : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) ((2 * m - 1 : ℕ) : ℤ), puL Λ αU _ b - b = puL Λ (puncturedQuadricFamily O m π).ι _ d)
    {W : SmallScheme₂} [IsQuasiCompactSeparated W] (φ : W ⟶ Sp (affineQuadricFamilyRing O m π)) [Etale φ] (w : W)
    (hw : φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {w}) (αW : W ⟶ W)
    (hαW : αW ≫ φ = φ ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ))) (W' : W.Opens) (hW' : (W' : Set W) = {w}ᶜ)
    (αW' : W'.toScheme ⟶ W'.toScheme) (hαW' : αW' ≫ W'.ι = W'.ι ≫ αW)
    (a : EtaleHypercohomology (done Λ W'.toScheme) ((2 * m - 1 : ℕ) : ℤ)) :
    ∃ b : EtaleHypercohomology (done Λ W) ((2 * m - 1 : ℕ) : ℤ),
      puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) a - a = puL Λ W'.ι ((2 * m - 1 : ℕ) : ℤ) b := by
  obtain ⟨x, hx, hk⟩ := hpt O K π h0 h1 m hm
  have hWU : W' = φ ⁻¹ᵁ (puncturedQuadricFamily O m π) := by
    apply TopologicalSpace.Opens.ext
    change (W' : Set W) = φ.base ⁻¹' (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))
    rw [hW', ← hw, Set.preimage_compl, compl_compl]
  subst hWU
  have hp := isPullback_morphismRestrict φ (puncturedQuadricFamily O m π)
  have hx' : (puncturedQuadricFamily O m π : Set (Sp (affineQuadricFamilyRing O m π)))ᶜ = {x} := by rw [← Scheme.Opens.range_ι]; exact hx
  have hw' : φ.base ⁻¹' {x} = {w} := by rw [← hx']; exact hw
  have e1 : ((2 * m - 1 : ℕ) : ℤ) + 1 = 2 * (m : ℤ) := by omega
  have hz : Subsingleton (EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) (((2 * m - 1 : ℕ) : ℤ) + 1)) := by
    rw [e1]; exact ht Λ l k O K h2 π h0 h1 m hm
  obtain ⟨bU, cW, ha⟩ := decomp φ hx hw' hk _ hz a
  obtain ⟨αU, hαU⟩ : ∃ αU : (puncturedQuadricFamily O m π).toScheme ⟶ (puncturedQuadricFamily O m π).toScheme,
      αU ≫ (puncturedQuadricFamily O m π).ι = (puncturedQuadricFamily O m π).ι ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) :=
    ⟨_, IsOpenImmersion.lift_fac _ _ (har O π m θ hθ)⟩
  obtain ⟨d, hd⟩ := hfix αU hαU bU
  have hcomm : αW' ≫ (φ ∣_ puncturedQuadricFamily O m π) = (φ ∣_ puncturedQuadricFamily O m π) ≫ αU := by
    rw [← cancel_mono (puncturedQuadricFamily O m π).ι]
    calc (αW' ≫ φ ∣_ puncturedQuadricFamily O m π) ≫ (puncturedQuadricFamily O m π).ι = αW' ≫ ((φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι ≫ φ) := by
          rw [Category.assoc, hp.w]
      _ = (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι ≫ (αW ≫ φ) := by rw [← Category.assoc, hαW', Category.assoc]
      _ = (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι ≫ (φ ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ))) := by rw [hαW]
      _ = ((φ ∣_ puncturedQuadricFamily O m π) ≫ (puncturedQuadricFamily O m π).ι) ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) := by
          rw [hp.w, Category.assoc]
      _ = (φ ∣_ puncturedQuadricFamily O m π ≫ αU) ≫ (puncturedQuadricFamily O m π).ι := by rw [Category.assoc, Category.assoc, hαU]
  have E1 : ∀ z, puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) (puL Λ (φ ∣_ puncturedQuadricFamily O m π) _ z) =
      puL Λ (φ ∣_ puncturedQuadricFamily O m π) _ (puL Λ αU _ z) := fun z => by rw [← puL_comp, hcomm, puL_comp]
  have E2 : ∀ z, puL Λ αW' ((2 * m - 1 : ℕ) : ℤ) (puL Λ (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι _ z) =
      puL Λ (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι _ (puL Λ αW _ z) := fun z => by rw [← puL_comp, hαW', puL_comp]
  have E3 : ∀ z, puL Λ (φ ∣_ puncturedQuadricFamily O m π) ((2 * m - 1 : ℕ) : ℤ) (puL Λ (puncturedQuadricFamily O m π).ι _ z) =
      puL Λ (φ ⁻¹ᵁ puncturedQuadricFamily O m π).ι _ (puL Λ φ _ z) := fun z => by rw [← puL_comp, hp.w, puL_comp]
  have hd' : puL Λ αU _ bU = bU + puL Λ (puncturedQuadricFamily O m π).ι _ d := by rw [← hd]; abel
  refine ⟨puL Λ φ _ d + puL Λ αW _ cW - cW, ?_⟩
  rw [ha, map_add, E1, E2, hd', map_add, E3, map_sub, map_add]
  abel

theorem doublePointInertiaTrivial_of_parts (ht : QuadricTotalSpaceVanishing) (hpt : QuadricVertexSinglePoint) (har : QuadricAutPreservesPunctured) (hu : PuncturedQuadricAutTrivial) : DoublePointInertiaTrivial :=
  fun Λ _ l k _ O K _ _ _ _ h2 π h0 h1 m hm θ hθ hres W _ φ _ w hw αW hαW W' hW' αW' hαW' a =>
    doublePoint_inertia_trivial_of_punctured (K := K) ht hpt har h2 h0 h1 hm θ hθ (hu Λ l k O K h2 π h0 h1 m hm θ hθ hres) φ w hw αW hαW W' hW' αW' hαW' a

end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

abbrev hyperbolicQuadricRing (R : Type) [CommRing R] (m : ℕ) : Type :=
  MvPolynomial (Fin m ⊕ Fin m) R ⧸ Ideal.span {∑ j : Fin m, MvPolynomial.X (Sum.inl j) * MvPolynomial.X (Sum.inr j) -
    (1 : MvPolynomial (Fin m ⊕ Fin m) R)}

def qBase (O K : Type) [CommRing O] [Field K] [Algebra O K] (m : ℕ) (π : O) :
    affineQuadricFamilyRing O m π →+* affineQuadricFamilyRing K m (algebraMap O K π) :=
  Ideal.quotientMap _ (MvPolynomial.map (algebraMap O K)) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
    have e : MvPolynomial.map (algebraMap O K) (∑ i, (MvPolynomial.X i : MvPolynomial (Fin (2 * m)) O) ^ 2 -
        MvPolynomial.C π) = ∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C (algebraMap O K π) := by
      simp [map_sub, map_sum, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]
    rw [e]
    exact Ideal.subset_span rfl)

def CohomologyAlgClosedExtInvariance : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (F K : Type) [Field F] [IsAlgClosed F] [Field K]
  [IsAlgClosed K] [Algebra F K], (l : F) ≠ 0 → ∀ (X X' : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp F) [Smooth f] (f' : X' ⟶ Sp K)
  (g : X' ⟶ X), IsPullback g f' f (specMapOfRingHom₂ (algebraMap F K)) → ∀ i : ℤ, Function.Bijective (puL Λ g i)

def HyperbolicQuadricSmooth : Prop := ∀ (F : Type) [Field F] (m : ℕ), Smooth (specMapOfRingHom₂ (algebraMap F (hyperbolicQuadricRing F m)))

def QuadricBaseChangeHyperbolic : Prop := ∀ (F K : Type) [Field F] [IsAlgClosed F] [Field K] [Algebra F K], (2 : F) ≠ 0 → ∀ c : K, c ≠ 0 →
  ∀ m : ℕ, 1 ≤ m → ∃ φ : hyperbolicQuadricRing F m →+* affineQuadricFamilyRing K m c,
    IsPullback (specMapOfRingHom₂ φ) (specMapOfRingHom₂ (algebraMap K (affineQuadricFamilyRing K m c))) (specMapOfRingHom₂ (algebraMap F (hyperbolicQuadricRing F m))) (specMapOfRingHom₂ (algebraMap F K)) ∧
    ∀ (θ : K ≃+* K) (hθ : θ c = c), (∀ a : F, θ (algebraMap F K a) = algebraMap F K a) → (qAut m c θ hθ).comp φ = φ

def ExistsAlgClosedAlgebraicSubfield : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K], ∃ F : IntermediateField ℚ K, IsAlgClosed F ∧
  ∀ a : F, ∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval (a : K) p = 0

def InertiaFixesAlgebraicNumbers : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K]
  [CharZero (IsLocalRing.ResidueField O)], CharZero K ∧ ∀ θ : O ≃+* O,
  (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) → ∀ θK : K ≃+* K,
  (∀ z : O, θK (algebraMap O K z) = algebraMap O K (θ z)) →
  ∀ a : K, (∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval a p = 0) → θK a = a

def PuncturedQuadricGenericFibreMap : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (π : O) (m : ℕ), 1 ≤ m →
  algebraMap O K π ≠ 0 → ∃ g : Sp (affineQuadricFamilyRing K m (algebraMap O K π)) ⟶ (puncturedQuadricFamily O m π).toScheme,
    IsPullback g (specMapOfRingHom₂ (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)))) ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) (specMapOfRingHom₂ (algebraMap O K)) ∧
    g ≫ (puncturedQuadricFamily O m π).ι = specMapOfRingHom₂ (qBase O K m π)

def QuadricCoefficientMapEquivariant : Prop := ∀ (O K : Type) [CommRing O] [Field K] [Algebra O K] (π : O) (m : ℕ) (θ : O ≃+* O) (hθ : θ π = π)
  (θK : K ≃+* K) (hK : ∀ z : O, θK (algebraMap O K z) = algebraMap O K (θ z)) (hc : θK (algebraMap O K π) = algebraMap O K π),
  (qAut m (algebraMap O K π) θK hc).comp (qBase O K m π) = (qBase O K m π).comp (qAut m π θ hθ)

def PuncturedQuadricInertiaTrivialCharZero : Prop := ∀ (Λ : Type) [CommRing Λ] (l k : ℕ) [Coef Λ l k] (O K : Type) [CommRing O] [Field K]
  [Algebra O K] [Trait O K] [CharZero (IsLocalRing.ResidueField O)], IsUnit ((2 * l : ℕ) : O) → ∀ π : O, π ≠ 0 →
  ¬ IsUnit π → ∀ m : ℕ, 1 ≤ m → ∀ (θ : O ≃+* O) (hθ : θ π = π),
  (∀ z, IsLocalRing.residue O (θ z) = IsLocalRing.residue O z) →
  ∀ (αU : (puncturedQuadricFamily O m π).toScheme ⟶ (puncturedQuadricFamily O m π).toScheme),
    αU ≫ (puncturedQuadricFamily O m π).ι = (puncturedQuadricFamily O m π).ι ≫ Spec.map (CommRingCat.ofHom (qAut m π θ hθ)) →
  ∀ b : EtaleHypercohomology (done Λ (puncturedQuadricFamily O m π).toScheme) ((2 * m - 1 : ℕ) : ℤ),
    ∃ d : EtaleHypercohomology (done Λ (Sp (affineQuadricFamilyRing O m π))) ((2 * m - 1 : ℕ) : ℤ), puL Λ αU _ b - b = puL Λ (puncturedQuadricFamily O m π).ι _ d

theorem doublePointInertiaCharZeroAt_of_parts (ht : QuadricTotalSpaceVanishing) (hpt : QuadricVertexSinglePoint) (har : QuadricAutPreservesPunctured) (hu : PuncturedQuadricInertiaTrivialCharZero) (l : ℕ) : DoublePointInertiaCharZeroAt l :=
  fun Λ _ k _ O K _ _ _ _ _ h2 π h0 h1 m hm θ hθ hres W _ φ _ w hw αW hαW W' hW' αW' hαW' a =>
    doublePoint_inertia_trivial_of_punctured (K := K) ht hpt har h2 h0 h1 hm θ hθ (hu Λ l k O K h2 π h0 h1 m hm θ hθ hres) φ w hw αW hαW W' hW' αW' hαW' a

theorem doublePointInertiaCharZeroOdd_of_parts (ht : QuadricTotalSpaceVanishing) (hpt : QuadricVertexSinglePoint) (har : QuadricAutPreservesPunctured) (hu : PuncturedQuadricInertiaTrivialCharZero) : DoublePointInertiaCharZeroOdd :=
  fun l _ => doublePointInertiaCharZeroAt_of_parts ht hpt har hu l

end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

theorem puncturedQuadricAutTrivialCharZero_of_parts (hfx : CohomologyAlgClosedExtInvariance) (hsm : HyperbolicQuadricSmooth) (hhy : QuadricBaseChangeHyperbolic) (hfa : ExistsAlgClosedAlgebraicSubfield) (hth : InertiaFixesAlgebraicNumbers) (hg2 : PuncturedQuadricGenericFibreMap)
    (hbq : QuadricCoefficientMapEquivariant) : PuncturedQuadricInertiaTrivialCharZero := by
  intro Λ _ l k _ O K _ _ _ hO _ h2 π h0 h1 m hm θ hθ hres αU hαU b
  have hK := hO.cl
  have hdom := hO.dom
  have hfr := hO.fr
  obtain ⟨hchar, hfix⟩ := hth O K
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2
  have h2O : IsUnit (2 : O) := isUnit_of_mul_isUnit_left h2
  have hlO : IsUnit (l : O) := isUnit_of_mul_isUnit_right h2
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hc : algebraMap O K π ≠ 0 := fun h => h0 (hinj (by rw [h, map_zero]))
  have hlK : (l : K) ≠ 0 := by
    have := hlO.map (algebraMap O K); rw [map_natCast] at this; exact this.ne_zero
  have h2K : (2 : K) ≠ 0 := by
    have := h2O.map (algebraMap O K); rw [map_ofNat] at this; exact this.ne_zero
  let θK : K ≃+* K := IsFractionRing.ringEquivOfRingEquiv θ
  have hθK : ∀ z : O, θK (algebraMap O K z) = algebraMap O K (θ z) :=
    fun z => IsFractionRing.ringEquivOfRingEquiv_algebraMap θ z
  have hcK : θK (algebraMap O K π) = algebraMap O K π := by rw [hθK, hθ]
  obtain ⟨g, sq, hg⟩ := hg2 O K π m hm hc
  obtain ⟨hsmU, hqsU⟩ := puncturedQuadricSmooth_holds O π m hm h2O
  have hb := smoothTraitGenericRestriction_holds Λ l k O K hlO (puncturedQuadricFamily O m π).toScheme _ ((puncturedQuadricFamily O m π).ι ≫ qStructMap O m π) _ g sq ((2 * m - 1 : ℕ) : ℤ)
  have hcomm : specMapOfRingHom₂ (qAut m (algebraMap O K π) θK hcK) ≫ g = g ≫ αU := by
    rw [← cancel_mono (puncturedQuadricFamily O m π).ι, Category.assoc, hg, Category.assoc, hαU, ← Category.assoc, hg]
    show Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      hbq O K π m θ hθ θK hθK hcK]
  haveI : CharZero K := hchar
  obtain ⟨F, hFc, hIsLocallyTrivialOverAlgebra⟩ := hfa K
  haveI := hFc
  have hFfix : ∀ a : F, θK (algebraMap F K a) = algebraMap F K a := fun a => hfix θ hres θK hθK _ (hIsLocallyTrivialOverAlgebra a)
  have h2F : (2 : F) ≠ 0 := fun h => h2K (by rw [← map_ofNat (algebraMap F K) 2, h, map_zero])
  have hlF : (l : F) ≠ 0 := fun h => hlK (by rw [← map_natCast (algebraMap F K) l, h, map_zero])
  obtain ⟨φ, sqφ, hφ⟩ := hhy F K h2F (algebraMap O K π) hc m hm
  haveI := hsm F m
  haveI : IsQuasiCompactSeparated (Sp (hyperbolicQuadricRing F m)) := IsQuasiCompactSeparated.of_isAffine
  have hbφ := hfx Λ l k F K hlF (Sp (hyperbolicQuadricRing F m)) (Sp (affineQuadricFamilyRing K m (algebraMap O K π))) (specMapOfRingHom₂ (algebraMap F (hyperbolicQuadricRing F m)))
    (specMapOfRingHom₂ (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π)))) (specMapOfRingHom₂ φ) sqφ ((2 * m - 1 : ℕ) : ℤ)
  have hαφ : specMapOfRingHom₂ (qAut m (algebraMap O K π) θK hcK) ≫ specMapOfRingHom₂ φ = specMapOfRingHom₂ φ := by
    show Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hφ θK hcK hFfix]
  have htriv : ∀ x, puL Λ (specMapOfRingHom₂ (qAut m (algebraMap O K π) θK hcK)) ((2 * m - 1 : ℕ) : ℤ) x = x := by
    intro x
    obtain ⟨y, rfl⟩ := hbφ.2 x
    rw [← puL_comp, hαφ]
  have he : puL Λ g _ (puL Λ αU ((2 * m - 1 : ℕ) : ℤ) b) = puL Λ g _ b := by
    rw [← puL_comp, ← hcomm, puL_comp, htriv]
  refine ⟨0, ?_⟩
  rw [hb.1 he, sub_self, map_zero]

end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace QuadricVertexPoint

abbrev polyClass (O : Type) [CommRing O] (m : ℕ) (π : O) : MvPolynomial (Fin (2 * m)) O →+* affineQuadricFamilyRing O m π :=
  Ideal.Quotient.mk _

def baseMap (O : Type) [CommRing O] (m : ℕ) (π : O) : O →+* affineQuadricFamilyRing O m π :=
  (polyClass O m π).comp MvPolynomial.C

theorem sum_squares (O : Type) [CommRing O] (m : ℕ) (π : O) :
    ∑ i, (polyClass O m π (MvPolynomial.X i)) ^ 2 = baseMap O m π π := by
  have h : polyClass O m π (∑ i, (MvPolynomial.X i) ^ 2 - MvPolynomial.C π) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
  rw [map_sub, sub_eq_zero, map_sum] at h
  simpa [baseMap] using h

def reduction (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (π : O) (hπ : ¬ IsUnit π) :
    affineQuadricFamilyRing O m π →+* IsLocalRing.ResidueField O :=
  Ideal.Quotient.lift _ ((IsLocalRing.residue O).comp MvPolynomial.constantCoeff) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have h0 : IsLocalRing.residue O π = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hπ)
    simp [map_sum, h0])

theorem reduction_class (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (π : O) (hπ : ¬ IsUnit π)
    (f : MvPolynomial (Fin (2 * m)) O) :
    reduction O m π hπ (polyClass O m π f) = IsLocalRing.residue O (MvPolynomial.constantCoeff f) :=
  Ideal.Quotient.lift_mk _ _ _

theorem reduction_surjective (O : Type) [CommRing O] [IsLocalRing O] (m : ℕ) (π : O) (hπ : ¬ IsUnit π) :
    Function.Surjective (reduction O m π hπ) := by
  intro z
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨polyClass O m π (MvPolynomial.C c), by rw [reduction_class, MvPolynomial.constantCoeff_C]⟩

theorem class_sub_mem (O : Type) [CommRing O] (m : ℕ) (π : O) (P : Ideal (affineQuadricFamilyRing O m π))
    (hP : ∀ i, polyClass O m π (MvPolynomial.X i) ∈ P) (f : MvPolynomial (Fin (2 * m)) O) :
    polyClass O m π f - baseMap O m π (MvPolynomial.constantCoeff f) ∈ P := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [baseMap]
  | add p q hp hq =>
    have h := P.add_mem hp hq
    rw [map_add, map_add, map_add]
    convert h using 1
    ring
  | mul_X p i _ =>
    have h := P.mul_mem_left (polyClass O m π p) (hP i)
    simpa using h

theorem notMem_range_iff (O : Type) [CommRing O] (m : ℕ) (π : O) (P : Sp (affineQuadricFamilyRing O m π)) :
    P ∉ Set.range (puncturedQuadricFamily O m π).ι ↔ ∀ i, polyClass O m π (MvPolynomial.X i) ∈ P.asIdeal := by
  have key : ∀ i, P ∈ (Sp (affineQuadricFamilyRing O m π)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (affineQuadricFamilyRing O m π))).inv
      (Ideal.Quotient.mk _ (MvPolynomial.X i))) ↔ polyClass O m π (MvPolynomial.X i) ∉ P.asIdeal := by
    intro i
    rw [basicOpen_eq_of_affine]
    exact PrimeSpectrum.mem_basicOpen _ _
  rw [Scheme.Opens.range_ι]
  change P ∉ ((puncturedQuadricFamily O m π : (Sp (affineQuadricFamilyRing O m π)).Opens) : Set _) ↔ _
  rw [SetLike.mem_coe, puncturedQuadricFamily, TopologicalSpace.Opens.mem_iSup]
  simp only [key]
  push Not
  rfl

theorem sepClosed_at {A : Type} [CommRing A] (x : Sp A) [x.asIdeal.IsMaximal] {k : Type} [Field k] [IsAlgClosed k]
    (e : (A ⧸ x.asIdeal) ≃+* k) : IsSepClosed ((Sp A).residueField x) := by
  have e1 : (A ⧸ x.asIdeal) ≃+* x.asIdeal.ResidueField :=
    RingEquiv.ofBijective (algebraMap _ _) (Ideal.bijective_algebraMap_quotient_residueField x.asIdeal)
  have e2 : ((Sp A).residueField x) ≃+* x.asIdeal.ResidueField :=
    (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).commRingCatIsoToRingEquiv
  have : IsAlgClosed ((Sp A).residueField x) :=
    IsAlgClosed.of_ringEquiv k _ (e.symm.trans (e1.trans e2.symm))
  infer_instance

end QuadricVertexPoint

open QuadricVertexPoint in
theorem quadricVertexSinglePoint_holds : QuadricVertexSinglePoint := by
  intro O K _ _ _ _ π h0 h1 m _
  have hT : Trait O K := inferInstance
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hT.cl'
  have hs := reduction_surjective O m π h1
  have hmax : (RingHom.ker (reduction O m π h1)).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  let x : Sp (affineQuadricFamilyRing O m π) := (⟨RingHom.ker (reduction O m π h1), hmax.isPrime⟩ : PrimeSpectrum (affineQuadricFamilyRing O m π))
  have : x.asIdeal.IsMaximal := hmax
  refine ⟨x, ?_, sepClosed_at x (RingHom.quotientKerEquivOfSurjective hs)⟩
  ext P
  rw [Set.mem_compl_iff, notMem_range_iff, Set.mem_singleton_iff]
  constructor
  · intro hP
    have : P.asIdeal.IsPrime := P.isPrime
    have hpi : π ∈ P.asIdeal.comap (baseMap O m π) := by
      rw [Ideal.mem_comap, ← sum_squares]
      exact Ideal.sum_mem _ fun i _ => Ideal.pow_mem_of_mem _ (hP i) 2 two_pos
    have hc : P.asIdeal.comap (baseMap O m π) = IsLocalRing.maximalIdeal O := by
      rcases hT.two _ (inferInstance : (P.asIdeal.comap (baseMap O m π)).IsPrime) with h | h
      · rw [h] at hpi
        exact absurd ((Submodule.mem_bot _).1 hpi) h0
      · exact h
    have hle : RingHom.ker (reduction O m π h1) ≤ P.asIdeal := by
      intro a ha
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h2 : IsLocalRing.residue O (MvPolynomial.constantCoeff f) = 0 := by
        rw [← reduction_class]
        exact ha
      have h3 : MvPolynomial.constantCoeff f ∈ P.asIdeal.comap (baseMap O m π) := by
        rw [hc]
        exact (IsLocalRing.residue_eq_zero_iff _).1 h2
      have h4 := P.asIdeal.add_mem (class_sub_mem O m π _ hP f) (Ideal.mem_comap.1 h3)
      simpa using h4
    apply PrimeSpectrum.ext
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle).symm
  · rintro rfl i
    change _ ∈ RingHom.ker (reduction O m π h1)
    rw [RingHom.mem_ker, reduction_class, MvPolynomial.constantCoeff_X, map_zero]

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

namespace QuadricAutomorphismRange

abbrev coordinate (O : Type) [CommRing O] (m : ℕ) (π : O) (i : Fin (2 * m)) : affineQuadricFamilyRing O m π :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem mem_puncturedQuadric_iff_coordinate_notMem {O : Type} [CommRing O] {m : ℕ} {π : O} (x : Sp (affineQuadricFamilyRing O m π)) :
    x ∈ puncturedQuadricFamily O m π ↔ ∃ i, coordinate O m π i ∉ x.asIdeal := by
  unfold puncturedQuadricFamily
  rw [TopologicalSpace.Opens.mem_iSup]
  refine exists_congr fun i => ?_
  rw [basicOpen_eq_of_affine]
  exact PrimeSpectrum.mem_basicOpen (R := affineQuadricFamilyRing O m π) _ _

theorem qAut_coordinate {O : Type} [CommRing O] (m : ℕ) (π : O) (θ : O ≃+* O) (hθ : θ π = π) (i : Fin (2 * m)) :
    qAut m π θ hθ (coordinate O m π i) = coordinate O m π i := by
  unfold qAut coordinate
  rw [Ideal.quotientMap_mk, MvPolynomial.map_X]

end QuadricAutomorphismRange

open QuadricAutomorphismRange in
theorem quadricAutPreservesPunctured_holds : QuadricAutPreservesPunctured := by
  intro O _ π m θ hθ
  rintro _ ⟨z, rfl⟩
  rw [Scheme.Opens.range_ι]
  have hz : (puncturedQuadricFamily O m π).ι z ∈ puncturedQuadricFamily O m π := by
    have := Set.mem_range_self (f := (puncturedQuadricFamily O m π).ι) z
    rwa [Scheme.Opens.range_ι] at this
  obtain ⟨i, hi⟩ := (mem_puncturedQuadric_iff_coordinate_notMem _).1 hz
  rw [Scheme.Hom.comp_apply]
  refine (mem_puncturedQuadric_iff_coordinate_notMem _).2 ⟨i, fun h => hi ?_⟩
  have h' : qAut m π θ hθ (coordinate O m π i) ∈ ((puncturedQuadricFamily O m π).ι z).asIdeal := h
  rwa [qAut_coordinate] at h'

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace FieldExtensionInvariance
variable {Λ : Type} [CommRing Λ]

def residueEquiv (F : Type) [Field F] : F ≃+* IsLocalRing.ResidueField F :=
  RingEquiv.ofBijective (IsLocalRing.residue F)
    ⟨(IsLocalRing.residue F).injective, IsLocalRing.residue_surjective⟩

theorem algClosedResidue (F : Type) [Field F] [IsAlgClosed F] : IsAlgClosed (IsLocalRing.ResidueField F) :=
  IsAlgClosed.of_ringEquiv F _ (residueEquiv F)

theorem pointAcyc {F Ω : Type} [Field F] [IsSepClosed F] [Field Ω] [IsSepClosed Ω] (x : Sp Ω ⟶ Sp F) :
    AcycMap Λ x := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective x
  have e : a = CommRingCat.ofHom ((a.hom.comp (residueEquiv F).symm.toRingHom).comp (IsLocalRing.residue F)) := by
    ext t
    have : (residueEquiv F).symm (IsLocalRing.residue F t) = t := (residueEquiv F).symm_apply_apply t
    simp [this]
  rw [e]
  exact acycMap_sh F _

theorem unitPush {F K : Type} [Field F] [IsAlgClosed F] [Field K] [IsAlgClosed K] (j : Sp K ⟶ Sp F) :
    (DerivedArrowOver.u j : DerivedArrowOver j 0 (done Λ _) _).IsPush := by
  have := algClosedResidue F
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push j (done Λ (Sp K)) 0
  have bL : Bdd L := ⟨0, hL⟩
  obtain ⟨ψ, hψ⟩ := (hφ 0 0 (add_zero 0) (done Λ (Sp F))).2 (DerivedArrowOver.u j)
  dsimp only at hψ
  have ha : ψ.Acyc := DerivedArrowOver.Acyc.of_comp_left _ _ (by rw [hψ]; exact acyc_u_of_isAlgClosed j) hφ.acyc
  have hψc : ψ.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small ψ fun x _ => ?_
    have hx : AcycMap Λ x.x := pointAcyc x.x
    have hx' : AcycMap Λ (x.x ≫ 𝟙 _) := by rwa [Category.comp_id]
    obtain ⟨θ, hθ⟩ := ((DerivedArrowOver.cst_isCartesianOfDegree (f := x.x ≫ 𝟙 _) (ModuleCat.of Λ Λ)).bij (𝟙 _) (x.x ≫ 𝟙 _)
      (Category.id_comp _) 0 0 (add_zero 0) _).2 ((DerivedArrowOver.cartesianArrow x.x L).comp ψ (x.x ≫ 𝟙 _) 0)
    dsimp only at hθ
    have h1 : θ.Acyc := DerivedArrowOver.Acyc.of_comp_right _ _ (by rw [hθ]; exact (hx L bL).comp ha _ _)
      (hx'.acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _))
    rw [← hθ]
    exact ((DerivedArrowOver.isCartesianOfDegree_iff_acyc θ).2 h1).comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
  rw [← hψ]
  exact hφ.comp ((DerivedArrowOver.isPush_iff_isCartesianOfDegree ψ).2 hψc) _ _

end FieldExtensionInvariance

theorem cohomologyAlgClosedExtInvariance_holds : CohomologyAlgClosedExtInvariance := by
  intro Λ _ l k _ F K _ _ _ _ _ hl X X' _ f _ f' g sq i
  have hi : Inv l (Sp F) := by
    have := (IsUnit.mk0 _ hl).map (Scheme.ΓSpecIso (.of F)).inv.hom
    rwa [map_natCast] at this
  have hp : (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ X') _).IsPush := by
    refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap F K)) f (DerivedArrowOver.u g) (DerivedArrowOver.u _) (DerivedArrowOver.u f') (DerivedArrowOver.u f)
      ⟨sq.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) (FieldExtensionInvariance.unitPush _)
    rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]
  exact hp.acyc i i (zero_add _)

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open MvPolynomial
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace HyperbolicQuadricCharts

variable (R : Type) [CommRing R] (m : ℕ)

abbrev hypCoord (t : Fin m ⊕ Fin m) : hyperbolicQuadricRing R m := Ideal.Quotient.mk _ (MvPolynomial.X t)

theorem hyp_rel : ∑ j : Fin m, hypCoord R m (Sum.inl j) * hypCoord R m (Sum.inr j) = 1 := by
  have h : Ideal.Quotient.mk (Ideal.span {∑ j : Fin m, (X (Sum.inl j) : MvPolynomial (Fin m ⊕ Fin m) R) * X (Sum.inr j) -
      (1 : MvPolynomial (Fin m ⊕ Fin m) R)}) (∑ j : Fin m, X (Sum.inl j) * X (Sum.inr j) - 1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  rw [map_sub, sub_eq_zero, map_sum, map_one] at h
  simpa only [map_mul] using h

variable {R m}

def hypLift {T : Type} [CommRing T] (b : R →+* T) (U W : Fin m → T) (h : ∑ j, U j * W j = 1) : hyperbolicQuadricRing R m →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom b (Sum.elim U W)) (by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp [h])

section
variable {T : Type} [CommRing T] (b : R →+* T) (U W : Fin m → T) (h : ∑ j, U j * W j = 1)

theorem hypLift_algebraMap (x : R) : hypLift b U W h (algebraMap R _ x) = b x := by
  have e : algebraMap R (hyperbolicQuadricRing R m) x = Ideal.Quotient.mk _ (MvPolynomial.C x) := rfl
  rw [e]
  simp [hypLift]

theorem hypLift_left (j : Fin m) : hypLift b U W h (hypCoord R m (Sum.inl j)) = U j := by
  simp [hypLift, hypCoord]

theorem hypLift_right (j : Fin m) : hypLift b U W h (hypCoord R m (Sum.inr j)) = W j := by
  simp [hypLift, hypCoord]
end

theorem hypHom_ext {T : Type} [CommRing T] (f g : hyperbolicQuadricRing R m →+* T)
    (h1 : ∀ x, f (algebraMap R _ x) = g (algebraMap R _ x))
    (h2 : ∀ t, f (hypCoord R m t) = g (hypCoord R m t)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun x => h1 x) (fun t => h2 t))

def hypPoint {B : Type} [CommRing B] [Algebra R B] (c : Fin m ⊕ Fin m → B)
    (hc : ∑ j, c (Sum.inl j) * c (Sum.inr j) = 1) : hyperbolicQuadricRing R m →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ (aeval c) (by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp only [map_mul, map_sub, map_sum, aeval_X, map_one, hc, sub_self, mul_zero])

theorem hypPoint_coord {B : Type} [CommRing B] [Algebra R B] (c : Fin m ⊕ Fin m → B)
    (hc : ∑ j, c (Sum.inl j) * c (Sum.inr j) = 1) (t : Fin m ⊕ Fin m) :
    hypPoint (R := R) c hc (hypCoord R m t) = c t :=
  (Ideal.Quotient.lift_mk _ _ _).trans (aeval_X c t)

theorem hypAlg_ext {B : Type} [CommRing B] [Algebra R B] (f g : hyperbolicQuadricRing R m →ₐ[R] B)
    (h : ∀ t, f (hypCoord R m t) = g (hypCoord R m t)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro t
  exact h t

theorem correct_sum {B : Type} [CommRing B] (c : Fin m ⊕ Fin m → B) (t : Fin m ⊕ Fin m) (e : B) :
    ∑ j, (c (Sum.inl j) + if Sum.inl j = t.swap then e else 0) *
      (c (Sum.inr j) + if Sum.inr j = t.swap then e else 0) = ∑ j, c (Sum.inl j) * c (Sum.inr j) + c t * e := by
  rcases t with j₀ | j₀
  · simp only [Sum.swap_inl, reduceCtorEq, if_false, add_zero, Sum.inr.injEq, mul_add, Finset.sum_add_distrib,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · simp only [Sum.swap_inr, reduceCtorEq, if_false, add_zero, Sum.inl.injEq, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [mul_comm e]

theorem formallySmooth_away (t : Fin m ⊕ Fin m) :
    Algebra.FormallySmooth R (Localization.Away (hypCoord R m t)) := by
  set L := Localization.Away (hypCoord R m t)
  refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ I hI φ => ?_
  let φ₀ : hyperbolicQuadricRing R m →ₐ[R] B ⧸ I := φ.comp (IsScalarTower.toAlgHom R (hyperbolicQuadricRing R m) L)
  have hsurj := Ideal.Quotient.mk_surjective (I := I)
  choose c hc using fun j => hsurj (φ₀ (hypCoord R m j))
  have hyu : IsUnit (φ₀ (hypCoord R m t)) := by
    have : IsUnit (algebraMap (hyperbolicQuadricRing R m) L (hypCoord R m t)) := IsLocalization.Away.algebraMap_isUnit _
    exact this.map φ
  have hcu : IsUnit (c t) := PuncturedQuadricCharts.unit_lift I hI _ (by rw [hc]; exact hyu)
  obtain ⟨v, hv⟩ := hcu.exists_right_inv
  set G : B := ∑ j, c (Sum.inl j) * c (Sum.inr j) - 1 with hG
  have hGI : G ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hG]
    have := congrArg φ₀ (hyp_rel R m)
    simp only [map_sum, map_mul, map_one] at this
    simp only [map_sub, map_sum, map_mul, map_one, hc]
    rw [this, sub_self]
  set e : B := -(G * v) with he
  have heI : e ∈ I := by
    rw [he]
    exact I.neg_mem (I.mul_mem_right _ hGI)
  let c' : Fin m ⊕ Fin m → B := fun s => c s + if s = t.swap then e else 0
  have hmk : ∀ s, Ideal.Quotient.mk I (c' s) = φ₀ (hypCoord R m s) := by
    intro s
    have : Ideal.Quotient.mk I (if s = t.swap then e else 0) = 0 := by
      split_ifs
      · exact Ideal.Quotient.eq_zero_iff_mem.mpr heI
      · simp
    simp only [c', map_add, this, add_zero, hc]
  have hrel : ∑ j, c' (Sum.inl j) * c' (Sum.inr j) = 1 := by
    simp only [c']
    rw [correct_sum, he]
    linear_combination (-G) * hv + hG.symm
  let ψ₁ : hyperbolicQuadricRing R m →ₐ[R] B := hypPoint c' hrel
  have hkey : (Ideal.Quotient.mkₐ R I).comp ψ₁ = φ₀ := by
    apply hypAlg_ext
    intro s
    simp only [AlgHom.comp_apply, ψ₁, hypPoint_coord, Ideal.Quotient.mkₐ_eq_mk, hmk]
  have hun : IsUnit (ψ₁ (hypCoord R m t)) := by
    refine PuncturedQuadricCharts.unit_lift I hI _ ?_
    have := congrArg (fun f => f (hypCoord R m t)) hkey
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [this]
    exact hyu
  have hun' : ∀ y : Submonoid.powers (hypCoord R m t), IsUnit (ψ₁ y) := by
    rintro ⟨_, n, rfl⟩
    simpa using hun.pow n
  let ψ : L →ₐ[R] B := IsLocalization.liftAlgHom (M := Submonoid.powers (hypCoord R m t)) hun'
  refine ⟨ψ, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (hypCoord R m t))
  refine RingHom.ext fun x => ?_
  have hψ : ψ (algebraMap (hyperbolicQuadricRing R m) L x) = ψ₁ x := IsLocalization.lift_eq _ _
  change Ideal.Quotient.mk I (ψ (algebraMap (hyperbolicQuadricRing R m) L x)) = φ (algebraMap (hyperbolicQuadricRing R m) L x)
  rw [hψ]
  exact AlgHom.congr_fun hkey x

theorem finPres_away (t : Fin m ⊕ Fin m) :
    Algebra.FinitePresentation R (Localization.Away (hypCoord R m t)) := by
  have : Algebra.FinitePresentation R (hyperbolicQuadricRing R m) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton _)
  have : Algebra.FinitePresentation (hyperbolicQuadricRing R m) (Localization.Away (hypCoord R m t)) :=
    IsLocalization.Away.finitePresentation (hypCoord R m t)
  exact Algebra.FinitePresentation.trans R (hyperbolicQuadricRing R m) _

end HyperbolicQuadricCharts
end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

theorem existsAlgClosedAlgebraicSubfield_holds : ExistsAlgClosedAlgebraicSubfield := by
  intro K _ _ _
  refine ⟨algebraicClosure ℚ K, ?_, ?_⟩
  · exact (algebraicClosure.isAlgClosure ℚ K).isAlgClosed
  · intro a
    have h : IsAlgebraic ℚ (a : K) := (mem_algebraicClosure_iff.mp a.2)
    obtain ⟨p, hp, hp0⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr h
    exact ⟨p, hp, hp0⟩

namespace ResidueCharZeroAlgebraicElements

variable {O : Type} [CommRing O] (K : Type) [Field K] [Algebra O K] [Trait O K]
include K

theorem charZeroRing [CharZero (IsLocalRing.ResidueField O)] : CharZero O :=
  (IsLocalRing.residue O).charZero

theorem intUnit [CharZero (IsLocalRing.ResidueField O)] (n : ℤ) (hn : n ≠ 0) : IsUnit (n : O) := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_intCast]
  exact Int.cast_ne_zero.mpr hn

theorem algInRange [CharZero (IsLocalRing.ResidueField O)] (a : K) (h : IsAlgebraic ℤ a) : ∃ z : O, algebraMap O K z = a := by
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  have : IsIntegrallyClosed O := Trait.icl (O := O) (K := K)
  obtain ⟨y, hy, hi⟩ := h.exists_integral_multiple
  have hi' : IsIntegral O (y • a) := hi.tower_top
  obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
  obtain ⟨u, hu⟩ := intUnit (O := O) K y hy
  refine ⟨(↑u⁻¹ : O) * w, ?_⟩
  have e : algebraMap O K (u : O) = (y : K) := by rw [hu, map_intCast]
  have e' : algebraMap O K (↑u⁻¹ : O) * (y : K) = 1 := by
    rw [← e, ← map_mul, Units.inv_mul, map_one]
  rw [map_mul, hw, zsmul_eq_mul, ← mul_assoc, e', one_mul]

end ResidueCharZeroAlgebraicElements

theorem inertiaFixesAlgebraicNumbers_holds : InertiaFixesAlgebraicNumbers := by
  intro O K _ _ _ _ _
  have : IsDomain O := Trait.dom (O := O) (K := K)
  have : IsFractionRing O K := Trait.fr
  have : CharZero O := ResidueCharZeroAlgebraicElements.charZeroRing K
  have inj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hK0 : CharZero K := charZero_of_injective_algebraMap inj
  refine ⟨hK0, ?_⟩
  intro θ hres θK hK a ⟨p, hp, hp0⟩
  have ha : IsAlgebraic ℤ a := ⟨p, hp, hp0⟩
  obtain ⟨z, rfl⟩ := ResidueCharZeroAlgebraicElements.algInRange (O := O) K a ha
  have hb : IsAlgebraic ℤ (θK (algebraMap O K z)) := by
    refine ⟨p, hp, ?_⟩
    have e := Polynomial.aeval_algHom_apply ((θK : K →+* K).toIntAlgHom) (algebraMap O K z) p
    rw [hp0, map_zero] at e
    exact e
  by_contra hne
  have hd : algebraMap O K (θ z - z) ≠ 0 := by
    rw [map_sub, ← hK]
    exact sub_ne_zero.mpr hne
  have halg : IsAlgebraic ℚ (algebraMap O K (θ z - z)) := by
    rw [map_sub, ← hK]
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mp (hb.sub ha)
  have hinv : IsAlgebraic ℤ (algebraMap O K (θ z - z))⁻¹ :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr halg.inv
  obtain ⟨v, hv⟩ := ResidueCharZeroAlgebraicElements.algInRange (O := O) K _ hinv
  have hu : IsUnit (θ z - z) := by
    refine IsUnit.of_mul_eq_one v (inj ?_)
    rw [map_mul, hv, mul_inv_cancel₀ hd, map_one]
  have hr := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hu
  exact hr (by rw [map_sub, hres, sub_self])

theorem quadricCoefficientMapEquivariant_holds : QuadricCoefficientMapEquivariant := by
  intro O K _ _ _ π m θ hθ θK hK hc
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro z
    simp [qAut, qBase, Ideal.quotientMap_mk, MvPolynomial.map_C, hK]
  · intro i
    simp [qAut, qBase, Ideal.quotientMap_mk, MvPolynomial.map_X]

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace QuadricGenericFibreMap

open QuadricGenericFibrePushout

theorem baseMap_eq_qBase (O K : Type) [CommRing O] [Field K] [Algebra O K] (π : O) (m : ℕ) :
    baseMap O K π m = qBase O K m π := by
  refine Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun x => ?_) (fun i => ?_))
  · simp [baseMap, qBase]
  · simp [baseMap, qBase]

end QuadricGenericFibreMap

open QuadricGenericFibrePushout QuadricGenericFibreMap in
theorem puncturedQuadricGenericFibreMap_holds : PuncturedQuadricGenericFibreMap := by
  intro O K _ _ _ π m _ hc
  have P := isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_square O K π m)
  let g := IsOpenImmersion.lift (puncturedQuadricFamily O m π).ι (specMapOfRingHom₂ (baseMap O K π m)) (range_subset hc)
  have hg : g ≫ (puncturedQuadricFamily O m π).ι = specMapOfRingHom₂ (baseMap O K π m) := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g, ?_, by rw [hg, baseMap_eq_qBase]⟩
  have w : g ≫ (puncturedQuadricFamily O m π).ι ≫ qStructMap O m π = specMapOfRingHom₂ (algebraMap K (affineQuadricFamilyRing K m (algebraMap O K π))) ≫ specMapOfRingHom₂ (algebraMap O K) := by
    rw [← Category.assoc, hg]
    exact P.w
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk w
    (fun s => P.lift (s.fst ≫ (puncturedQuadricFamily O m π).ι) s.snd (by simpa using s.condition)) (fun s => ?_) (fun s => ?_)
    (fun s t h1 h2 => ?_)⟩⟩
  · rw [← cancel_mono (puncturedQuadricFamily O m π).ι, Category.assoc, hg]
    exact P.lift_fst _ _ _
  · exact P.lift_snd _ _ _
  · refine P.hom_ext ?_ ?_
    · rw [P.lift_fst, ← h1, Category.assoc, hg]
    · rw [P.lift_snd, ← h2]

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace HyperbolicQuadricIndices
open HyperbolicQuadricCharts QuadricGenericFibrePushout

abbrev pIndex {m : ℕ} (j : Fin m) : Fin (2 * m) := finProdFinEquiv ((0 : Fin 2), j)
abbrev qIndex {m : ℕ} (j : Fin m) : Fin (2 * m) := finProdFinEquiv ((1 : Fin 2), j)

theorem sum_pairs {m : ℕ} {T : Type} [AddCommMonoid T] (f : Fin (2 * m) → T) :
    ∑ i, f i = ∑ j : Fin m, (f (pIndex j) + f (qIndex j)) := by
  rw [← Equiv.sum_comp finProdFinEquiv f, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem index_cases {m : ℕ} (i : Fin (2 * m)) : (∃ j : Fin m, i = pIndex j) ∨ ∃ j : Fin m, i = qIndex j := by
  obtain ⟨⟨a, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases a
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

def pairFun {m : ℕ} {T : Type} (P Q : Fin m → T) (i : Fin (2 * m)) : T :=
  ![P (finProdFinEquiv.symm i).2, Q (finProdFinEquiv.symm i).2] (finProdFinEquiv.symm i).1

theorem pairFun_p {m : ℕ} {T : Type} (P Q : Fin m → T) (j : Fin m) : pairFun P Q (pIndex j) = P j := by
  simp [pairFun, pIndex]

theorem pairFun_q {m : ℕ} {T : Type} (P Q : Fin m → T) (j : Fin m) : pairFun P Q (qIndex j) = Q j := by
  simp [pairFun, qIndex]

theorem hyp_ident {T : Type} [CommRing T] {H G J C D : T} (U W : T) (hH : 2 * H = 1) (hG : 2 * J * G = 1)
    (hJ : J * J = -1) (hC : C * D = 1) :
    (H * (U + C * W)) ^ 2 + (G * (U - C * W)) ^ 2 = C * (U * W) ∧
    H * (U + C * W) + J * (G * (U - C * W)) = U ∧
    D * (H * (U + C * W) - J * (G * (U - C * W))) = W := by
  have hJG : J * G = H := by linear_combination (-(J * G)) * hH + H * hG
  have hHG : H ^ 2 + G ^ 2 = 0 := by linear_combination (-(H + J * G)) * hJG + G ^ 2 * hJ
  have h4 : 4 * H ^ 2 = 1 := by linear_combination (2 * H + 1) * hH
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((U - C * W) ^ 2) * hHG + (C * U * W) * h4
  · linear_combination (U - C * W) * hJG + U * hH
  · linear_combination (-(D * (U - C * W))) * hJG + (2 * H * W) * hC + W * hH

theorem hyp_ident' {T : Type} [CommRing T] {H G J C D : T} (Y Z : T) (hH : 2 * H = 1) (hG : 2 * J * G = 1)
    (hC : C * D = 1) :
    H * ((Y + J * Z) + C * (D * (Y - J * Z))) = Y ∧ G * ((Y + J * Z) - C * (D * (Y - J * Z))) = Z := by
  refine ⟨?_, ?_⟩
  · linear_combination (H * (Y - J * Z)) * hC + Y * hH
  · linear_combination (-(G * (Y - J * Z))) * hC + Z * hG

variable {K : Type} [Field K] {m : ℕ} {c : K}

def quadLift {T : Type} [CommRing T] (b : K →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c) : affineQuadricFamilyRing K m c →+* T :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom b y) (kills_span _ _ (by simp [h]))

theorem quadLift_coord {T : Type} [CommRing T] (b : K →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c)
    (i : Fin (2 * m)) : quadLift b y h (coord K m c i) = y i := by
  simp [quadLift, coord]

theorem quadLift_algebraMap {T : Type} [CommRing T] (b : K →+* T) (y : Fin (2 * m) → T) (h : ∑ i, y i ^ 2 = b c)
    (k : K) : quadLift b y h (algebraMap K _ k) = b k := by
  have e : algebraMap K (affineQuadricFamilyRing K m c) k = Ideal.Quotient.mk _ (MvPolynomial.C k) := rfl
  rw [e]
  simp [quadLift]

theorem quadHom_ext {T : Type} [CommRing T] (f g : affineQuadricFamilyRing K m c →+* T)
    (h1 : ∀ k, f (algebraMap K _ k) = g (algebraMap K _ k))
    (h2 : ∀ i, f (coord K m c i) = g (coord K m c i)) : f = g :=
  Ideal.Quotient.ringHom_ext (MvPolynomial.ringHom_ext (fun k => h1 k) (fun i => h2 i))

theorem qAut_algebraMap (θ : K ≃+* K) (hθ : θ c = c) (k : K) :
    qAut m c θ hθ (algebraMap K _ k) = algebraMap K _ (θ k) := by
  have e : ∀ k : K, algebraMap K (affineQuadricFamilyRing K m c) k = Ideal.Quotient.mk _ (MvPolynomial.C k) := fun _ => rfl
  rw [e, e]
  simp [qAut]

theorem qAut_coord (θ : K ≃+* K) (hθ : θ c = c) (i : Fin (2 * m)) :
    qAut m c θ hθ (coord K m c i) = coord K m c i := by
  simp [qAut, coord]

variable (c) in
def uImage (i : K) (j : Fin m) : affineQuadricFamilyRing K m c :=
  coord K m c (pIndex j) + algebraMap K _ i * coord K m c (qIndex j)

variable (c) in
def wImage (i : K) (j : Fin m) : affineQuadricFamilyRing K m c :=
  algebraMap K _ c⁻¹ * (coord K m c (pIndex j) - algebraMap K _ i * coord K m c (qIndex j))

theorem image_rel {i : K} (hi : i * i = -1) (hc : c ≠ 0) :
    ∑ j : Fin m, uImage c i j * wImage c i j = 1 := by
  have hJ : algebraMap K (affineQuadricFamilyRing K m c) i * algebraMap K (affineQuadricFamilyRing K m c) i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have hC : algebraMap K (affineQuadricFamilyRing K m c) c⁻¹ * algebraMap K (affineQuadricFamilyRing K m c) c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have r := coord_rel K m c
  rw [sum_pairs (fun i => coord K m c i ^ 2)] at r
  calc ∑ j : Fin m, uImage c i j * wImage c i j
      = ∑ j : Fin m, algebraMap K (affineQuadricFamilyRing K m c) c⁻¹ * (coord K m c (pIndex j) ^ 2 + coord K m c (qIndex j) ^ 2) :=
        Finset.sum_congr rfl fun j _ => by
          simp only [uImage, wImage]
          linear_combination (-(algebraMap K (affineQuadricFamilyRing K m c) c⁻¹ * coord K m c (qIndex j) ^ 2)) * hJ
    _ = 1 := by rw [← Finset.mul_sum, r, hC]

variable {F : Type} [Field F] [Algebra F K]

def phiHyp (i : K) (hi : i * i = -1) (hc : c ≠ 0) : hyperbolicQuadricRing F m →+* affineQuadricFamilyRing K m c :=
  hypLift ((algebraMap K (affineQuadricFamilyRing K m c)).comp (algebraMap F K)) (uImage c i) (wImage c i) (image_rel hi hc)

section
variable (i : K) (hi : i * i = -1) (hc : c ≠ 0)

theorem phiHyp_algebraMap (x : F) : phiHyp i hi hc (algebraMap F (hyperbolicQuadricRing F m) x) =
    algebraMap K (affineQuadricFamilyRing K m c) (algebraMap F K x) := hypLift_algebraMap _ _ _ _ x

theorem phiHyp_left (j : Fin m) : phiHyp (F := F) i hi hc (hypCoord F m (Sum.inl j)) = uImage c i j :=
  hypLift_left _ _ _ _ j

theorem phiHyp_right (j : Fin m) : phiHyp (F := F) i hi hc (hypCoord F m (Sum.inr j)) = wImage c i j :=
  hypLift_right _ _ _ _ j

theorem phiHyp_invariant (θ : K ≃+* K) (hθ : θ c = c) (hF : ∀ a : F, θ (algebraMap F K a) = algebraMap F K a)
    (hiθ : θ i = i) : (qAut m c θ hθ).comp (phiHyp (F := F) i hi hc) = phiHyp i hi hc := by
  refine hypHom_ext _ _ (fun x => ?_) (fun t => ?_)
  · simp only [RingHom.comp_apply, phiHyp_algebraMap, qAut_algebraMap, hF]
  · rcases t with j | j
    · simp only [RingHom.comp_apply, phiHyp_left, uImage, map_add, map_mul, qAut_algebraMap, qAut_coord, hiθ]
    · simp only [RingHom.comp_apply, phiHyp_right, wImage, map_sub, map_mul, qAut_algebraMap, qAut_coord, hiθ,
        map_inv₀, hθ]

set_option linter.unusedSectionVars false

variable (h2 : (2 : K) ≠ 0)
include h2 hi hc

section
variable {T : Type} [CommRing T] (a : hyperbolicQuadricRing F m →+* T) (b : K →+* T)

theorem const_two : 2 * b 2⁻¹ = 1 := by
  rw [← map_ofNat b 2, ← map_mul, mul_inv_cancel₀ h2, map_one]

theorem two_mul_map_mul_map_two_mul_inv : 2 * b i * b (2 * i)⁻¹ = 1 := by
  have hi0 : i ≠ 0 := by
    rintro rfl
    have : (1 : K) = 0 := by linear_combination hi
    exact one_ne_zero this
  rw [← map_ofNat b 2, ← map_mul, ← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hi0), map_one]

theorem const_sq : b i * b i = -1 := by
  rw [← map_mul, hi, map_neg, map_one]

theorem const_inv : b c * b c⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel₀ hc, map_one]
end
end

end HyperbolicQuadricIndices
end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q
namespace HyperbolicQuadricPushout
open HyperbolicQuadricCharts HyperbolicQuadricIndices QuadricGenericFibrePushout PuncturedQuadricSmoothness

attribute [local instance] smooth_local

theorem hyp_smooth (F : Type) [Field F] (m : ℕ) : Smooth (specMapOfRingHom₂ (algebraMap F (hyperbolicQuadricRing F m))) := by
  let D : Fin m ⊕ Fin m → (Sp (hyperbolicQuadricRing F m)).Opens := fun t =>
    (Sp (hyperbolicQuadricRing F m)).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of (hyperbolicQuadricRing F m))).inv (hypCoord F m t))
  have hU : iSup D = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    by_contra hx
    let p : PrimeSpectrum (hyperbolicQuadricRing F m) := x
    have hall : ∀ t, hypCoord F m t ∈ p.asIdeal := by
      intro t
      by_contra ht
      apply hx
      refine TopologicalSpace.Opens.mem_iSup.2 ⟨t, ?_⟩
      change x ∈ (Sp (hyperbolicQuadricRing F m)).basicOpen _
      rw [basicOpen_eq_of_affine (R := CommRingCat.of (hyperbolicQuadricRing F m))]
      exact (PrimeSpectrum.mem_basicOpen _ _).2 ht
    have h1 : (1 : hyperbolicQuadricRing F m) ∈ p.asIdeal := by
      rw [← hyp_rel F m]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (hall _)
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) _ hU fun t => ?_
  refine basic_smooth F (hyperbolicQuadricRing F m) (hypCoord F m t) ⟨formallySmooth_away t, finPres_away t⟩ _ ?_
  exact Scheme.Opens.range_ι _

set_option linter.unusedSectionVars false

section
variable {F K : Type} [Field F] [Field K] [Algebra F K] {m : ℕ} {c : K} {T : Type} [CommRing T]

def halfFirst (a : hyperbolicQuadricRing F m →+* T) (b : K →+* T) (c : K) (j : Fin m) : T :=
  b 2⁻¹ * (a (hypCoord F m (Sum.inl j)) + b c * a (hypCoord F m (Sum.inr j)))

def halfSecond (a : hyperbolicQuadricRing F m →+* T) (b : K →+* T) (c i : K) (j : Fin m) : T :=
  b (2 * i)⁻¹ * (a (hypCoord F m (Sum.inl j)) - b c * a (hypCoord F m (Sum.inr j)))

variable {i : K} (hi : i * i = -1) (hc : c ≠ 0) (h2 : (2 : K) ≠ 0) (a : hyperbolicQuadricRing F m →+* T) (b : K →+* T)
include hi hc h2

theorem desc_rel : ∑ k, pairFun (halfFirst a b c) (halfSecond a b c i) k ^ 2 = b c := by
  rw [sum_pairs (fun k => pairFun (halfFirst a b c) (halfSecond a b c i) k ^ 2)]
  simp only [pairFun_p, pairFun_q]
  have r := congrArg a (hyp_rel F m)
  simp only [map_sum, map_mul, map_one] at r
  calc _ = ∑ j : Fin m, b c * (a (hypCoord F m (Sum.inl j)) * a (hypCoord F m (Sum.inr j))) :=
        Finset.sum_congr rfl fun j _ => (hyp_ident _ _ (const_two i hi hc h2 b) (two_mul_map_mul_map_two_mul_inv i hi hc h2 b)
          (const_sq i hi hc h2 b) (const_inv i hi hc h2 b)).1
    _ = b c := by rw [← Finset.mul_sum, r, mul_one]

def descHyp : affineQuadricFamilyRing K m c →+* T :=
  quadLift b (pairFun (halfFirst a b c) (halfSecond a b c i)) (desc_rel hi hc h2 a b)

theorem descHyp_algebraMap (k : K) : descHyp hi hc h2 a b (algebraMap K _ k) = b k :=
  quadLift_algebraMap _ _ _ k

theorem descHyp_first (j : Fin m) : descHyp hi hc h2 a b (coord K m c (pIndex j)) = halfFirst a b c j :=
  (quadLift_coord _ _ _ _).trans (pairFun_p _ _ j)

theorem descHyp_second (j : Fin m) : descHyp hi hc h2 a b (coord K m c (qIndex j)) = halfSecond a b c i j :=
  (quadLift_coord _ _ _ _).trans (pairFun_q _ _ j)

theorem descHyp_comp (h : ∀ x : F, a (algebraMap F _ x) = b (algebraMap F K x)) :
    (descHyp hi hc h2 a b).comp (phiHyp i hi hc) = a := by
  have I := fun U W => hyp_ident (T := T) U W (const_two i hi hc h2 b) (two_mul_map_mul_map_two_mul_inv i hi hc h2 b)
    (const_sq i hi hc h2 b) (const_inv i hi hc h2 b)
  refine hypHom_ext _ _ (fun x => ?_) (fun t => ?_)
  · rw [RingHom.comp_apply, phiHyp_algebraMap, descHyp_algebraMap, h]
  · rcases t with j | j
    · rw [RingHom.comp_apply, phiHyp_left, uImage, map_add, map_mul, descHyp_first, descHyp_second,
        descHyp_algebraMap]
      exact (I _ _).2.1
    · rw [RingHom.comp_apply, phiHyp_right, wImage, map_mul, map_sub, map_mul, descHyp_first, descHyp_second,
        descHyp_algebraMap, descHyp_algebraMap]
      exact (I _ _).2.2

theorem descHyp_unique (t : affineQuadricFamilyRing K m c →+* T) (h1 : t.comp (phiHyp i hi hc) = a)
    (h3 : t.comp (algebraMap K _) = b) : t = descHyp hi hc h2 a b := by
  have tb : ∀ k, t (algebraMap K _ k) = b k := fun k => congrArg (fun f : K →+* T => f k) h3
  have hu : ∀ j, a (hypCoord F m (Sum.inl j)) = t (coord K m c (pIndex j)) + b i * t (coord K m c (qIndex j)) := by
    intro j
    rw [← h1, RingHom.comp_apply, phiHyp_left, uImage, map_add, map_mul, tb]
  have hw : ∀ j, a (hypCoord F m (Sum.inr j)) =
      b c⁻¹ * (t (coord K m c (pIndex j)) - b i * t (coord K m c (qIndex j))) := by
    intro j
    rw [← h1, RingHom.comp_apply, phiHyp_right, wImage, map_mul, map_sub, map_mul, tb, tb]
  have I := fun Y Z => hyp_ident' (T := T) Y Z (const_two i hi hc h2 b) (two_mul_map_mul_map_two_mul_inv i hi hc h2 b)
    (const_inv i hi hc h2 b)
  refine quadHom_ext _ _ (fun k => ?_) (fun k => ?_)
  · rw [tb, descHyp_algebraMap]
  · rcases index_cases k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [descHyp_first, halfFirst, hu, hw]
      exact (I _ _).1.symm
    · rw [descHyp_second, halfSecond, hu, hw]
      exact (I _ _).2.symm
end

theorem pushout_hyp {F K : Type} [Field F] [Field K] [Algebra F K] {m : ℕ} {c i : K} (hi : i * i = -1) (hc : c ≠ 0)
    (h2 : (2 : K) ≠ 0) : IsPushout (CommRingCat.ofHom (algebraMap F (hyperbolicQuadricRing F m)))
      (CommRingCat.ofHom (algebraMap F K)) (CommRingCat.ofHom (phiHyp i hi hc))
      (CommRingCat.ofHom (algebraMap K (affineQuadricFamilyRing K m c))) := by
  have w : CommRingCat.ofHom (algebraMap F (hyperbolicQuadricRing F m)) ≫ CommRingCat.ofHom (phiHyp i hi hc) =
      CommRingCat.ofHom (algebraMap F K) ≫ CommRingCat.ofHom (algebraMap K (affineQuadricFamilyRing K m c)) := by
    ext x
    exact phiHyp_algebraMap i hi hc x
  have hs : ∀ (s : PushoutCocone (CommRingCat.ofHom (algebraMap F (hyperbolicQuadricRing F m))) (CommRingCat.ofHom (algebraMap F K)))
      (x : F), s.inl.hom (algebraMap F _ x) = s.inr.hom (algebraMap F K x) :=
    fun s x => congrArg (fun f => f.hom x) s.condition
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w
    (fun s => CommRingCat.ofHom (descHyp hi hc h2 s.inl.hom s.inr.hom)) (fun s => ?_) (fun s => ?_)
    (fun s t h1 h3 => ?_)⟩⟩
  · exact CommRingCat.hom_ext (descHyp_comp hi hc h2 s.inl.hom s.inr.hom (hs s))
  · refine CommRingCat.hom_ext (RingHom.ext fun k => ?_)
    exact descHyp_algebraMap hi hc h2 s.inl.hom s.inr.hom k
  · refine CommRingCat.hom_ext ?_
    exact descHyp_unique hi hc h2 s.inl.hom s.inr.hom t.hom (congrArg CommRingCat.Hom.hom h1)
      (congrArg CommRingCat.Hom.hom h3)

end HyperbolicQuadricPushout

open HyperbolicQuadricPushout in
theorem hyperbolicQuadricSmooth_holds : HyperbolicQuadricSmooth := fun F _ m => hyp_smooth F m

open HyperbolicQuadricPushout HyperbolicQuadricIndices in
theorem quadricBaseChangeHyperbolic_holds : QuadricBaseChangeHyperbolic := by
  intro F K _ _ _ _ h2 c hc m _
  obtain ⟨ι, hι⟩ := IsAlgClosed.exists_eq_mul_self (-1 : F)
  have h2K : (2 : K) ≠ 0 := by
    intro h
    apply h2
    apply (algebraMap F K).injective
    rw [map_ofNat, map_zero]
    exact h
  have hi : algebraMap F K ι * algebraMap F K ι = -1 := by
    rw [← map_mul, ← hι, map_neg, map_one]
  refine ⟨phiHyp (algebraMap F K ι) hi hc, ?_, fun θ hθ hF => phiHyp_invariant _ hi hc θ hθ hF (hF ι)⟩
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (pushout_hyp hi hc h2K)

end DworkFamily.DworkPicardLefschetz.Q

end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

theorem doublePointLocalCohomology_of_totalVanishing (ht : QuadricTotalSpaceVanishing) : DoublePointLocalCohomology := doublePointLocalCohomology_of_quadric_inputs puncturedQuadricSmooth_holds puncturedQuadricGenericFibre_holds DworkFamily.DworkPicardLefschetz.QuadricOverTrait.affineQuadricMiddleCyclic_holds ht

theorem doublePointCohomologyAt_of_localCohomology (h : DoublePointLocalCohomology) (l : ℕ) : DoublePointCohomologyAt l :=
  fun Λ _ k _ O K _ _ _ _ h2 π h0 h1 m hm => h Λ l k O K h2 π h0 h1 m hm

theorem doublePointInertiaTrivialAt_of_forall (h : DoublePointInertiaTrivial) (l : ℕ) : DoublePointInertiaTrivialAt l :=
  fun Λ _ k _ O K _ _ _ _ h2 π h0 h1 m hm θ hθ hr W _ φ _ w hw αW hαW W' hW' αW' hαW' a =>
    h Λ l k O K h2 π h0 h1 m hm θ hθ hr W φ w hw αW hαW W' hW' αW' hαW' a

theorem doublePointCohomologyOdd_of_totalSpaceVanishing (ht : QuadricTotalSpaceVanishing) : DoublePointCohomologyOdd := fun l _ => doublePointCohomologyAt_of_localCohomology (doublePointLocalCohomology_of_totalVanishing ht) l

theorem doublePointInertiaTrivialOdd_of_parts (ht : QuadricTotalSpaceVanishing) (hpt : QuadricVertexSinglePoint) (har : QuadricAutPreservesPunctured) (hu : PuncturedQuadricAutTrivial) : DoublePointInertiaTrivialOdd :=
  fun l _ => doublePointInertiaTrivialAt_of_forall (doublePointInertiaTrivial_of_parts ht hpt har hu) l

end DworkFamily.DworkPicardLefschetz.Q
end
end
section

open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.Q

theorem puncturedQuadricInertiaTrivialCharZero_holds : PuncturedQuadricInertiaTrivialCharZero := puncturedQuadricAutTrivialCharZero_of_parts cohomologyAlgClosedExtInvariance_holds hyperbolicQuadricSmooth_holds quadricBaseChangeHyperbolic_holds existsAlgClosedAlgebraicSubfield_holds inertiaFixesAlgebraicNumbers_holds puncturedQuadricGenericFibreMap_holds quadricCoefficientMapEquivariant_holds

theorem doublePointInertiaCharZeroOdd_of_totalSpaceVanishing (ht : QuadricTotalSpaceVanishing) : DoublePointInertiaCharZeroOdd := doublePointInertiaCharZeroOdd_of_parts ht quadricVertexSinglePoint_holds quadricAutPreservesPunctured_holds puncturedQuadricInertiaTrivialCharZero_holds

theorem doublePointLocalCohomology_holds : DoublePointLocalCohomology := doublePointLocalCohomology_of_totalVanishing DworkFamily.DworkPicardLefschetz.QuadricOverTrait.quadricTotalVanishing_holds

theorem doublePointCohomologyOdd_holds : DoublePointCohomologyOdd := doublePointCohomologyOdd_of_totalSpaceVanishing DworkFamily.DworkPicardLefschetz.QuadricOverTrait.quadricTotalVanishing_holds

theorem doublePointInertiaCharZeroOdd_holds : DoublePointInertiaCharZeroOdd := doublePointInertiaCharZeroOdd_of_totalSpaceVanishing DworkFamily.DworkPicardLefschetz.QuadricOverTrait.quadricTotalVanishing_holds

end DworkFamily.DworkPicardLefschetz.Q

end
end
