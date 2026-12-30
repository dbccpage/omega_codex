import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.Devissage
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.ProjectiveObjects
import Gln.Functoriality.SmallRank.EtaleCohomology.Limits.AbelianGroupSystems
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.PointsOfSites
import Gln.Functoriality.SmallRank.EtaleCohomology.Foundations.EtaleSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.StrictHenselization.EtaleNeighbourhoods
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ]

theorem acyc_ofSh_x0 {A : Type} [CommRing A] [SH A] (F : Sh Λ (Sp A)) :
    (DerivedArrowOver.ofSh (𝟙 ((pb Λ (closedResiduePoint A)).obj F))).Acyc := by
  intro n k h
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hk : k < 0 := by omega
    exact ⟨fun a b _ => (sheaf_cohomology_neg_eq_zero F n hn a).trans (sheaf_cohomology_neg_eq_zero F n hn b).symm,
      fun y => ⟨0, (sheaf_cohomology_neg_eq_zero _ k hk _).trans (sheaf_cohomology_neg_eq_zero _ k hk y).symm⟩⟩
  · obtain rfl : k = 0 := by omega
    have hu : (etalePullbackPushAdj Λ (closedResiduePoint A)).homEquiv F ((pb Λ (closedResiduePoint A)).obj F) (𝟙 _) = (etalePullbackPushAdj Λ (closedResiduePoint A)).unit.app F := by
      simp [Adjunction.homEquiv_unit]
    refine bij_of_comm4s (h0Equiv ((pb Λ (closedResiduePoint A)).obj F)).bijective (h0Equiv F).bijective (bijective_globalSections_closedResiduePoint F)
      (fun c => ?_)
    rw [h0Equiv_act, hu]
  · have hk : 0 < k := by omega
    exact ⟨fun a b _ => (sheaf_cohomology_pos_eq_zero_strictlyHenselian F n hn a).trans (sheaf_cohomology_pos_eq_zero_strictlyHenselian F n hn b).symm,
      fun y => ⟨0, (sheaf_cohomology_pos_eq_zero_strictlyHenselian _ k hk _).trans (sheaf_cohomology_pos_eq_zero_strictlyHenselian _ k hk y).symm⟩⟩

theorem acycMap_x0 {A : Type} [CommRing A] [SH A] : AcycMap Λ (closedResiduePoint A) := by
  apply acycMap_of_sheaf
  intro F
  obtain ⟨α, hα⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree (closedResiduePoint A) ((singleTerm₂ Λ (Sp A)).obj F)).bij (𝟙 _) (closedResiduePoint A) (Category.id_comp _) 0 0
    (by omega) ((singleTerm₂ Λ _).obj ((pb Λ (closedResiduePoint A)).obj F))).2 (DerivedArrowOver.ofSh (𝟙 _))
  dsimp only at hα
  have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα]; exact (DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hαa : α.Acyc := ((DerivedArrowOver.isPush_iff_isCartesianOfDegree α).2 hαc).acyc
  exact DerivedArrowOver.Acyc.of_comp_left _ _ (by rw [hα]; exact acyc_ofSh_x0 F) hαa

theorem spm_comp_residue {A : Type} [CommRing A] [IsLocalRing A] {Ω : Type} [Field Ω]
    (r : IsLocalRing.ResidueField A →+* Ω) : specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) = specMapOfRingHom₂ r ≫ closedResiduePoint A := by
  simp [specMapOfRingHom₂, closedResiduePoint, CommRingCat.ofHom_comp, Spec.map_comp]

theorem acycMap_sh' (A : Type) [CommRing A] [SH A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (r : IsLocalRing.ResidueField A →+* Ω) : AcycMap Λ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) := by
  intro K hK
  have e := spm_comp_residue r
  have h1 : (DerivedArrowOver.tr K (specMapOfRingHom₂ r) (closedResiduePoint A) _ e.symm).Acyc := (DerivedArrowOver.isCartesianOfDegree_iff_acyc _).1 (DerivedArrowOver.tr_isCartesianOfDegree _ _ _ _ _)
  have h2 : (DerivedArrowOver.cartesianArrow (closedResiduePoint A) K).Acyc := acycMap_x0 K hK
  have := DerivedArrowOver.Acyc.comp h1 h2 (ef := specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) (d := 0) e.symm (by omega)
  rwa [DerivedArrowOver.tr_comp_cart_eq_cart] at this
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

variable (R Ω) in
def toA : R →+* A R Ω :=
  (ι (Classical.choice (IsFiltered.nonempty : Nonempty (PointedEtaleAlgebra R Ω)))).comp (algebraMap R _)

theorem ι_alg (a : PointedEtaleAlgebra R Ω) : (ι a).comp (algebraMap R a.Q) = toA R Ω := by
  refine RingHom.ext fun r => ?_
  simp only [toA, RingHom.comp_apply]
  let o := Classical.choice (IsFiltered.nonempty : Nonempty (PointedEtaleAlgebra R Ω))
  rw [← ι_map (IsFiltered.leftToMax a o), ← ι_map (IsFiltered.rightToMax a o), AlgHom.commutes, AlgHom.commutes]

theorem r0_toA : (r0 R Ω).comp (toA R Ω) = algebraMap R Ω := by
  refine RingHom.ext fun r => ?_
  simp only [toA, RingHom.comp_apply, r0_ι]
  exact AlgHom.commutes _ r

theorem alg_etale (a : PointedEtaleAlgebra R Ω) : Etale (specMapOfRingHom₂ (algebraMap R a.Q)) :=
  HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)


theorem spm_comp_spm₃ {P S T : Type} [CommRing P] [CommRing S] [CommRing T] (f : P →+* S) (g : S →+* T) :
    specMapOfRingHom₂ g ≫ specMapOfRingHom₂ f = specMapOfRingHom₂ (g.comp f) := by
  rw [specMapOfRingHom₂, specMapOfRingHom₂, specMapOfRingHom₂, ← Spec.map_comp]; rfl

variable {X : SmallScheme₂} (j : Sp R ⟶ X)

variable (Ω) in
def EtaleNeighbourhoodDiagram : (PointedEtaleAlgebra R Ω)ᵒᵖ ⥤ Over X where
  obj a := Over.mk (specMapOfRingHom₂ (algebraMap R a.unop.Q) ≫ j)
  map {a b} f := Over.homMk (specMapOfRingHom₂ f.unop.1.toRingHom) (by
    dsimp only [Over.mk_left, Over.mk_hom]
    rw [← Category.assoc, spm_comp_spm₃, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap])
  map_id a := by ext1; simp [specMapOfRingHom₂]
  map_comp f g := by ext1; simp [specMapOfRingHom₂]; rw [← Spec.map_comp]; rfl

variable (Ω) in
def FFπ : (Functor.const (PointedEtaleAlgebra R Ω)ᵒᵖ).obj (Over.mk (specMapOfRingHom₂ (toA R Ω) ≫ j)) ⟶ EtaleNeighbourhoodDiagram Ω j where
  app a := Over.homMk (specMapOfRingHom₂ (ι a.unop)) (by
    dsimp only [EtaleNeighbourhoodDiagram, Over.mk_left, Over.mk_hom]
    rw [← Category.assoc, spm_comp_spm₃, ι_alg]; rfl)
  naturality a b f := by
    ext1
    show 𝟙 _ ≫ specMapOfRingHom₂ (ι b.unop) = specMapOfRingHom₂ (ι a.unop) ≫ specMapOfRingHom₂ f.unop.1.toRingHom
    rw [Category.id_comp, spm_comp_spm₃]; congr 1; exact (RingHom.ext fun y => ι_map f.unop y).symm

theorem nonempty_isLimit_FF_cone : Nonempty (IsLimit (Cone.mk _ (FFπ Ω j))) := by
  have h0 : IsLimit (Scheme.Spec.mapCone (colimit.cocone (D R Ω)).op) :=
    isLimitOfPreserves Scheme.Spec (colimit.isColimit _).op
  let α : (D R Ω).op ⋙ Scheme.Spec ≅ EtaleNeighbourhoodDiagram Ω j ⋙ Over.forget X :=
    NatIso.ofComponents (fun a => Iso.refl _) (fun f => by
      simp only [Iso.refl_hom]; rfl)
  have h1 : IsLimit ((Over.forget X).mapCone (Cone.mk _ (FFπ Ω j))) :=
    (IsLimit.equivOfNatIsoOfIso α _ _ (Cone.ext (Iso.refl _) (fun a => by
      simp only [Iso.refl_hom, Category.id_comp]))) h0
  have : IsConnected (PointedEtaleAlgebra R Ω)ᵒᵖ := IsCofiltered.isConnected _
  exact ⟨isLimitOfReflects (Over.forget X) h1⟩

end SL
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem map_pt (a : PointedEtaleAlgebra R Ω) (p : a.Q[X]) : p.map a.pt.toRingHom = (p.map (ι a)).map (r0 R Ω) := by
  rw [Polynomial.map_map]; congr 1; exact RingHom.ext fun y => (r0_ι a y).symm

theorem map_lift {Q S : Type} [CommRing Q] [CommRing S] (G : Q →+* S) (f : S[X]) (hf : f.Monic)
    (y : Fin f.natDegree → Q) (hy : ∀ i, G (y i) = f.coeff i) :
    (X ^ f.natDegree + ∑ i : Fin f.natDegree, C (y i) * X ^ (i : ℕ)).map G = f := by
  conv_rhs => rw [hf.as_sum]
  simp [Polynomial.map_add, Polynomial.map_sum, hy, Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]

theorem monic_lift {Q : Type} [CommRing Q] (d : ℕ) (y : Fin d → Q) :
    (X ^ d + ∑ i : Fin d, C (y i) * X ^ (i : ℕ)).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

instance : HenselianLocalRing (A R Ω) where
  is_henselian f hf a₀ h₁ h₂ := by
    obtain ⟨a, y, hy⟩ := exists_rep_fam (fun i : Option (Fin f.natDegree) => i.elim a₀ (fun i => f.coeff i))
    have hmap := map_lift (ι a) f hf (fun i => y (some i)) (fun i => by simpa using hy (some i))
    have e1 : ((X ^ f.natDegree + ∑ i : Fin f.natDegree, C (y (some i)) * X ^ (i : ℕ)).map
        a.pt.toRingHom).eval (a.pt (y none)) = 0 := by
      rw [map_pt, hmap, ← r0_ι, hy none]
      exact (eval_map_hom (r0 R Ω) f a₀).trans ((mem_max_iff _).1 h₁)
    have e2 : ((X ^ f.natDegree + ∑ i : Fin f.natDegree, C (y (some i)) * X ^ (i : ℕ)).derivative.map
        a.pt.toRingHom).eval (a.pt (y none)) ≠ 0 := by
      rw [map_pt, ← Polynomial.derivative_map, hmap, ← r0_ι, hy none]
      exact (eval_map_hom (r0 R Ω) (derivative f) a₀).trans_ne (h₂.map (r0 R Ω)).ne_zero
    obtain ⟨z, hz, hzr⟩ := exists_root_lift a _ (monic_lift _ (fun i => y (some i))) _ e1 e2
    refine ⟨z, by rwa [hmap] at hz, ?_⟩
    rw [mem_max_iff, map_sub, hzr, ← r0_ι, hy none]; exact sub_self _

variable (R Ω) in
abbrev rr : IsLocalRing.ResidueField (A R Ω) →+* Ω := IsLocalRing.ResidueField.lift (r0 R Ω)

theorem rr_comp_residue : (rr R Ω).comp (IsLocalRing.residue (A R Ω)) = r0 R Ω :=
  IsLocalRing.ResidueField.lift_comp_residue _

instance [IsAlgClosed Ω] : SH (A R Ω) where
  sep := by
    apply IsSepClosed.of_exists_root
    intro p hp hirr hsep
    choose x hx using fun i : Fin p.natDegree => IsLocalRing.residue_surjective (p.coeff i)
    obtain ⟨a, y, hy⟩ := exists_rep_fam x
    have hmap := map_lift ((IsLocalRing.residue (A R Ω)).comp (ι a)) p hp y (fun i => by simp [hy, hx])
    have hpt' : ∀ q : a.Q[X], q.map a.pt.toRingHom =
        (q.map ((IsLocalRing.residue (A R Ω)).comp (ι a))).map (rr R Ω) := by
      intro q; rw [Polynomial.map_map]; congr 1
      refine RingHom.ext fun z => ?_
      rw [← RingHom.comp_assoc, rr_comp_residue]; exact (r0_ι a z).symm
    have hdeg : (p.map (rr R Ω)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root (p.map (rr R Ω)) hdeg
    have e1 : ((X ^ p.natDegree + ∑ i : Fin p.natDegree, C (y i) * X ^ (i : ℕ)).map
        a.pt.toRingHom).eval ω = 0 := by rw [hpt', hmap]; exact hω
    have e2 : ((X ^ p.natDegree + ∑ i : Fin p.natDegree, C (y i) * X ^ (i : ℕ)).derivative.map
        a.pt.toRingHom).eval ω ≠ 0 := by
      rw [hpt', ← Polynomial.derivative_map, hmap, Polynomial.eval_map]
      exact hsep.eval₂_derivative_ne_zero (rr R Ω) (by rw [← Polynomial.eval_map]; exact hω)
    obtain ⟨z, hz, -⟩ := exists_root_lift a _ (monic_lift _ y) ω e1 e2
    refine ⟨IsLocalRing.residue (A R Ω) z, ?_⟩
    rw [← hmap, ← Polynomial.map_map, eval_map_hom, hz, map_zero]
end SL
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω] {X : SmallScheme₂} (j : Sp R ⟶ X)

theorem isProEt_toA [X.IsSeparated] [IsOpenImmersion j] : IsProEt (specMapOfRingHom₂ (toA R Ω) ≫ j) := by
  have hj : IsAffineHom j := IsAffineHom.of_comp j (terminal.from X)
  refine ⟨(PointedEtaleAlgebra R Ω)ᵒᵖ, inferInstance, inferInstance, EtaleNeighbourhoodDiagram Ω j, FFπ Ω j, nonempty_isLimit_FF_cone j, fun a => ⟨?_, ?_⟩⟩
  · have := alg_etale a.unop; exact inferInstanceAs (Etale (specMapOfRingHom₂ _ ≫ j))
  · exact inferInstanceAs (IsAffineHom (specMapOfRingHom₂ _ ≫ j))

theorem point_eq (y : Sp Ω ⟶ Sp R) (hy : y = specMapOfRingHom₂ (algebraMap R Ω)) :
    specMapOfRingHom₂ ((rr R Ω).comp (IsLocalRing.residue (A R Ω))) ≫ (specMapOfRingHom₂ (toA R Ω) ≫ j) = y ≫ j := by
  rw [rr_comp_residue, ← Category.assoc, spm_comp_spm₃, r0_toA, hy]

theorem stalk_range (t : (Sp (A R Ω)).presheaf.stalk ((specMapOfRingHom₂ (r0 R Ω)) (IsLocalRing.closedPoint Ω))) :
    (Scheme.stalkClosedPointTo (specMapOfRingHom₂ (r0 R Ω))).hom t ∈ (r0 R Ω).range := by
  obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ t
  have hc : (specMapOfRingHom₂ (r0 R Ω)) (IsLocalRing.closedPoint Ω) = IsLocalRing.closedPoint (A R Ω) :=
    IsLocalRing.comap_closedPoint (r0 R Ω)
  have hU' : U = ⊤ := IsLocalRing.closed_point_mem_iff.1 (hc ▸ hU)
  subst hU'
  have := congrArg (fun g => g.hom s) (Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom (r0 R Ω)))
  exact ⟨_, this.symm⟩

theorem small_int (z : Sp Ω ⟶ X) (hz : specMapOfRingHom₂ (r0 R Ω) ≫ (specMapOfRingHom₂ (toA R Ω) ≫ j) = z)
    (h : IsIntegralHom (Spec.map (X.descResidueField (Scheme.stalkClosedPointTo z)))) : (rr R Ω).IsIntegral := by
  subst hz
  rw [IsIntegralHom.SpecMap_iff] at h
  have e := Scheme.descResidueField_stalkClosedPointTo_comp (f := specMapOfRingHom₂ (toA R Ω) ≫ j) (specMapOfRingHom₂ (r0 R Ω))
  erw [e, CommRingCat.hom_comp] at h
  have hk := RingHom.IsIntegral.tower_top _ _ h
  set k := (Scheme.descResidueField (Scheme.stalkClosedPointTo (specMapOfRingHom₂ (r0 R Ω)))).hom with hkdef
  have hr : ∀ w, k w ∈ (rr R Ω).range := by
    intro w
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective w
    have h1 := congrArg (fun g => g.hom t) (Scheme.residue_descResidueField (Scheme.stalkClosedPointTo (specMapOfRingHom₂ (r0 R Ω))))
    obtain ⟨u, hu⟩ := stalk_range t
    refine ⟨IsLocalRing.residue _ u, ?_⟩
    rw [← RingHom.comp_apply, rr_comp_residue, hu]
    exact h1.symm
  intro ω
  obtain ⟨p, hp, hpe⟩ := hk ω
  have hl : p.map k ∈ Polynomial.lifts (rr R Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; rw [Polynomial.coeff_map]; exact hr _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hp.map k)
  refine ⟨q, hqm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq, Polynomial.eval_map]; exact hpe

end SL
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {X : SmallScheme₂}

theorem exists_strLoc' [X.IsSeparated] (x : GPt X) : ∃ (A : Type) (_ : CommRing A) (_ : SH A) (s : Sp A ⟶ X)
    (r : IsLocalRing.ResidueField A →+* x.Ω), IsProEt s ∧ specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ s = x.x ∧
      (x.Small → r.IsIntegral) := by
  obtain ⟨R, j, hj, hx, -⟩ := Scheme.exists_affine_mem_range_and_range_subset (x := x.pt) (U := ⊤) (by trivial)
  have hsub : Set.range x.x ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    rwa [Subsingleton.elim p (IsLocalRing.closedPoint x.Ω)]
  let y := IsOpenImmersion.lift j x.x hsub
  have hy : y ≫ j = x.x := IsOpenImmersion.lift_fac _ _ _
  letI : Algebra R x.Ω := (Spec.preimage y).hom.toAlgebra
  have hy' : y = specMapOfRingHom₂ (algebraMap R x.Ω) := (Spec.map_preimage y).symm
  refine ⟨SL.A R x.Ω, inferInstance, inferInstance, specMapOfRingHom₂ (SL.toA R x.Ω) ≫ j, SL.rr R x.Ω, SL.isProEt_toA j,
    (SL.point_eq j y hy').trans hy, fun hS => SL.small_int j x.x ?_ hS⟩
  rw [← SL.rr_comp_residue]
  exact (SL.point_eq j y hy').trans hy
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}
theorem exists_strLoc [X.IsSeparated] (x : GPt X) : ∃ (A : Type) (_ : CommRing A) (_ : SH A) (s : Sp A ⟶ X)
    (r : IsLocalRing.ResidueField A →+* x.Ω), IsProEt s ∧ specMapOfRingHom₂ (r.comp (IsLocalRing.residue A)) ≫ s = x.x ∧
      (x.Small → r.IsIntegral) := exists_strLoc' x
theorem acycMap_sh (A : Type) [CommRing A] [SH A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (r : IsLocalRing.ResidueField A →+* Ω) : AcycMap Λ (specMapOfRingHom₂ (r.comp (IsLocalRing.residue A))) := acycMap_sh' A r
end EtaleCohomologyTheory
end
end
