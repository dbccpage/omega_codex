import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.FiniteSchemes
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem acycMap_spm_residue (O : Type) [CommRing O] [SH O] : AcycMap Λ (specMapOfRingHom₂ (IsLocalRing.residue O)) := by
  have := SH.sep (A := O)
  exact acycMap_sh O (RingHom.id _)

theorem locallyConstant_spec_isLocalRing_apply_eq {O : Type} [CommRing O] [IsLocalRing O] {M : Type} (F : LocallyConstant (Sp O) M) (p q : Sp O) :
    F p = F q := by
  have h : ∀ p : Sp O, F p = F (IsLocalRing.closedPoint O) := fun p => by
    have hs : p ⤳ IsLocalRing.closedPoint O := IsLocalRing.specializes_closedPoint p
    exact hs.mem_open (F.isLocallyConstant.isOpen_fiber (F (IsLocalRing.closedPoint O))) rfl
  rw [h p, h q]

theorem locallyConstant_comp_isLocalRing_apply_eq {O : Type} [CommRing O] [IsLocalRing O] {M : Type} (F : LocallyConstant X M) (y : Sp O ⟶ X)
    (p q : Sp O) : F (y p) = F (y q) := locallyConstant_spec_isLocalRing_apply_eq (F.comap ⟨y, y.continuous⟩) p q

theorem cohomology_zero_ext_of_isLocalRing {O : Type} [CommRing O] [IsLocalRing O] {a b : EtaleHypercohomology (done Λ (Sp O)) 0} (p : Sp O)
    (h : lcEquiv _ (ModuleCat.of Λ Λ) a p = lcEquiv _ (ModuleCat.of Λ Λ) b p) : a = b := by
  apply (lcEquiv (Sp O) (ModuleCat.of Λ Λ)).injective
  ext q
  rw [locallyConstant_spec_isLocalRing_apply_eq _ q p, h, locallyConstant_spec_isLocalRing_apply_eq _ q p]

theorem acyc_u_of_isAlgClosed {O K : Type} [CommRing O] [SH O] [IsAlgClosed (IsLocalRing.ResidueField O)] [Field K] [IsAlgClosed K]
    (j : Sp K ⟶ Sp O) : (DerivedArrowOver.u j : DerivedArrowOver j 0 (done Λ _) _).Acyc := by
  intro n k h
  obtain rfl : n = k := by omega
  rcases eq_or_ne n 0 with rfl | hn
  · let pt : Sp K := IsLocalRing.closedPoint K
    refine ⟨fun a b hab => cohomology_zero_ext_of_isLocalRing (j pt) ?_, fun c => ?_⟩
    · rw [← lcEquiv_act j, ← lcEquiv_act j]
      exact congrArg (fun y => lcEquiv (Sp K) (ModuleCat.of Λ Λ) y pt) hab
    · refine ⟨(lcEquiv _ (ModuleCat.of Λ Λ)).symm (LocallyConstant.const _ (lcEquiv _ (ModuleCat.of Λ Λ) c pt)),
        cohomology_zero_ext_of_isLocalRing pt ?_⟩
      dsimp only
      rw [lcEquiv_act j, LinearEquiv.apply_symm_apply]
      rfl
  · have h1 := wt_hhΩ_sub (Λ := Λ) (Ω := K) n hn
    have h2 := wt_hhΩ_sub (Λ := Λ) (Ω := IsLocalRing.ResidueField O) n hn
    have h3 := ((acycMap_spm_residue (Λ := Λ) O).acyc (DerivedArrowOver.cst_isCartesianOfDegree (ModuleCat.of Λ Λ)) (bounded_single₂ _) n n (zero_add n)).1
    have h4 : Subsingleton (EtaleHypercohomology (done Λ (Sp O)) n) := h3.subsingleton
    exact ⟨fun a b _ => h4.elim a b, fun c => ⟨0, h1.elim _ _⟩⟩

theorem isCartesianOfDegree_of_isPush_etale_mono {j : X ⟶ Y} [Etale j] [Mono j] {K : D Λ X} {L : D Λ Y} {φ : DerivedArrowOver j 0 K L} (hφ : φ.IsPush)
    (hK : Bdd K) : φ.IsCartesianOfDegree := by
  have sq : IsPullback (𝟙 X) (𝟙 X) j j := IsKernelPair.id_of_mono j
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.id K) (DerivedArrowOver.cartesianArrow j L) (DerivedArrowOver.id_isCartesianOfDegree _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := (DerivedArrowOver.isPush_iff_isCartesianOfDegree φ').1 (baseChangeAlong_etale j j φ' φ _ _ hb hK hφ)
  have h2 := h1.comp (DerivedArrowOver.cart_isCartesianOfDegree j L) hb.sq.w.symm (add_zero 0)
  rw [hb.w] at h2
  have key : ∀ (q : X ⟶ Y) (h : 𝟙 X ≫ j = q), ((DerivedArrowOver.id K).comp φ q 0 h).IsCartesianOfDegree → φ.IsCartesianOfDegree := by
    intro q h h3
    obtain rfl : j = q := (Category.id_comp j).symm.trans h
    rwa [DerivedArrowOver.id_comp] at h3
  exact key _ rfl h2

theorem trait_point_generic_or_special {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {Ω : Type} [Field Ω]
    (x : Sp Ω ⟶ Sp O) : (∃ x' : Sp Ω ⟶ Sp K, x' ≫ specMapOfRingHom₂ (algebraMap O K) = x) ∨
      ∃ r : IsLocalRing.ResidueField O →+* Ω, specMapOfRingHom₂ (r.comp (IsLocalRing.residue O)) = x := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective x
  have := hO.fr
  have := hO.dom
  rcases hO.two (RingHom.ker a.hom) (RingHom.ker_isPrime _) with h | h
  · left
    have hi : Function.Injective a.hom := (RingHom.injective_iff_ker_eq_bot _).2 h
    refine ⟨specMapOfRingHom₂ (IsFractionRing.lift hi), ?_⟩
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact IsFractionRing.lift_algebraMap hi t
  · right
    refine ⟨Ideal.Quotient.lift _ a.hom fun t ht => (RingHom.mem_ker).1 (h ▸ ht), ?_⟩
    congr 1

theorem isPush_u_spm_algebraMap_of_trait {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] :
    (DerivedArrowOver.u (specMapOfRingHom₂ (algebraMap O K)) : DerivedArrowOver _ 0 (done Λ _) _).IsPush := by
  have := hO.cl
  have := hO.cl'
  have := hO.op
  generalize hj : specMapOfRingHom₂ (algebraMap O K) = j at *
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push j (done Λ (Sp K)) 0
  have bL : Bdd L := ⟨0, hL⟩
  obtain ⟨ψ, hψ⟩ := (hφ 0 0 (add_zero 0) (done Λ (Sp O))).2 (DerivedArrowOver.u j)
  dsimp only at hψ
  have hc : φ.IsCartesianOfDegree := isCartesianOfDegree_of_isPush_etale_mono hφ (bounded_single₂ _)
  have ha : ψ.Acyc := DerivedArrowOver.Acyc.of_comp_left _ _ (by rw [hψ]; exact acyc_u_of_isAlgClosed j) hφ.acyc
  have hψc : ψ.IsCartesianOfDegree := by
    refine DerivedArrowOver.isCartesianOfDegree_of_small ψ fun x _ => ?_
    rcases trait_point_generic_or_special (K := K) x.x with ⟨x', hx⟩ | ⟨r, hr⟩
    · rw [hj] at hx
      obtain ⟨α, hα⟩ := (hc.bij x' x.x hx 0 0 (add_zero 0) _).2 (DerivedArrowOver.cartesianArrow x.x L)
      dsimp only at hα
      have hαc : α.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp _ _ (by rw [hα]; exact DerivedArrowOver.cart_isCartesianOfDegree _ _) hc
      rw [← hα, DerivedArrowOver.comp_assoc (fg := j) (b := 0) α φ ψ hx (Category.comp_id j) rfl (by omega) (by omega) (by omega),
        hψ]
      exact hαc.comp (DerivedArrowOver.cst_isCartesianOfDegree _) _ _
    · have hx : AcycMap Λ x.x := hr ▸ acycMap_sh O r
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

section trait
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {l k : ℕ} [hΛ : Coef Λ l k] (hl : IsUnit (l : O))
  {d : ℕ} {f : X ⟶ Sp O} (hf : Good Λ d f)
include hO hΛ hl hf
theorem isPush_u_genericFibre {X' : SmallScheme₂} {f' : X' ⟶ Sp K} {g : X' ⟶ X} (sq : IsPullback g f' f (specMapOfRingHom₂ (algebraMap O K))) :
    (DerivedArrowOver.u g : DerivedArrowOver g 0 (done Λ X') _).IsPush := by
  have := hf.pr
  have := hf.sm
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_hom f
  have hi : Inv l (Sp O) := by
    have := hl.map (Scheme.ΓSpecIso (.of O)).inv.hom
    rwa [map_natCast] at this
  refine smooth_baseChange_along hi (specMapOfRingHom₂ (algebraMap O K)) f (DerivedArrowOver.u g) (DerivedArrowOver.u _) (DerivedArrowOver.u f') (DerivedArrowOver.u f)
    ⟨sq.flip, DerivedArrowOver.cst_isCartesianOfDegree _, DerivedArrowOver.cst_isCartesianOfDegree _, ?_⟩ (bounded_single₂ _) isPush_u_spm_algebraMap_of_trait
  rw [DerivedArrowOver.cst_comp, DerivedArrowOver.cst_comp]

theorem acycMap_specialFibre {X' : SmallScheme₂} {f' : X' ⟶ Sp (IsLocalRing.ResidueField O)} {g : X' ⟶ X}
    (sq : IsPullback g f' f (specMapOfRingHom₂ (IsLocalRing.residue O))) : AcycMap Λ g := by
  intro M ⟨a, ha⟩
  obtain ⟨L, φ, hL, hφ⟩ := DerivedArrowOver.exists_push f M a
  obtain ⟨φ', hb⟩ := exists_isBC sq φ (DerivedArrowOver.cartesianArrow g M) (DerivedArrowOver.cartesianArrow _ L) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h1 := hf.pbc.baseChangeAlong_of_properBaseChange _ φ' φ _ _ hb ⟨a, ha⟩ hφ
  refine DerivedArrowOver.Acyc.of_comp_right (ef := g ≫ f) rfl (add_zero 0) ?_ hφ.acyc
  rw [← hb.w]
  exact h1.acyc.comp (acycMap_spm_residue O L ⟨a, hL⟩) _ _
end trait
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z C : SmallScheme₂}

theorem isWt_residue_of_section_count {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {c : C ⟶ Sp O} [IsFinite c]
    {P : D Λ (Sp O)} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) {τ : DerivedArrowOver (𝟙 _) 0 (done Λ (Sp O)) P}
    (h1 : IsWt φ τ (specMapOfRingHom₂ (algebraMap O K)) fun _ => 1) (m : (Sp (IsLocalRing.ResidueField O) ⟶ C) → Λ)
    (hm : ∀ z, z ≫ c = specMapOfRingHom₂ (IsLocalRing.residue O) →
      m z = Nat.card {y : {y : Sp O ⟶ C // y ≫ c = 𝟙 _} // specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y.1 = z}) :
    IsWt φ τ (specMapOfRingHom₂ (IsLocalRing.residue O)) m := by
  classical
  have := hO.cl
  have := hO.cl'
  intro X0 g0 c0 P0 φ0 χ0 hb0 τ0 hτ0 n w0
  rcases eq_or_ne n 0 with rfl | hn
  swap
  · exact (wt_hhΩ_sub n hn).elim _ _
  obtain ⟨w, rfl⟩ := ((acycMap_spm_residue O).acyc hb0.c₂ (hφ.bdd (bounded_single₂ _)) 0 0 (add_zero 0)).2 w0
  obtain ⟨XK, gK, cK, _, PK, φK, χK, hbK, -⟩ := exists_finite_isBC_isPush hφ (specMapOfRingHom₂ (algebraMap O K))
  obtain ⟨τK, hτK⟩ := hbK.wtTau τ
  have : IsFinite c0 := MorphismProperty.of_isPullback hb0.sq inferInstance
  have : Finite _ := (baseChangeSectionEquiv hb0.sq).finite_iff.1 (HH_finite_scheme_bijective_points c0 (done Λ X0) 0).1
  have : Finite _ := (baseChangeSectionEquiv hbK.sq).finite_iff.1 (HH_finite_scheme_bijective_points cK (done Λ XK) 0).1
  have := Fintype.ofFinite {b : Sp K ⟶ C // b ≫ c = specMapOfRingHom₂ (algebraMap O K)}
  have := Fintype.ofFinite {b : Sp (IsLocalRing.ResidueField O) ⟶ C // b ≫ c = specMapOfRingHom₂ (IsLocalRing.residue O)}
  let E := Equiv.ofBijective _ (bijective_section_to_generic_point (K := K) c)
  have := Fintype.ofEquiv _ E.symm
  let p0 : Sp (IsLocalRing.ResidueField O) := IsLocalRing.closedPoint _
  let pK : Sp K := IsLocalRing.closedPoint _
  have eK := congrArg (fun y => lcEquiv _ (ModuleCat.of Λ Λ) y pK) (h1 φK χK hbK τK hτK 0 (χK.act w 0))
  dsimp only at eK ⊢
  rw [stalk_eval_eq_sum_mul_lcEquiv hbK (fun _ => 1), act_act_eq_u_act_of_comp_eq hτK, lcEquiv_act, ← E.sum_comp] at eK
  refine cohomology_zero_ext_of_isLocalRing p0 ?_
  rw [stalk_eval_eq_sum_mul_lcEquiv hb0 m, act_act_eq_u_act_of_comp_eq hτ0, lcEquiv_act, locallyConstant_spec_isLocalRing_apply_eq _ _ (specMapOfRingHom₂ (algebraMap O K) pK), eK]
  generalize lcEquiv _ (ModuleCat.of Λ Λ) (φ.act w 0) = F
  let ρ : {y : Sp O ⟶ C // y ≫ c = 𝟙 _} →
      {b : Sp (IsLocalRing.ResidueField O) ⟶ C // b ≫ c = specMapOfRingHom₂ (IsLocalRing.residue O)} := fun y =>
    ⟨specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y.1, by rw [Category.assoc, y.2, Category.comp_id]⟩
  rw [← Finset.sum_fiberwise Finset.univ ρ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => F (b.1 p0)), Finset.sum_const, nsmul_eq_mul, hm b.1 b.2,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  · congr 3
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Subtype.ext_iff
  · intro y hy
    obtain rfl := (Finset.mem_filter.1 hy).2
    rw [one_mul]
    show F ((specMapOfRingHom₂ (algebraMap O K) ≫ y.1) pK) = F ((specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y.1) p0)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact locallyConstant_comp_isLocalRing_apply_eq F y.1 _ _

theorem wt_lift' {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] {f : X ⟶ Sp O}
    {X' C' : SmallScheme₂} {f' : X' ⟶ Sp K} {g : X' ⟶ X} (sq : IsPullback g f' f (specMapOfRingHom₂ (algebraMap O K)))
    {c : C ⟶ X} [IsFinite c] {P : D Λ X} {φ : DerivedArrowOver c 0 (done Λ C) P} (hφ : φ.IsPush) {τ : DerivedArrowOver (𝟙 X) 0 (done Λ X) P}
    {g' : C' ⟶ C} {c' : C' ⟶ X'} [Etale c'] {P' : D Λ X'} {φ' : DerivedArrowOver c' 0 (done Λ C') P'} {χ : DerivedArrowOver g 0 P' P}
    (hb : IsBC φ' φ (DerivedArrowOver.u g') χ) {τ' : DerivedArrowOver (𝟙 X') 0 (done Λ X') P'} (hτ : τ'.comp χ g 0 = (DerivedArrowOver.u g).comp τ g 0)
    (htr : IsTr φ' τ') (x : Sp O ⟶ X) (hx : x ≫ f = 𝟙 _) : IsWt φ τ (specMapOfRingHom₂ (IsLocalRing.residue O) ≫ x) fun z =>
      (Nat.card {y : Sp O ⟶ C // y ≫ c = x ∧ specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y = z} : Λ) := by
  have := hO.cl
  have : IsFinite c' := MorphismProperty.of_isPullback hb.sq inferInstance
  obtain ⟨C1, g1, c1, _, P1, φ1, χ1, hb1, hφ1⟩ := exists_finite_isBC_isPush hφ x
  obtain ⟨τ1, hτ1⟩ := hb1.wtTau τ
  let xK : Sp K ⟶ X' := sq.lift (specMapOfRingHom₂ (algebraMap O K) ≫ x) (𝟙 _)
    (by rw [Category.assoc, hx, Category.comp_id, Category.id_comp])
  have hxK : xK ≫ g = specMapOfRingHom₂ (algebraMap O K) ≫ x := sq.lift_fst _ _ _
  have h1 : IsWt φ τ (xK ≫ g) fun _ => 1 := (IsWt.bc' hb hτ xK fun _ => 1).2 (htr.isWt' xK)
  rw [hxK] at h1
  have h2 : IsWt φ1 τ1 (specMapOfRingHom₂ (algebraMap O K)) fun _ => 1 := (IsWt.bc' hb1 hτ1 (specMapOfRingHom₂ (algebraMap O K)) fun _ => 1).1 h1
  have h3 := isWt_residue_of_section_count (K := K) hφ1 h2 (fun z => (Nat.card {y : Sp O ⟶ C // y ≫ c = x ∧
    specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y = z ≫ g1} : Λ)) fun z hz => congrArg Nat.cast (card_lifts_eq_card_sections hb1.sq _ z hz)
  exact (IsWt.bc' hb1 hτ1 (specMapOfRingHom₂ (IsLocalRing.residue O)) fun z =>
    (Nat.card {y : Sp O ⟶ C // y ≫ c = x ∧ specMapOfRingHom₂ (IsLocalRing.residue O) ≫ y = z} : Λ)).2 h3
end EtaleCohomologyTheory
end
end
