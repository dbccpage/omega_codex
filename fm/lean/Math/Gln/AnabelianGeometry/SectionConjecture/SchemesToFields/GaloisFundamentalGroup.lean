import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.Normalisation

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

variable {F : Type} [Field F] [Algebra K F] [CharZero K] [IsSeparated X.hom] (G : Generic X F)
  {S : Set (ValuationSubring F)}

omit [CharZero K] [IsSeparated X.hom] in
theorem Generic.specMap_comp_lift_of_inertia {E : Type} [Field E] [Algebra F E] {w : ValuationSubring E}
    (hw : ∃ c, sp (w.comap (algebraMap F E)).subtype ≫ c = G.η) {σ : E ≃ₐ[F] E} (hσ : Inertial w σ) {Y : Cover X} (y : (fib (G.ext E)).obj Y) :
    sp (σ : E →+* E) ≫ lft y = lft y := by
  obtain ⟨c₀, hc₀⟩ := hw
  let i : w.comap (algebraMap F E) →+* w := ((algebraMap F E).comp (w.comap (algebraMap F E)).subtype).codRestrict w fun x => x.2
  have hc : sp w.subtype ≫ sp i ≫ c₀ = G.ext E := by
    rw [Generic.ext, ← hc₀, specMap_comp_assoc₂, specMap_comp_assoc₂]; rfl
  obtain ⟨z, rfl⟩ := (fibMap_bijective_subtype w hc Y).2 y
  have hC : Carries σ w w := hσ.1
  have e : ∀ {Z : Scheme.{0}} (t : Spec (.of w) ⟶ Z),
      sp w.subtype ≫ sp hC.hom ≫ t = sp (σ : E →+* E) ≫ sp w.subtype ≫ t := fun t => by
    rw [specMap_comp_assoc₂, specMap_comp_assoc₂]; rfl
  have h1 : sp hC.hom ≫ sp i ≫ c₀ = sp i ≫ c₀ := by
    rw [specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext fun x => Subtype.ext (σ.commutes x)
  have h2 : sp hC.hom ≫ lft z = lft z := by
    refine ext_of_local (IsLocalRing.residue w) Y.obj.hom (by rw [Category.assoc, lift_comp_coverHom, h1]) ?_
    rw [specMap_comp_assoc₂]
    congr 2
    refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ← ValuationSubring.coe_mem_nonunits_iff]
    exact hσ.2 x x.2
  rw [lift_fibMap, ← e, h2]

theorem Generic.split (hS : G.Cusps S) (Y : Cover X) : Function.Surjective ((fibMap (f := G.ext (unr K F S)) (f' := G.ext (AlgebraicClosure F))
    (sp (algebraMap (unr K F S) (AlgebraicClosure F))) (by rw [specMap_comp_assoc₂]; rfl)).app Y) := fun y => by
  obtain ⟨z, hz⟩ := exists_factor_of_fixed (lft y) (algebraMap (unr K F S) (AlgebraicClosure F))
    {τ | ∃ (w : ValuationSubring (AlgebraicClosure F)) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
      IsPlace K w ∧ w.comap (algebraMap F _) ∉ S ∧ Inertial w σ ∧ τ = σ}
    (by rintro _ ⟨w, σ, hw, h, hσ, rfl⟩; exact G.specMap_comp_lift_of_inertia ((hS _ ((isPlace_comap_iff w).2 hw)).1 h) hσ y)
    (fun a ha => ⟨⟨a, (mem_unr_iff K F S a).2 fun w σ hw h hσ => ha _ ⟨w, σ, hw, h, hσ, rfl⟩⟩, rfl⟩)
  refine ⟨mkFib z (specMap_cancel₂ (algebraMap (unr K F S) (AlgebraicClosure F)) ?_), fibre_point_ext hz⟩
  rw [← Category.assoc, hz, lift_comp_coverHom, specMap_comp_assoc₂]
  rfl

omit [CharZero K] [IsSeparated X.hom] in
theorem Generic.specMap_comp_ext {L E : Type} [Field L] [Field E] [Algebra F L] [Algebra F E] (j : L →ₐ[F] E) :
    sp (j : L →+* E) ≫ G.ext L = G.ext E := by
  rw [specMap_comp_assoc₂, j.comp_algebraMap]

omit [CharZero K] [IsSeparated X.hom] in
theorem isClosed_galAut_eq {E : Type} [Field E] [Algebra F E] (η : Spec (.of F) ⟶ X.left) {Y : Cover X}
    (y y' : (fib (sp (algebraMap F E) ≫ η)).obj Y) : IsClosed {g : E ≃ₐ[F] E | (galAut E η g).hom.app Y y = y'} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  exact fun g hg => ⟨_, fun g' (hg' : _ = _) h => hg (hg'.symm.trans h), isOpen_galAut_eq η y _, rfl⟩

theorem Generic.galAut_injective (hF : IsCurve K F) (hS : G.Cusps S) : Function.Injective (galAut (unr K F S) G.η) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  refine AlgEquiv.ext fun a => ?_
  let L := IntermediateField.adjoin F {a}
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  obtain ⟨Y, y, h⟩ := exists_isNorm G hF L hS L.val
  let z := (fibMap _ (G.specMap_comp_ext L.val)).app Y y
  have e : sp (g : unr K F S →+* unr K F S) ≫ lft z = lft z := by
    rw [← lift_galAut, hg]; rfl
  have := (h.points _ z).unique (y₁ := (g : unr K F S →ₐ[F] unr K F S).comp L.val) (y₂ := L.val)
    (by rw [← e, lift_fibMap, specMap_comp_assoc₂]; rfl) rfl
  exact congr($this ⟨a, IntermediateField.mem_adjoin_simple_self F a⟩)

theorem Generic.exists_galAut_eq (hF : IsCurve K F) (hS : G.Cusps S) (γ : Aut (fib (G.ext (unr K F S)))) (L : IntermediateField F (unr K F S))
    [FiniteDimensional F L] : ∃ g : FundamentalGroupOutside K F S, ∀ (Y : Cover X) (y : (fib (G.ext (unr K F S))).obj Y),
      (∃ z : Spec (.of L) ⟶ Y.obj.left, sp (algebraMap L (unr K F S)) ≫ z = lft y) →
        (galAut (unr K F S) G.η g).hom.app Y y = γ.hom.app Y y := by
  obtain ⟨Y₀, y₀, h⟩ := exists_isNorm G hF L hS L.val
  let z₀ := (fibMap _ (G.specMap_comp_ext L.val)).app Y₀ y₀
  obtain ⟨j, hj, -⟩ := h.points _ (γ.hom.app Y₀ z₀)
  let g : FundamentalGroupOutside K F S := AlgEquiv.ofBijective (j.liftNormal (unr K F S)) (AlgHom.normal_bijective F _ _ _)
  have hg : (galAut (unr K F S) G.η g).hom.app Y₀ z₀ = γ.hom.app Y₀ z₀ := by
    refine fibre_point_ext ?_
    rw [← hj, lift_galAut, lift_fibMap, specMap_comp_assoc₂]
    congr 2
    exact RingHom.ext fun x => j.liftNormal_commutes (unr K F S) x
  refine ⟨g, fun Y y ⟨z, hz⟩ => ?_⟩
  have hz' : z ≫ Y.obj.hom = G.ext L := specMap_cancel₂ (algebraMap L (unr K F S)) (by
    rw [← Category.assoc, hz, lift_comp_coverHom]; exact (G.specMap_comp_ext L.val).symm)
  obtain ⟨u, hu⟩ := h.desc Y (mkFib z hz')
  have : y = (fib _).map u z₀ := fibre_point_ext (by
    rw [← hz, fibre_point_map, lift_fibMap, Category.assoc, ← fibre_point_map, hu]; rfl)
  rw [this, NatTrans.naturality_apply, NatTrans.naturality_apply, hg]

theorem Generic.galAut_surjective (hF : IsCurve K F) (hS : G.Cusps S) : Function.Surjective (galAut (unr K F S) G.η) := fun γ => by
  let T : {L : IntermediateField F (unr K F S) // FiniteDimensional F L} → Set (FundamentalGroupOutside K F S) := fun L =>
    {g | ∀ (Y : Cover X) (y : (fib (G.ext (unr K F S))).obj Y),
      (∃ z : Spec (.of L.1) ⟶ Y.obj.left, sp (algebraMap L.1 (unr K F S)) ≫ z = lft y) →
        (galAut (unr K F S) G.η g).hom.app Y y = γ.hom.app Y y}
  have hc : ∀ L, IsClosed (T L) := fun L => by
    simp only [T, Set.ofPred_forall]
    exact isClosed_iInter fun Y => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_galAut_eq _ _ _
  have ha : ∀ L L', L.1 ≤ L'.1 → T L' ⊆ T L := fun L L' h g hg Y y ⟨z, hz⟩ =>
    hg Y y ⟨sp (IntermediateField.inclusion h : L.1 →+* L'.1) ≫ z, by rw [specMap_comp_assoc₂, ← hz]; rfl⟩
  have : Nonempty {L : IntermediateField F (unr K F S) // FiniteDimensional F L} := ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
    (fun L L' => ⟨⟨L.1 ⊔ L'.1, haveI := L.2; haveI := L'.2; inferInstance⟩, ha _ _ le_sup_left, ha _ _ le_sup_right⟩)
    (fun L => haveI := L.2; G.exists_galAut_eq hF hS γ L.1) (fun L => (hc L).isCompact) hc
  refine ⟨g, Iso.ext ?_⟩
  ext Y y
  obtain ⟨L, hL, z, hz⟩ := exists_finite_factor G.η y
  exact Set.mem_iInter.1 hg ⟨L, hL⟩ Y y ⟨_, hz⟩

theorem Generic.galAut_bijective (hF : IsCurve K F) (hS : G.Cusps S) : Function.Bijective (galAut (unr K F S) G.η) :=
  ⟨G.galAut_injective hF hS, G.galAut_surjective hF hS⟩

omit [CharZero K] [IsSeparated X.hom] in
theorem isOpen_pi1 {ξ : GeomPoint X} {Y : Cover X} (y : (fibre ξ).obj Y) (s : Set ((fibre ξ).obj Y)) :
    IsOpen {γ : EtaleFundamentalGroup ξ | γ.hom.app Y y ∈ s} :=
  (iInf₂_le (f := fun (Y : Cover X) (y : (fibre ξ).obj Y) =>
    TopologicalSpace.induced (fun γ : EtaleFundamentalGroup ξ => γ.hom.app Y y) ⊥) Y y :) _ ⟨s, trivial, rfl⟩

omit [CharZero K] [IsSeparated X.hom] in
theorem continuous_pi1 {ξ : GeomPoint X} {A : Type} [TopologicalSpace A] {f : A → EtaleFundamentalGroup ξ}
    (h : ∀ (Y : Cover X) (y y' : (fibre ξ).obj Y), IsOpen {a | (f a).hom.app Y y = y'}) : Continuous f := by
  refine continuous_iInf_rng.2 fun Y => continuous_iInf_rng.2 fun y => ?_
  let : TopologicalSpace ((fibre ξ).obj Y) := ⊥
  have : DiscreteTopology ((fibre ξ).obj Y) := ⟨rfl⟩
  exact continuous_induced_rng.2 (continuous_discrete_rng.2 (h Y y))

omit [CharZero K] [IsSeparated X.hom] in
instance t2Space_pi1 (ξ : GeomPoint X) : T2Space (EtaleFundamentalGroup ξ) where
  t2 γ δ h := by
    obtain ⟨Y, y, h⟩ : ∃ Y y, γ.hom.app Y y ≠ δ.hom.app Y y := by
      by_contra hc
      push Not at hc
      refine h (Iso.ext ?_)
      ext Y y
      exact hc Y y
    exact ⟨_, _, isOpen_pi1 y {γ.hom.app Y y}, isOpen_pi1 y {δ.hom.app Y y}, rfl, rfl,
      Set.disjoint_left.2 fun a ha hb => h (Eq.trans (Eq.symm ha) hb)⟩

theorem Generic.exists_equiv (hF : IsCurve K F) (hS : G.Cusps S) {ξ : GeomPoint X} (p : fib (G.ext (unr K F S)) ≅ fibre ξ) :
    ∃ e : FundamentalGroupOutside K F S ≃ₜ* EtaleFundamentalGroup ξ, ∀ g, e g = p.symm ≪≫ galAut (unr K F S) G.η g ≪≫ p := by
  let e : FundamentalGroupOutside K F S ≃* EtaleFundamentalGroup ξ := (MulEquiv.ofBijective _ (G.galAut_bijective hF hS)).trans p.conjAut
  have he : ∀ g, e g = p.symm ≪≫ galAut (unr K F S) G.η g ≪≫ p := fun g => p.conjAut_apply _
  have hc : Continuous e := continuous_pi1 fun Y y y' => by
    convert isOpen_galAut_eq G.η (p.inv.app Y y) (p.inv.app Y y') using 1
    refine Set.ext fun g => ?_
    change (e g).hom.app Y y = y' ↔ (galAut (unr K F S) G.η g).hom.app Y (p.inv.app Y y) = p.inv.app Y y'
    rw [he]
    change p.hom.app Y ((galAut (unr K F S) G.η g).hom.app Y (p.inv.app Y y)) = y' ↔ _
    constructor
    · rintro rfl; simp
    · intro h; rw [h]; simp
  exact ⟨{ e with continuous_toFun := hc, continuous_invFun := hc.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }, he⟩

end SectionsAndComplements.SchemesToFields
