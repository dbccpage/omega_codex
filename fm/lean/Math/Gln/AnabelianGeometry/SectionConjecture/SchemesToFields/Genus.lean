import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.FunctionField
import Gln.AnabelianGeometry.SectionConjecture.SchemesToFields.PointsOfCovers

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section
namespace SectionsAndComplements.SchemesToFields
open CategoryTheory AlgebraicGeometry Opposite SectionsAndComplements.FunctionField₂

variable {K : Type} [Field K] {X : Over (Spec (.of K))}

section algebra
open scoped TensorProduct IntermediateField
variable {A B D F : Type} [CommRing A] [CommRing B] [CommRing D] [Algebra K A] [Algebra K B] [Algebra K D] [Field F] [Algebra K F]

def kaehlerMap (φ : A →ₐ[K] B) : Ω[A⁄K] →ₗ[K] Ω[B⁄K] :=
  letI := φ.toAlgebra
  haveI : IsScalarTower K A B := .of_algHom φ
  (KaehlerDifferential.map K K A B).restrictScalars K

theorem kaehlerMap_D (φ : A →ₐ[K] B) (a : A) : kaehlerMap φ (KaehlerDifferential.D K A a) = KaehlerDifferential.D K B (φ a) :=
  letI := φ.toAlgebra
  haveI : IsScalarTower K A B := .of_algHom φ
  KaehlerDifferential.map_D K K A B a

theorem kaehlerMap_smul (φ : A →ₐ[K] B) (a : A) (ω : Ω[A⁄K]) : kaehlerMap φ (a • ω) = φ a • kaehlerMap φ ω := by
  letI := φ.toAlgebra
  haveI : IsScalarTower K A B := .of_algHom φ
  change KaehlerDifferential.map K K A B (a • ω) = algebraMap A B a • KaehlerDifferential.map K K A B ω
  rw [map_smul, algebraMap_smul]

theorem kaehler_induction {P : Ω[A⁄K] → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hD : ∀ a b : A, P (a • KaehlerDifferential.D K A b)) (ω : Ω[A⁄K]) : P ω := by
  have h : ω ∈ Submodule.span A (Set.range (KaehlerDifferential.D K A)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  suffices ∀ a : A, P (a • ω) by simpa using this 1
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨b, rfl⟩ := hx; exact fun a => hD a b
  | zero => simpa using h0
  | add x y _ _ hx hy => exact fun a => by rw [smul_add]; exact hadd _ _ (hx a) (hy a)
  | smul c x _ hx => exact fun a => by rw [smul_smul]; exact hx _

theorem kaehlerMap_kaehlerMap₂ (φ : A →ₐ[K] B) (ψ : B →ₐ[K] D) (ω : Ω[A⁄K]) : kaehlerMap ψ (kaehlerMap φ ω) = kaehlerMap (ψ.comp φ) ω := by
  induction ω using kaehler_induction with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hD a b => simp [kaehlerMap_smul, kaehlerMap_D]

theorem kaehlerMap_injective [IsDomain A] [Algebra.FormallySmooth K A] (φ : A →ₐ[K] F)
    (h : letI := φ.toAlgebra; IsFractionRing A F) : Function.Injective (kaehlerMap φ) := by
  letI := φ.toAlgebra
  haveI : IsScalarTower K A F := .of_algHom φ
  haveI := KaehlerDifferential.isLocalizedModule_map K A F (nonZeroDivisors A)
  rw [injective_iff_map_eq_zero]
  intro ω hω
  obtain ⟨s, hs⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) (KaehlerDifferential.map K K A F)).1 hω
  exact (smul_eq_zero.1 (show (s : A) • ω = 0 from hs)).resolve_left (nonZeroDivisors.ne_zero s.2)

theorem exists_transcendental [IsDomain A] [Algebra.IsStandardSmoothOfRelativeDimension 1 K A] [Algebra A F]
    [IsScalarTower K A F] [IsFractionRing A F] : ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F := by
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K A
  let P := MvPolynomial (Fin 1) K
  letI : Algebra P A := g.toAlgebra
  haveI : IsScalarTower K P A := .of_algHom g
  haveI : Algebra.Etale P A := hg
  letI : Algebra P F := ((algebraMap A F).comp (algebraMap P A)).toAlgebra
  haveI : IsScalarTower P A F := .of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective g := FaithfulSMul.algebraMap_injective P A
  let t : F := algebraMap A F (g (MvPolynomial.X 0))
  refine ⟨t, ?_, ?_⟩
  · rw [transcendental_algebraMap_iff (IsFractionRing.injective A F)]
    exact (transcendental_algebraMap_iff (S := P) (A := A) hinj).2 (MvPolynomial.transcendental_X K 0)
  · let g' : P →ₐ[K] K⟮t⟯ := MvPolynomial.aeval fun _ => IntermediateField.AdjoinSimple.gen K t
    letI : Algebra P K⟮t⟯ := g'.toAlgebra
    haveI : IsScalarTower P K⟮t⟯ F := .of_algebraMap_eq fun p => by
      have : (IsScalarTower.toAlgHom K A F).comp g = (K⟮t⟯.val).comp g' := by
        ext i
        rw [Subsingleton.elim i 0]
        simp [g', t]
      exact congr($this p)
    haveI : Algebra.FormallyUnramified A F := .of_isLocalization (nonZeroDivisors A)
    haveI : Algebra.EssFiniteType A F := .of_isLocalization F (nonZeroDivisors A)
    haveI : Algebra.FormallyUnramified P F := .comp P A F
    haveI : Algebra.EssFiniteType P F := .comp P A F
    haveI : Algebra.FormallyUnramified K⟮t⟯ F := .of_restrictScalars P _ _
    haveI : Algebra.EssFiniteType K⟮t⟯ F := .of_comp P _ _
    exact Algebra.FormallyUnramified.finite_of_free _ _

theorem mem_range_of_isDomain [IsDomain A] [IsIntegrallyClosed A] [Algebra A F] [IsScalarTower K A F] [IsFractionRing A F]
    {a : F} (ha : IsAlgebraic K a) (h : IsDomain (A ⊗[K] K⟮a⟯)) : a ∈ (algebraMap K F).range := by
  haveI : FiniteDimensional K K⟮a⟯ := IntermediateField.adjoin.finiteDimensional ha.isIntegral
  let f := IsScalarTower.toAlgHom K A F
  have hr : ∀ x : K⟮a⟯, K⟮a⟯.val x ∈ f.range := fun x =>
    IsIntegrallyClosed.algebraMap_eq_of_integral
      (((Algebra.IsIntegral.isIntegral (R := K) x).map K⟮a⟯.val).tower_top (A := A))
  let j : K⟮a⟯ →ₐ[K] A := (AlgEquiv.ofInjective f (IsFractionRing.injective A F)).symm.toAlgHom.comp
    (K⟮a⟯.val.codRestrict f.range hr)
  have hj : Function.Injective (Algebra.TensorProduct.map j (AlgHom.id K K⟮a⟯)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := K⟮a⟯) j.toLinearMap j.injective
  haveI : IsDomain (K⟮a⟯ ⊗[K] K⟮a⟯) := hj.isDomain _
  have hf : IsField (K⟮a⟯ ⊗[K] K⟮a⟯) := isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)
  have hm : Function.Injective (Algebra.TensorProduct.lmul' K (S := K⟮a⟯)) := by
    letI := hf.toField
    exact RingHom.injective _
  have hle := LinearMap.finrank_le_finrank_of_injective (f := (Algebra.TensorProduct.lmul' K (S := K⟮a⟯)).toLinearMap) hm
  rw [Module.finrank_tensorProduct] at hle
  have hpos : 0 < Module.finrank K K⟮a⟯ := Module.finrank_pos
  have h1 : Module.finrank K K⟮a⟯ = 1 := by nlinarith
  exact IntermediateField.mem_bot.1 (IntermediateField.finrank_adjoin_simple_eq_one_iff.1 h1)
end algebra

variable {F : Type} [Field F] [Algebra K F]

theorem isDomain_tensor [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] {U : X.left.Opens}
    (hU : IsAffineOpen U) [Nontrivial (Fn X U)] (L : Type) [Field L] [Algebra K L] : IsDomain (TensorProduct K (Fn X U) L) := by
  let s := sp (algebraMap K L)
  let XL : Over (Spec (.of L)) := Over.mk (Limits.pullback.snd X.hom s)
  haveI : SmoothOfRelativeDimension 1 XL.hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback (IsPullback.of_hasPullback X.hom s) inferInstance
  haveI : ConnectedSpace XL.left := GeometricallyConnected.connectedSpace_of_subsingleton (Limits.pullback.snd X.hom s)
  haveI : IsIntegral (Limits.pullback X.hom s) := isIntegral_of_smooth (X := XL)
  let i : Spec (.of (Fn X U)) ⟶ X.left := hU.fromSpec
  haveI : IsOpenImmersion i := hU.isOpenImmersion_fromSpec
  let m : Limits.pullback (sp (algebraMap K (Fn X U))) s ⟶ Limits.pullback X.hom s :=
    Limits.pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (fromSpec_over hU).symm) (by simp)
  haveI : IsOpenImmersion m := inferInstance
  haveI : Nontrivial (TensorProduct K (Fn X U) L) := inferInstance
  haveI := isIntegral_of_isOpenImmersion ((pullbackSpecIso K (Fn X U) L).inv ≫ m)
  exact (affine_isIntegral_iff (.of (TensorProduct K (Fn X U) L))).1 this

theorem Generic.isCurve [CharZero K] [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom] (G : Generic X F) :
    IsCurve K F := by
  obtain ⟨V, -, U, hU, hx, e, hs⟩ := SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := X.hom)
    (G.η (IsLocalRing.closedPoint F))
  obtain rfl : V = ⊤ := top_unique fun y _ => by
    have : X.hom (G.η (IsLocalRing.closedPoint F)) ∈ V := e hx
    rwa [Subsingleton.elim y (X.hom _)]
  have hne : (U : Set X.left).Nonempty := ⟨_, hx⟩
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 1 K (Fn X U) :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of K)).inv _).2 hs
  haveI := G.dedekind hU hne
  letI := (evK G.overK hU (G.top_le hne)).toAlgebra
  haveI : IsScalarTower K (Fn X U) F := .of_algHom (evK G.overK hU (G.top_le hne))
  haveI := G.frac hU hne
  exact ⟨exists_transcendental (A := Fn X U), fun a ha => mem_range_of_isDomain (A := Fn X U) ha (isDomain_tensor hU _)⟩

theorem evalAlgHom_comp_res {f : Spec (.of F) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K F)) {U V : X.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (h : V ≤ U) (h₁ : ⊤ ≤ f ⁻¹ᵁ U) (h₂ : ⊤ ≤ f ⁻¹ᵁ V) : (evK hf hV h₂).comp (res X h) = evK hf hU h₁ :=
  AlgHom.ext fun a => congrArg (Scheme.ΓSpecIso (.of F)).hom congr($(f.map_appLE h₂ (homOfLE h).op) a)

theorem kaehlerMap_forms_eq {f : Spec (.of F) ⟶ X.left} (hf : f ≫ X.hom = sp (algebraMap K F)) (ω : forms X)
    (U V : X.left.affineOpens) (h₁ : ⊤ ≤ f ⁻¹ᵁ U.1) (h₂ : ⊤ ≤ f ⁻¹ᵁ V.1) :
    kaehlerMap (evK hf U.2 h₁) (ω.1 U) = kaehlerMap (evK hf V.2 h₂) (ω.1 V) := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hx, hle⟩ := X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (show f (IsLocalRing.closedPoint F) ∈ ((U.1 ⊓ V.1 : X.left.Opens) : Set X.left) from
      ⟨h₁ (Set.mem_univ _), h₂ (Set.mem_univ _)⟩) (U.1 ⊓ V.1).isOpen
  have hle' : W ≤ U.1 ⊓ V.1 := hle
  have h₃ := top_le_of_closedPoint f hx
  rw [← evalAlgHom_comp_res hf U.2 hW (hle'.trans inf_le_left) h₁ h₃, ← evalAlgHom_comp_res hf V.2 hW (hle'.trans inf_le_right) h₂ h₃, ← kaehlerMap_kaehlerMap₂,
    ← kaehlerMap_kaehlerMap₂]
  exact congrArg _ ((ω.2 U ⟨W, hW⟩ _).trans (ω.2 V ⟨W, hW⟩ _).symm)

theorem Generic.genus_le [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] (G : Generic X F) :
    SectionsAndComplements.genus X ≤ FunctionField₂.genus K F := by
  obtain ⟨U, hU, -, h⟩ := exists_affine G.η
  let Φ : forms X →ₗ[K] Ω[F⁄K] :=
    (kaehlerMap (evK G.overK hU h)).comp ((LinearMap.proj (⟨U, hU⟩ : X.left.affineOpens)).comp (forms X).subtype)
  have hΦ (ω : forms X) (V : X.left.affineOpens) (h' : ⊤ ≤ G.η ⁻¹ᵁ V.1) : Φ ω = kaehlerMap (evK G.overK V.2 h') (ω.1 V) :=
    kaehlerMap_forms_eq G.overK ω ⟨U, hU⟩ V h h'
  have hmem (ω : forms X) : Φ ω ∈ regular K F := by
    refine (Submodule.mem_iInf _).2 fun w => (Submodule.mem_iInf _).2 fun hw => ?_
    obtain ⟨c, hc⟩ := (existsUnique_centre G.overK w hw.mem).exists
    obtain ⟨V, hV, hne, hc'⟩ := exists_affine c
    have hw' (a : Fn X V) : evK G.overK hV (G.top_le hne) a ∈ w := by
      have : evK G.overK hV (G.top_le hne) a = (ev c V hc' a : F) := congr($(ev_comp w.subtype hc hV hc' (G.top_le hne)) a)
      rw [this]
      exact (ev c V hc' a).2
    rw [hΦ ω ⟨V, hV⟩ (G.top_le hne)]
    induction ω.1 ⟨V, hV⟩ using kaehler_induction with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd x y hx hy => rw [map_add]; exact add_mem hx hy
    | hD a b => rw [kaehlerMap_smul, kaehlerMap_D]; exact Submodule.subset_span ⟨_, hw' a, _, hw' b, rfl⟩
  refine LinearMap.rank_le_of_injective (Φ.codRestrict _ hmem) ((injective_iff_map_eq_zero _).2 fun ω hω => ?_)
  have h0 : Φ ω = 0 := congrArg Subtype.val hω
  refine Subtype.ext (funext fun V => ?_)
  rcases (V.1 : Set X.left).eq_empty_or_nonempty with hV | hV
  · haveI : Subsingleton (Fn X V.1) := by
      rw [show V.1 = ⊥ from TopologicalSpace.Opens.ext hV]
      exact inferInstanceAs (Subsingleton Γ(X.left, ⊥))
    haveI := Module.subsingleton (Fn X V.1) Ω[Fn X V.1⁄K]
    exact Subsingleton.elim _ _
  · haveI := G.dedekind V.2 hV
    haveI := SmoothOfRelativeDimension.smooth 1 X.hom
    haveI : Algebra.Smooth K (Fn X V.1) :=
      (RingHom.Smooth.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of K)).inv _).2
        (X.hom.smooth_appLE (isAffineOpen_top _) V.2 le_top)
    exact kaehlerMap_injective _ (G.frac V.2 hV) (((hΦ ω V (G.top_le hV)).symm.trans h0).trans (map_zero _).symm)

end SectionsAndComplements.SchemesToFields
