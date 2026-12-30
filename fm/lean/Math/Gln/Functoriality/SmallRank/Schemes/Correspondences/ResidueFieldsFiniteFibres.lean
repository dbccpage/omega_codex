import Gln.Functoriality.SmallRank.Schemes.ProjectiveSpace.ProjectiveLineGluing
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.CorrespondenceSpecialisation
import Gln.Functoriality.SmallRank.EtaleCohomology.ShimuraTower.TranscendenceDegreeBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.KrullDimension.ResidueFieldTranscendenceDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.AlgebraicGroupStructure.JacobianProperOfTrivialAffineSubgroups
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullDimensionUpperBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.StalkRegular
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ClosedImmersions.FactorOfGeometricPoints
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Schemes.TopForms.Statement
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.LineBundleCohomology.MumfordBundleEulerCharacteristic
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim
variable {κ : Type} [Field κ] {X : SmallScheme₂}

theorem stalk_map (x : Sp κ ⟶ X) {p : X} (hp : x (closedPoint κ) = p) :
    ∃ π : X.presheaf.stalk p ⟶ CommRingCat.of κ, Spec.map π ≫ X.fromSpecStalk p = x := by
  subst hp
  exact ⟨Scheme.stalkClosedPointTo x, Scheme.Spec_stalkClosedPointTo_fromSpecStalk x⟩

theorem stalk_ret {p : X} (f : X ⟶ Sp κ) (π : X.presheaf.stalk p ⟶ CommRingCat.of κ)
    (h : Spec.map π ≫ X.fromSpecStalk p ≫ f = 𝟙 _) :
    ∃ i : CommRingCat.of κ ⟶ X.presheaf.stalk p, Spec.map i = X.fromSpecStalk p ≫ f ∧ i ≫ π = 𝟙 _ :=
  ⟨Spec.preimage (X.fromSpecStalk p ≫ f), Spec.map_preimage _, Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, h, Spec.map_id])⟩

theorem pt_inj (f : X ⟶ Sp κ) : Function.Injective (RationalPointOver.pt : RationalPointOver f → X) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  obtain ⟨π, e⟩ := stalk_map x (p := x (closedPoint κ)) rfl
  obtain ⟨ρ, e'⟩ := stalk_map y (p := x (closedPoint κ)) h.symm
  obtain ⟨i, hi0, hi⟩ := stalk_ret f π (by rw [← Category.assoc, e, hx])
  obtain ⟨i', hi0', hi'⟩ := stalk_ret f ρ (by rw [← Category.assoc, e', hy])
  have ii : i = i' := Spec.map_injective (hi0.trans hi0'.symm)
  subst ii
  have hs : Function.Surjective ρ.hom := fun c => ⟨i.hom c, congr($hi' c)⟩
  have hm : (RingHom.ker ρ.hom).IsMaximal := RingHom.ker_isMaximal_of_surjective _ hs
  have hρ : RingHom.ker ρ.hom = maximalIdeal _ := IsLocalRing.eq_maximalIdeal hm
  have : π = ρ := by
    ext v
    have h1 : v - i.hom (π.hom v) ∈ RingHom.ker π.hom := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero]
      exact (congr($hi (π.hom v))).symm
    have h2 : v - i.hom (π.hom v) ∈ RingHom.ker ρ.hom := by
      rw [hρ]; exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _) h1
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h2
    exact (h2.trans congr($hi' (π.hom v))).symm
  subst this
  exact Subtype.ext (e.symm.trans e')

theorem pt_closed (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (x : RationalPointOver f) : IsClosed {x.pt} := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨x, hx⟩ := x
  rw [show RationalPointOver.pt ⟨x, hx⟩ = x (closedPoint κ) from rfl, isClosed_singleton_iff_locallyOfFiniteType]
  let ρ := Scheme.descResidueField (Scheme.stalkClosedPointTo x)
  have e : Spec.map ρ ≫ X.fromSpecResidueField _ = x := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ x
  let i : CommRingCat.of κ ⟶ X.residueField (x (closedPoint κ)) := Spec.preimage (X.fromSpecResidueField _ ≫ f)
  have hi : i ≫ ρ = 𝟙 _ := Spec.map_injective (by
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, e, hx, Spec.map_id])
  have hb : Function.Bijective ρ.hom := ⟨ρ.hom.injective, fun c => ⟨i.hom c, congr($hi c)⟩⟩
  have : IsIso ρ := (ConcreteCategory.isIso_iff_bijective ρ).2 hb
  have : LocallyOfFiniteType (x ≫ f) := by rw [hx]; infer_instance
  have : LocallyOfFiniteType x := locallyOfFiniteType_of_comp x f
  have e' : X.fromSpecResidueField (x (closedPoint κ)) = inv (Spec.map ρ) ≫ x :=
    (IsIso.eq_inv_comp _).2 e
  rw [e']; infer_instance

theorem exists_rationalPointOver_of_isClosed [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {y : X} (hy : IsClosed {y}) :
    ∃ x : RationalPointOver f, x.pt = y := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h1 : LocallyOfFiniteType (X.fromSpecResidueField y) := isClosed_singleton_iff_locallyOfFiniteType.mp hy
  let g := X.fromSpecResidueField y ≫ f
  let φ := Spec.preimage g
  have hg : Spec.map φ = g := Spec.map_preimage g
  have hft : LocallyOfFiniteType (Spec.map φ) := by rw [hg]; infer_instance
  have hft' : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  let _ : Algebra κ (X.residueField y) := φ.hom.toAlgebra
  have : Algebra.FiniteType κ (X.residueField y) := hft'
  have : Module.Finite κ (X.residueField y) := finite_of_finite_type_of_isJacobsonRing κ _
  have : Algebra.IsAlgebraic κ (X.residueField y) := inferInstance
  let ψ : X.residueField y →ₐ[κ] κ := IsAlgClosed.lift
  refine ⟨⟨Spec.map (CommRingCat.ofHom (ψ : X.residueField y →+* κ)) ≫ X.fromSpecResidueField y, ?_⟩, ?_⟩
  · rw [Category.assoc]
    change _ ≫ g = _
    rw [← hg, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext a
    exact ψ.commutes a
  · have : (X.fromSpecResidueField y) ((Spec.map (CommRingCat.ofHom (ψ : X.residueField y →+* κ))) (closedPoint κ)) ∈
        Set.range (X.fromSpecResidueField y) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at this
    exact this

theorem exists_rationalPointOver_mem_of_isLocallyClosed [IsAlgClosed κ] (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {Z : Set X} (hZ : Z.Nonempty)
    (hl : IsLocallyClosed Z) : ∃ x : RationalPointOver f, x.pt ∈ Z := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints hZ hl
  obtain ⟨x, rfl⟩ := exists_rationalPointOver_of_isClosed f hc
  exact ⟨x, hy⟩

abbrev residueFieldAlgebra₂ (f : X ⟶ Sp κ) (x : X) : Algebra κ (X.residueField x) :=
  ((Scheme.ΓSpecIso (.of κ)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x).hom.toAlgebra

theorem fromSpecResidueField_comp_eq_spm (f : X ⟶ Sp κ) (x : X) : X.fromSpecResidueField x ≫ f =
    @specMapOfRingHom₂ κ (X.residueField x) _ _ (@algebraMap κ (X.residueField x) _ _ (residueFieldAlgebra₂ f x)) := by
  have h1 : f = X.toSpecΓ ≫ Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (.of κ)).inv := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
      Category.comp_id]
  have h2 : X.fromSpecStalk x ≫ f = Spec.map ((Scheme.ΓSpecIso (.of κ)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial) := by
    conv_lhs => rw [h1]
    rw [← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, Spec.map_comp, Spec.map_comp, Category.assoc]
  change Spec.map (X.residue x) ≫ X.fromSpecStalk x ≫ f = Spec.map ((Scheme.ΓSpecIso (.of κ)).inv ≫ f.appTop ≫ X.presheaf.germ ⊤ x trivial ≫ X.residue x)
  rw [h2, ← Spec.map_comp]
  simp only [Category.assoc]

theorem trLe_iff (f : X ⟶ Sp κ) (T : Set X) (d : ℕ) : TrLe f T d ↔
    ∀ x ∈ T, @Algebra.trdeg κ (X.residueField x) _ _ (residueFieldAlgebra₂ f x) ≤ d := by
  refine ⟨fun h x hx => ?_, fun h Ω _ _ x hx hp hr => ?_⟩
  · letI := residueFieldAlgebra₂ f x
    exact h (X.residueField x) (X.fromSpecResidueField x) (fromSpecResidueField_comp_eq_spm f x) inferInstance
      (by rw [Scheme.range_fromSpecResidueField]; exact Set.singleton_subset_iff.2 hx)
  · have hm := hr ⟨closedPoint Ω, rfl⟩
    letI := residueFieldAlgebra₂ f (x (closedPoint Ω))
    refine (EtaleDuality.TranscendenceDegreeSpecialization.spec_trdeg (L := X.residueField (x (closedPoint Ω))) f x (X.fromSpecResidueField _) hx (fromSpecResidueField_comp_eq_spm f _) ?_).trans (h _ hm)
    rw [Scheme.fromSpecResidueField_apply]

theorem trLe_dim (f : X ⟶ Sp κ) [LocallyOfFiniteType f] (T : Set X) (d : ℕ) : TrLe f T d ↔
    ∀ x ∈ T, topologicalKrullDim (closure ({x} : Set X)) ≤ d := by
  rw [trLe_iff]
  refine forall₂_congr fun x _ => ?_
  rw [← toENat_trdeg_residueField_eq_topologicalKrullDim_closure f x, ← Cardinal.toENat_le_natCast]
  norm_cast

theorem dim_succ_le {X : Type*} [TopologicalSpace X] {T E : Set X} (hT : IsClosed T) (hE : IsClosed E)
    (hi : IsIrreducible E) (h : T ⊂ E) : topologicalKrullDim T + 1 ≤ topologicalKrullDim X := by
  rcases isEmpty_or_nonempty (IrreducibleCloseds T) with he | he
  · rw [topologicalKrullDim, Order.krullDim_eq_bot, WithBot.bot_add]; exact bot_le
  have hind : Topology.IsInducing (Subtype.val : T → X) := Topology.IsInducing.subtypeVal
  let g := IrreducibleCloseds.map (Subtype.val : T → X) hind.continuous
  have hg : StrictMono g := IrreducibleCloseds.map_strictMono_of_isInducing hind
  let e : IrreducibleCloseds X := ⟨E, hi, hE⟩
  have hle : ∀ c, g c < e := fun c => by
    have h1 : (g c : Set X) ⊆ T := by
      rw [IrreducibleCloseds.coe_map]
      exact closure_minimal (by rintro _ ⟨y, -, rfl⟩; exact y.2) hT
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.1 (h1.trans h.1)) fun hc => h.2 ?_
    have : (g c : Set X) = E := congrArg _ hc
    exact this ▸ h1
  let φ : WithTop (IrreducibleCloseds T) → IrreducibleCloseds X := fun c => c.recTopCoe e g
  have hφ : StrictMono φ := by
    intro a b hab
    induction b using WithTop.recTopCoe with
    | top =>
      obtain ⟨a, rfl⟩ := WithTop.ne_top_iff_exists.1 hab.ne
      exact hle a
    | coe b =>
      induction a using WithTop.recTopCoe with
      | top => exact absurd hab (by simp)
      | coe a => exact hg (WithTop.coe_lt_coe.1 hab)
  rw [topologicalKrullDim, ← Order.krullDim_WithTop]
  exact Order.krullDim_le_of_strictMono φ hφ

theorem exists_sub {C : SmallScheme₂} (T : Set C) (hT : IsClosed T) :
    ∃ (S : SmallScheme₂) (i : S ⟶ C), IsClosedImmersion i ∧ Set.range i = T := by
  let I := Scheme.IdealSheafData.vanishingIdeal (X := C) ⟨T, hT⟩
  exact ⟨I.subscheme, I.subschemeι, inferInstance, by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]; rfl⟩

variable [IsAlgClosed κ]

theorem fin_sub {X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f] {Z : Set X} (hZ : IsClosed Z)
    (hi : IsPreirreducible Z) (hf : {x : RationalPointOver f | x.pt ∈ Z}.Finite) : Z.Subsingleton := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have h1 : (Z ∩ closedPoints X).Finite := (hf.image RationalPointOver.pt).subset fun y hy => by
    obtain ⟨x, rfl⟩ := exists_rationalPointOver_of_isClosed f hy.2
    exact ⟨x, hy.1, rfl⟩
  have h2 : IsClosed (Z ∩ closedPoints X) := by
    have : IsClosed (⋃ y ∈ Z ∩ closedPoints X, ({y} : Set X)) := h1.isClosed_biUnion fun y hy => hy.2
    rwa [Set.biUnion_of_singleton] at this
  have h3 : Z = Z ∩ closedPoints X := by
    have := JacobsonSpace.closure_inter_closedPoints_eq_closure hZ.isLocallyClosed
    rwa [h2.closure_eq, hZ.closure_eq, eq_comm] at this
  have h4 : Z.Finite := h3 ▸ h1
  have := subsingleton_image_closure_of_finite_of_isPreirreducible (f := id) hZ.isLocallyClosed hi continuous_id
    IsClosedMap.id (by simpa using h4)
  simpa [hZ.closure_eq] using this

theorem dim_range {S C : SmallScheme₂} (i : S ⟶ C) [IsClosedImmersion i] :
    topologicalKrullDim S = topologicalKrullDim (Set.range i) :=
  IsHomeomorph.topologicalKrullDim_eq _ i.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph

theorem fib_dim {C X : SmallScheme₂} (fC : C ⟶ Sp κ) [LocallyOfFiniteType fC] (fX : X ⟶ Sp κ) [LocallyOfFiniteType fX]
    (o : C ⟶ X) (ho : o ≫ fX = fC) {T : Set C} (hT : IsClosed T) (hi : IsIrreducible T) (x : RationalPointOver fC) (hx : x.pt ∈ T)
    (hf : {y : RationalPointOver fC | y.pt ∈ T ∧ o y.pt = o x.pt}.Finite) :
    topologicalKrullDim T ≤ topologicalKrullDim (closure (o '' T)) := by
  obtain ⟨S, i, hc, rfl⟩ := exists_sub T hT
  have hemb := i.isClosedEmbedding
  have : IrreducibleSpace S := by
    rw [irreducibleSpace_def]
    have h1 : (Set.univ : Set S).Nonempty := by obtain ⟨_, y, rfl⟩ := hi.1; exact ⟨y, trivial⟩
    refine ⟨h1, fun u v hu hv ⟨a, _, ha⟩ ⟨b, _, hb⟩ => ?_⟩
    obtain ⟨u', hu', rfl⟩ := hemb.isInducing.isOpen_iff.1 hu
    obtain ⟨v', hv', rfl⟩ := hemb.isInducing.isOpen_iff.1 hv
    obtain ⟨_, ⟨y, rfl⟩, h⟩ := hi.2 u' v' hu' hv' ⟨_, ⟨a, rfl⟩, ha⟩ ⟨_, ⟨b, rfl⟩, hb⟩
    exact ⟨y, trivial, h⟩
  have hyc : IsClosed {o x.pt} := pt_closed fX ⟨x.1 ≫ o, by rw [Category.assoc, ho, x.2]⟩
  obtain ⟨x', hx'⟩ := hx
  obtain ⟨Z, hxZ, hZf, hZi, hZc, hd⟩ := exists_isIrreducible_topologicalKrullDim_le_add_of_apply_eq_of_isClosed_singleton
    (i ≫ fC) fX (i ≫ o) (by rw [Category.assoc, ho]) hyc (x := x') (by simp [hx'])
  have hZ' : (i '' Z).Subsingleton := by
    refine fin_sub fC (hemb.isClosedMap _ hZc) (hZi.image _ i.continuous.continuousOn).2 (hf.subset ?_)
    rintro y ⟨z, hz, hzy⟩
    refine ⟨⟨z, hzy⟩, ?_⟩
    have := hZf hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Scheme.Hom.comp_apply] at this
    rw [← hzy, this]
  have hZs : Subsingleton Z := ⟨fun a b => Subtype.ext (hemb.injective (hZ' ⟨_, a.2, rfl⟩ ⟨_, b.2, rfl⟩))⟩
  have hZ0 : topologicalKrullDim Z ≤ 0 := topologicalKrullDim_zero_of_discreteTopology _
  rw [← dim_range, ← Set.range_comp]
  refine hd.trans ?_
  have e : Set.range (i ≫ o) = Set.range (o ∘ i) := by ext; simp
  rw [e]
  exact (add_le_add hZ0 le_rfl).trans (zero_add _).le
end MiddleDegreeVanishing.HeckeCorrespondence.GroundPointFibreDim
end
end
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace ResidueFieldHeightDim
variable {R B M : Type} [CommRing R] [CommRing B] [AddCommGroup M] [Module R M] [Algebra R B] [IsLocalRing B]
  (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime B p]

include p in
theorem fractionMod (t : ResidueField B ⊗[R] M) : ∃ w : R, w ∉ p ∧ ∃ m : M, w • t = 1 ⊗ₜ m := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, fun h => (‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).2 h)), 0, by simp⟩
  | tmul k s0 =>
    obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective k
    obtain ⟨⟨r, w⟩, hw⟩ := IsLocalization.surj p.primeCompl b
    refine ⟨w, w.2, r • s0, ?_⟩
    rw [TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    congr 1
    have h1 : (w : R) • residue B b = residue B (b * algebraMap R B w) := by
      rw [Algebra.smul_def, map_mul, mul_comm]; rfl
    rw [h1, hw, Algebra.smul_def, mul_one]; rfl
  | add x y hx hy =>
    obtain ⟨w1, h1, s1, e1⟩ := hx
    obtain ⟨w2, h2, s2, e2⟩ := hy
    refine ⟨w1 * w2, fun h => (‹p.IsPrime›.mem_or_mem h).elim h1 h2, w2 • s1 + w1 • s2, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, ← e1, ← e2, smul_add,
      mul_comm, mul_smul, mul_comm, mul_smul, smul_comm w1 w2]

include p in
theorem residueNe {w : R} (hw : w ∉ p) : algebraMap R (ResidueField B) w ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply R B (ResidueField B)]
  intro h
  exact hw ((IsLocalization.AtPrime.to_map_mem_maximal_iff B p w).1 ((residue_eq_zero_iff _).1 h))

include p in
theorem fibreBound [Module.Finite R M] : ∃ a : R, a ∉ p ∧ ∀ (K : Type) [Field K] [Algebra R K],
    algebraMap R K a ≠ 0 → Module.finrank K (K ⊗[R] M) ≤ Module.finrank (ResidueField B) (ResidueField B ⊗[R] M) := by
  set K0 := ResidueField B
  set d := Module.finrank K0 (K0 ⊗[R] M)
  have : Module.Free K0 (K0 ⊗[R] M) := Module.Free.of_divisionRing K0 _
  let bs := Module.finBasis K0 (K0 ⊗[R] M)
  choose w hw m hm using fun j => fractionMod (B := B) p (bs j)
  have hspan : Submodule.span K0 (Set.range fun j => (1 : K0) ⊗ₜ[R] m j) = ⊤ := by
    rw [eq_top_iff, ← bs.span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have h1 : bs j = (algebraMap R K0 (w j))⁻¹ • ((1 : K0) ⊗ₜ[R] m j) := by
      rw [← hm j, ← algebraMap_smul K0 (w j) (bs j), smul_smul, inv_mul_cancel₀ (residueNe p (hw j)), one_smul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  set N := Submodule.span R (Set.range m)
  have hsub : Subsingleton (K0 ⊗[R] (M ⧸ N)) := by
    have hz : LinearMap.baseChange K0 N.mkQ = 0 := by
      refine LinearMap.ext_on_range (v := fun j => (1 : K0) ⊗ₜ[R] m j) hspan fun j => ?_
      simp only [LinearMap.baseChange_tmul, Submodule.mkQ_apply, LinearMap.zero_apply]
      rw [(Submodule.Quotient.mk_eq_zero N).2 (Submodule.subset_span ⟨j, rfl⟩), TensorProduct.tmul_zero]
    have hs : Function.Surjective (LinearMap.baseChange K0 N.mkQ) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective _ N.mkQ_surjective
    refine ⟨fun x y => ?_⟩
    obtain ⟨x, rfl⟩ := hs x
    obtain ⟨y, rfl⟩ := hs y
    rw [hz]; rfl
  have hB : Subsingleton (B ⊗[R] (M ⧸ N)) := by
    rw [← IsLocalRing.subsingleton_tensorProduct (R := B)]
    exact (TensorProduct.AlgebraTensorModule.cancelBaseChange R B K0 K0 (M ⧸ N)).toEquiv.subsingleton
  have hloc : IsLocalizedModule p.primeCompl (TensorProduct.mk R B (M ⧸ N) 1) :=
    (isLocalizedModule_iff_isBaseChange p.primeCompl B _).2 (TensorProduct.isBaseChange R (M ⧸ N) B)
  have hann : ∀ x : M ⧸ N, ∃ s : p.primeCompl, s • x = 0 := fun x =>
    (IsLocalizedModule.eq_zero_iff p.primeCompl (TensorProduct.mk R B (M ⧸ N) 1)).1 (Subsingleton.elim _ _)
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M ⧸ N)
  choose s hs using fun i => hann (g i)
  let a : p.primeCompl := ∏ i, s i
  have ha : ∀ x : M ⧸ N, (a : R) • x = 0 := by
    have h1 : ∀ i, (a : R) • g i = 0 := fun i => by
      have : s i ∣ a := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      obtain ⟨c, hc⟩ := this
      change a • g i = 0
      rw [hc, mul_comm, mul_smul, hs i, smul_zero]
    intro x
    have hx : x ∈ Submodule.span R (Set.range g) := hg ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨i, rfl⟩ := h; exact h1 i
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  refine ⟨a, a.2, fun K _ _ hK => ?_⟩
  set W := Submodule.span K (Set.range fun j => (1 : K) ⊗ₜ[R] m j)
  have hN : ∀ x ∈ N, (1 : K) ⊗ₜ[R] x ∈ W := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨j, rfl⟩ := h; exact Submodule.subset_span ⟨j, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [TensorProduct.tmul_add]; exact W.add_mem hx hy
    | smul r x _ hx =>
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K r]
      exact W.smul_mem _ hx
  have htop : W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    induction y using TensorProduct.induction_on with
    | zero => exact W.zero_mem
    | add x y hx hy => exact W.add_mem (hx trivial) (hy trivial)
    | tmul k x =>
      have h1 : (a : R) • x ∈ N := (Submodule.Quotient.mk_eq_zero N).1 (ha (Submodule.Quotient.mk x))
      have h2 : k ⊗ₜ[R] x = (k * (algebraMap R K a)⁻¹) • ((1 : K) ⊗ₜ[R] ((a : R) • x)) := by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K (a : R), smul_smul, mul_assoc, inv_mul_cancel₀ hK, mul_one,
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h2]
      exact W.smul_mem _ (hN _ h1)
  calc Module.finrank K (K ⊗[R] M) = Module.finrank K W := by rw [htop, finrank_top]
    _ ≤ Fintype.card (Fin d) := finrank_range_le_card _
    _ = d := by simp

theorem topDimEq (α : Type) [TopologicalSpace α] [QuasiSober α] [T0Space α] :
    topologicalKrullDim α = @Order.krullDim α (specializationPreorder α) := by
  letI := specializationOrder α
  exact Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints

theorem dimLeHeight {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] [QuasiSober Y] [T0Space Y] (f : Y → X)
    (hf : Topology.IsInducing f) (t : Y) (ht : ∀ y, t ⤳ y) :
    topologicalKrullDim Y ≤ @Order.height X (specializationPreorder X) (f t) := by
  letI := specializationOrder Y
  letI := specializationPreorder X
  letI : OrderTop Y := { top := t, le_top := ht }
  have hmono : StrictMono f := fun a b hab =>
    lt_iff_le_not_ge.2 ⟨hf.specializes_iff.2 hab.le, fun h => hab.not_ge (hf.specializes_iff.1 h)⟩
  rw [topDimEq, ← Order.height_top_eq_krullDim]
  exact WithBot.coe_le_coe.2 (Order.height_le_height_apply_of_strictMono f hmono ⊤)

theorem dimAdd {X : SmallScheme₂} (z : X) :
    topologicalKrullDim (closure ({z} : Set X)) + ringKrullDim (X.presheaf.stalk z) ≤ topologicalKrullDim X := by
  have hemb : Topology.IsClosedEmbedding (Subtype.val : closure ({z} : Set X) → X) :=
    isClosed_closure.isClosedEmbedding_subtypeVal
  have : QuasiSober (closure ({z} : Set X)) := hemb.quasiSober
  have : Nonempty X := ⟨z⟩
  have h1 := dimLeHeight (Subtype.val : closure ({z} : Set X) → X) Topology.IsInducing.subtypeVal ⟨z, subset_closure rfl⟩
    (fun y => (Topology.IsInducing.subtypeVal.specializes_iff).1 (specializes_iff_mem_closure.2 y.2))
  have h3 : ((Order.height z + Order.coheight z : ℕ∞) : WithBot ℕ∞) ≤ Order.krullDim X := by
    rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty (α := X)]
    exact WithBot.coe_le_coe.2 (le_iSup (fun a : X => Order.height a + Order.coheight a) z)
  rw [ringKrullDim_stalk_eq_coheight, topDimEq X]
  refine le_trans ?_ h3
  rw [WithBot.coe_add]
  exact add_le_add_left h1 _

end ResidueFieldHeightDim
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace FrobeniusResidueSurjective
variable {κ : Type} [Field κ] {X : SmallScheme₂}

def FrobeniusConditionOnLocalPoints (q : ℕ) (f : X ⟶ Sp κ) (F : X ⟶ X) : Prop :=
  ∀ (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] [Algebra κ T] (σ : T →+* T) (x₁ x₂ : Sp T ⟶ X),
    (∀ a, σ a = a ^ q) → x₁ ≫ f = specMapOfRingHom₂ (algebraMap κ T) → x₂ ≫ f = specMapOfRingHom₂ (algebraMap κ T) → x₁ ≫ F = x₂ ≫ F →
    specMapOfRingHom₂ σ ≫ x₁ = specMapOfRingHom₂ σ ≫ x₂

theorem frobEq {q : ℕ} [Fact q.Prime] [CharP κ q] {f : X ⟶ Sp κ} {F : X ⟶ X} (hF : FrobeniusConditionOnLocalPoints q f F) (hFf : F ≫ f = f)
    (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (x₁ x₂ : Sp T ⟶ X) (h : x₁ ≫ F = x₂ ≫ F) :
    ∃ σ : T →+* T, (∀ a, σ a = a ^ q) ∧ specMapOfRingHom₂ σ ≫ x₁ = specMapOfRingHom₂ σ ≫ x₂ := by
  letI : Algebra κ T := (Spec.preimage (x₁ ≫ f)).hom.toAlgebra
  have h1 : x₁ ≫ f = specMapOfRingHom₂ (algebraMap κ T) := by
    rw [← Spec.map_preimage (x₁ ≫ f)]; rfl
  have h2 : x₂ ≫ f = specMapOfRingHom₂ (algebraMap κ T) := by
    rw [← h1, ← hFf, ← Category.assoc, ← h, Category.assoc]
  have : CharP T q := charP_of_injective_algebraMap (algebraMap κ T).injective q
  have : ExpChar T q := ExpChar.prime Fact.out
  exact ⟨frobenius T q, fun a => frobenius_def q a, hF T _ x₁ x₂ (fun a => frobenius_def q a) h1 h2 h⟩

theorem frobEqField {q : ℕ} [Fact q.Prime] [CharP κ q] {f : X ⟶ Sp κ} {F : X ⟶ X} (hF : FrobeniusConditionOnLocalPoints q f F) (hFf : F ≫ f = f)
    (T : Type) [Field T] (x₁ x₂ : Sp T ⟶ X) (h : x₁ ≫ F = x₂ ≫ F) :
    ∃ σ : T →+* T, (∀ a, σ a = a ^ q) ∧ specMapOfRingHom₂ σ ≫ x₁ = specMapOfRingHom₂ σ ≫ x₂ := frobEq hF hFf T x₁ x₂ h

theorem pointInj {q : ℕ} [Fact q.Prime] [CharP κ q] {f : X ⟶ Sp κ} {F : X ⟶ X} (hF : FrobeniusConditionOnLocalPoints q f F) (hFf : F ≫ f = f)
    {z₁ z₂ : X} (h : F z₁ = F z₂) : z₁ = z₂ := by
  let g₁ := X.fromSpecResidueField z₁ ≫ F
  let g₂ := X.fromSpecResidueField z₂ ≫ F
  let a₁ : Spec (X.residueField z₁) := closedPoint _
  let a₂ : Spec (X.residueField z₂) := closedPoint _
  have hh : g₁ a₁ = g₂ a₂ := by simp [g₁, g₂, h]
  obtain ⟨u, hu₁, hu₂⟩ := Scheme.Pullback.exists_preimage_pullback a₁ a₂ hh
  let P := pullback g₁ g₂
  let x₁ := P.fromSpecResidueField u ≫ pullback.fst g₁ g₂ ≫ X.fromSpecResidueField z₁
  let x₂ := P.fromSpecResidueField u ≫ pullback.snd g₁ g₂ ≫ X.fromSpecResidueField z₂
  have hx : x₁ ≫ F = x₂ ≫ F := by
    simp only [x₁, x₂, Category.assoc]
    exact congrArg (P.fromSpecResidueField u ≫ ·) pullback.condition
  obtain ⟨σ, -, hσ⟩ := frobEqField hF hFf (P.residueField u) x₁ x₂ hx
  have e := congrArg (fun t => t (closedPoint (P.residueField u))) hσ
  simpa [x₁, x₂, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using e

theorem stalkFrob {q : ℕ} [Fact q.Prime] [CharP κ q] {f : X ⟶ Sp κ} {F : X ⟶ X} (hF : FrobeniusConditionOnLocalPoints q f F) (hFf : F ≫ f = f)
    (z : X) (T : Type) [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (ψ₁ ψ₂ : X.presheaf.stalk z →+* T)
    (h : ψ₁.comp (F.stalkMap z).hom = ψ₂.comp (F.stalkMap z).hom) (a : X.presheaf.stalk z) : ψ₁ a ^ q = ψ₂ a ^ q := by
  let x₁ := specMapOfRingHom₂ ψ₁ ≫ X.fromSpecStalk z
  let x₂ := specMapOfRingHom₂ ψ₂ ≫ X.fromSpecStalk z
  have hx : x₁ ≫ F = x₂ ≫ F := by
    simp only [x₁, x₂, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk]
    simp only [specMapOfRingHom₂, ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext b; exact RingHom.congr_fun h b
  obtain ⟨σ, hσ, he⟩ := frobEq hF hFf T x₁ x₂ hx
  have h2 : specMapOfRingHom₂ σ ≫ specMapOfRingHom₂ ψ₁ = specMapOfRingHom₂ σ ≫ specMapOfRingHom₂ ψ₂ := by
    rw [← cancel_mono (X.fromSpecStalk z)]
    simpa only [Category.assoc, x₁, x₂] using he
  have h3 : σ.comp ψ₁ = σ.comp ψ₂ := by
    have := Spec.map_injective (by simpa only [specMapOfRingHom₂, ← Spec.map_comp] using h2)
    exact CommRingCat.hom_ext_iff.1 this
  have := RingHom.congr_fun h3 a
  simpa [hσ] using this

theorem ptEq [IsAlgClosed κ] {f : X ⟶ Sp κ} [IsSeparated f] [LocallyOfFiniteType f] {F : X ⟶ X} (S : X ≅ X) {SS : Set X}
    (hFf : F ≫ f = f) (hSf : S.hom ≫ f = f) (hSS : IsClosed SS)
    (hF2 : ∀ x : RationalPointOver f, x.pt ∈ SS → x.1 ≫ F ≫ F = x.1 ≫ S.hom) {z : X} (hz : z ∈ SS) :
    X.fromSpecResidueField z ≫ F ≫ F = X.fromSpecResidueField z ≫ S.hom := by
  have h : (F ≫ F) ≫ f = S.hom ≫ f := by simp [hFf, hSf]
  let Δ := pullback.diagonal f
  let φ' : X ⟶ pullback f f := pullback.lift (F ≫ F) S.hom h
  let i := pullback.fst φ' Δ
  let j := pullback.snd φ' Δ
  have hij : i ≫ φ' = j ≫ Δ := pullback.condition
  have e1 : φ' ≫ pullback.fst f f = F ≫ F := pullback.lift_fst _ _ _
  have e2 : φ' ≫ pullback.snd f f = S.hom := pullback.lift_snd _ _ _
  have d1 : Δ ≫ pullback.fst f f = 𝟙 _ := pullback.diagonal_fst f
  have d2 : Δ ≫ pullback.snd f f = 𝟙 _ := pullback.diagonal_snd f
  have h1 : i ≫ F ≫ F = j := by
    rw [← e1, ← Category.assoc, hij, Category.assoc, d1, Category.comp_id]
  have h2 : i ≫ S.hom = j := by
    rw [← e2, ← Category.assoc, hij, Category.assoc, d2, Category.comp_id]
  have hc : ∀ x : RationalPointOver f, x.pt ∈ SS → x.pt ∈ Set.range i := fun x hx => by
    have h3 : x.1 ≫ φ' = (x.1 ≫ S.hom) ≫ Δ := by
      apply pullback.hom_ext
      · rw [Category.assoc, e1, Category.assoc, d1, Category.comp_id]; exact hF2 x hx
      · rw [Category.assoc, e2, Category.assoc, d2, Category.comp_id]
    refine ⟨pullback.lift x.1 (x.1 ≫ S.hom) h3 (closedPoint κ), ?_⟩
    have h4 : pullback.lift x.1 (x.1 ≫ S.hom) h3 ≫ i = x.1 := pullback.lift_fst _ _ _
    exact congrArg (fun t => t (closedPoint κ)) h4
  have hSr : SS ⊆ Set.range i := by
    have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
    rw [← JacobsonSpace.closure_inter_closedPoints hSS]
    refine closure_minimal (fun w hw => ?_) i.isClosedEmbedding.isClosed_range
    obtain ⟨x, rfl⟩ := GroundPointFibreDim.exists_rationalPointOver_of_isClosed f hw.2
    exact hc x hw.1
  obtain ⟨g', hg', -⟩ := IsClosedImmersion.existsUnique_comp_eq_of_range_subset_of_isReduced i
    (X.fromSpecResidueField z) (by rw [Scheme.range_fromSpecResidueField]; exact Set.singleton_subset_iff.2 (hSr hz))
  rw [← hg', Category.assoc, Category.assoc, h1, h2]

theorem resSurj [IsAlgClosed κ] {f : X ⟶ Sp κ} [IsSeparated f] [LocallyOfFiniteType f] {F : X ⟶ X} (S : X ≅ X) {SS : Set X}
    (hFf : F ≫ f = f) (hSf : S.hom ≫ f = f) (hSS : IsClosed SS)
    (hF2 : ∀ x : RationalPointOver f, x.pt ∈ SS → x.1 ≫ F ≫ F = x.1 ≫ S.hom) {z : X} (hz : z ∈ SS) :
    Function.Surjective (ResidueField.map (F.stalkMap z).hom) := by
  have hg := ptEq S hFf hSf hSS hF2 hz
  have hpt : F (F z) = S.hom z := by
    have := congrArg (fun t => t (closedPoint (X.residueField z))) hg
    simpa [Scheme.fromSpecResidueField_apply] using this
  have key : ∀ p, F (F z) = p → ∃ τ : X.presheaf.stalk p ⟶ X.presheaf.stalk (F z),
      Spec.map τ ≫ X.fromSpecStalk p = X.fromSpecStalk (F z) ≫ F := by
    rintro _ rfl; exact ⟨F.stalkMap (F z), Scheme.SpecMap_stalkMap_fromSpecStalk F⟩
  obtain ⟨τ, hτ⟩ := key _ hpt
  have heq : S.hom.stalkMap z ≫ X.residue z = τ ≫ F.stalkMap z ≫ X.residue z := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (S.hom z))]
    simp only [Spec.map_comp, Category.assoc, hτ, Scheme.SpecMap_stalkMap_fromSpecStalk]
    simp only [Scheme.SpecMap_stalkMap_fromSpecStalk_assoc]
    simpa [Scheme.fromSpecResidueField] using hg.symm
  intro t
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective t
  have hbij : Function.Bijective (S.hom.stalkMap z).hom := ConcreteCategory.bijective_of_isIso _
  obtain ⟨b, rfl⟩ := hbij.2 a
  refine ⟨residue _ (τ.hom b), ?_⟩
  rw [ResidueField.map_residue]
  exact (congrArg (fun u => u.hom b) heq).symm

end FrobeniusResidueSurjective
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TensorProduct
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace FibreRankLength
variable {κ : Type} [Field κ] {X : SmallScheme₂}

theorem finrankLeFibre {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R κ]
    [Module.Finite R S] [Algebra κ T] [Module.Finite κ T] (ρ : S →+* T) (hρ : Epi (CommRingCat.ofHom ρ))
    (hc : ∀ r, ρ (algebraMap R S r) = algebraMap κ T (algebraMap R κ r)) :
    Module.finrank κ T ≤ Module.finrank κ (κ ⊗[R] S) := by
  letI : Algebra R T := ((algebraMap κ T).comp (algebraMap R κ)).toAlgebra
  have : IsScalarTower R κ T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρA : S →ₐ[R] T := { ρ with commutes' := hc }
  let Ψ : κ ⊗[R] S →ₐ[κ] T := Algebra.TensorProduct.lift (Algebra.ofId κ T) ρA fun _ _ => Commute.all _ _
  have hfac : CommRingCat.ofHom (Algebra.TensorProduct.includeRight : S →ₐ[R] κ ⊗[R] S).toRingHom ≫
      CommRingCat.ofHom Ψ.toRingHom = CommRingCat.ofHom ρ := by
    ext s; simp [Ψ, ρA]
  have : Epi (CommRingCat.ofHom Ψ.toRingHom) := epi_of_epi_fac hfac
  have hfin : (CommRingCat.ofHom Ψ.toRingHom).hom.Finite := by
    refine RingHom.Finite.of_comp_finite (f := algebraMap κ (κ ⊗[R] S)) ?_
    have : Ψ.toRingHom.comp (algebraMap κ (κ ⊗[R] S)) = algebraMap κ T := Ψ.comp_algebraMap
    rw [CommRingCat.hom_ofHom, this]
    exact RingHom.finite_algebraMap.2 inferInstance
  have hs : Function.Surjective Ψ := RingHom.surjective_of_epi_of_finite _ hfin
  exact LinearMap.finrank_le_finrank_of_surjective (f := Ψ.toLinearMap) hs

theorem affLift {T : Type} [CommRing T] {V : X.Opens} (hV : IsAffineOpen V) (u : Sp T ⟶ X)
    (hu : Set.range u ⊆ V) : ∃ ρ : Γ(X, V) ⟶ CommRingCat.of T, Spec.map ρ ≫ hV.fromSpec = u := by
  have hr : Set.range u ⊆ Set.range hV.fromSpec := by rw [hV.range_fromSpec]; exact hu
  refine ⟨Spec.preimage (IsOpenImmersion.lift hV.fromSpec u hr), ?_⟩
  rw [Spec.map_preimage, IsOpenImmersion.lift_fac]

theorem pointFibre {f : X ⟶ Sp κ} (F : X ⟶ X) [IsFinite F] {V : X.Opens} (hV : IsAffineOpen V) (x' : RationalPointOver f)
    (χ : Γ(X, V) ⟶ CommRingCat.of κ) (hχ : Spec.map χ ≫ hV.fromSpec = x'.1)
    [Algebra Γ(X, V) Γ(X, F ⁻¹ᵁ V)] (hS : algebraMap Γ(X, V) Γ(X, F ⁻¹ᵁ V) = (F.app V).hom)
    [Module.Finite Γ(X, V) Γ(X, F ⁻¹ᵁ V)] [Algebra Γ(X, V) κ] (hκ : algebraMap Γ(X, V) κ = χ.hom)
    (T : Type) [CommRing T] [Algebra κ T] [Module.Finite κ T] (x : Sp T ⟶ X) [Mono x]
    (hxF : x ≫ F = specMapOfRingHom₂ (algebraMap κ T) ≫ x'.1) :
    Module.finrank κ T ≤ Module.finrank κ (κ ⊗[Γ(X, V)] Γ(X, F ⁻¹ᵁ V)) := by
  have hpt : ∀ t : Sp κ, x'.1 t ∈ V := fun t => by
    rw [← hχ, Scheme.Hom.comp_apply]
    have : hV.fromSpec (Spec.map χ t) ∈ Set.range hV.fromSpec := ⟨_, rfl⟩
    rwa [hV.range_fromSpec] at this
  have hr : Set.range x ⊆ (F ⁻¹ᵁ V : X.Opens) := by
    rintro _ ⟨t, rfl⟩
    have : (x ≫ F) t ∈ V := by rw [hxF, Scheme.Hom.comp_apply]; exact hpt _
    simpa using this
  have hU := hV.preimage F
  obtain ⟨ρ, hρ⟩ := affLift hU x hr
  have hepi : Epi ρ := ⟨fun {W} g₁ g₂ h => by
    apply Spec.map_injective
    rw [← cancel_mono x, ← hρ]
    simp only [← Category.assoc, ← Spec.map_comp, h]⟩
  have hcomp : F.app V ≫ ρ = χ ≫ CommRingCat.ofHom (algebraMap κ T) := by
    apply Spec.map_injective
    rw [← cancel_mono hV.fromSpec, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, hχ,
      Scheme.Hom.app_eq_appLE, IsAffineOpen.SpecMap_appLE_fromSpec F hV hU le_rfl, ← Category.assoc, hρ, hxF]
  refine finrankLeFibre ρ.hom (by simpa using hepi) fun r => ?_
  rw [hS, hκ]
  exact congrArg (fun u => u.hom r) hcomp

theorem lenAt [IsAlgClosed κ] {q c e : ℕ} [Fact q.Prime] [CharP κ q] {f : X ⟶ Sp κ} [IsSeparated f]
    [LocallyOfFiniteType f] {F : X ⟶ X} [IsFinite F] (S : X ≅ X) {SS : Set X} {Sg : Set (RationalPointOver f)}
    (hFf : F ≫ f = f) (hSf : S.hom ≫ f = f) (hSS : IsClosed SS)
    (hF2 : ∀ x : RationalPointOver f, x.pt ∈ SS → x.1 ≫ F ≫ F = x.1 ≫ S.hom) (hd : Dense (RationalPointOver.pt '' Sg))
    (hSg : ∀ x' ∈ Sg, ∃ (T : Type) (_ : CommRing T) (_ : Algebra κ T) (_ : Module.Finite κ T) (x : Sp T ⟶ X),
      q ^ c ≤ Module.finrank κ T ∧ Mono x ∧ x ≫ F = specMapOfRingHom₂ (algebraMap κ T) ≫ x'.1)
    (hfr : FrobeniusResidueSurjective.FrobeniusConditionOnLocalPoints q f F) {z : X} (hz : z ∈ SS) (a : Fin e → X.presheaf.stalk z)
    (ha : maximalIdeal (X.presheaf.stalk z) = Ideal.span (Set.range a)) : c ≤ e := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  obtain ⟨V, hV, hzV⟩ : ∃ V : X.Opens, IsAffineOpen V ∧ F z ∈ V := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hp, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (F z)) isOpen_univ
    exact ⟨V, hV, hp⟩
  have hU := hV.preimage F
  let z' : V := ⟨F z, hzV⟩
  let zU : (F ⁻¹ᵁ V : X.Opens) := ⟨z, hzV⟩
  letI : Algebra Γ(X, V) Γ(X, F ⁻¹ᵁ V) := (F.app V).hom.toAlgebra
  have : Module.Finite Γ(X, V) Γ(X, F ⁻¹ᵁ V) := F.finite_app V hV
  letI : Algebra Γ(X, F ⁻¹ᵁ V) (X.presheaf.stalk z) := X.presheaf.algebra_section_stalk zU
  have : IsLocalization.AtPrime (X.presheaf.stalk z) (hU.primeIdealOf zU).asIdeal := hU.isLocalization_stalk zU
  letI : Algebra Γ(X, V) (X.presheaf.stalk (F z)) := X.presheaf.algebra_section_stalk z'
  have : IsLocalization.AtPrime (X.presheaf.stalk (F z)) (hV.primeIdealOf z').asIdeal := hV.isLocalization_stalk z'
  have hcm := IsAffineOpen.comap_primeIdealOf_appLE (f := F) (x := z) V hV (F ⁻¹ᵁ V) hU le_rfl hzV
  have hQ : (hU.primeIdealOf zU).asIdeal.comap (algebraMap Γ(X, V) Γ(X, F ⁻¹ᵁ V)) = (hV.primeIdealOf z').asIdeal := by
    have := congrArg PrimeSpectrum.asIdeal hcm
    rwa [← Scheme.Hom.app_eq_appLE] at this
  have hφ : ∀ r, (F.stalkMap z).hom (algebraMap Γ(X, V) (X.presheaf.stalk (F z)) r) =
      algebraMap Γ(X, F ⁻¹ᵁ V) (X.presheaf.stalk z) (algebraMap Γ(X, V) Γ(X, F ⁻¹ᵁ V) r) := fun r =>
    Scheme.Hom.germ_stalkMap_apply F V z hzV r
  have hun : ∀ Q' : Ideal Γ(X, F ⁻¹ᵁ V), Q'.IsPrime → Q'.comap (algebraMap Γ(X, V) Γ(X, F ⁻¹ᵁ V)) =
      (hV.primeIdealOf z').asIdeal → Q' = (hU.primeIdealOf zU).asIdeal := by
    intro Q' hQ' hc
    let pt : PrimeSpectrum Γ(X, F ⁻¹ᵁ V) := ⟨Q', hQ'⟩
    have h0 : Spec.map (F.app V) pt = hV.primeIdealOf z' := PrimeSpectrum.ext hc
    have h1 : F (hU.fromSpec pt) = F z := by
      have e1 := IsAffineOpen.SpecMap_appLE_fromSpec F hV hU le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at e1
      have e2 := congrArg (fun t => t pt) e1
      simp only [Scheme.Hom.comp_apply, h0, hV.fromSpec_primeIdealOf] at e2
      exact e2.symm
    have h2 := FrobeniusResidueSurjective.pointInj hfr hFf h1
    have h3 : pt = hU.primeIdealOf zU := hU.fromSpec.isOpenEmbedding.injective (h2.trans (hU.fromSpec_primeIdealOf zU).symm)
    exact congrArg PrimeSpectrum.asIdeal h3
  obtain ⟨a0, ha0, hbd⟩ := ResidueFieldHeightDim.fibreBound (R := Γ(X, V)) (B := X.presheaf.stalk (F z)) (M := Γ(X, F ⁻¹ᵁ V))
    (hV.primeIdealOf z').asIdeal
  have hmem : F z ∈ X.basicOpen a0 := by
    rw [Scheme.mem_basicOpen _ _ _ hzV]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ (hV.primeIdealOf z').asIdeal a0).2 ha0
  obtain ⟨_, hy, ⟨x', hx', rfl⟩⟩ := hd.inter_open_nonempty (X.basicOpen a0) (X.basicOpen a0).isOpen ⟨_, hmem⟩
  have hpt : ∀ t : Sp κ, t = closedPoint κ := fun t => Subsingleton.elim _ _
  have hr : Set.range x'.1 ⊆ V := by
    rintro _ ⟨t, rfl⟩
    rw [hpt t]
    exact X.basicOpen_le a0 hy
  obtain ⟨χ, hχ⟩ := affLift hV x'.1 hr
  letI : Algebra Γ(X, V) κ := χ.hom.toAlgebra
  have hne : algebraMap Γ(X, V) κ a0 ≠ 0 := by
    intro h0
    have h1 : hV.fromSpec (Spec.map χ (closedPoint κ)) ∈ X.basicOpen a0 := by
      have := congrArg (fun t => t (closedPoint κ)) hχ
      simp only [Scheme.Hom.comp_apply] at this
      rw [this]; exact hy
    have h2 : Spec.map χ (closedPoint κ) ∈ PrimeSpectrum.basicOpen a0 := by
      rw [← hV.fromSpec_preimage_basicOpen]; exact h1
    exact h2 (by change χ.hom a0 ∈ maximalIdeal κ; rw [show χ.hom a0 = 0 from h0]; exact zero_mem _)
  obtain ⟨T, _, _, _, x, hT, hmono, hxF⟩ := hSg x' hx'
  have hlen := hT.trans ((pointFibre F hV x' χ hχ rfl rfl T x hxF).trans (hbd κ hne))
  exact FrobeniusFibreLength.coreLen (hU.primeIdealOf zU).asIdeal (hV.primeIdealOf z').asIdeal (F.stalkMap z).hom hq hQ hφ hun
    (FrobeniusResidueSurjective.resSurj S hFf hSf hSS hF2 hz) (FrobeniusResidueSurjective.stalkFrob hfr hFf z) hlen a ha

end FibreRankLength

theorem lenDim : LenDim := by
  intro κ _ _ q _ _ n c m X f _ _ _ F _ S SS Sg hFf hSf hSS hmc hF2 hd hSg hfr
  have hsm : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : LocallyOfFiniteType f := inferInstance
  rw [GroundPointFibreDim.trLe_dim]
  intro z hz
  have hreg : IsRegularLocalRing (X.presheaf.stalk z) := Smooth.isRegularLocalRing_stalk (f := f) z
  have hfg : (maximalIdeal (X.presheaf.stalk z)).FG := IsNoetherian.noetherian _
  obtain ⟨s, hs, hsp⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank hfg
  set e := (maximalIdeal (X.presheaf.stalk z)).spanFinrank with he
  let eq := s.equivFinOfCardEq hs
  have hr : Set.range (fun i => (eq.symm i : X.presheaf.stalk z)) = s := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact (eq.symm i).2
    · intro hx; exact ⟨eq ⟨x, hx⟩, by simp⟩
  have hc : c ≤ e := FibreRankLength.lenAt S hFf hSf hSS hF2 hd hSg hfr hz (fun i => (eq.symm i : X.presheaf.stalk z))
    (by rw [hr]; exact hsp.symm)
  have hdim : topologicalKrullDim (closure ({z} : Set X)) + (e : WithBot ℕ∞) ≤ n := by
    have h1 := ResidueFieldHeightDim.dimAdd z
    rw [← IsRegularLocalRing.spanFinrank_maximalIdeal] at h1
    exact h1.trans (SmoothOfRelativeDimension.topologicalKrullDim_le f n)
  induction h : topologicalKrullDim (closure ({z} : Set X)) using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    rw [h] at hdim
    induction d using ENat.recTopCoe with
    | top =>
      exfalso
      have h2 : ((⊤ : ℕ∞) + (e : ℕ∞) : ℕ∞) ≤ (n : ℕ∞) := by
        have h3 : (((⊤ : ℕ∞) + (e : ℕ∞) : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
          rw [WithBot.coe_add]; exact_mod_cast hdim
        exact WithBot.coe_le_coe.1 h3
      rw [top_add] at h2
      exact ENat.coe_ne_top n (top_le_iff.1 h2)
    | coe d =>
      have : d + e ≤ n := by exact_mod_cast hdim
      have : d ≤ m := by omega
      exact_mod_cast this

end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing
noncomputable section
namespace MiddleDegreeVanishing
namespace FiniteOfFinitePoints
open _root_.UnitaryShimuraModels.ValuativeTestSquares HeckeCorrespondence HeckeCorrespondence.GroundPointFibreDim

theorem pts_finite {κ : Type} [Field κ] {W V : SmallScheme₂} (g : W ⟶ V) [IsFinite g] (v : Sp κ ⟶ V) :
    {y : Sp κ ⟶ W | y ≫ g = v}.Finite := by
  have hP : (Set.univ : Set ↥(show SmallScheme₂ from pullback g v)).Finite := by
    refine ((pullback.snd g v).finite_preimage_singleton (closedPoint κ)).subset fun z _ => ?_
    show (pullback.snd g v).base z = _
    exact Subsingleton.elim _ _
  have : Finite ↥(show SmallScheme₂ from pullback g v) := Set.finite_univ_iff.mp hP
  let e : {y : Sp κ ⟶ W // y ≫ g = v} → RationalPointOver (pullback.snd g v) := fun y =>
    ⟨pullback.lift y.1 (𝟙 _) (by rw [y.2, Category.id_comp]), pullback.lift_snd _ _ _⟩
  have he : Function.Injective fun y => (e y).pt := by
    intro y y' h
    have h' := congrArg Subtype.val (pt_inj _ h)
    apply Subtype.ext
    calc y.1 = (e y).1 ≫ pullback.fst g v := (pullback.lift_fst _ _ _).symm
      _ = (e y').1 ≫ pullback.fst g v := by rw [h']
      _ = y'.1 := pullback.lift_fst _ _ _
  exact Set.finite_coe_iff.mp (Finite.of_injective _ he)

theorem finite_rationalPoints_pullback {κ : Type} [Field κ] {C X T : SmallScheme₂} (c : C ⟶ X) (p : T ⟶ X) (s : Sp κ ⟶ T)
    (h : {z : Sp κ ⟶ C | z ≫ c = s ≫ p}.Finite) : {x : Sp κ ⟶ pullback c p | x ≫ pullback.snd c p = s}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x => x ≫ pullback.fst c p) (h.subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    show (x ≫ pullback.fst c p) ≫ c = s ≫ p
    rw [Category.assoc, pullback.condition, ← Category.assoc, Set.mem_ofPred_eq.mp hx]
  · intro x hx x' hx' e
    exact pullback.hom_ext e (Eq.trans (Set.mem_ofPred_eq.mp hx) (Eq.symm (Set.mem_ofPred_eq.mp hx')))

theorem fin_of_pts {κ : Type} [Field κ] [IsAlgClosed κ] {W X : SmallScheme₂} (f : X ⟶ Sp κ) [LocallyOfFiniteType f]
    (b : W ⟶ X) [IsProper b] (h : ∀ x : Sp κ ⟶ X, x ≫ f = 𝟙 _ → {y : Sp κ ⟶ W | y ≫ b = x}.Finite) : IsFinite b := by
  suffices LocallyQuasiFinite b from IsFinite.of_isProper_of_locallyQuasiFinite b
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ b.quasiFiniteLocus := by
    by_contra h'; push Not at h'; exact hne (eq_top_iff.mpr fun x _ => h' x)
  let Z : Set X := b.base '' (b.quasiFiniteLocus : Set W)ᶜ
  have hZ : IsClosed Z := b.isClosedMap _ b.quasiFiniteLocus.isOpen.isClosed_compl
  obtain ⟨y, x', hx', e⟩ := exists_rationalPointOver_mem_of_isLocallyClosed f (Z := Z) ⟨_, x, hx, rfl⟩ hZ.isLocallyClosed
  have hf := finite_fibre b y.1 (h y.1 y.2) (closedPoint κ)
  have e' : b x' = y.1 (closedPoint κ) := e
  rw [← e'] at hf
  exact hx' (quasiFiniteAt_of_finite_fibre b x' hf)

theorem fin_two {O K k : Type} [CommRing O] [IsLocalRing O] [Field K] [IsAlgClosed K] (σ : O →+* K)
    (hσ : Function.Injective σ) [Field k] [IsAlgClosed k] (ρ : O →+* k) [IsLocalHom ρ]
    (two : ∀ 𝔭 : Ideal O, 𝔭.IsPrime → 𝔭 = ⊥ ∨ 𝔭 = maximalIdeal O) {X : SmallScheme₂} (c : X ⟶ Sp O) [IsProper c]
    (hK : {x : Sp K ⟶ X | x ≫ c = specMapOfRingHom₂ σ}.Finite) (hk : {x : Sp k ⟶ X | x ≫ c = specMapOfRingHom₂ ρ}.Finite) : IsFinite c := by
  suffices LocallyQuasiFinite c from IsFinite.of_isProper_of_locallyQuasiFinite c
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ c.quasiFiniteLocus := by
    by_contra h; push Not at h; exact hne (eq_top_iff.mpr fun x _ => h x)
  let Z : Set (Sp O) := c.base '' (c.quasiFiniteLocus : Set X)ᶜ
  have hZ : IsClosed Z := c.isClosedMap _ c.quasiFiniteLocus.isOpen.isClosed_compl
  have key : ∀ y ∈ Z, ¬ (c ⁻¹' {y}).Finite := by
    rintro _ ⟨x', hx', rfl⟩ hfin
    exact hx' (quasiFiniteAt_of_finite_fibre c x' hfin)
  have hy : c.base x ∈ Z := ⟨x, hx, rfl⟩
  rcases two _ (c.base x).isPrime with h0 | hm
  · obtain ⟨yb, hyb, hZb⟩ := geomPt O K σ (Sp O) (𝟙 _) Z hZ _ hy
      (by show (c x).asIdeal = _; rw [h0, (RingHom.injective_iff_ker_eq_bot σ).mp hσ])
    rw [Category.comp_id] at hyb
    subst hyb
    exact key _ (hZb (closedPoint K)) (finite_fibre c _ hK _)
  · obtain ⟨yb, hyb, hZb⟩ := geomPt O k ρ (Sp O) (𝟙 _) Z hZ _ hy
      (by show (c x).asIdeal = _; rw [hm, ker_local])
    rw [Category.comp_id] at hyb
    subst hyb
    exact key _ (hZb (closedPoint k)) (finite_fibre c _ hk _)

end FiniteOfFinitePoints
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace AffineLineTranscendenceDegree
open GroundPointFibreDim

theorem withBot_le_of_add_one_le₂ {a : WithBot ℕ∞} {n : ℕ} (h : a + 1 ≤ (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞)) : a ≤ (n : ℕ∞) := by
  induction a with
  | bot => exact bot_le
  | coe b =>
    have h' : b + 1 ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
    have : b ≤ n := by
      cases b with
      | top => simp at h'
      | coe b => exact_mod_cast Nat.le_of_succ_le_succ (by exact_mod_cast h')
    exact_mod_cast this

theorem tr_line {κ : Type} [Field κ] {U A : SmallScheme₂} (f : U ⟶ Sp κ) (p : A ⟶ U) (t : Γ(A, ⊤)) (S : Set U) (m : ℕ)
    (h1 : IsAffineLineOver p t) (hS : TrLe f S m) : TrLe (p ≫ f) (p ⁻¹' S) (m + 1) := by
  intro Ω _ _ x hx hp hr
  let u : U := (x ≫ p) (closedPoint Ω)
  have hu : u ∈ S := hr ⟨closedPoint Ω, rfl⟩
  letI := residueFieldAlgebra₂ f u
  have hK := (trLe_iff f S m).1 hS u hu
  let ψ₀ : U.residueField u ⟶ CommRingCat.of Ω := Scheme.descResidueField (Scheme.stalkClosedPointTo (x ≫ p))
  have e₀ : Spec.map ψ₀ ≫ U.fromSpecResidueField u = x ≫ p :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ _ (x ≫ p)
  letI : Algebra (U.residueField u) Ω := ψ₀.hom.toAlgebra
  let τ : Ω := (Scheme.ΓSpecIso (.of Ω)).hom (fn x t)
  let ψ : MvPolynomial (Fin 1) (U.residueField u) →ₐ[U.residueField u] Ω := MvPolynomial.aeval fun _ => τ
  let ψr : MvPolynomial (Fin 1) (U.residueField u) →+* Ω := ψ
  let s : Γ(Sp (MvPolynomial (Fin 1) (U.residueField u)), ⊤) := (Scheme.ΓSpecIso (.of _)).inv (MvPolynomial.X 0)
  obtain ⟨b, ⟨hb1, hb2⟩, -⟩ := h1 _ (specMapOfRingHom₂ (algebraMap (U.residueField u) (MvPolynomial (Fin 1) (U.residueField u))) ≫
    U.fromSpecResidueField u) (fun _ => s)
  have hψ₁ : CommRingCat.ofHom (algebraMap (U.residueField u) (MvPolynomial (Fin 1) (U.residueField u))) ≫
      CommRingCat.ofHom ψr = ψ₀ := by
    ext c
    exact ψ.commutes c
  have hxb : specMapOfRingHom₂ ψr ≫ b = x := by
    refine (h1 _ (x ≫ p) fun _ => fn x t).unique ⟨?_, fun _ => ?_⟩ ⟨rfl, fun _ => rfl⟩
    · rw [Category.assoc, hb1, ← Category.assoc, ← Spec.map_comp, hψ₁, e₀]
    · have h3 := hb2 ()
      have h4 : (Scheme.ΓSpecIso (.of Ω)).inv τ = fn x t := by simp [τ]
      have h5 : (Scheme.ΓSpecIso (.of Ω)).inv (ψr (MvPolynomial.X 0)) = (specMapOfRingHom₂ ψr).appTop s :=
        congr($(Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψr)) (MvPolynomial.X 0))
      have h6 : ψr (MvPolynomial.X 0) = τ := MvPolynomial.aeval_X _ _
      change (specMapOfRingHom₂ ψr).appTop (fn b t) = fn x t
      rw [h3, ← h5, h6, h4]
  have hsur : SurjectiveOnStalks (specMapOfRingHom₂ ψr) := by
    have : SurjectiveOnStalks (specMapOfRingHom₂ ψr ≫ b) := by rw [hxb]; infer_instance
    exact SurjectiveOnStalks.of_comp _ b
  have hψ : ψr.SurjectiveOnStalks := (HasRingHomProperty.Spec_iff (P := @SurjectiveOnStalks)).1 hsur
  have h2 : Algebra.trdeg (U.residueField u) Ω ≤ (1 : ℕ) := EtaleCohomologyTheory.trdeg_le_of_surjectiveOnStalks 1 ψ hψ
  have : IsScalarTower κ (U.residueField u) Ω := IsScalarTower.of_algebraMap_eq' (by
    let A₀ : CommRingCat.of κ ⟶ U.residueField u := CommRingCat.ofHom (algebraMap κ (U.residueField u))
    have e1 : U.fromSpecResidueField u ≫ f = Spec.map A₀ := fromSpecResidueField_comp_eq_spm f u
    have h : Spec.map (A₀ ≫ ψ₀) = specMapOfRingHom₂ (algebraMap κ Ω) := by
      rw [Spec.map_comp, ← e1, ← Category.assoc, e₀, Category.assoc, hx]
    exact (congrArg CommRingCat.Hom.hom (Spec.map_injective h)).symm)
  rw [← trdeg_add_eq κ (U.residueField u) (A := Ω)]
  push_cast at h2 ⊢
  exact add_le_add hK h2
end AffineLineTranscendenceDegree
open GroundPointFibreDim AffineLineTranscendenceDegree

theorem trCalc : TrCalc := by
  intro κ _ _
  refine ⟨?_, ?_, fun U A f p t S m h1 hS => tr_line f p t S m h1 hS, ?_⟩
  · intro V U f a Z m h Ω _ _ x hx hp hr
    obtain ⟨z, hz, hzx⟩ := hr ⟨closedPoint Ω, rfl⟩
    letI := residueFieldAlgebra₂ (a ≫ f) z
    refine (EtaleDuality.TranscendenceDegreeSpecialization.spec_trdeg (L := V.residueField z) f x (V.fromSpecResidueField z ≫ a) hx ?_ ?_).trans
      ((trLe_iff (a ≫ f) Z m).1 h z hz)
    · rw [Category.assoc]; exact fromSpecResidueField_comp_eq_spm (a ≫ f) z
    · rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hzx]
  · intro U f S m h Ω _ _ x hx hp hr
    obtain ⟨S', hm, hS'⟩ := h _ (hr ⟨closedPoint Ω, rfl⟩)
    refine hS' Ω x hx hp ?_
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim q (closedPoint Ω)]
  · intro V U f _ a _ Z S S' hZ hS hS' h y ⟨hyS, hyS'⟩
    by_contra hy
    have hc : IsClosed (a '' Z) := a.isClosedMap _ hZ
    obtain ⟨x, hx⟩ := exists_rationalPointOver_mem_of_isLocallyClosed f (Z := S ∩ (S' ∪ a '' Z)ᶜ) ⟨y, hyS, by simp [hyS', hy]⟩
      (hS.isLocallyClosed.inter (hS'.union hc).isOpen_compl.isLocallyClosed)
    obtain ⟨w, hw, e⟩ := h x hx.1 (fun h' => hx.2 (Or.inl h'))
    refine hx.2 (Or.inr ⟨w.pt, hw, ?_⟩)
    exact congrArg (fun g : Sp κ ⟶ U => g (closedPoint κ)) e

theorem qFin : QFin := by
  intro κ _ _ V U f _ a _ S Z m hZ hS haZ hf
  rw [trLe_dim]
  intro z hz
  have hSd := (trLe_dim f S m).1 hS (a z) (haZ ⟨z, hz, rfl⟩)
  have hTZ : closure {z} ⊆ Z := closure_minimal (Set.singleton_subset_iff.2 hz) hZ
  obtain ⟨x, hxT⟩ := exists_rationalPointOver_mem_of_isLocallyClosed (a ≫ f) (Z := closure {z}) ⟨z, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
  have h1 := fib_dim (a ≫ f) f a rfl isClosed_closure isIrreducible_singleton.closure x hxT
    ((hf x (hTZ hxT)).subset fun y ⟨hy, e⟩ => ⟨hTZ hy, congrArg Subtype.val
      (pt_inj f (a₁ := ⟨y.1 ≫ a, by rw [Category.assoc, y.2]⟩) (a₂ := ⟨x.1 ≫ a, by rw [Category.assoc, x.2]⟩) e)⟩)
  have h2 : closure (a '' closure {z}) = closure {a z} := by
    refine (closure_minimal (image_closure_subset_closure_image a.continuous) isClosed_closure).trans_eq ?_ |>.antisymm ?_
    · simp
    · exact closure_mono (Set.singleton_subset_iff.2 ⟨z, subset_closure rfl, rfl⟩)
  rw [h2] at h1
  exact h1.trans hSd

theorem cloPts : ClosedPointsClosure := by
  intro κ _ _ X f _
  refine ⟨?_, ?_, ?_, pt_inj f, ?_⟩
  · intro P hP x
    refine ⟨fun h => ?_, fun h => subset_closure ⟨x, h, rfl⟩⟩
    by_contra hx
    obtain ⟨U, hU, hU'⟩ := hP x hx
    obtain ⟨_, hy, ⟨p, hp, rfl⟩⟩ := mem_closure_iff.1 h U U.isOpen hU
    exact hU' p hy hp
  · intro S S' hS hS' h y hy
    by_contra hn
    obtain ⟨x, hx⟩ := exists_rationalPointOver_mem_of_isLocallyClosed f (Z := S ∩ S'ᶜ) ⟨y, hy, hn⟩ (hS.isLocallyClosed.inter hS'.isOpen_compl.isLocallyClosed)
    exact hx.2 (h x hx.1)
  · intro S hS hd
    rw [dense_iff_inter_open]
    intro W hW hne
    obtain ⟨y, hyW, hyS⟩ := hd.inter_open_nonempty W hW hne
    obtain ⟨x, hx⟩ := exists_rationalPointOver_mem_of_isLocallyClosed f (Z := W ∩ Sᶜ) ⟨y, hyW, hyS⟩ (hW.isLocallyClosed.inter hS.isOpen_compl.isLocallyClosed)
    exact ⟨_, hx.1, x, hx.2, rfl⟩
  · intro n _ _ Y hY hc
    have : Smooth f := SmoothOfRelativeDimension.smooth (n + 1) f
    have hd : ∀ x : X, IsDomain (X.presheaf.stalk x) := PerfectRingCohomology.T.stalk_dom f
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
    have : IsNoetherian X := {}
    have hfin : Finite (irreducibleComponents X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
    have key : ∀ x : X, ∃ (E : Set X) (η : X), IsClosed E ∧ IsIrreducible E ∧ x ∈ E ∧ IsGenericPoint η E ∧ η ∉ Y := by
      intro x
      have hE : irreducibleComponent x ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
      have hcl : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
      have hop : IsOpen (irreducibleComponent x) := PerfectRingCohomology.T.comp_open hd (fun i : irreducibleComponents X => (i : Set X))
        (fun i => i.2) (fun y => ⟨⟨_, irreducibleComponent_mem_irreducibleComponents y⟩, mem_irreducibleComponent⟩)
        ⟨_, hE⟩
      have hn := hc _ ⟨hcl, hop⟩ ⟨x, mem_irreducibleComponent⟩
      have hg := hE.1.isGenericPoint_genericPoint hcl
      refine ⟨_, _, hcl, hE.1, mem_irreducibleComponent, hg, fun h => hn ?_⟩
      rw [← hg.def]
      exact closure_minimal (Set.singleton_subset_iff.2 h) hY
    refine ⟨?_, ?_⟩
    · rw [dense_iff_inter_open]
      rintro W hW ⟨x, hxW⟩
      obtain ⟨E, η, -, -, hxE, hg, hη⟩ := key x
      exact ⟨η, (hg.mem_open_set_iff hW).2 ⟨x, hxE, hxW⟩, hη⟩
    · rw [trLe_dim]
      intro x hx
      obtain ⟨E, η, hcl, hi, hxE, hg, hη⟩ := key x
      have hsub : closure {x} ⊆ E := closure_minimal (Set.singleton_subset_iff.2 hxE) hcl
      have hY' : closure {x} ⊆ Y := closure_minimal (Set.singleton_subset_iff.2 hx) hY
      have h1 := dim_succ_le (T := closure {x}) isClosed_closure hcl hi ⟨hsub, fun h => hη (hY' (h hg.mem))⟩
      have h2 := SmoothOfRelativeDimension.topologicalKrullDim_le f (n + 1)
      exact withBot_le_of_add_one_le₂ (h1.trans (by exact_mod_cast h2))
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory IsLocalRing TopologicalSpace
noncomputable section
namespace MiddleDegreeVanishing.HeckeCorrespondence
namespace KrullHeightClosureDimension
open GroundPointFibreDim AffineLineTranscendenceDegree

theorem dim_quot {B : Type} [CommRing B] (a : PrimeSpectrum B) :
    ringKrullDim (B ⧸ a.asIdeal) = Order.coheight a := by
  have : PrimeSpectrum.zeroLocus (R := B) a.asIdeal = Set.Ici a := rfl
  rw [ringKrullDim_quotient, this, Order.coheight_eq_krullDim_Ici]

theorem exists_prime {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {r n : ℕ}
    (hA : ringKrullDim A = n) (s : Fin r → A) (hs : ∀ i, s i ∈ maximalIdeal A) :
    ∃ Q : PrimeSpectrum A, (∀ i, s i ∈ Q.asIdeal) ∧ (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q.asIdeal) + r := by
  classical
  let F : Finset A := Finset.univ.image s
  have hF0 : (F : Set A) ⊆ maximalIdeal A := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact hs i
  have hF : (F : Set A) ⊆ Ring.jacobson A := by rwa [IsLocalRing.ringJacobson_eq_maximalIdeal]
  let I := Ideal.span (F : Set A)
  have hI : I ≤ maximalIdeal A := Ideal.span_le.2 hF0
  have h1 := ringKrullDim_le_ringKrullDim_quotient_add_card F hF
  have hc : F.card ≤ r := Finset.card_image_le.trans (by simp)
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI)
  have hfin : ringKrullDim (A ⧸ I) ≤ n := (ringKrullDim_quotient_le I).trans hA.le
  have e := Order.krullDim_eq_iSup_coheight_of_nonempty (α := PrimeSpectrum (A ⧸ I))
  have hlt : ⨆ a : PrimeSpectrum (A ⧸ I), Order.coheight a < ⊤ := by
    have h2 : ((⨆ a : PrimeSpectrum (A ⧸ I), Order.coheight a : ℕ∞) : WithBot ℕ∞) ≤ ((n : ℕ∞) : WithBot ℕ∞) := by
      rw [← e]; exact hfin
    exact (WithBot.coe_le_coe.1 h2).trans_lt (ENat.natCast_lt_top n)
  obtain ⟨a, ha⟩ := ENat.exists_eq_iSup_of_lt_top hlt
  let π : A →+* (A ⧸ I) ⧸ a.asIdeal := (Ideal.Quotient.mk a.asIdeal).comp (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let Q : PrimeSpectrum A := PrimeSpectrum.comap (Ideal.Quotient.mk I) a
  have hQ : Q.asIdeal = RingHom.ker π := by
    ext v
    simp [Q, π, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have hd : ringKrullDim (A ⧸ Q.asIdeal) = ringKrullDim ((A ⧸ I) ⧸ a.asIdeal) := by
    rw [hQ]; exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hπ)
  refine ⟨Q, fun i => ?_, ?_⟩
  · have : s i ∈ I := Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem s (Finset.mem_univ i)))
    have h0 : Ideal.Quotient.mk I (s i) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 this
    change Ideal.Quotient.mk I (s i) ∈ a.asIdeal
    rw [h0]; exact zero_mem _
  · have h2 : ringKrullDim (A ⧸ I) = ((⨆ a : PrimeSpectrum (A ⧸ I), Order.coheight a : ℕ∞) : WithBot ℕ∞) := e
    rw [hd, dim_quot, ha, ← h2, ← hA]
    exact h1.trans (add_le_add le_rfl (by exact_mod_cast hc))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {X : SmallScheme₂}

theorem not_basic {p : X} (U : X.Opens) (hp : p ∈ U) (e : Γ(X, U)) (Q : PrimeSpectrum (X.presheaf.stalk p))
    (hQ : X.presheaf.germ U p hp e ∈ Q.asIdeal) : X.fromSpecStalk p Q ∉ X.basicOpen e := by
  intro h
  have h1 : Q ∈ X.fromSpecStalk p ⁻¹ᵁ X.basicOpen e := h
  rw [Scheme.preimage_basicOpen, Scheme.fromSpecStalk_app hp, CommRingCat.comp_apply, CommRingCat.comp_apply,
    Scheme.basicOpen_res, basicOpen_eq_of_affine] at h1
  exact h1.2 hQ

theorem exists_gen (f : X ⟶ Sp κ) (n r : ℕ) [SmoothOfRelativeDimension n f]
    (B : Set X) (hB : IsClosed B) (y : RationalPointOver f) (hy : y.pt ∈ B) (hl : LocEq f B y r) :
    ∃ δ : X, δ ⤳ y.pt ∧ δ ∈ B ∧ (n : WithBot ℕ∞) ≤ topologicalKrullDim (closure ({δ} : Set X)) + r := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨U, e, hyU, he⟩ := hl
  let s : Fin r → X.presheaf.stalk y.pt := fun i => X.presheaf.germ U y.pt hyU (e i)
  have hs : ∀ i, s i ∈ maximalIdeal (X.presheaf.stalk y.pt) := fun i => by
    have := ((he y hyU).1 hy) i
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu => this ((Scheme.mem_basicOpen _ _ _ hyU).2 hu)
  have hA : ringKrullDim (X.presheaf.stalk y.pt) = n :=
    SmoothOfRelativeDimension.ringKrullDim_stalk_eq_of_isClosed κ f n y.pt (pt_closed f y)
  obtain ⟨Q, hQ, hd⟩ := exists_prime hA s hs
  have hsp : X.fromSpecStalk y.pt Q ⤳ y.pt := by
    have : X.fromSpecStalk y.pt Q ∈ Set.range (X.fromSpecStalk y.pt) := ⟨Q, rfl⟩
    rwa [Scheme.range_fromSpecStalk] at this
  have hδU : X.fromSpecStalk y.pt Q ∈ U := hsp.mem_open U.isOpen hyU
  have hδe : ∀ i, X.fromSpecStalk y.pt Q ∉ X.basicOpen (e i) := fun i => not_basic U hyU (e i) Q (hQ i)
  have hδB : X.fromSpecStalk y.pt Q ∈ B := by
    by_contra hn
    obtain ⟨x, hx⟩ := exists_rationalPointOver_mem_of_isLocallyClosed f (Z := ((U : Set X) ∩ ⋂ i, ((X.basicOpen (e i) : X.Opens) : Set X)ᶜ) ∩ Bᶜ)
      ⟨_, ⟨hδU, Set.mem_iInter.2 hδe⟩, hn⟩
      ((U.isOpen.isLocallyClosed.inter (isClosed_iInter fun i =>
        (X.basicOpen (e i)).isOpen.isClosed_compl).isLocallyClosed).inter hB.isOpen_compl.isLocallyClosed)
    exact hx.2 ((he x hx.1.1).2 fun i => Set.mem_iInter.1 hx.1.2 i)
  let j : Sp (X.presheaf.stalk y.pt ⧸ Q.asIdeal) ⟶ X := specMapOfRingHom₂ (Ideal.Quotient.mk Q.asIdeal) ≫ X.fromSpecStalk y.pt
  have : IsClosedImmersion (specMapOfRingHom₂ (Ideal.Quotient.mk Q.asIdeal)) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have hemb : Topology.IsEmbedding j := j.isEmbedding
  have hr : ∀ P, j P ∈ closure ({X.fromSpecStalk y.pt Q} : Set X) := fun P => by
    rw [← specializes_iff_mem_closure]
    have h1 : Q ≤ PrimeSpectrum.comap (Ideal.Quotient.mk Q.asIdeal) P := fun v hv => by
      change Ideal.Quotient.mk Q.asIdeal v ∈ P.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hv]; exact zero_mem _
    exact ((PrimeSpectrum.le_iff_specializes _ _).1 h1).map (X.fromSpecStalk y.pt).continuous
  have hind := hemb.isInducing.codRestrict hr
  have h3 := hind.topologicalKrullDim_le
  have h4 : topologicalKrullDim (Sp (X.presheaf.stalk y.pt ⧸ Q.asIdeal)) =
      ringKrullDim (X.presheaf.stalk y.pt ⧸ Q.asIdeal) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
  rw [h4] at h3
  exact ⟨_, hsp, hδB, hd.trans (add_le_add h3 le_rfl)⟩
end KrullHeightClosureDimension
open GroundPointFibreDim AffineLineTranscendenceDegree KrullHeightClosureDimension

theorem infFib : InfFib := by
  intro κ _ _ n r m X C f _ _ c₁ c₂ _ B SS y ω hc hB hS hyB hyS hl hT hmr hex hω huq
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian (c₁ ≫ f)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace (c₁ ≫ f)
  have : IsNoetherian C := {}
  obtain ⟨δ, hsp, hδB, hd⟩ := exists_gen f n r B hB y hyB hl
  have hDB : closure {δ} ⊆ B := closure_minimal (Set.singleton_subset_iff.2 hδB) hB
  have hδS : δ ∉ SS := fun h => hyS (hsp.mem_closed hS h)
  let W : Set C := c₁ ⁻¹' closure {δ} ∩ c₂ ⁻¹' SS
  have hW : IsClosed W := (isClosed_closure.preimage c₁.continuous).inter (hS.preimage c₂.continuous)
  have him := (trCalc κ).2.2.2 C X f c₁ W (closure {δ}) SS hW isClosed_closure hS (fun y' h1 h2 => by
    obtain ⟨ω', e, h3⟩ := hex y' (hDB h1) h2
    refine ⟨ω', ⟨?_, h3⟩, e⟩
    have : c₁ ω'.pt = y'.pt := congrArg (fun g : Sp κ ⟶ X => g (closedPoint κ)) e
    change c₁ ω'.pt ∈ closure {δ}
    rw [this]; exact h1)
  obtain ⟨S, hSf, hSc, hSi, hSe⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  obtain ⟨w, hwW, hwδ⟩ := him (show δ ∈ closure {δ} \ SS from ⟨subset_closure rfl, hδS⟩)
  obtain ⟨T, hTS, hwT⟩ : w ∈ ⋃₀ S := hSe ▸ hwW
  have hTW : T ⊆ W := hSe ▸ Set.subset_sUnion_of_mem hTS
  have hTc := hSc T hTS
  have hTi := hSi T hTS
  have hcl : IsClosed (c₁ '' T) := c₁.isClosedMap _ hTc
  have hyT : y.pt ∈ c₁ '' T :=
    closure_minimal (Set.singleton_subset_iff.2 (show δ ∈ c₁ '' T from ⟨w, hwT, hwδ⟩)) hcl (specializes_iff_mem_closure.1 hsp)
  obtain ⟨v, hvT, hvy⟩ := hyT
  obtain ⟨ω', hω'⟩ := exists_rationalPointOver_mem_of_isLocallyClosed (c₁ ≫ f) (Z := T ∩ c₁ ⁻¹' {y.pt}) ⟨v, hvT, hvy⟩
    (hTc.inter ((pt_closed f y).preimage c₁.continuous)).isLocallyClosed
  have e' : ω'.1 ≫ c₁ = y.1 := congrArg Subtype.val (pt_inj f (a₁ := ⟨ω'.1 ≫ c₁, by rw [Category.assoc, ω'.2]⟩) (a₂ := y) hω'.2)
  have hωT : ω.pt ∈ T := huq ω' e' (hTW hω'.1).2 ▸ hω'.1
  intro hfin
  have hfin' : {ω' : RationalPointOver (c₁ ≫ f) | ω'.1 ≫ c₂ = ω.1 ≫ c₂}.Finite := hfin
  have h1 := fib_dim (c₁ ≫ f) f c₂ hc hTc hTi ω hωT (hfin'.subset fun a ⟨_, e⟩ => congrArg Subtype.val
    (pt_inj f (a₁ := ⟨a.1 ≫ c₂, by rw [Category.assoc, hc, a.2]⟩) (a₂ := ⟨ω.1 ≫ c₂, by rw [Category.assoc, hc, ω.2]⟩) e))
  obtain ⟨g, hg⟩ : ∃ g, IsGenericPoint g T := ⟨_, hTi.isGenericPoint_genericPoint hTc⟩
  have hwW' := hTW hg.mem
  have h2 : closure (c₂ '' T) = closure {c₂ g} := by
    refine subset_antisymm (closure_minimal ?_ isClosed_closure) (closure_mono (Set.singleton_subset_iff.2 ⟨_, hg.mem, rfl⟩))
    rw [← hg.def]
    exact image_closure_subset_closure_image c₂.continuous |>.trans (by simp)
  rw [h2] at h1
  have h3 := h1.trans ((trLe_dim f SS m).1 hT _ hwW'.2)
  have h4 : TrLe (c₁ ≫ f) {g} m := by
    rw [trLe_dim]
    rintro _ rfl
    rwa [hg.def]
  have h5 := (trCalc κ).1 C X f c₁ _ m h4
  have hδ : c₁ g = δ := by
    have a1 : c₁ g ⤳ δ := hwδ ▸ (hg.specializes hwT).map c₁.continuous
    have a2 : δ ⤳ c₁ g := specializes_iff_mem_closure.2 hwW'.1
    exact a1.antisymm a2 |>.eq
  have h6 := (trLe_dim f _ m).1 h5 δ ⟨_, rfl, hδ⟩
  have h7 := hd.trans (add_le_add h6 le_rfl)
  have h8 : ((n : ℕ∞) : WithBot ℕ∞) ≤ ((m + r : ℕ) : ℕ∞) := by exact_mod_cast h7
  have h9 : n ≤ m + r := by exact_mod_cast h8
  omega
end MiddleDegreeVanishing.HeckeCorrespondence
end
end
