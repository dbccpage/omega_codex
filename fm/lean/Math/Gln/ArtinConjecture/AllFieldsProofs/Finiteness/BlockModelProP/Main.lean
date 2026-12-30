import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockClosedFibre
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockFibreFieldIndependence
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.PermutationChainsFree
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.GroupRingMinimalModel
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockTensorRank
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InducedModules
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedField
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Chart
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.BlockModelProP
open CategoryTheory MonoidalCategory IsLocalRing _root_.ArtinAllFields.Cx _root_.ArtinAllFields.EF.Sh ArtinAllFieldsProofs.BlockStagewiseFiniteness

theorem ker_open {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type} [CommRing A]
    (W W' : Rep.{0} A G) (hW : ∀ᶠ x in nhds (1 : G), W.ρ x = 1 ∧ W'.ρ x = 1) :
    IsOpen ((W.ρ.ker ⊓ W'.ρ.ker : Subgroup G) : Set G) :=
  Subgroup.isOpen_of_mem_nhds _ (hW.mono fun x hx => ⟨hx.1, hx.2⟩)

theorem pgroup_quot {G : Type} [Group G] {p : ℕ} (H : Subgroup G) [H.Normal] (h : ∀ x : G, ∃ k : ℕ, x ^ p ^ k ∈ H) :
    IsPGroup p (G ⧸ H) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨k, hk⟩ := h x
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩

theorem rmul_one' (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal] : rmul A H 1 = 𝟙 _ := by
  ext x : 2
  simp [rmul, MonoidAlgebra.one_def.symm]

theorem rmul_mul' (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal] (q q' : G ⧸ H) :
    rmul A H (q * q') = rmul A H q ≫ rmul A H q' := by
  ext x : 2
  refine LinearMap.ext fun x => ?_
  simp [rmul, mul_assoc, MonoidAlgebra.single_mul_single]

theorem compactInduction_exact_of_smooth_three {M : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] {T : Set (Pl K)} {J : Subgroup (GA K M)}
    (hJ : IsCompactOpenSubgroupAt T J) {U V W : Rep.{0} R J} (f : U ⟶ V) (g : V ⟶ W) (hU : IsSmoothRep U) (hV : IsSmoothRep V) (hW : IsSmoothRep W)
    (ex : Function.Exact f.hom g.hom) : Function.Exact ((compactInductionFunctor R T J).map f).hom ((compactInductionFunctor R T J).map g).hom := by
  obtain ⟨C, hC⟩ := hJ.exists_sum
  obtain ⟨eU, heU⟩ := hC R U hU
  obtain ⟨eV, heV⟩ := hC R V hV
  obtain ⟨eW, heW⟩ := hC R W hW
  intro x
  constructor
  · intro hx
    have hz : ∀ c, (eV x) c ∈ Set.range f.hom := fun c => by
      rw [heV]
      apply (ex _).1
      have h1 := congrArg (fun z => eW z c) hx
      simp only [heW, map_zero, Finsupp.zero_apply] at h1
      exact h1
    obtain ⟨z, hz'⟩ : eV x ∈ Set.range (Finsupp.mapRange f.hom (map_zero _)) := by
      rw [Finsupp.range_mapRange]; exact hz
    refine ⟨eU.symm z, eV.injective (Finsupp.ext fun c => ?_)⟩
    have hzc := heU (eU.symm z) c
    rw [LinearEquiv.apply_symm_apply] at hzc
    rw [heV, ← hz', Finsupp.mapRange_apply, hzc]
    rfl
  · rintro ⟨z, rfl⟩
    apply eW.injective
    ext c
    rw [heW, map_zero, Finsupp.zero_apply]
    exact ex.apply_apply_eq_zero (z.1 c)

section unit
variable {A : Type} [CommRing A] [IsLocalRing A]

def oneTmul (M : ModuleCat.{0} A) :
    M ⟶ (ModuleCat.restrictScalars (residue A)).obj ((ArtinAllFields.OperatorCalculus.tens (residue A)).F.obj M) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (residue A)).obj ((ArtinAllFields.OperatorCalculus.tens (residue A)).F.obj M))
  { toFun := fun x => ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) M)
    map_add' := fun x y => TensorProduct.tmul_add _ _ _
    map_smul' := fun a x => by
      change ((1 : ResidueField A) ⊗ₜ[A] (a • x) : TensorProduct A (ResidueField A) M) =
        (residue A a) • ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) M)
      rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
      congr 1 }

theorem oneTmul_apply (M : ModuleCat.{0} A) (x : M) :
    (oneTmul M).hom x = ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) M) := rfl

def residueFibreComplex (Y0 : ArtinAllFields.OperatorCalculus.Cx A) : ArtinAllFields.OperatorCalculus.Cx A :=
  ((ModuleCat.restrictScalars (residue A)).mapHomologicalComplex _).obj ((ArtinAllFields.OperatorCalculus.tens (residue A)).cx.obj Y0)

def toResidueFibreComplex (Y0 : ArtinAllFields.OperatorCalculus.Cx A) : Y0 ⟶ residueFibreComplex Y0 where
  f m := oneTmul (Y0.X m)
  comm' i j _ := by
    ext x
    rfl

theorem toResidueFibreComplex_surjective (Y0 : ArtinAllFields.OperatorCalculus.Cx A) (m : ℤ) : Function.Surjective ((toResidueFibreComplex Y0).f m).hom := by
  intro t
  change ∃ x, ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) (Y0.X m)) = t
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, TensorProduct.tmul_zero _ _⟩
  | tmul c x =>
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    refine ⟨a • x, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, mul_one]; rfl
  | add s t hs ht =>
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨y, rfl⟩ := ht
    exact ⟨x + y, TensorProduct.tmul_add _ _ _⟩

theorem ker_toResidueFibreComplex (Y0 : ArtinAllFields.OperatorCalculus.Cx A) (m : ℤ) :
    LinearMap.ker ((toResidueFibreComplex Y0).f m).hom = (maximalIdeal A • ⊤ : Submodule A (Y0.X m)) := by
  ext x
  rw [LinearMap.mem_ker]
  change ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) (Y0.X m)) = 0 ↔ _
  have e := TensorProduct.quotTensorEquivQuotSMul (Y0.X m) (maximalIdeal A)
  have key : TensorProduct.quotTensorEquivQuotSMul (Y0.X m) (maximalIdeal A)
      ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) (Y0.X m)) = Submodule.Quotient.mk x := by
    have := TensorProduct.quotTensorEquivQuotSMul_mk_tmul (M := Y0.X m) (maximalIdeal A) 1 x
    rw [one_smul] at this
    exact this
  refine Iff.trans (LinearEquiv.map_eq_zero_iff (TensorProduct.quotTensorEquivQuotSMul (Y0.X m) (maximalIdeal A))
    (x := ((1 : ResidueField A) ⊗ₜ[A] x : TensorProduct A (ResidueField A) (Y0.X m)))).symm ?_
  rw [key, Submodule.Quotient.mk_eq_zero]

theorem length_restrict (N : ModuleCat.{0} (ResidueField A)) :
    Module.length A ((ModuleCat.restrictScalars (residue A)).obj N) = Module.length (ResidueField A) N := by
  letI : Module A N := Module.compHom N (residue A)
  haveI : IsScalarTower A (ResidueField A) N := ⟨fun a c n => by
    change (a • c) • n = residue A a • (c • n)
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  have h1 := Module.length_eq_of_surjective (S := A) (R := ResidueField A) (M := N)
    (by rw [IsLocalRing.ResidueField.algebraMap_eq]; exact IsLocalRing.residue_surjective)
  rw [← h1]
  rfl

theorem length_homology_residueFibreComplex (Y0 : ArtinAllFields.OperatorCalculus.Cx A) (m : ℤ) :
    Module.length A ((residueFibreComplex Y0).homology m) =
      Module.length (ResidueField A) (((ArtinAllFields.OperatorCalculus.tens (residue A)).cx.obj Y0).homology m) := by
  have iso := (((ArtinAllFields.OperatorCalculus.tens (residue A)).cx.obj Y0).sc m).mapHomologyIso (ModuleCat.restrictScalars (residue A))
  rw [show Module.length A ((residueFibreComplex Y0).homology m) = _ from iso.toLinearEquiv.length_eq]
  exact length_restrict _
end unit

section perm
variable (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal]

theorem smul_mul_q (g : G) (x q : G ⧸ H) : g • (x * q) = (g • x) * q := by
  induction x using QuotientGroup.induction_on with | H a => ?_
  induction q using QuotientGroup.induction_on with | H b => ?_
  rw [← QuotientGroup.mk_mul, MulAction.Quotient.smul_mk, MulAction.Quotient.smul_mk, smul_eq_mul, smul_eq_mul,
    ← QuotientGroup.mk_mul, mul_assoc]

abbrev cE (X : Type) : MonoidAlgebra A X ≃ₗ[A] (X →₀ A) := MonoidAlgebra.coeffLinearEquiv A

def aug : Rep.ofMulAction A G (G ⧸ H) ⟶ Rep.trivial A G A :=
  Rep.ofHom ⟨Finsupp.linearCombination A (fun _ => (1 : A)) ∘ₗ (cE A (G ⧸ H)).toLinearMap, fun g => by
    refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [Representation.ofMulAction_single]⟩

abbrev relRep : Rep.{0} A G := Rep.ofMulAction A G (Σ _ : G ⧸ H, G ⧸ H)

def relMap : relRep A H ⟶ Rep.ofMulAction A G (G ⧸ H) :=
  Rep.ofHom ⟨Finsupp.linearCombination A (fun s : Σ _ : G ⧸ H, G ⧸ H =>
      (MonoidAlgebra.single (s.2 * s.1) (1 : A) - MonoidAlgebra.single s.2 (1 : A) : MonoidAlgebra A (G ⧸ H))) ∘ₗ
      (cE A _).toLinearMap, fun g => by
    refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨q, x⟩ := s
    simp [Representation.ofMulAction_single, smul_mul_q]⟩

def incl (q : G ⧸ H) : Rep.ofMulAction A G (G ⧸ H) ⟶ relRep A H :=
  Rep.ofHom ⟨(cE A _).symm.toLinearMap ∘ₗ Finsupp.lmapDomain A A (fun x : G ⧸ H => (⟨q, x⟩ : Σ _ : G ⧸ H, G ⧸ H)) ∘ₗ
      (cE A _).toLinearMap, fun g => by
    refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
    simp [Representation.ofMulAction_single]⟩

def proj (q : G ⧸ H) : relRep A H ⟶ Rep.ofMulAction A G (G ⧸ H) :=
  Rep.ofHom ⟨Finsupp.linearCombination A (fun s : Σ _ : G ⧸ H, G ⧸ H =>
      (if s.1 = q then MonoidAlgebra.single s.2 (1 : A) else 0 : MonoidAlgebra A (G ⧸ H))) ∘ₗ (cE A _).toLinearMap, fun g => by
    refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
    obtain ⟨q', x⟩ := s
    by_cases h : q' = q <;> simp [Representation.ofMulAction_single, h]⟩
end perm

section perm2
variable (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal]

theorem aug_single (x : G ⧸ H) (c : A) : (aug A H).hom (MonoidAlgebra.single x c) = c := by
  simp [aug]

theorem relMap_single (q x : G ⧸ H) (c : A) : (relMap A H).hom (MonoidAlgebra.single (⟨q, x⟩ : Σ _ : G ⧸ H, G ⧸ H) c) =
    MonoidAlgebra.single (x * q) c - MonoidAlgebra.single x c := by
  simp [relMap, smul_sub]

theorem aug_surj : Function.Surjective (aug A H).hom := fun c => ⟨MonoidAlgebra.single 1 c, aug_single A H 1 c⟩

theorem aug_relMap (u) : (aug A H).hom ((relMap A H).hom u) = 0 := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | single s c =>
    obtain ⟨q, x⟩ := s
    rw [relMap_single, map_sub, aug_single, aug_single, sub_self]

def wMap : MonoidAlgebra A (G ⧸ H) →ₗ[A] MonoidAlgebra A (Σ _ : G ⧸ H, G ⧸ H) :=
  (cE A _).symm.toLinearMap ∘ₗ Finsupp.lmapDomain A A (fun x : G ⧸ H => (⟨x, 1⟩ : Σ _ : G ⧸ H, G ⧸ H)) ∘ₗ
      (cE A _).toLinearMap

theorem relMap_w (v) : (relMap A H).hom (wMap A H v) = v - MonoidAlgebra.single 1 ((aug A H).hom v) := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp [wMap]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, MonoidAlgebra.single_add]; abel
  | single x c =>
    have : wMap A H (MonoidAlgebra.single x c) = MonoidAlgebra.single (⟨x, 1⟩ : Σ _ : G ⧸ H, G ⧸ H) c := by
      simp [wMap]
    rw [this, relMap_single, aug_single, one_mul]

theorem exact_rel : Function.Exact (relMap A H).hom (aug A H).hom := by
  intro v
  constructor
  · intro hv
    refine ⟨wMap A H v, ?_⟩
    rw [relMap_w, hv, MonoidAlgebra.single_zero, sub_zero]
  · rintro ⟨u, rfl⟩
    exact aug_relMap A H u
end perm2

section perm3
variable (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal]

theorem rmul_single (q x : G ⧸ H) (c : A) : (rmul A H q).hom (MonoidAlgebra.single x c) = MonoidAlgebra.single (x * q) c := by
  simp [rmul, MonoidAlgebra.single_mul_single]

theorem incl_rel (q : G ⧸ H) : incl A H q ≫ relMap A H = rmul A H q - 𝟙 _ := by
  ext x : 2
  refine MonoidAlgebra.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [incl, relMap, rmul, Rep.sub_hom, Rep.hom_comp, Rep.hom_id, MonoidAlgebra.single_mul_single]

theorem rel_sum [Fintype (G ⧸ H)] : relMap A H = ∑ q, proj A H q ≫ (rmul A H q - 𝟙 _) := by
  ext x : 2
  refine MonoidAlgebra.lhom_ext' fun s => LinearMap.ext_ring ?_
  obtain ⟨q', x⟩ := s
  simp [relMap, proj, rmul, Rep.sum_hom, Rep.sub_hom, Rep.hom_comp, Rep.hom_id, MonoidAlgebra.single_mul_single,
    Representation.IntertwiningMap.sum_apply, apply_ite]
end perm3

section perm4
variable (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) [H.Normal]

theorem smul_q_eq {g : G} (hg : g ∈ H) (x : G ⧸ H) : g • x = x := by
  induction x using QuotientGroup.induction_on with | H a => ?_
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
  have := (inferInstance : H.Normal).conj_mem g⁻¹ (H.inv_mem hg) a⁻¹
  simpa [mul_assoc] using this

theorem isSmooth_permutationRep [TopologicalSpace G] (hH : IsOpen (H : Set G)) : IsSmoothRep (Rep.ofMulAction A G (G ⧸ H)) := by
  intro v
  filter_upwards [hH.mem_nhds H.one_mem] with g hg
  change Representation.ofMulAction A G (G ⧸ H) g v = v
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single x c => rw [Representation.ofMulAction_single, smul_q_eq H hg]

theorem isSmooth_relRep [TopologicalSpace G] (hH : IsOpen (H : Set G)) : IsSmoothRep (relRep A H) := by
  intro v
  filter_upwards [hH.mem_nhds H.one_mem] with g hg
  change Representation.ofMulAction A G (Σ _ : G ⧸ H, G ⧸ H) g v = v
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | single s c =>
    obtain ⟨q, x⟩ := s
    rw [Representation.ofMulAction_single, Sigma.smul_mk, smul_q_eq H hg]

theorem isSmooth_trivial [TopologicalSpace G] : IsSmoothRep (Rep.trivial A G A) := fun _ => Filter.Eventually.of_forall fun _ => rfl

theorem free_perm (X : Type) [MulAction G X] : Module.Free A (Rep.ofMulAction A G X) :=
  Module.Free.of_equiv (cE A X).symm

theorem free_triv : Module.Free A (Rep.trivial A G A) := Module.Free.self A
end perm4

theorem sum_mem_span {A : Type} [CommRing A] {X Y : ModuleCat.{0} A} {ι : Type} [Fintype ι] (T : ι → (X ⟶ X))
    (P : ι → (Y ⟶ X)) (w : Y) :
    (∑ q, P q ≫ (T q - 𝟙 X)).hom w ∈ Submodule.span A (⋃ q, Set.range fun v => (T q).hom v - v) := by
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun q _ => Submodule.subset_span (Set.mem_iUnion_of_mem q ⟨(P q).hom w, ?_⟩)
  simp

abbrev CosetPermutationRep (A : Type) [CommRing A] {G : Type} [Group G] (H : Subgroup G) : Rep.{0} A G := Rep.ofMulAction A G (G ⧸ H)

theorem transfer {A : Type} [CommRing A] [IsLocalRing A] {P : Type} {X X' : ArtinAllFields.OperatorCalculus.Cx A} (h : X' = X)
    (act : P → (X ⟶ X)) (act' : P → (X' ⟶ X')) (hact : ∀ q, HEq (act' q) (act q)) (g : ℤ → ℕ)
    (hyp : ∃ (Q : ArtinAllFields.OperatorCalculus.Cx A) (π : X' ⟶ Q), (∀ m, Function.Surjective (π.f m).hom) ∧
      (∀ m, LinearMap.ker (π.f m).hom = (maximalIdeal A • ⊤ : Submodule A (X'.X m)) ⊔
        Submodule.span A (⋃ q, Set.range fun v => ((act' q).f m).hom v - v)) ∧
      ∀ m, Module.length A (Q.homology m) ≤ g m) :
    ∃ (Q : ArtinAllFields.OperatorCalculus.Cx A) (π : X ⟶ Q), (∀ m, Function.Surjective (π.f m).hom) ∧
      (∀ m, LinearMap.ker (π.f m).hom = (maximalIdeal A • ⊤ : Submodule A (X.X m)) ⊔
        Submodule.span A (⋃ q, Set.range fun v => ((act q).f m).hom v - v)) ∧
      ∀ m, Module.length A (Q.homology m) ≤ g m := by
  subst h
  obtain rfl : act' = act := funext fun q => eq_of_heq (hact q)
  exact hyp

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} (D : Num F) {S : F.Lev}
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]
  {y : Datum N (StageRingProduct R) S} {𝒜 : ℕ → Set (Pos D.K)}

theorem apply_eq_empty_or_univ_of_eq_bot_or_top (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) (j : ℕ) : 𝒜 j = ∅ ∨ 𝒜 j = Set.univ := by
  rcases h𝒜 with rfl | rfl
  exacts [Or.inl rfl, Or.inr rfl]

theorem perm_bd (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M))
    (H : Subgroup J) [H.Normal] (i : StageIndex₂) : ∃ b : ℤ, ∀ m > b, Subsingleton ((permutationChainComplex D y 𝒜 B J H i).X m) := by
  have hst := ok.ring i.1
  have hex := ArtinAllFields.EF.Sh.isEx_id D.X (D.isLev S i.2) (apply_eq_empty_or_univ_of_eq_bot_or_top D h𝒜 i.2) (N := N) (R := R i.1)
  refine ⟨0, fun m hm => ?_⟩
  show Subsingleton (((chains D.X (D.lev S i.2) (idRel N (R i.1) (D.lev S i.2)) (𝒜 i.2)).obj _).X m)
  exact hex.nonpos _ m hm

theorem permAct_one {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) (H : Subgroup J) [H.Normal] (i : StageIndex₂) :
    permAct D y 𝒜 B J H i 1 = 𝟙 (permutationChainComplex D y 𝒜 B J H i) := by
  unfold permAct permutationChainComplex; rw [rmul_one', (compactInductionFunctor _ _ _).map_id, (blkFun D y 𝒜 B i).map_id]

theorem permAct_mul {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) (H : Subgroup J) [H.Normal] (i : StageIndex₂)
    (q q' : J ⧸ H) : permAct D y 𝒜 B J H i (q * q') = permAct D y 𝒜 B J H i q ≫ permAct D y 𝒜 B J H i q' := by
  unfold permAct; rw [rmul_mul', (compactInductionFunctor _ _ _).map_comp, (blkFun D y 𝒜 B i).map_comp]; rfl

theorem chain_exact (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) :
    ∀ᶠ i in StageUltrafilter₃, ∀ {U V W : Rep.{0} (R i.1) J} (f : U ⟶ V) (g : V ⟶ W), IsSmoothRep U → IsSmoothRep V → IsSmoothRep W →
      Module.Free (R i.1) U → Module.Free (R i.1) V → Module.Free (R i.1) W →
      Function.Exact f.hom g.hom → ∀ m, Function.Exact
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map f)).f m).hom
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map g)).f m).hom := by
  filter_upwards [D.isChart ok] with i hc
  intro U V W f g hU hV hW fU fV fW ex m
  have hst := ok.ring i.1
  have comp_eq_chart : IsMod (Set.range fun v : Tame S => (D.gen (↑↑v) i.2).w) (D.chartMod y i) := hc.isMod D.X.odd
  have fin : (wild p D.K).Finite := Lc.finite_wild p D.K
  have nil := hst.nil
  have sm : ∀ k, IsLocallyConstant (D.stageCharacter₂ y i k ∘ part (wild p D.K)) := fun k =>
    (FixedFieldPlaces.exists_chrs_pow_prime_pow_eq_one D ok i k).elim fun n hn => by
      haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      exact FixedFieldPlaces.smooth_part fin hn
  have hT : wild p D.K ∪ (Set.range fun v : Tame S => (D.gen (↑↑v) i.2).w) ⊆ D.lev S i.2 := by
    refine Set.union_subset (D.isLev S i.2).wild ?_
    intro x hx
    have : x ∈ D.lev S i.2 \ wild p _ := by rw [D.lev_diff]; exact hx
    exact this.1
  have stage : ∀ (X : Rep.{0} (R i.1) J), IsSmoothRep X → Module.Free (R i.1) X →
      IsAt (D.lev S i.2) ((tensorRight (D.chartMod y i)).obj ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).obj ((compactInductionFunctor (R i.1) B.V J).obj X))) := by
    intro X hX fX
    have m1 := hJ.isMod hX (W := X)
    have m2 := isMod_par D.X fin nil sm le m1
    have m3 := m2.tensor comp_eq_chart hT
    exact ⟨m3.smooth, m3.at_⟩
  have e1 := compactInduction_exact_of_smooth_three hJ f g hU hV hW ex
  have e2 := par_exact D.X fin nil sm le ((compactInductionFunctor (R i.1) B.V J).map f) ((compactInductionFunctor (R i.1) B.V J).map g)
    (isSmoothRep_ind _ _) (isSmoothRep_ind _ _) e1
  have e3 : Function.Exact ((tensorRight (D.chartMod y i)).map ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map ((compactInductionFunctor (R i.1) B.V J).map f))).hom
      ((tensorRight (D.chartMod y i)).map ((par D.X (wild p D.K) (D.stageCharacter₂ y i) B).map ((compactInductionFunctor (R i.1) B.V J).map g))).hom := by
    haveI := comp_eq_chart.free
    exact Module.Flat.rTensor_exact _ e2
  exact (isEx_id D.X (D.isLev S i.2) (apply_eq_empty_or_univ_of_eq_bot_or_top D h𝒜 i.2)).exact _ _ (stage U hU fU) (stage V hV fV) (stage W hW fW) e3 m

instance blkFun_additive {M : ℕ} (B : Blk N M D.K) (i : StageIndex₂) : (blkFun D y 𝒜 B i).Additive := by
  unfold blkFun; infer_instance

set_option maxHeartbeats 400000 in
theorem augΦ_surj {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) (H : Subgroup J) [H.Normal]
    (hopen : IsOpen (H : Set J)) (i : StageIndex₂) (hex : ∀ {U V W : Rep.{0} (R i.1) J} (f : U ⟶ V) (g : V ⟶ W), IsSmoothRep U → IsSmoothRep V → IsSmoothRep W →
      Module.Free (R i.1) U → Module.Free (R i.1) V → Module.Free (R i.1) W →
      Function.Exact f.hom g.hom → ∀ m, Function.Exact
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map f)).f m).hom
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map g)).f m).hom) (m : ℤ) :
    Function.Surjective (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (aug (R i.1) H))).f m).hom := by
  intro z
  have ex0 : Function.Exact (aug (R i.1) H).hom (0 : Rep.trivial (R i.1) J (R i.1) ⟶ Rep.trivial (R i.1) J (R i.1)).hom := by
    intro v
    simp only [Rep.zero_hom]
    exact ⟨fun _ => aug_surj (R i.1) H v, fun _ => rfl⟩
  have e := hex (aug (R i.1) H) 0 (isSmooth_permutationRep _ H hopen) (isSmooth_trivial _) (isSmooth_trivial _) (free_perm _ _) (free_triv _)
    (free_triv _) ex0 m
  refine (e z).1 ?_
  rw [Functor.map_zero, Functor.map_zero]
  rfl

set_option maxHeartbeats 400000 in
theorem augΦ_ker {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) [CompactSpace J] (H : Subgroup J) [H.Normal]
    (hopen : IsOpen (H : Set J)) (i : StageIndex₂) (hex : ∀ {U V W : Rep.{0} (R i.1) J} (f : U ⟶ V) (g : V ⟶ W), IsSmoothRep U → IsSmoothRep V → IsSmoothRep W →
      Module.Free (R i.1) U → Module.Free (R i.1) V → Module.Free (R i.1) W →
      Function.Exact f.hom g.hom → ∀ m, Function.Exact
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map f)).f m).hom
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map g)).f m).hom) (m : ℤ) :
    LinearMap.ker (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (aug (R i.1) H))).f m).hom =
      Submodule.span (R i.1) (⋃ q : J ⧸ H, Set.range fun v =>
        (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))).f m).hom v - v) := by
  haveI : Finite (J ⧸ H) := Subgroup.quotient_finite_of_isOpen H hopen
  haveI : Fintype (J ⧸ H) := Fintype.ofFinite _
  let Ψ := compactInductionFunctor (R i.1) B.V J ⋙ blkFun D y 𝒜 B i ⋙ HomologicalComplex.eval _ _ m
  have e := hex (relMap (R i.1) H) (aug (R i.1) H) (isSmooth_relRep _ H hopen) (isSmooth_permutationRep _ H hopen) (isSmooth_trivial _)
    (free_perm _ _) (free_perm _ _) (free_triv _) (exact_rel (R i.1) H) m
  rw [LinearMap.exact_iff.1 e]
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    have h1 : Ψ.map (relMap (R i.1) H) = ∑ q, Ψ.map (proj (R i.1) H q) ≫ (Ψ.map (rmul (R i.1) H q) - 𝟙 _) := by
      rw [rel_sum, Functor.map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Functor.map_comp, Functor.map_sub]
      rw [CategoryTheory.Functor.map_id]
    change (Ψ.map (relMap (R i.1) H)).hom w ∈ _
    rw [h1]
    exact sum_mem_span (fun q => Ψ.map (rmul (R i.1) H q)) (fun q => Ψ.map (proj (R i.1) H q)) w
  · rw [Submodule.span_le]
    intro x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx
    obtain ⟨v, rfl⟩ := hq
    refine ⟨(Ψ.map (incl (R i.1) H q)).hom v, ?_⟩
    have h2 : Ψ.map (incl (R i.1) H q ≫ relMap (R i.1) H) = Ψ.map (rmul (R i.1) H q) - 𝟙 _ := by
      rw [incl_rel, Functor.map_sub]
      rw [CategoryTheory.Functor.map_id]
    have hs := congrArg (fun f => f.hom v) h2
    simp only [Functor.map_comp, ModuleCat.hom_comp, ModuleCat.hom_sub, ModuleCat.hom_id, LinearMap.comp_apply,
      LinearMap.sub_apply, LinearMap.id_apply] at hs
    exact hs

theorem fibre_bound (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : ∃ g : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃,
    haveI := (ok.ring i.1).isLocal
    ∀ m, Module.length (ResidueField (R i.1)) (((ArtinAllFields.OperatorCalculus.tens (residue (R i.1))).cx.obj
      ((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (Rep.trivial (R i.1) J (R i.1))))).homology m) ≤ g m := by
  obtain ⟨r, hr⟩ := fibre_blk_const D.X (𝒜 0) (apply_eq_empty_or_univ_of_eq_bot_or_top D h𝒜 0) B le hJ
  refine ⟨r, ?_⟩
  filter_upwards [fibre_blk_iso D ok h𝒜 B le hJ] with i hi
  have hl := (ok.ring i.1).isLocal
  letI : Algebra ℤ_[p] (ResidueField (R i.1)) := ((residue (R i.1)).comp (algebraMap ℤ_[p] (R i.1))).toAlgebra
  obtain ⟨e⟩ := hi
  have h0 : 𝒜 i.2 = 𝒜 0 := by rcases h𝒜 with rfl | rfl <;> rfl
  rw [h0] at e
  haveI : CharP (ResidueField (R i.1)) p := by
    rw [CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)]
    obtain ⟨n, hn⟩ := (ok.ring i.1).nil
    have hm : ((p : ℕ) : R i.1) ∈ maximalIdeal (R i.1) :=
      (IsLocalRing.maximalIdeal.isMaximal (R i.1)).isPrime.mem_of_pow_mem n (by rw [hn]; exact Ideal.zero_mem _)
    have := (IsLocalRing.residue_eq_zero_iff _).2 hm
    rwa [map_natCast] at this
  intro m
  obtain ⟨hf, hle⟩ := hr (ResidueField (R i.1)) m
  rw [(HomologicalComplex.homologyMapIso e m).toLinearEquiv.length_eq, Module.length_eq_finrank]
  exact_mod_cast hle

set_option maxHeartbeats 6000000 in
theorem perm_fibre' (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) : ∃ g : ℤ → ℕ, ∀ᶠ i in StageUltrafilter₃, ∀ (H : Subgroup J) [H.Normal],
    IsOpen (H : Set J) →
    haveI := (ok.ring i.1).isLocal
    ∃ (Q : ArtinAllFields.OperatorCalculus.Cx (R i.1)) (π : (blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (CosetPermutationRep (R i.1) H)) ⟶ Q),
      (∀ m, Function.Surjective (π.f m).hom) ∧
      (∀ m, LinearMap.ker (π.f m).hom = (maximalIdeal (R i.1) • ⊤ : Submodule (R i.1)
          (((blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (CosetPermutationRep (R i.1) H))).X m)) ⊔
        Submodule.span (R i.1) (⋃ q : J ⧸ H, Set.range fun v =>
          (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))).f m).hom v - v)) ∧
      ∀ m, Module.length (R i.1) (Q.homology m) ≤ g m := by
  obtain ⟨g, hg⟩ := fibre_bound D ok h𝒜 B le hJ
  refine ⟨g, ?_⟩
  filter_upwards [hg, chain_exact D ok h𝒜 B le hJ] with i hgi hex
  intro H _ hopen
  have hl := (ok.ring i.1).isLocal
  have hc : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  refine ⟨residueFibreComplex _, (blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (aug (R i.1) H)) ≫ toResidueFibreComplex _, ?_, ?_, ?_⟩
  · intro m
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact (toResidueFibreComplex_surjective _ m).comp (augΦ_surj D B J H hopen i hex m)
  · intro m
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.ker_comp, ker_toResidueFibreComplex, ← augΦ_ker D B J H hopen i hex m]
    have hmap : Submodule.map (((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (aug (R i.1) H))).f m).hom
        (maximalIdeal (R i.1) • ⊤) = maximalIdeal (R i.1) • ⊤ := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.2 (augΦ_surj D B J H hopen i hex m)]
    rw [← hmap, Submodule.comap_map_eq]
  · intro m
    rw [length_homology_residueFibreComplex]
    exact hgi m

set_option maxHeartbeats 6000000 in
theorem perm_obj {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) (H : Subgroup J) [H.Normal] (i : StageIndex₂) :
    (blkFun D y 𝒜 B i).obj ((compactInductionFunctor (R i.1) B.V J).obj (CosetPermutationRep (R i.1) H)) = permutationChainComplex D y 𝒜 B J H i := rfl

set_option maxHeartbeats 6000000 in
theorem perm_act {M : ℕ} (B : Blk N M D.K) (J : Subgroup (GA D.K M)) (H : Subgroup J) [H.Normal] (i : StageIndex₂) (q : J ⧸ H) :
    HEq ((blkFun D y 𝒜 B i).map ((compactInductionFunctor (R i.1) B.V J).map (rmul (R i.1) H q))) (permAct D y 𝒜 B J H i q) := HEq.rfl

set_option maxHeartbeats 6000000 in
theorem blockModelAt_of_isProP (ok : y.Ok) (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤) {M : ℕ} (B : Blk N M D.K) (le : B.V ⊆ wild p _)
    {J : Subgroup (GA D.K M)} (hJ : IsCompactOpenSubgroupAt B.V J) (pp : IsProP p J) : BlkModelAt D y 𝒜 B J := by
  obtain ⟨g, hg⟩ := perm_fibre' D ok h𝒜 B le hJ
  refine ⟨g, ?_⟩
  filter_upwards [hg, perm_free D ok h𝒜 B le hJ pp, tensor_rank D ok h𝒜 B le hJ] with i hgi hfree htr
  intro W W' κ hW r b s t e hκ m
  have hl := (ok.ring i.1).isLocal
  have ha := (ok.ring i.1).artinian
  have hopen := ker_open W W' hW
  have hc : CompactSpace J := isCompact_iff_compactSpace.1 hJ.compact
  have hfin : Finite (J ⧸ (W.ρ.ker ⊓ W'.ρ.ker)) := Subgroup.quotient_finite_of_isOpen _ hopen
  have pg := pgroup_quot (p := p) (W.ρ.ker ⊓ W'.ρ.ker) (pp _ inferInstance hopen)
  obtain ⟨Q, π, surj, ker, fib⟩ := transfer (perm_obj D B J (W.ρ.ker ⊓ W'.ρ.ker) i)
    (permAct D y 𝒜 B J (W.ρ.ker ⊓ W'.ρ.ker) i) _ (perm_act D B J (W.ρ.ker ⊓ W'.ρ.ker) i) g (hgi _ hopen)
  have grp := grp_min (A := R i.1) (P := J ⧸ (W.ρ.ker ⊓ W'.ρ.ker)) (ok.ring i.1).nil pg
    (permutationChainComplex D y 𝒜 B J (W.ρ.ker ⊓ W'.ρ.ker) i) Q (permAct D y 𝒜 B J (W.ρ.ker ⊓ W'.ρ.ker) i)
    (permAct_one D B J _ i) (permAct_mul D B J _ i) (hfree _ hopen) (perm_bd D ok h𝒜 B J _ i) π surj ker g fib
  have hH : ∀ x ∈ W.ρ.ker ⊓ W'.ρ.ker, W.ρ x = 1 ∧ W'.ρ x = 1 := fun x hx =>
    ⟨MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hx).1, MonoidHom.mem_ker.1 (Subgroup.mem_inf.1 hx).2⟩
  have key := htr _ hopen g grp W W' κ hH r b s t e hκ m
  convert key using 1

end ArtinAllFieldsProofs.BlockModelProP
