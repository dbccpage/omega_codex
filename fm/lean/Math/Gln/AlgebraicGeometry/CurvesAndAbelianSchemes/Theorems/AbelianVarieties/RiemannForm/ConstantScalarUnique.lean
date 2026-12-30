import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.GlobalFunctions.JacobianCechRankOfStructureSheaf
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.EulerCharacteristic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RiemannForm
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.RelativePicard.Functor
section
namespace FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_algebraMap_sections_top
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

set_option maxHeartbeats 3200000 in
theorem solution
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (𝒦 : A.OrderedAffineCover) (s : Γ(A, ⊤)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f ⊤
    ∃ c : K, s = algebraMap K Γ(A, ⊤) c := by
  classical
  letI instK : ∀ U : A.Opens, Algebra K Γ(A, U) := fun U => Scheme.TwoAffineOpenCover.algebraOfHom f U
  let F := OModulePresheaf.unit f

  let ρ : Γ(A, ⊤) →ₗ[K] F.cochain 𝒦 0 :=
    LinearMap.pi fun t => F.res (le_top : 𝒦.inter t ≤ ⊤)
  have hρ : ∀ (s : Γ(A, ⊤)) (t : 𝒦.Idx 0), ρ s t = (A.presheaf.map (homOfLE (le_top : 𝒦.inter t ≤ ⊤)).op).hom s :=
    fun _ _ => rfl

  have hker : ∀ s : Γ(A, ⊤), ρ s ∈ F.H0 𝒦 := by
    intro s
    rw [LinearMap.mem_ker]
    funext u
    rw [OModulePresheaf.d_apply]
    show ∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • F.res (𝒦.inter_le_inter_face u j) (F.res le_top s) = 0
    simp_rw [OModulePresheaf.res_res]
    rw [Fin.sum_univ_two]
    simp
  let ρ' : Γ(A, ⊤) →ₗ[K] ↥(F.H0 𝒦) := LinearMap.codRestrict (F.H0 𝒦) ρ hker

  have hinj : Function.Injective ρ' := by
    intro s t hst
    have hst' : ∀ i : 𝒦.Idx 0, ρ s i = ρ t i := fun i => by
      have := congrArg (fun x : ↥(F.H0 𝒦) => (x : F.cochain 𝒦 0) i) hst
      exact this

    let idx : 𝒦.ι → 𝒦.Idx 0 := fun i => ⟨fun _ => i, fun a b h => absurd h (by omega)⟩
    have hcov : (⊤ : A.Opens) ≤ ⨆ i : 𝒦.ι, 𝒦.inter (idx i) := by
      rw [← 𝒦.iSup_eq_top]
      refine iSup_le fun i => ?_
      refine le_trans ?_ (le_iSup (fun i => 𝒦.inter (idx i)) i)
      exact le_iInf fun _ => le_rfl
    exact TopCat.Sheaf.eq_of_locally_eq' A.sheaf (fun i : 𝒦.ι => 𝒦.inter (idx i)) ⊤ (fun i => homOfLE le_top) hcov s t
      (fun i => hst' (idx i))

  have h1 : Module.finrank K ↥(F.H0 𝒦) = 1 := by
    have := GoodReductionJacobian.AbelianSchemePropertyBundle.cechFinrank_unit_zero_eq_one K f hA 𝒦
    rwa [OModulePresheaf.cechFinrank_zero] at this
  haveI : Module.Finite K ↥(F.H0 𝒦) := Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  haveI : Module.Finite K Γ(A, ⊤) := Module.Finite.of_injective ρ' hinj
  have hle : Module.finrank K Γ(A, ⊤) ≤ 1 := h1 ▸ LinearMap.finrank_le_finrank_of_injective hinj

  rcases Nat.lt_or_ge 0 (Module.finrank K Γ(A, ⊤)) with hpos | hzero
  · haveI : Nontrivial Γ(A, ⊤) := Module.finrank_pos_iff.mp hpos
    have hinjK : Function.Injective (Algebra.linearMap K Γ(A, ⊤)) := (algebraMap K Γ(A, ⊤)).injective
    have hrange : LinearMap.range (Algebra.linearMap K Γ(A, ⊤)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinjK, Module.finrank_self]
      omega
    have : s ∈ LinearMap.range (Algebra.linearMap K Γ(A, ⊤)) := by rw [hrange]; trivial
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hc.symm⟩
  · have h0 : Module.finrank K Γ(A, ⊤) = 0 := by omega
    haveI : Subsingleton Γ(A, ⊤) := Module.finrank_zero_iff.mp h0
    exact ⟨0, Subsingleton.elim _ _⟩
end S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_algebraMap_sections_top
end FermatProofs
end
section
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.AbelianSchemePropertyBundle.exists_eq_algebraMap_sections_top
    (K : Type u) [Field K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (𝒦 : A.OrderedAffineCover) (s : Γ(A, ⊤)) :
    letI := Scheme.TwoAffineOpenCover.algebraOfHom f ⊤
    ∃ c : K, s = algebraMap K Γ(A, ⊤) c := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_AbelianSchemePropertyBundle_exists_eq_algebraMap_sections_top.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isConstScalar
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian AlgebraicGeometry.RiemannForm Opposite TopologicalSpace

namespace ConstScalarEndomorphism

variable {X : Scheme.{0}}

def res' (r : Γ(X, ⊤)) (U : X.Opens) : Γ(X, U) := X.presheaf.map (homOfLE (le_top (a := U))).op r

abbrev unitMod (X : Scheme.{0}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

def toU (V : X.Opens) (t : Γ(X, V)) : Γ(unitMod X, V) := t

def ofU (V : X.Opens) (t : Γ(unitMod X, V)) : Γ(X, V) := t
@[scoped simp] theorem ofUnitMod_toUnitMod (V : X.Opens) (t : Γ(X, V)) : ofU V (toU V t) = t := rfl
@[scoped simp] theorem toUnitMod_ofUnitMod (V : X.Opens) (t : Γ(unitMod X, V)) : toU V (ofU V t) = t := rfl
theorem toU_mul (V : X.Opens) (a t : Γ(X, V)) : toU V (a * t) = a • toU V t := rfl

theorem unit_end_app (τ : unitMod X ⟶ unitMod X) (V : X.Opens) (t : Γ(X, V)) :
    ofU V (τ.app V (toU V t)) = t * ofU V (τ.app V (toU V 1)) := by
  have h : toU V t = t • toU V 1 := by rw [← toU_mul, mul_one]
  rw [h, Scheme.Modules.Hom.app_smul]
  rfl

theorem unit_end_res (τ : unitMod X ⟶ unitMod X) {V W : X.Opens} (i : V ⟶ W) :
    X.presheaf.map i.op (ofU W (τ.app W (toU W 1))) = ofU V (τ.app V (toU V 1)) := by
  have h := PresheafOfModules.naturality_apply τ.val i.op (toU W 1)
  have h1 : (unitMod X).val.map i.op (toU W 1) = toU V 1 := by
    change X.presheaf.map i.op 1 = 1; exact map_one _
  rw [h1] at h
  exact h.symm

section Local
variable (M : X.Modules) (σ : M ⟶ M) (U : X.Opens) (e : M.restrict U.ι ≅ unitMod (U : Scheme.{0}))

def locEnd : unitMod (U : Scheme.{0}) ⟶ unitMod (U : Scheme.{0}) :=
  e.inv ≫ (Scheme.Modules.restrictFunctor U.ι).map σ ≫ e.hom

def locScalar : Γ((U : Scheme.{0}), ⊤) := ofU ⊤ ((locEnd M σ U e).app ⊤ (toU ⊤ 1))

theorem restrict_map_eq : (Scheme.Modules.restrictFunctor U.ι).map σ = e.hom ≫ locEnd M σ U e ≫ e.inv := by
  simp [locEnd]

theorem app_eq_locScalar_smul (V : (U : Scheme.{0}).Opens) (s : Γ(M.restrict U.ι, V)) :
    ((Scheme.Modules.restrictFunctor U.ι).map σ).app V s =
      ((U : Scheme.{0}).presheaf.map (homOfLE (le_top (a := V))).op (locScalar M σ U e)) • s := by
  rw [restrict_map_eq M σ U e, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app]
  change e.inv.app V ((locEnd M σ U e).app V (e.hom.app V s)) = _
  have h1 : (locEnd M σ U e).app V (e.hom.app V s) =
      toU V (ofU V (e.hom.app V s) * ofU V ((locEnd M σ U e).app V (toU V 1))) := by
    rw [← unit_end_app]; rfl
  rw [h1, mul_comm, toU_mul, Scheme.Modules.Hom.app_smul, toUnitMod_ofUnitMod]
  change _ • (e.hom ≫ e.inv).app V s = _
  rw [e.hom_inv_id, Scheme.Modules.Hom.id_app, locScalar, unit_end_res (locEnd M σ U e) (homOfLE (le_top (a := V)))]
  rfl

theorem app_image_eq_smul (V : (U : Scheme.{0}).Opens) (s : Γ(M, U.ι ''ᵁ V)) :
    σ.app (U.ι ''ᵁ V) s =
      ((U.ι.appIso V).inv ((U : Scheme.{0}).presheaf.map (homOfLE (le_top (a := V))).op (locScalar M σ U e))) • s :=
  app_eq_locScalar_smul M σ U e V s

end Local

theorem exists_eq_image {U : X.Opens} (W : X.Opens) (hW : W ≤ U.ι ''ᵁ ⊤) : ∃ V : (U : Scheme.{0}).Opens, W = U.ι ''ᵁ V := by
  refine ⟨U.ι ⁻¹ᵁ W, ?_⟩
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  rw [Scheme.Opens.ι_image_top] at hW
  exact (inf_eq_right.2 hW).symm

section Glue
variable (M : X.Modules) (hM : Scheme.Modules.IsInvertible M) (σ : M ⟶ M)
include hM

theorem exists_triv (x : X) : ∃ (U : X.Opens), x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unitMod (U : Scheme.{0})) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := hM.1 x
  exact ⟨U, hx, ⟨(Scheme.Modules.restrictFunctorIsoPullback U.ι).app M ≪≫ e⟩⟩

def Uo (x : X) : X.Opens := (exists_triv M hM x).choose
theorem mem_auxiliaryOpen (x : X) : x ∈ Uo M hM x := (exists_triv M hM x).choose_spec.1

def triv (x : X) : M.restrict (Uo M hM x).ι ≅ unitMod ((Uo M hM x) : Scheme.{0}) :=
  (exists_triv M hM x).choose_spec.2.some

def Wo (x : X) : X.Opens := (Uo M hM x).ι ''ᵁ ⊤
theorem Wo_eq_Uo (x : X) : Wo M hM x = Uo M hM x := Scheme.Opens.ι_image_top _
theorem mem_chosenOpen (x : X) : x ∈ Wo M hM x := by rw [Wo_eq_Uo]; exact mem_auxiliaryOpen M hM x
theorem top_le_iSup_chosenOpen : (⊤ : X.Opens) ≤ ⨆ x, Wo M hM x := fun x _ => Opens.mem_iSup.2 ⟨x, mem_chosenOpen M hM x⟩

def localScalarSection (x : X) : Γ(X, Wo M hM x) :=
  ((Uo M hM x).ι.appIso ⊤).inv (locScalar M σ (Uo M hM x) (triv M hM x))

theorem scalar_on (x : X) (W : X.Opens) (hW : W ≤ Wo M hM x) (s : Γ(M, W)) :
    σ.app W s = (X.presheaf.map (homOfLE hW).op (localScalarSection M hM σ x)) • s := by
  obtain ⟨V, rfl⟩ := exists_eq_image W hW
  rw [app_image_eq_smul M σ (Uo M hM x) (triv M hM x) V s]
  congr 1
  change (((Uo M hM x) : Scheme.{0}).presheaf.map (homOfLE (le_top (a := V))).op ≫ ((Uo M hM x).ι.appIso V).inv)
      (locScalar M σ (Uo M hM x) (triv M hM x)) = _
  rw [Scheme.Hom.appIso_inv_naturality]
  rfl

theorem scalar_unique (x : X) (W : X.Opens) (hW : W ≤ Wo M hM x) (b₁ b₂ : Γ(X, W))
    (h : ∀ s : Γ(M, W), b₁ • s = b₂ • s) : b₁ = b₂ := by
  obtain ⟨V, rfl⟩ := exists_eq_image W hW
  set e := triv M hM x
  let g : Γ(M.restrict (Uo M hM x).ι, V) := e.inv.app V (toU V 1)
  have hg : e.hom.app V g = toU V 1 := by
    change (e.inv ≫ e.hom).app V (toU V 1) = toU V 1
    rw [e.inv_hom_id, Scheme.Modules.Hom.id_app]; rfl

  set c₁ : Γ((Uo M hM x : Scheme.{0}), V) := ((Uo M hM x).ι.appIso V).hom b₁ with hc₁
  set c₂ : Γ((Uo M hM x : Scheme.{0}), V) := ((Uo M hM x).ι.appIso V).hom b₂ with hc₂
  have hb₁ : b₁ = ((Uo M hM x).ι.appIso V).inv c₁ := by rw [hc₁, Iso.hom_inv_id_apply]
  have hb₂ : b₂ = ((Uo M hM x).ι.appIso V).inv c₂ := by rw [hc₂, Iso.hom_inv_id_apply]
  have key : ∀ c : Γ((Uo M hM x : Scheme.{0}), V),
      e.hom.app V ((((Uo M hM x).ι.appIso V).inv c) • (show Γ(M, (Uo M hM x).ι ''ᵁ V) from g)) = toU V c := by
    intro c
    change e.hom.app V (c • g) = toU V c
    rw [Scheme.Modules.Hom.app_smul, hg, ← toU_mul, mul_one]
  have := h g
  rw [hb₁, hb₂] at this
  have h2 := congrArg (e.hom.app V) this
  rw [key, key] at h2
  rw [hb₁, hb₂]
  exact congrArg _ h2

theorem isCompatible_localScalar : TopCat.Presheaf.IsCompatible X.sheaf.obj (Wo M hM) (localScalarSection M hM σ) := by
  intro x y
  apply scalar_unique M hM x (Wo M hM x ⊓ Wo M hM y) inf_le_left
  intro s
  change (X.presheaf.map (homOfLE (inf_le_left : Wo M hM x ⊓ Wo M hM y ≤ Wo M hM x)).op (localScalarSection M hM σ x)) • s =
    (X.presheaf.map (homOfLE (inf_le_right : Wo M hM x ⊓ Wo M hM y ≤ Wo M hM y)).op (localScalarSection M hM σ y)) • s
  rw [← scalar_on M hM σ x _ inf_le_left s, ← scalar_on M hM σ y _ inf_le_right s]

theorem exists_global : ∃ r : Γ(X, ⊤), ∀ x : X,
    X.presheaf.map (homOfLE (le_top (a := Wo M hM x))).op r = localScalarSection M hM σ x := by
  obtain ⟨r, hr, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf (Wo M hM) ⊤ (fun x => homOfLE le_top)
    (top_le_iSup_chosenOpen M hM) (localScalarSection M hM σ) (isCompatible_localScalar M hM σ)
  exact ⟨r, hr⟩

theorem exists_forall_app_eq_smul : ∃ r : Γ(X, ⊤), ∀ (W : X.Opens) (s : Γ(M, W)), σ.app W s = res' r W • s := by
  obtain ⟨r, hr⟩ := exists_global M hM σ
  refine ⟨r, fun W s => ?_⟩

  apply TopCat.Sheaf.eq_of_locally_eq' ⟨M.presheaf, Scheme.Modules.isSheaf M⟩ (fun x => W ⊓ Wo M hM x) W
    (fun x => homOfLE inf_le_left) (fun y hy => Opens.mem_iSup.2 ⟨y, hy, mem_chosenOpen M hM y⟩)
  intro x
  change M.presheaf.map (homOfLE (inf_le_left : W ⊓ Wo M hM x ≤ W)).op (σ.app W s) =
    M.presheaf.map (homOfLE (inf_le_left : W ⊓ Wo M hM x ≤ W)).op (res' r W • s)
  rw [Scheme.Modules.map_smul]
  have h1 : M.presheaf.map (homOfLE (inf_le_left : W ⊓ Wo M hM x ≤ W)).op (σ.app W s) =
      σ.app (W ⊓ Wo M hM x) (M.presheaf.map (homOfLE (inf_le_left : W ⊓ Wo M hM x ≤ W)).op s) :=
    (PresheafOfModules.naturality_apply σ.val (homOfLE (inf_le_left : W ⊓ Wo M hM x ≤ W)).op s).symm
  rw [h1, scalar_on M hM σ x _ inf_le_right]
  congr 1
  rw [← hr x]
  change (X.presheaf.map _ ≫ X.presheaf.map _) r = (X.presheaf.map _ ≫ X.presheaf.map _) r
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

end Glue

theorem exists_orderedAffineCover (Y : Scheme.{0}) [CompactSpace Y] : Nonempty Y.OrderedAffineCover := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : Y.affineOpens => ((U : Y.Opens) : Set Y))
    (fun U => (U : Y.Opens).2) (fun y _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
      exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, hyU⟩)
  let ι : Type := {U : Y.affineOpens // U ∈ t}
  letI : Fintype ι := inferInstance
  letI : LinearOrder ι := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  refine ⟨{ ι := ι, U := fun i => (i.1 : Y.Opens), isAffineOpen := fun i => i.1.2, iSup_eq_top := ?_ }⟩
  refine eq_top_iff.2 fun y _ => ?_
  have := ht (Set.mem_univ y)
  simp only [Set.mem_iUnion, exists_prop] at this
  obtain ⟨U, hUt, hyU⟩ := this
  exact Opens.mem_iSup.2 ⟨⟨U, hUt⟩, hyU⟩

end ConstScalarEndomorphism
p2m_reactivate "FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isConstScalar.ConstScalarEndomorphism"

open ConstScalarEndomorphism in
theorem solution
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (σ : M ⟶ M) :
    ∃! c : k, IsConstScalar f σ c := by
  classical
  haveI : IsProper f := hA.proper
  haveI : CompactSpace A := by
    constructor
    have := QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ CompactSpace.isCompact_univ
    simpa using this
  obtain ⟨𝒦⟩ := exists_orderedAffineCover A
  obtain ⟨r, hr⟩ := exists_forall_app_eq_smul M hM σ
  obtain ⟨c, hc⟩ := GoodReductionJacobian.AbelianSchemePropertyBundle.exists_eq_algebraMap_sections_top k f hA 𝒦 r
  have happ : ∀ c : k, f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) =
      (f.appLE ⊤ ⊤ le_top) ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := fun c => by
    have : f.appLE ⊤ ⊤ le_top = f.appTop := by
      show _ = f.app ⊤; rw [Scheme.Hom.app_eq_appLE]; rfl
    rw [this]
  have hcval : IsConstScalar f σ c := by
    intro U s
    rw [hr U s, hc, happ]
    rfl
  refine ⟨c, hcval, fun c' hc' => ?_⟩

  obtain ⟨x, -⟩ := (hA.connectedFibres (IsLocalRing.closedPoint k)).nonempty
  have hres : A.presheaf.map (homOfLE (le_top (a := Wo M hM x))).op (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c')) =
      A.presheaf.map (homOfLE (le_top (a := Wo M hM x))).op (f.appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) := by
    refine scalar_unique M hM x (Wo M hM x) le_rfl _ _ fun s => ?_
    have e1 := hc' (Wo M hM x) s
    have e2 := hcval (Wo M hM x) s
    rw [← e1, ← e2]
  haveI : Nonempty ↥(Wo M hM x) := ⟨⟨x, mem_chosenOpen M hM x⟩⟩
  let φ : k →+* Γ(A, Wo M hM x) :=
    (A.presheaf.map (homOfLE (le_top (a := Wo M hM x))).op).hom.comp
      (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
  exact φ.injective hres
end
end S_AlgebraicGeometry_RiemannForm_existsUnique_isConstScalar
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RiemannForm

theorem AlgebraicGeometry.RiemannForm.existsUnique_isConstScalar
    (k : Type) [Field k] {A : Scheme.{0}} (f : A ⟶ Spec (CommRingCat.of k))
    (hA : AbelianSchemePropertyBundle k f)
    (M : A.Modules) (hM : Scheme.Modules.IsInvertible M) (σ : M ⟶ M) :
    ∃! c : k, IsConstScalar f σ c := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_RiemannForm_existsUnique_isConstScalar.solution
end
