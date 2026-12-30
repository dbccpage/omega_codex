import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativePicardZero
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.RelativeGroupLaw
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.GoodReductionJacobian.RelativeGroupLawKernel
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.NeronModels.EndomorphismExtension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.AbelianSchemes.EndomorphismDegree
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianFiniteFlatOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.MultiplicationMap.JacobianUnramifiedOfUnit
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.Rigidity.JacobianEqOnPrimePowerTorsion
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.AbelianVarieties.RelativeGroupLaw.JacobianMultiplicationSurjectiveOnPoints
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_eq_pow_of_forall_isTorsionPoint_schemeHomOverComp_eq_one
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace TorsionKillingDivisibility

section Points

variable {R : Type u} [CommRing R] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of R)}

theorem transition_idPoint {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    (x : SchemeHomOver t f) :
    GoodReductionJacobian.schemeHomOverComp x.1 x.2 (RelativeGroupLaw.idPoint (f := f)) = x :=
  Subtype.ext (Category.comp_id x.1)

theorem nsmul_coe (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) :
    (L.nsmul t n x).1 = x.1 ≫ L.schemeNsmul n := by
  have h := L.nsmul_natural f t x.1 x.2 n RelativeGroupLaw.idPoint
  rw [transition_idPoint] at h
  rw [← h]
  rfl

theorem one_coe (L : RelativeGroupLaw R f) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    (L.one t).1 = t ≫ (L.one (𝟙 (Spec (CommRingCat.of R)))).1 := by
  have h := L.one_natural (𝟙 (Spec (CommRingCat.of R))) t t (Category.comp_id t)
  rw [← h]
  rfl

theorem nsmul_eq_pow (L : RelativeGroupLaw R f) (hc : L.IsCommutative) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (n : ℕ) (x : SchemeHomOver t f) :
    L.nsmul t n x = (letI := L.pointCommGroup hc t; x ^ n) := by
  letI := L.pointCommGroup hc t
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [RelativeGroupLaw.nsmul_succ, ih, pow_succ]
      rfl

theorem transition_postcomp {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    (x : SchemeHomOver t f) (β : SchemeHomOver f f) :
    GoodReductionJacobian.schemeHomOverComp ψ hψ (NeronModelInfra.schemeHomOverComp x β) =
      NeronModelInfra.schemeHomOverComp (GoodReductionJacobian.schemeHomOverComp ψ hψ x) β :=
  Subtype.ext (Category.assoc _ _ _).symm

def IsHom (L : RelativeGroupLaw R f) (β : SchemeHomOver f f) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver t f),
    NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
      L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β)

namespace IsHom

variable {L : RelativeGroupLaw R f} {β : SchemeHomOver f f}

theorem comp_one (H : IsHom L β) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (L.one t) β = L.one t := by
  letI := L.pointGroup t
  have h := H t (L.one t) (L.one t)
  rw [L.one_mul] at h

  have h' : (NeronModelInfra.schemeHomOverComp (L.one t) β) * 1 =
      (NeronModelInfra.schemeHomOverComp (L.one t) β) *
        (NeronModelInfra.schemeHomOverComp (L.one t) β) := by
    rw [mul_one]; exact h
  exact (mul_left_cancel h').symm

theorem comp_nsmul (H : IsHom L β) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    (n : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.nsmul t n x) β =
      L.nsmul t n (NeronModelInfra.schemeHomOverComp x β) := by
  induction n with
  | zero => exact H.comp_one t
  | succ n ih => rw [RelativeGroupLaw.nsmul_succ, RelativeGroupLaw.nsmul_succ, H, ih]

end IsHom

theorem idPoint_comp (β : SchemeHomOver f f) :
    NeronModelInfra.schemeHomOverComp (RelativeGroupLaw.idPoint (f := f)) β = β :=
  Subtype.ext (Category.id_comp β.1)

end Points

section Split

variable {K : Type u} [Field K]

theorem hom_ext_of_forall_point [IsAlgClosed K] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (CommRingCat.of K)) [IsFinite g] [Etale g] {Y : Scheme.{u}} (u v : Z ⟶ Y)
    (h : ∀ p : Spec (CommRingCat.of K) ⟶ Z, p ≫ g = 𝟙 _ → p ≫ u = p ≫ v) : u = v := by
  classical
  haveI : IsAffine Z := isAffine_of_isAffineHom g

  set ψ : CommRingCat.of K ⟶ Γ(Z, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ g.appTop with hψ
  have hg : g = Z.isoSpec.hom ≫ Spec.map ψ := by
    rw [hψ, Spec.map_comp, Scheme.isoSpec_hom_naturality_assoc, Scheme.isoSpec_Spec_hom,
      ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  have hSpec : Spec.map ψ = Z.isoSpec.inv ≫ g := by rw [hg, Iso.inv_hom_id_assoc]
  haveI : IsFinite (Spec.map ψ) := by rw [hSpec]; infer_instance
  haveI : Etale (Spec.map ψ) := by rw [hSpec]; infer_instance
  have hfin : ψ.hom.Finite := (IsFinite.SpecMap_iff ψ).mp inferInstance
  have het : ψ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).mp inferInstance
  letI alg : Algebra K Γ(Z, ⊤) := ψ.hom.toAlgebra
  haveI : Algebra.Etale K Γ(Z, ⊤) := het
  haveI : Module.Finite K Γ(Z, ⊤) := hfin
  obtain ⟨I, hI, Ai, _, _, e, hsep⟩ :=
    (Algebra.FormallyEtale.iff_exists_algEquiv_prod K Γ(Z, ⊤)).mp inferInstance

  have hAi : ∀ i, Function.Bijective (algebraMap K (Ai i)) := fun i => by
    haveI := hsep i
    haveI : Algebra.IsIntegral K (Ai i) := ⟨Algebra.IsSeparable.isIntegral K⟩
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ei : ∀ i, K ≃ₐ[K] Ai i := fun i => AlgEquiv.ofBijective (Algebra.ofId K (Ai i)) (hAi i)
  let e' : Γ(Z, ⊤) ≃ₐ[K] (I → K) := e.trans (AlgEquiv.piCongrRight fun i => (ei i).symm)
  haveI := Fintype.ofFinite I

  let Rg : I → CommRingCat.{u} := fun _ => CommRingCat.of K
  let φiso : Γ(Z, ⊤) ≅ CommRingCat.of (I → K) := e'.toRingEquiv.toCommRingCatIso
  let Φ : (∐ fun i : I => Spec (Rg i)) ⟶ Z := sigmaSpec Rg ≫ Spec.map φiso.hom ≫ Z.isoSpec.inv
  haveI : IsIso Φ := inferInstance
  apply (cancel_epi Φ).mp
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc, ← Category.assoc]
  apply h

  change ((Sigma.ι (fun i : I => Spec (Rg i)) i ≫ sigmaSpec Rg) ≫ Spec.map φiso.hom ≫
    Z.isoSpec.inv) ≫ g = 𝟙 _
  rw [ι_sigmaSpec, Category.assoc, Category.assoc, ← hSpec, ← Spec.map_comp, ← Spec.map_comp]
  have hring : ((ψ ≫ φiso.hom) ≫ CommRingCat.ofHom (Pi.evalRingHom (fun i : I => (Rg i : Type u)) i))
      = 𝟙 _ := by
    ext k
    change Pi.evalRingHom (fun _ : I => K) i (e' (algebraMap K Γ(Z, ⊤) k)) = k
    rw [AlgEquiv.commutes]
    rfl
  rw [hring, Spec.map_id]

end Split

section Nsmul

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem connectedSpace (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace A := by
  rw [connectedSpace_iff_univ]
  have h := hA.connectedFibres (IsLocalRing.closedPoint K)
  convert h using 1
  exact (Set.eq_univ_of_forall fun a => Subsingleton.elim _ _).symm

theorem surjective_of_isFinite_of_flat [LocallyOfFiniteType f] [PreconnectedSpace A]
    (N : A ⟶ A) [IsFinite N] [Flat N] : Surjective N := by
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : LocallyOfFinitePresentation N := inferInstance
  have hlc := Scheme.Hom.isLocallyConstant_finrank N
  refine (Scheme.Hom.one_le_finrank_iff_surjective N).mp fun x => ?_
  rw [hlc.apply_eq_of_preconnectedSpace x (N x)]
  exact Scheme.Hom.one_le_finrank_map N x

theorem nsmul_props (L : RelativeGroupLaw K f) (hc : L.IsCommutative)
    (hA : AbelianSchemePropertyBundle K f) (n : ℕ) (hn : (n : K) ≠ 0) :
    IsFinite (L.schemeNsmul n) ∧ Flat (L.schemeNsmul n) ∧ Etale (L.schemeNsmul n) ∧
      Surjective (L.schemeNsmul n) := by
  have hcomm : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      L.mul t x y = L.mul t y x := fun t x y => hc t x y
  have hn' : IsUnit (n : K) := isUnit_iff_ne_zero.mpr hn
  obtain ⟨hfinN, hflatN⟩ := L.isFinite_and_flat_schemeNsmul_of_isUnit hA hcomm n hn'
  haveI := hfinN
  haveI := hflatN
  haveI : FormallyUnramified (L.schemeNsmul n) :=
    L.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing hcomm n hn'
  haveI : Smooth f := hA.smooth
  haveI : ConnectedSpace A := connectedSpace hA
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : LocallyOfFinitePresentation (L.schemeNsmul n) := inferInstance
  haveI : Etale (L.schemeNsmul n) := Etale.of_formallyUnramified_of_flat _
  exact ⟨hfinN, hflatN, this, surjective_of_isFinite_of_flat (f := f) (L.schemeNsmul n)⟩

end Nsmul

section Torsion

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem kerι_comp_base (L : RelativeGroupLaw K f) (n : ℕ) :
    pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ f =
      L.schemeKerStr n := by
  calc pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ f
      = pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫
          (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over]
    _ = (pullback.snd (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫
          (L.one (𝟙 (Spec (CommRingCat.of K)))).1) ≫ f := by
        rw [← Category.assoc, pullback.condition]
    _ = L.schemeKerStr n := by
        rw [Category.assoc, (L.one (𝟙 (Spec (CommRingCat.of K)))).2, Category.comp_id]

theorem kerι_comp_eq [IsAlgClosed K] (L : RelativeGroupLaw K f) (n : ℕ)
    [IsFinite (L.schemeNsmul n)] [Etale (L.schemeNsmul n)] (β : SchemeHomOver f f)
    (hker : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x →
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))) :
    pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ β.1 =
      L.schemeKerStr n ≫ (L.one (𝟙 (Spec (CommRingCat.of K)))).1 := by
  set e := L.one (𝟙 (Spec (CommRingCat.of K))) with he
  set ι := pullback.fst (L.schemeNsmul n) e.1 with hι
  apply hom_ext_of_forall_point (L.schemeKerStr n)
  intro p hp
  let x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f :=
    ⟨p ≫ ι, by rw [Category.assoc, hι, kerι_comp_base, hp]⟩
  have hx : L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x := by
    change L.nsmul _ n x = e
    apply Subtype.ext
    rw [nsmul_coe]
    change (p ≫ ι) ≫ L.schemeNsmul n = e.1
    rw [Category.assoc, hι, pullback.condition, ← Category.assoc]
    change (p ≫ L.schemeKerStr n) ≫ e.1 = e.1
    rw [hp, Category.id_comp]
  have h := congrArg Subtype.val (hker x hx)
  change (p ≫ ι) ≫ β.1 = e.1 at h
  rw [← Category.assoc, h, ← Category.assoc, hp, Category.id_comp]

theorem comp_eq_one_of_isTorsionPoint (L : RelativeGroupLaw K f) (n : ℕ) (β : SchemeHomOver f f)
    (hK : pullback.fst (L.schemeNsmul n) (L.one (𝟙 (Spec (CommRingCat.of K)))).1 ≫ β.1 =
      L.schemeKerStr n ≫ (L.one (𝟙 (Spec (CommRingCat.of K)))).1)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (d : SchemeHomOver t f)
    (hd : L.IsTorsionPoint t n d) :
    NeronModelInfra.schemeHomOverComp d β = L.one t := by
  apply Subtype.ext
  change d.1 ≫ β.1 = (L.one t).1
  have h1 : d.1 ≫ L.schemeNsmul n = t ≫ (L.one (𝟙 (Spec (CommRingCat.of K)))).1 := by
    rw [← nsmul_coe, ← one_coe]
    exact congrArg Subtype.val hd
  rw [← pullback.lift_fst d.1 t h1, Category.assoc, hK, ← Category.assoc, pullback.lift_snd]
  exact (one_coe L t).symm

end Torsion

section Descent

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

theorem comp_eq_of_comp_nsmul_eq (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (n : ℕ)
    (β : SchemeHomOver f f) (H : IsHom L β)
    (hT : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (d : SchemeHomOver t f),
      L.IsTorsionPoint t n d → NeronModelInfra.schemeHomOverComp d β = L.one t)
    {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ A) (h : g₁ ≫ L.schemeNsmul n = g₂ ≫ L.schemeNsmul n) :
    g₁ ≫ β.1 = g₂ ≫ β.1 := by
  have hy : g₂ ≫ f = g₁ ≫ f := by
    calc g₂ ≫ f = g₂ ≫ (L.schemeNsmul n ≫ f) := by rw [L.schemeNsmul_over]
      _ = (g₁ ≫ L.schemeNsmul n) ≫ f := by rw [← Category.assoc, ← h]
      _ = g₁ ≫ f := by rw [Category.assoc, L.schemeNsmul_over]
  let x : SchemeHomOver (g₁ ≫ f) f := ⟨g₁, rfl⟩
  let y : SchemeHomOver (g₁ ≫ f) f := ⟨g₂, hy⟩
  letI := L.pointCommGroup hc (g₁ ≫ f)
  have hxy : x ^ n = y ^ n := by
    rw [← nsmul_eq_pow, ← nsmul_eq_pow]
    apply Subtype.ext
    rw [nsmul_coe, nsmul_coe]
    exact h
  have hd : L.IsTorsionPoint (g₁ ≫ f) n (x * y⁻¹) := by
    change L.nsmul _ n (x * y⁻¹) = L.one _
    rw [nsmul_eq_pow L hc]
    change (x * y⁻¹) ^ n = 1
    rw [mul_pow, inv_pow, hxy, mul_inv_cancel]
  have hkill := hT (g₁ ≫ f) (x * y⁻¹) hd
  have hhom := H (g₁ ≫ f) (x * y⁻¹) y
  rw [hkill] at hhom
  change NeronModelInfra.schemeHomOverComp (x * y⁻¹ * y) β =
    1 * NeronModelInfra.schemeHomOverComp y β at hhom
  rw [inv_mul_cancel_right, one_mul] at hhom
  exact congrArg Subtype.val hhom

theorem isHom_of_nsmul_comp_eq (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (n : ℕ)
    [Flat (L.schemeNsmul n)] [Surjective (L.schemeNsmul n)] [QuasiCompact (L.schemeNsmul n)]
    (β : SchemeHomOver f f) (H : IsHom L β) (γ : SchemeHomOver f f)
    (hγ : L.schemeNsmul n ≫ γ.1 = β.1) : IsHom L γ := by
  intro T t x y
  have H0 : ∀ {T' : Scheme.{u}} (t' : T' ⟶ Spec (CommRingCat.of K)) (z : SchemeHomOver t' f),
      NeronModelInfra.schemeHomOverComp (L.nsmul t' n z) γ =
        NeronModelInfra.schemeHomOverComp z β := by
    intro T' t' z
    apply Subtype.ext
    change (L.nsmul t' n z).1 ≫ γ.1 = z.1 ≫ β.1
    rw [nsmul_coe, Category.assoc, hγ]

  have hNf : L.schemeNsmul n ≫ f = f := L.schemeNsmul_over n
  let p₁ := pullback.fst x.1 (L.schemeNsmul n)
  let q₁ := pullback.snd x.1 (L.schemeNsmul n)
  have hpq₁ : p₁ ≫ x.1 = q₁ ≫ L.schemeNsmul n := pullback.condition
  let p₂ := pullback.fst (p₁ ≫ y.1) (L.schemeNsmul n)
  let q₂ := pullback.snd (p₁ ≫ y.1) (L.schemeNsmul n)
  have hpq₂ : p₂ ≫ p₁ ≫ y.1 = q₂ ≫ L.schemeNsmul n := pullback.condition
  let ψ := p₂ ≫ p₁
  let t₂ := ψ ≫ t
  have hq₁ : (p₂ ≫ q₁) ≫ f = t₂ := by
    calc (p₂ ≫ q₁) ≫ f = p₂ ≫ q₁ ≫ (L.schemeNsmul n ≫ f) := by rw [Category.assoc, hNf]
      _ = p₂ ≫ (q₁ ≫ L.schemeNsmul n) ≫ f := by rw [Category.assoc]
      _ = p₂ ≫ (p₁ ≫ x.1) ≫ f := by rw [hpq₁]
      _ = t₂ := by rw [Category.assoc, x.2]; rfl
  have hq₂ : q₂ ≫ f = t₂ := by
    calc q₂ ≫ f = q₂ ≫ (L.schemeNsmul n ≫ f) := by rw [hNf]
      _ = (q₂ ≫ L.schemeNsmul n) ≫ f := by rw [Category.assoc]
      _ = (p₂ ≫ p₁ ≫ y.1) ≫ f := by rw [hpq₂]
      _ = t₂ := by rw [Category.assoc, Category.assoc, y.2]; rfl
  let x' : SchemeHomOver t₂ f := ⟨p₂ ≫ q₁, hq₁⟩
  let y' : SchemeHomOver t₂ f := ⟨q₂, hq₂⟩
  have hx' : GoodReductionJacobian.schemeHomOverComp ψ rfl x = L.nsmul t₂ n x' := by
    apply Subtype.ext
    rw [nsmul_coe]
    change (p₂ ≫ p₁) ≫ x.1 = (p₂ ≫ q₁) ≫ L.schemeNsmul n
    rw [Category.assoc, hpq₁, Category.assoc]
  have hy' : GoodReductionJacobian.schemeHomOverComp ψ rfl y = L.nsmul t₂ n y' := by
    apply Subtype.ext
    rw [nsmul_coe]
    change (p₂ ≫ p₁) ≫ y.1 = q₂ ≫ L.schemeNsmul n
    rw [Category.assoc]
    exact hpq₂
  haveI : Epi ψ := epi_comp _ _
  apply Subtype.ext
  apply (cancel_epi ψ).mp
  have lhs : ψ ≫ (NeronModelInfra.schemeHomOverComp (L.mul t x y) γ).1 =
      (NeronModelInfra.schemeHomOverComp (L.mul t₂ (L.nsmul t₂ n x') (L.nsmul t₂ n y')) γ).1 := by
    have hm := L.mul_natural t t₂ ψ rfl x y
    rw [hx', hy'] at hm
    rw [← hm]
    rfl
  have rhs : ψ ≫ (L.mul t (NeronModelInfra.schemeHomOverComp x γ)
        (NeronModelInfra.schemeHomOverComp y γ)).1 =
      (L.mul t₂ (NeronModelInfra.schemeHomOverComp (L.nsmul t₂ n x') γ)
        (NeronModelInfra.schemeHomOverComp (L.nsmul t₂ n y') γ)).1 := by
    have hm := L.mul_natural t t₂ ψ rfl (NeronModelInfra.schemeHomOverComp x γ)
      (NeronModelInfra.schemeHomOverComp y γ)
    rw [transition_postcomp, transition_postcomp, hx', hy'] at hm
    rw [← hm]
    rfl
  rw [lhs, rhs]
  congr 1
  letI := L.pointCommGroup hc t₂
  have hmul : L.mul t₂ (L.nsmul t₂ n x') (L.nsmul t₂ n y') = L.nsmul t₂ n (L.mul t₂ x' y') := by
    rw [nsmul_eq_pow L hc, nsmul_eq_pow L hc, nsmul_eq_pow L hc]
    change x' ^ n * y' ^ n = (x' * y') ^ n
    rw [mul_pow]
  rw [hmul, H0, H0, H0, H t₂ x' y']

theorem exists_nsmul_comp_eq (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (n : ℕ)
    [Flat (L.schemeNsmul n)] [Surjective (L.schemeNsmul n)] [QuasiCompact (L.schemeNsmul n)]
    (β : SchemeHomOver f f) (H : IsHom L β)
    (hT : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (d : SchemeHomOver t f),
      L.IsTorsionPoint t n d → NeronModelInfra.schemeHomOverComp d β = L.one t) :
    ∃ γ : SchemeHomOver f f, L.schemeNsmul n ≫ γ.1 = β.1 := by
  let γ₀ : A ⟶ A := EffectiveEpi.desc (L.schemeNsmul n) β.1
    (fun g₁ g₂ h => comp_eq_of_comp_nsmul_eq L hc n β H hT g₁ g₂ h)
  have hγ₀ : L.schemeNsmul n ≫ γ₀ = β.1 := EffectiveEpi.fac _ _ _
  refine ⟨⟨γ₀, ?_⟩, hγ₀⟩
  apply (cancel_epi (L.schemeNsmul n)).mp
  rw [← Category.assoc, hγ₀, β.2, L.schemeNsmul_over]

end Descent

theorem main (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}}
    (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (n : ℕ) (hn : (n : K) ≠ 0) (β : SchemeHomOver f f) (H : IsHom L β)
    (hker : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x →
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))) :
    ∃ γ : SchemeHomOver f f, IsHom L γ ∧ β = (letI := L.pointCommGroup hc f; γ ^ n) := by
  obtain ⟨hfin, hflat, het, hsurj⟩ := nsmul_props L hc hA n hn
  haveI := hfin
  haveI := hflat
  haveI := het
  haveI := hsurj
  have hK := kerι_comp_eq L n β hker
  have hT : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (d : SchemeHomOver t f),
      L.IsTorsionPoint t n d → NeronModelInfra.schemeHomOverComp d β = L.one t :=
    fun t d hd => comp_eq_one_of_isTorsionPoint L n β hK t d hd
  obtain ⟨γ, hγ⟩ := exists_nsmul_comp_eq L hc n β H hT
  have Hγ : IsHom L γ := isHom_of_nsmul_comp_eq L hc n β H γ hγ
  refine ⟨γ, Hγ, ?_⟩
  rw [← nsmul_eq_pow L hc]
  have h := Hγ.comp_nsmul f n RelativeGroupLaw.idPoint
  rw [idPoint_comp] at h
  rw [← h]
  apply Subtype.ext
  change β.1 = (L.nsmul f n RelativeGroupLaw.idPoint).1 ≫ γ.1
  exact hγ.symm

end TorsionKillingDivisibility

open TorsionKillingDivisibility in
theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (n : ℕ) (hn : (n : K) ≠ 0) (β : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    (hker : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x →
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))) :
    ∃ γ : SchemeHomOver f f,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
          L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ)) ∧
      β = (letI := L.pointCommGroup hc f; γ ^ n) := by
  obtain ⟨γ, Hγ, h⟩ := main K f L hc hA n hn β (fun T t x y => hβ t x y) hker
  exact ⟨γ, fun t x y => Hγ t x y, h⟩

end
end S_GoodReductionJacobian_RelativeGroupLaw_exists_eq_pow_of_forall_isTorsionPoint_schemeHomOverComp_eq_one
end FermatProofs
end
section
attribute [-instance] int_three_isPrime int_bot_isPrime instTopologicallyFGOfFiniteType
attribute [-simp] GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.exists_eq_pow_of_forall_isTorsionPoint_schemeHomOverComp_eq_one
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (n : ℕ) (hn : (n : K) ≠ 0) (β : SchemeHomOver f f)
    (hβ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β))
    (hker : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x →
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K)))) :
    ∃ γ : SchemeHomOver f f,
      (∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
        NeronModelInfra.schemeHomOverComp (L.mul t x y) γ =
          L.mul t (NeronModelInfra.schemeHomOverComp x γ) (NeronModelInfra.schemeHomOverComp y γ)) ∧
      β = (letI := L.pointCommGroup hc f; γ ^ n) := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_exists_eq_pow_of_forall_isTorsionPoint_schemeHomOverComp_eq_one.solution
end
section
namespace FermatProofs.S_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul

set_option autoImplicit false

namespace SerreLemmaLinear

open Module Polynomial

variable {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]

def PCong (p : ℕ) (D : Module.End R M) (k : ℕ) : Prop :=
  ∀ x : M, ∃ y : M, D x = p ^ k • y

namespace PCong

variable {p : ℕ}

theorem zero_right (D : Module.End R M) : PCong p D 0 :=
  fun x => ⟨D x, by rw [pow_zero, one_smul]⟩

theorem zero_left (k : ℕ) : PCong p (0 : Module.End R M) k :=
  fun _ => ⟨0, by rw [LinearMap.zero_apply, smul_zero]⟩

theorem mono {D : Module.End R M} {k j : ℕ} (h : PCong p D k) (hjk : j ≤ k) : PCong p D j := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨p ^ (k - j) • y, ?_⟩
  rw [hy, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hjk]

theorem add {D D' : Module.End R M} {k : ℕ} (h : PCong p D k) (h' : PCong p D' k) :
    PCong p (D + D') k := by
  intro x
  obtain ⟨y, hy⟩ := h x
  obtain ⟨y', hy'⟩ := h' x
  exact ⟨y + y', by rw [LinearMap.add_apply, hy, hy', smul_add]⟩

theorem neg {D : Module.End R M} {k : ℕ} (h : PCong p D k) : PCong p (-D) k := by
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨-y, by rw [LinearMap.neg_apply, hy, smul_neg]⟩

theorem mul_left {D : Module.End R M} {k : ℕ} (h : PCong p D k) (D' : Module.End R M) :
    PCong p (D' * D) k := by
  intro x
  obtain ⟨y, hy⟩ := h x
  exact ⟨D' y, by rw [Module.End.mul_apply, hy, map_nsmul]⟩

theorem mul_right {D : Module.End R M} {k : ℕ} (h : PCong p D k) (D' : Module.End R M) :
    PCong p (D * D') k := by
  intro x
  obtain ⟨y, hy⟩ := h (D' x)
  exact ⟨y, by rw [Module.End.mul_apply, hy]⟩

theorem natCast_mul (X : Module.End R M) (j : ℕ) :
    PCong p (((p ^ j : ℕ) : Module.End R M) * X) j :=
  fun x => ⟨X x, by rw [Module.End.mul_apply, Module.End.natCast_apply]⟩

end PCong

theorem smul_pow_cancel {p : ℕ} (htf : ∀ x : M, p • x = 0 → x = 0) :
    ∀ (j : ℕ) {x y : M}, p ^ j • x = p ^ j • y → x = y := by
  intro j
  induction j with
  | zero => intro x y h; simpa using h
  | succ j ih =>
      intro x y h
      apply ih
      have h' : p • (p ^ j • x - p ^ j • y) = 0 := by
        rw [smul_sub, ← mul_smul, ← mul_smul, ← pow_succ', h, sub_self]
      exact sub_eq_zero.mp (htf _ h')

theorem natCast_mul_cancel {p : ℕ} (htf : ∀ x : M, p • x = 0 → x = 0) (j : ℕ)
    {F G : Module.End R M}
    (h : ((p ^ j : ℕ) : Module.End R M) * F = ((p ^ j : ℕ) : Module.End R M) * G) : F = G := by
  ext x
  have := congrArg (fun T : Module.End R M => T x) h
  simp only [Module.End.mul_apply, Module.End.natCast_apply] at this
  exact smul_pow_cancel htf j this

theorem PCong.exists_eq_natCast_mul {p : ℕ} (htf : ∀ x : M, p • x = 0 → x = 0)
    {D : Module.End R M} {k : ℕ} (h : PCong p D k) :
    ∃ W : Module.End R M, D = ((p ^ k : ℕ) : Module.End R M) * W := by
  classical
  choose w hw using h
  refine ⟨{ toFun := w, map_add' := ?_, map_smul' := ?_ }, ?_⟩
  · intro x y
    apply smul_pow_cancel htf k
    rw [← hw, map_add, hw, hw, smul_add]
  · intro r x
    apply smul_pow_cancel htf k
    rw [← hw, map_smul, hw, RingHom.id_apply, smul_comm]
  · ext x
    rw [Module.End.mul_apply, Module.End.natCast_apply]
    exact hw x

theorem PCong.of_natCast_mul_succ {p : ℕ} (htf : ∀ x : M, p • x = 0 → x = 0)
    {W : Module.End R M} {b : ℕ}
    (h : PCong p (((p ^ b : ℕ) : Module.End R M) * W) (b + 1)) : PCong p W 1 := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨y, smul_pow_cancel htf b ?_⟩
  rw [Module.End.mul_apply, Module.End.natCast_apply] at hy
  rw [hy, ← mul_smul, ← pow_add]

theorem exists_one_add_X_pow (n : ℕ) :
    ∃ Q : ℤ[X], ((1 : ℤ[X]) + X) ^ n = 1 + (n : ℤ[X]) * X + (n.choose 2 : ℤ[X]) * X ^ 2 + X ^ 3 * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨(n.choose 2 : ℤ[X]) + Q + Q * X, ?_⟩
      have hc : ((n + 1).choose 2 : ℤ[X]) = (n : ℤ[X]) + (n.choose 2 : ℤ[X]) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]
      rw [pow_succ, hQ, hc]
      push_cast
      ring

theorem exists_one_add_pow {E : Type*} [Ring E] (D : E) (n : ℕ) :
    ∃ Q : E, (1 + D) ^ n = 1 + (n : E) * D + (n.choose 2 : E) * D ^ 2 + D ^ 3 * Q := by
  obtain ⟨Q, hQ⟩ := exists_one_add_X_pow n
  refine ⟨Polynomial.aeval D Q, ?_⟩
  have := congrArg (Polynomial.aeval D) hQ
  simpa only [map_pow, map_add, map_one, Polynomial.aeval_X, map_mul, map_natCast] using this

theorem eq_one_of_prime_pow_eq_one {p : ℕ} (hp : p.Prime)
    (htf : ∀ x : M, p • x = 0 → x = 0)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, x = p ^ n • y) → x = 0)
    {a : ℕ} (ha : 1 ≤ a) (ha2 : p = 2 → 2 ≤ a)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (w : Module.End R M) (hw : w ^ ℓ = 1)
    (hwa : PCong p (w - 1) a) : w = 1 := by
  classical
  by_contra hne
  set D : Module.End R M := w - 1 with hDdef
  have hD : D ≠ 0 := sub_ne_zero.mpr hne

  have hb : ∃ b, a ≤ b ∧ PCong p D b ∧ ¬ PCong p D (b + 1) := by
    by_contra hall
    push Not at hall
    have hall' : ∀ k, PCong p D (a + k) := by
      intro k
      induction k with
      | zero => simpa using hwa
      | succ k ih => exact hall (a + k) (Nat.le_add_right a k) ih
    apply hD
    ext x
    rw [LinearMap.zero_apply]
    apply hsep
    intro n
    obtain ⟨y, hy⟩ := (hall' n).mono (Nat.le_add_left n a) x
    exact ⟨y, hy⟩
  obtain ⟨b, hab, hb, hb1⟩ := hb
  have hb1' : 1 ≤ b := le_trans ha hab
  obtain ⟨W, hW⟩ := hb.exists_eq_natCast_mul htf
  have hW1 : ¬ PCong p W 1 := fun h => hb1 (by
    rw [hW]

    intro x
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, ?_⟩
    rw [Module.End.mul_apply, Module.End.natCast_apply, hy, ← mul_smul, pow_one, ← pow_succ])

  obtain ⟨Q, hQ⟩ := exists_one_add_pow D ℓ
  have h1D : (1 : Module.End R M) + D = w := by rw [hDdef]; abel
  rw [h1D, hw] at hQ
  have hE1 : (ℓ : Module.End R M) * D + (ℓ.choose 2 : Module.End R M) * D ^ 2 + D ^ 3 * Q = 0 := by
    have : (1 : Module.End R M) + ((ℓ : Module.End R M) * D + (ℓ.choose 2 : Module.End R M) * D ^ 2
        + D ^ 3 * Q) = 1 + 0 := by
      rw [add_zero, ← add_assoc, ← add_assoc]; exact hQ.symm
    exact add_left_cancel this

  set q : Module.End R M := ((p ^ b : ℕ) : Module.End R M) with hqdef
  have hqc : ∀ T : Module.End R M, q * T = T * q := fun T => Nat.cast_comm _ _
  have hE1' : (ℓ : Module.End R M) * D + (ℓ.choose 2 : Module.End R M) * D ^ 2 + D ^ 3 * Q =
      q * ((ℓ : Module.End R M) * W + q * ((ℓ.choose 2 : Module.End R M) * (W * W))
        + q * q * (W * W * W * Q)) := by
    rw [hW]
    have e1 : (ℓ : Module.End R M) * (q * W) = q * ((ℓ : Module.End R M) * W) := by
      rw [← mul_assoc, ← hqc, mul_assoc]
    have e2 : (ℓ.choose 2 : Module.End R M) * (q * W) ^ 2 =
        q * (q * ((ℓ.choose 2 : Module.End R M) * (W * W))) := by
      rw [pow_two]

      calc (ℓ.choose 2 : Module.End R M) * (q * W * (q * W))
          = ((ℓ.choose 2 : Module.End R M) * q) * (W * q) * W := by noncomm_ring
        _ = (q * (ℓ.choose 2 : Module.End R M)) * (q * W) * W := by rw [hqc, ← hqc W]
        _ = q * (q * ((ℓ.choose 2 : Module.End R M) * (W * W))) := by
            rw [show (q * (ℓ.choose 2 : Module.End R M)) * (q * W) * W
                = q * (((ℓ.choose 2 : Module.End R M) * q) * (W * W)) by noncomm_ring, ← hqc]
            noncomm_ring
    have e3 : (q * W) ^ 3 * Q = q * (q * q * (W * W * W * Q)) := by
      calc (q * W) ^ 3 * Q = q * (W * q) * (W * q) * W * Q := by noncomm_ring
        _ = q * (q * W) * (q * W) * W * Q := by rw [← hqc W]
        _ = q * (q * (W * q) * W * W * Q) := by noncomm_ring
        _ = q * (q * (q * W) * W * W * Q) := by rw [← hqc W]
        _ = q * (q * q * (W * W * W * Q)) := by noncomm_ring
    rw [e1, e2, e3, ← mul_add, ← mul_add]
  have hE2 : (ℓ : Module.End R M) * W + q * ((ℓ.choose 2 : Module.End R M) * (W * W))
      + q * q * (W * W * W * Q) = 0 := by
    apply natCast_mul_cancel htf b
    rw [← hqdef, mul_zero, ← hE1', hE1]

  have hqq : q * q = ((p ^ (2 * b) : ℕ) : Module.End R M) := by
    rw [hqdef, ← Nat.cast_mul, ← pow_add, two_mul]
  rw [hqq] at hE2
  rcases eq_or_ne ℓ p with hℓp | hℓp
  ·
    subst hℓp

    have hZ : ∃ Z : Module.End R M,
        q * ((ℓ.choose 2 : Module.End R M) * (W * W))
          + ((ℓ ^ (2 * b) : ℕ) : Module.End R M) * (W * W * W * Q)
        = ((ℓ ^ 2 : ℕ) : Module.End R M) * Z := by
      rcases eq_or_ne ℓ 2 with hℓ2 | hℓ2
      ·
        have hb2 : 2 ≤ b := le_trans (ha2 hℓ2) hab
        refine ⟨((ℓ ^ (b - 2) : ℕ) : Module.End R M) * ((ℓ.choose 2 : Module.End R M) * (W * W))
          + ((ℓ ^ (2 * b - 2) : ℕ) : Module.End R M) * (W * W * W * Q), ?_⟩
        rw [mul_add]
        congr 1
        · conv_rhs => rw [← mul_assoc, ← Nat.cast_mul, ← pow_add, Nat.add_sub_cancel' hb2]
        · conv_rhs => rw [← mul_assoc, ← Nat.cast_mul, ← pow_add,
            Nat.add_sub_cancel' (by omega : 2 ≤ 2 * b)]
      ·
        have hlt : 2 < ℓ := lt_of_le_of_ne hℓ.two_le hℓ2.symm
        obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hℓ two_ne_zero hlt
        refine ⟨((ℓ ^ (b - 1) * c : ℕ) : Module.End R M) * (W * W)
          + ((ℓ ^ (2 * b - 2) : ℕ) : Module.End R M) * (W * W * W * Q), ?_⟩
        rw [mul_add]
        congr 1
        · conv_lhs => rw [hqdef, hc, ← mul_assoc, ← Nat.cast_mul]
          conv_rhs => rw [← mul_assoc, ← Nat.cast_mul]
          congr 2
          have eb : ℓ ^ b = ℓ ^ (b - 1) * ℓ := by rw [← pow_succ, Nat.sub_add_cancel hb1']
          rw [eb]
          ring
        · conv_rhs => rw [← mul_assoc, ← Nat.cast_mul, ← pow_add,
            Nat.add_sub_cancel' (by omega : 2 ≤ 2 * b)]
    obtain ⟨Z, hZ⟩ := hZ
    have h3 : ((ℓ ^ 1 : ℕ) : Module.End R M) * (W + (ℓ : Module.End R M) * Z) =
        ((ℓ ^ 1 : ℕ) : Module.End R M) * 0 := by
      rw [mul_zero, pow_one, mul_add, ← mul_assoc, ← Nat.cast_mul, ← pow_two, ← hZ, ← add_assoc]
      exact hE2
    have h4 : W + (ℓ : Module.End R M) * Z = 0 := natCast_mul_cancel htf 1 h3
    apply hW1
    intro x
    refine ⟨-(Z x), ?_⟩
    have : W = -((ℓ : Module.End R M) * Z) := eq_neg_of_add_eq_zero_left h4
    rw [this, LinearMap.neg_apply, Module.End.mul_apply, Module.End.natCast_apply, pow_one, smul_neg]
  ·
    have hcop : IsCoprime (ℓ : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hℓ hp).mpr hℓp)
    have hℓW : PCong p ((ℓ : Module.End R M) * W) 1 := by
      have : (ℓ : Module.End R M) * W =
          -(q * ((ℓ.choose 2 : Module.End R M) * (W * W))
            + ((p ^ (2 * b) : ℕ) : Module.End R M) * (W * W * W * Q)) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← add_assoc]; exact hE2
      rw [this]
      refine PCong.neg (PCong.add ?_ ?_)
      · exact (PCong.natCast_mul _ b).mono hb1'
      · exact (PCong.natCast_mul _ (2 * b)).mono (by omega)
    apply hW1
    intro x
    obtain ⟨y, hy⟩ := hℓW x
    rw [Module.End.mul_apply, Module.End.natCast_apply, pow_one] at hy
    obtain ⟨s, t, hst⟩ := hcop
    refine ⟨s • y + t • W x, ?_⟩
    calc W x = (1 : ℤ) • W x := (one_smul ℤ _).symm
      _ = (s * ℓ + t * p : ℤ) • W x := by rw [hst]
      _ = s • ((ℓ : ℤ) • W x) + t • ((p : ℤ) • W x) := by rw [add_smul, mul_smul, mul_smul]
      _ = s • (ℓ • W x) + t • (p • W x) := by rw [natCast_zsmul, natCast_zsmul]
      _ = p ^ 1 • (s • y + t • W x) := by rw [hy, pow_one, smul_add, smul_comm p s, smul_comm p t]

theorem eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul
    {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) (ha2 : p = 2 → 2 ≤ a)
    (htf : ∀ x : M, p • x = 0 → x = 0)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, x = p ^ n • y) → x = 0)
    (u : M →ₗ[R] M) (m : ℕ) (hm : m ≠ 0) (hu : u ^ m = 1)
    (hcong : ∀ x : M, ∃ y : M, u x - x = p ^ a • y) :
    u = 1 := by
  classical
  have hua : PCong p (u - 1) a := fun x => by
    obtain ⟨y, hy⟩ := hcong x
    exact ⟨y, by rw [LinearMap.sub_apply, Module.End.one_apply, hy]⟩

  have hex : ∃ n, 0 < n ∧ u ^ n = 1 := ⟨m, Nat.pos_of_ne_zero hm, hu⟩
  set n₀ := Nat.find hex with hn₀def
  obtain ⟨hn₀pos, hn₀⟩ : 0 < n₀ ∧ u ^ n₀ = 1 := Nat.find_spec hex
  by_contra hne
  have hn1 : n₀ ≠ 1 := by
    intro h1
    rw [h1, pow_one] at hn₀
    exact hne hn₀
  obtain ⟨ℓ, hℓ, c, hc⟩ := Nat.exists_prime_and_dvd hn1
  have hcpos : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hc; omega)
  have hclt : c < n₀ := by
    rw [hc]
    exact lt_mul_left hcpos hℓ.one_lt

  have hvℓ : (u ^ c) ^ ℓ = 1 := by rw [← pow_mul, mul_comm, ← hc]; exact hn₀
  have hva : PCong p (u ^ c - 1) a := by
    rw [← geom_sum_mul u c]
    exact hua.mul_left _
  have hv : u ^ c = 1 := eq_one_of_prime_pow_eq_one hp htf hsep ha ha2 hℓ (u ^ c) hvℓ hva
  exact Nat.find_min hex hclt ⟨hcpos, hv⟩

end SerreLemmaLinear

theorem solution
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) (ha2 : p = 2 → 2 ≤ a)
    (htf : ∀ x : M, p • x = 0 → x = 0)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, x = p ^ n • y) → x = 0)
    (u : M →ₗ[R] M) (m : ℕ) (hm : m ≠ 0) (hu : u ^ m = 1)
    (hcong : ∀ x : M, ∃ y : M, u x - x = p ^ a • y) :
    u = 1 :=
  SerreLemmaLinear.eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul hp a ha ha2 htf hsep
    u m hm hu hcong
end S_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul
end FermatProofs
end
section

set_option autoImplicit false

theorem Module.End.eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul
    {R : Type*} [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    {p : ℕ} (hp : p.Prime) (a : ℕ) (ha : 1 ≤ a) (ha2 : p = 2 → 2 ≤ a)
    (htf : ∀ x : M, p • x = 0 → x = 0)
    (hsep : ∀ x : M, (∀ n : ℕ, ∃ y : M, x = p ^ n • y) → x = 0)
    (u : M →ₗ[R] M) (m : ℕ) (hm : m ≠ 0) (hu : u ^ m = 1)
    (hcong : ∀ x : M, ∃ y : M, u x - x = p ^ a • y) :
    u = 1 := by p2m_exact_reverting @_root_.FermatProofs.S_Module_End_eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul.solution
end
section
namespace FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing
attribute [-instance] TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap
attribute [-instance] AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU
attribute [-instance] AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply
attribute [-simp] ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single
attribute [-simp] ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc
attribute [-simp] AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace SerreLemmaAbelianVariety

variable {K : Type u} [Field K] {A : Scheme.{u}} {f : A ⟶ Spec (CommRingCat.of K)}

section Points

variable (L : RelativeGroupLaw K f)

theorem comp_eq_transition {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (x : SchemeHomOver t f) (φ : SchemeHomOver f f) :
    NeronModelInfra.schemeHomOverComp x φ = GoodReductionJacobian.schemeHomOverComp x.1 x.2 φ :=
  rfl

theorem comp_mul {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (x : SchemeHomOver t f) (φ ψ : SchemeHomOver f f) :
    NeronModelInfra.schemeHomOverComp x (L.mul f φ ψ) =
      L.mul t (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp x ψ) := by
  rw [comp_eq_transition, comp_eq_transition, comp_eq_transition]
  exact L.mul_natural f t x.1 x.2 φ ψ

theorem comp_one {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (L.one f) = L.one t := by
  rw [comp_eq_transition]
  exact L.one_natural f t x.1 x.2

theorem comp_inv {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (x : SchemeHomOver t f) (φ : SchemeHomOver f f) :
    NeronModelInfra.schemeHomOverComp x (L.inv f φ) = L.inv t (NeronModelInfra.schemeHomOverComp x φ) := by
  letI := L.pointGroup t
  have h : L.mul t (NeronModelInfra.schemeHomOverComp x (L.inv f φ)) (NeronModelInfra.schemeHomOverComp x φ) =
      L.one t := by
    rw [← comp_mul, L.inv_mul_cancel, comp_one]
  have h' : (NeronModelInfra.schemeHomOverComp x (L.inv f φ)) * (NeronModelInfra.schemeHomOverComp x φ) = 1 := h
  have := eq_inv_of_mul_eq_one_left h'
  exact this

theorem comp_id {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverId f) = x :=
  NeronModelInfra.schemeHomOverComp_id_right x

theorem comp_comp {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f)
    (φ ψ : SchemeHomOver f f) :
    NeronModelInfra.schemeHomOverComp (NeronModelInfra.schemeHomOverComp x φ) ψ =
      NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverComp φ ψ) :=
  NeronModelInfra.schemeHomOverComp_assoc x φ ψ

theorem comp_npow {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} (x : SchemeHomOver t f)
    (σ : SchemeHomOver f f) (k : ℕ) :
    NeronModelInfra.schemeHomOverComp x (NeronModelInfra.schemeHomOverNpow σ k) =
      (fun y : SchemeHomOver t f => NeronModelInfra.schemeHomOverComp y σ)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [NeronModelInfra.schemeHomOverNpow_succ, ← comp_comp, ih, Function.iterate_succ_apply']

theorem nsmul_eq_pow {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (k : ℕ) (x : SchemeHomOver t f) :
    L.nsmul t k x = (letI := L.pointGroup t; x ^ k) := by
  letI := L.pointGroup t
  induction k with
  | zero => rfl
  | succ k ih => rw [L.nsmul_succ, ih, pow_succ]; rfl

theorem comp_one_pt_of_hom {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ)) :
    NeronModelInfra.schemeHomOverComp (L.one t) σ = L.one t := by
  letI := L.pointGroup t
  have h := hσ t (L.one t) (L.one t)
  rw [L.one_mul] at h

  have h' : NeronModelInfra.schemeHomOverComp (L.one t) σ * NeronModelInfra.schemeHomOverComp (L.one t) σ =
      NeronModelInfra.schemeHomOverComp (L.one t) σ * 1 := by
    rw [_root_.mul_one]; exact h.symm
  exact mul_left_cancel h'

theorem comp_nsmul_of_hom {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (k : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp (L.nsmul t k x) σ = L.nsmul t k (NeronModelInfra.schemeHomOverComp x σ) := by
  induction k with
  | zero => exact comp_one_pt_of_hom L t σ hσ
  | succ k ih => rw [L.nsmul_succ, L.nsmul_succ, hσ, ih]

theorem comp_hom_pow (hc : L.IsCommutative) {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K))
    (γ : SchemeHomOver f f) (k : ℕ) (x : SchemeHomOver t f) :
    NeronModelInfra.schemeHomOverComp x (letI := L.pointCommGroup hc f; γ ^ k) =
      L.nsmul t k (NeronModelInfra.schemeHomOverComp x γ) := by
  letI := L.pointCommGroup hc f
  induction k with
  | zero =>
      rw [pow_zero, L.nsmul_zero]
      exact comp_one L x
  | succ k ih =>
      rw [pow_succ, L.nsmul_succ, ← ih]
      exact comp_mul L x _ _

end Points

theorem exists_prime_pow_dvd_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ (p = 2 → 2 ≤ a) ∧ p ^ a ∣ n := by
  rcases n.eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k, rfl⟩ | ⟨p, hp, hdvd, hodd⟩
  · refine ⟨2, 2, Nat.prime_two, by norm_num, fun _ => le_rfl, ?_⟩
    have hk : 2 ≤ k := by
      by_contra hk
      push Not at hk
      interval_cases k <;> simp at hn
    exact Nat.pow_dvd_pow 2 hk
  · refine ⟨p, 1, hp, le_rfl, fun h2 => ?_, by simpa using hdvd⟩
    subst h2
    exact absurd hodd (by decide)

class IsComm (L : RelativeGroupLaw K f) : Prop where
  out : L.IsCommutative

section Tate

variable (L : RelativeGroupLaw K f) (p : ℕ)

abbrev Pt (f : A ⟶ Spec (CommRingCat.of K)) : Type u := SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f

def TateSeq : Type u :=
  {x : ℕ → Pt f // x 0 = L.one _ ∧ ∀ j, L.nsmul _ p (x (j + 1)) = x j}

variable {L p}

namespace TateSeq

theorem ext {x y : TateSeq L p} (h : ∀ j, x.1 j = y.1 j) : x = y :=
  Subtype.ext (funext h)

def zero : TateSeq L p :=
  ⟨fun _ => L.one _, rfl, fun _ => L.nsmul_unit _ p⟩

variable [IsComm L]

def add (x y : TateSeq L p) : TateSeq L p :=
  ⟨fun j => L.mul _ (x.1 j) (y.1 j), by
    refine ⟨?_, fun j => ?_⟩
    · change L.mul _ (x.1 0) (y.1 0) = _
      rw [x.2.1, y.2.1, L.one_mul]
    · letI := L.pointCommGroup IsComm.out (𝟙 (Spec (CommRingCat.of K)))
      have hx := x.2.2 j
      have hy := y.2.2 j
      rw [nsmul_eq_pow] at hx hy
      change L.nsmul _ p (L.mul _ (x.1 (j + 1)) (y.1 (j + 1))) = _
      rw [nsmul_eq_pow]
      change (x.1 (j + 1) * y.1 (j + 1)) ^ p = x.1 j * y.1 j
      rw [mul_pow]
      exact congrArg₂ (· * ·) hx hy⟩

def neg (x : TateSeq L p) : TateSeq L p :=
  ⟨fun j => L.inv _ (x.1 j), by
    letI := L.pointCommGroup IsComm.out (𝟙 (Spec (CommRingCat.of K)))
    refine ⟨?_, fun j => ?_⟩
    · change L.inv _ (x.1 0) = _
      rw [x.2.1]; exact inv_one
    · have hx := x.2.2 j
      rw [nsmul_eq_pow] at hx
      change L.nsmul _ p (L.inv _ (x.1 (j + 1))) = _
      rw [nsmul_eq_pow]
      change (x.1 (j + 1))⁻¹ ^ p = (x.1 j)⁻¹
      rw [inv_pow]
      exact congrArg _ hx⟩

scoped instance instZero : Zero (TateSeq L p) := ⟨zero⟩
scoped instance instAdd : Add (TateSeq L p) := ⟨add⟩
scoped instance instNeg : Neg (TateSeq L p) := ⟨neg⟩

scoped instance addCommGroup : AddCommGroup (TateSeq L p) where
  add := (· + ·)
  zero := 0
  neg := fun x => -x
  add_assoc x y z := ext fun j => L.mul_assoc _ _ _ _
  zero_add x := ext fun j => L.one_mul _ _
  add_zero x := ext fun j => L.mul_one _ _
  neg_add_cancel x := ext fun j => L.inv_mul_cancel _ _
  add_comm x y := ext fun j => IsComm.out _ _ _
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

theorem add_val (x y : TateSeq L p) (j : ℕ) : (x + y).1 j = L.mul _ (x.1 j) (y.1 j) := rfl

omit [IsComm L] in
theorem zero_val (j : ℕ) : (0 : TateSeq L p).1 j = L.one _ := rfl

theorem neg_val (x : TateSeq L p) (j : ℕ) : (-x).1 j = L.inv _ (x.1 j) := rfl

theorem sub_val (x y : TateSeq L p) (j : ℕ) : (x - y).1 j = L.mul _ (x.1 j) (L.inv _ (y.1 j)) := rfl

theorem nsmul_val (k : ℕ) (x : TateSeq L p) (j : ℕ) : (k • x).1 j = L.nsmul _ k (x.1 j) := by
  induction k with
  | zero => rw [zero_nsmul, L.nsmul_zero]; rfl
  | succ k ih => rw [succ_nsmul, L.nsmul_succ, add_val, ih]

omit [IsComm L] in

theorem torsion (x : TateSeq L p) (j : ℕ) :
    L.nsmul _ (p ^ j) (x.1 j) = L.one _ := by
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of K)))
  induction j with
  | zero => rw [pow_zero, L.nsmul_one_apply]; exact x.2.1
  | succ j ih =>
      have hx := x.2.2 j
      rw [nsmul_eq_pow] at hx ih ⊢
      change x.1 (j + 1) ^ p ^ (j + 1) = 1
      change x.1 (j + 1) ^ p = x.1 j at hx
      change x.1 j ^ p ^ j = 1 at ih
      rw [pow_succ', pow_mul, hx, ih]

theorem eq_zero_of_smul_eq_zero (x : TateSeq L p) (h : p • x = 0) : x = 0 := by
  refine ext fun j => ?_
  have hj := congrArg (fun z : TateSeq L p => z.1 (j + 1)) h
  rw [nsmul_val, x.2.2 j] at hj
  rw [hj]; rfl

theorem eq_zero_of_forall_exists (x : TateSeq L p) (h : ∀ k : ℕ, ∃ y : TateSeq L p, x = p ^ k • y) :
    x = 0 := by
  refine ext fun j => ?_
  obtain ⟨y, hy⟩ := h j
  rw [hy, nsmul_val, torsion y j]
  rfl

omit [IsComm L] in

def mapHom (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (x : TateSeq L p) : TateSeq L p :=
  ⟨fun j => NeronModelInfra.schemeHomOverComp (x.1 j) σ, by
    refine ⟨?_, fun j => ?_⟩
    · change NeronModelInfra.schemeHomOverComp (x.1 0) σ = _
      rw [x.2.1]; exact comp_one_pt_of_hom L _ σ hσ
    · change L.nsmul _ p (NeronModelInfra.schemeHomOverComp (x.1 (j + 1)) σ) = _
      rw [← comp_nsmul_of_hom L _ σ hσ, x.2.2 j]⟩

omit [IsComm L] in
@[scoped simp] theorem mapHom_val (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (x : TateSeq L p) (j : ℕ) :
    (mapHom σ hσ x).1 j = NeronModelInfra.schemeHomOverComp (x.1 j) σ := rfl

def mapEnd (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ)) :
    TateSeq L p →ₗ[ℤ] TateSeq L p :=
  AddMonoidHom.toIntLinearMap
    { toFun := mapHom σ hσ
      map_zero' := ext fun j => by rw [mapHom_val, zero_val]; exact comp_one_pt_of_hom L _ σ hσ
      map_add' := fun x y => ext fun j => by rw [mapHom_val, add_val, add_val, hσ]; rfl }

@[scoped simp] theorem mapEnd_apply (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (x : TateSeq L p) :
    mapEnd σ hσ x = mapHom σ hσ x := rfl

end TateSeq
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.SerreLemmaAbelianVariety.TateSeq"

end Tate
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.SerreLemmaAbelianVariety.TateSeq"

theorem exists_tateSeq_val_eq (L : RelativeGroupLaw K f) (p : ℕ)
    (hdiv : Function.Surjective (L.nsmul (𝟙 (Spec (CommRingCat.of K))) p))
    (j : ℕ) (z : Pt f) (hz : L.nsmul _ (p ^ j) z = L.one _) :
    ∃ x : TateSeq L p, x.1 j = z := by
  classical
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of K)))

  choose root hroot using hdiv

  let s : ℕ → Pt f := fun i => Nat.rec z (fun _ w => root w) i
  have hs0 : s 0 = z := rfl
  have hs : ∀ i, L.nsmul _ p (s (i + 1)) = s i := fun i => hroot (s i)

  let x : ℕ → Pt f := fun i => if i ≤ j then L.nsmul _ (p ^ (j - i)) z else s (i - j)
  have hxle : ∀ i, i ≤ j → x i = L.nsmul _ (p ^ (j - i)) z := fun i hi => if_pos hi
  have hxgt : ∀ i, j < i → x i = s (i - j) := fun i hi => if_neg (not_le.mpr hi)
  refine ⟨⟨x, ?_, fun i => ?_⟩, ?_⟩
  · rw [hxle 0 (Nat.zero_le _), Nat.sub_zero]; exact hz
  · rcases lt_trichotomy (i + 1) (j + 1) with h | h | h
    ·
      have hi1 : i + 1 ≤ j := Nat.lt_succ_iff.mp h
      have hi : i ≤ j := Nat.le_of_succ_le hi1
      rw [hxle _ hi1, hxle _ hi, nsmul_eq_pow, nsmul_eq_pow, nsmul_eq_pow]
      change (z ^ p ^ (j - (i + 1))) ^ p = z ^ p ^ (j - i)
      rw [← pow_mul, ← pow_succ]
      congr 2
      omega
    ·
      have hij : i = j := by omega
      subst hij
      rw [hxgt _ (Nat.lt_add_one _), hxle _ le_rfl, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero,
        L.nsmul_one_apply]
      exact hs 0
    ·
      have hji : j < i := by omega
      rw [hxgt _ (by omega), hxgt _ hji]
      have : i + 1 - j = (i - j) + 1 := by omega
      rw [this]
      exact hs _
  · change x j = z
    rw [hxle _ le_rfl, Nat.sub_self, pow_zero, L.nsmul_one_apply]

theorem connectedSpace_of_bundle (hA : AbelianSchemePropertyBundle K f) : ConnectedSpace A := by
  have hcf := hA.connectedFibres (default : ↥(Spec (CommRingCat.of K)))
  have huniv : f.base ⁻¹' {(default : ↥(Spec (CommRingCat.of K)))} = Set.univ := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [huniv] at hcf
  exact connectedSpace_iff_univ.mpr hcf

end SerreLemmaAbelianVariety
p2m_reactivate "FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.SerreLemmaAbelianVariety.TateSeq FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.SerreLemmaAbelianVariety"

open SerreLemmaAbelianVariety

theorem solution
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (n : ℕ) (hn3 : 3 ≤ n) (hn : (n : K) ≠ 0) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (m : ℕ) (hm : m ≠ 0) (hord : NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f)
    (hfix : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x → NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by
  classical

  obtain ⟨p, a, hp, ha, ha2, hpa⟩ := exists_prime_pow_dvd_of_three_le n hn3
  obtain ⟨c, hc'⟩ := hpa
  have hpK : (p : K) ≠ 0 := by
    intro h0
    apply hn
    rw [hc']; push_cast; rw [h0, zero_pow (by omega), zero_mul]
  have hpaK : ((p ^ a : ℕ) : K) ≠ 0 := by push_cast; exact pow_ne_zero _ hpK
  set e : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) := 𝟙 _ with he

  have hfix' : ∀ x : Pt f, L.nsmul e (p ^ a) x = L.one e → NeronModelInfra.schemeHomOverComp x σ = x := by
    intro x hx
    apply hfix
    letI := L.pointGroup e
    change L.nsmul e n x = L.one e
    rw [nsmul_eq_pow] at hx ⊢
    change x ^ n = 1
    change x ^ p ^ a = 1 at hx
    rw [hc', pow_mul, hx, one_pow]

  letI instE := L.pointCommGroup hc f
  set β : SchemeHomOver f f := σ * (NeronModelInfra.schemeHomOverId f)⁻¹ with hβdef
  have hβval : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp x β = L.mul t (NeronModelInfra.schemeHomOverComp x σ) (L.inv t x) := by
    intro T t x
    rw [hβdef]
    change NeronModelInfra.schemeHomOverComp x (L.mul f σ (L.inv f (NeronModelInfra.schemeHomOverId f))) = _
    rw [comp_mul, comp_inv, comp_id]
  have hβhom : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) β =
        L.mul t (NeronModelInfra.schemeHomOverComp x β) (NeronModelInfra.schemeHomOverComp y β) := by
    intro T t x y
    letI := L.pointCommGroup hc t
    rw [hβval, hβval, hβval, hσ]
    change (NeronModelInfra.schemeHomOverComp x σ * NeronModelInfra.schemeHomOverComp y σ) * (x * y)⁻¹ =
      (NeronModelInfra.schemeHomOverComp x σ * x⁻¹) * (NeronModelInfra.schemeHomOverComp y σ * y⁻¹)
    rw [mul_inv, mul_mul_mul_comm]
  have hβker : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) (p ^ a) x →
        NeronModelInfra.schemeHomOverComp x β = L.one (𝟙 (Spec (CommRingCat.of K))) := by
    intro x hx
    rw [hβval, hfix' x hx]
    exact L.mul_inv_cancel _ x
  obtain ⟨γ, hγ, hβγ⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_eq_pow_of_forall_isTorsionPoint_schemeHomOverComp_eq_one
      K f L hc hA (p ^ a) hpaK β hβhom hβker

  haveI : IsComm L := ⟨hc⟩
  let u : TateSeq L p →ₗ[ℤ] TateSeq L p := TateSeq.mapEnd σ hσ
  have hu_apply : ∀ x : TateSeq L p, u x = TateSeq.mapHom σ hσ x := fun x => rfl
  have multiplier_Hm_pow : ∀ (k : ℕ) (x : TateSeq L p) (j : ℕ),
      ((u ^ k) x).1 j = NeronModelInfra.schemeHomOverComp (x.1 j) (NeronModelInfra.schemeHomOverNpow σ k) := by
    intro k x j
    rw [Module.End.pow_apply, comp_npow]
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hu_apply, TateSeq.mapHom_val, ih]
  have hum : u ^ m = 1 := by
    refine LinearMap.ext fun x => TateSeq.ext fun j => ?_
    rw [multiplier_Hm_pow, hord, comp_id]; rfl
  have htf : ∀ x : TateSeq L p, p • x = 0 → x = 0 := fun x hx => TateSeq.eq_zero_of_smul_eq_zero x hx
  have hsep : ∀ x : TateSeq L p, (∀ k : ℕ, ∃ y : TateSeq L p, x = p ^ k • y) → x = 0 :=
    fun x hx => TateSeq.eq_zero_of_forall_exists x hx
  have hcong : ∀ x : TateSeq L p, ∃ y : TateSeq L p, u x - x = p ^ a • y := by
    intro x
    refine ⟨TateSeq.mapHom γ hγ x, TateSeq.ext fun j => ?_⟩
    rw [TateSeq.sub_val, hu_apply, TateSeq.mapHom_val, TateSeq.nsmul_val, TateSeq.mapHom_val,
      ← hβval, hβγ]
    exact comp_hom_pow L hc _ γ (p ^ a) (x.1 j)
  have hu1 : u = 1 :=
    Module.End.eq_one_of_pow_eq_one_of_forall_exists_sub_eq_prime_pow_smul hp a ha ha2 htf hsep u m hm hum hcong
  have hfixT : ∀ (x : TateSeq L p) (j : ℕ), NeronModelInfra.schemeHomOverComp (x.1 j) σ = x.1 j := by
    intro x j
    have := congrArg (fun z : TateSeq L p => z.1 j) (LinearMap.congr_fun hu1 x)
    simpa [hu_apply] using this

  haveI : Smooth f := hA.smooth
  haveI : ConnectedSpace A := connectedSpace_of_bundle hA
  have hdiv : Function.Surjective (L.nsmul (𝟙 (Spec (CommRingCat.of K))) p) :=
    GoodReductionJacobian.RelativeGroupLaw.nsmul_surjective_of_isAlgClosed_of_connectedSpace L
      (fun t x y => hc t x y) p (isUnit_iff_ne_zero.mpr hpK)
  have hfixall : ∀ (j : ℕ) (z : Pt f), L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) (p ^ j) z →
      NeronModelInfra.schemeHomOverComp z σ =
        NeronModelInfra.schemeHomOverComp z (NeronModelInfra.schemeHomOverId f) := by
    intro j z hz
    obtain ⟨x, rfl⟩ := exists_tateSeq_val_eq L p hdiv j z hz
    rw [hfixT, comp_id]

  exact GoodReductionJacobian.RelativeGroupLaw.eq_of_forall_isTorsionPoint_pow_schemeHomOverComp_eq
    K f L hc hA p hp hpK σ (NeronModelInfra.schemeHomOverId f) hfixall
end
end S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.PresheafOfModules.symmetricCategory SheafOfModules.instFaithfulRingSheafPModToPMod SheafOfModules.symmetricCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.PresheafOfModules.monoidalClosed SheafOfModules.instFullRingSheafPModToPMod SheafOfModules.monoidalCategory AlgebraicGeometry.Scheme.Modules.symmetricCategory SheafOfModules.monoidalClosed SheafOfModules.instIsLocalizationPModRingSheafSheafifyFunctorPresheafW SheafOfModules.sheafifyFunctor_monoidal AlgebraicGeometry.Scheme.Modules.monoidalClosed AlgebraicGeometry.instMonoidalPresheafOfModulesModulesSheafify AlgebraicGeometry.Scheme.Modules.monoidalCategory PresheafOfModules.instMonoidalClosed PresheafOfModules.InternalHom.instModuleCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies PresheafOfModules.InternalHom.instModuleCarrierObjOppositeRingCatCompCommRingCatForget₂RingHomCarrierCarrierAbPresheaf PresheafOfModules.InternalHom.instSMulCarrierObjOppositeCommRingCatSubtypePiFamilyMemAddSubgroupNaturalFamilies AlgebraicGeometry.Scheme.Hom.opensMapFinal AlgebraicGeometry.RelPicard.RigidifiedLineBundle.setoid AlgebraicGeometry.RelPicard.RigidifiedLineBundle.instInhabited AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections TwoChartCech.Sections.M0_moduleA TwoChartCech.Sections.M1_module TwoChartCech.Cover.A01_algebra TwoChartCech.Cover.A0_algebra TwoChartCech.Cover.A1_commRing TwoChartCech.Cover.A1_algebra TwoChartCech.Sections.M01_module TwoChartCech.Sections.M0_addCommGroup TwoChartCech.Sections.M0_tower TwoChartCech.Sections.M01_addCommGroup TwoChartCech.Cover.A0_commRing
attribute [-instance] TwoChartCech.Sections.M1_tower TwoChartCech.Sections.M01_moduleA TwoChartCech.Sections.M0_module TwoChartCech.Sections.M1_moduleA TwoChartCech.Sections.M1_addCommGroup TwoChartCech.Cover.A01_commRing TwoChartCech.Sections.M01_tower CoherentBaseChange.TwoTermComplex.C0_module CoherentBaseChange.TwoTermComplex.C0_addCommGroup CoherentBaseChange.TwoTermComplex.C1_module CoherentBaseChange.TwoTermComplex.C1_addCommGroup CoherentBaseChange.TwoTermComplex.C0_free CoherentBaseChange.TwoTermComplex.C1_finite CoherentBaseChange.TwoTermComplex.C0_finite CoherentBaseChange.TwoTermComplex.C1_free AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.Scheme.Modules.preservesBinaryProducts_opensMap AlgebraicGeometry.Scheme.Modules.pullback_monoidal AlgebraicGeometry.Scheme.Modules.sheafify_isLocalization' AlgebraicGeometry.Scheme.Modules.preservesTerminal_opensMap AlgebraicGeometry.Scheme.Modules.pullback₀_monoidal AlgebraicGeometry.Scheme.Modules.preservesFiniteProducts_opensMap AlgebraicGeometry.Scheme.Modules.instLiftingPresheafOfModulesSheafifyPresheafWOpensCarrierCarrierCommRingCatGrothendieckTopologyObjFunctorOppositeIsSheafSheafCompPullback₀Pullback PresheafOfModules.PullbackMonoidal.pullback_monoidal PresheafOfModules.PullbackMonoidal.isIso_δ PresheafOfModules.pushforward_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_η PresheafOfModules.free_monoidal PresheafOfModules.restrictScalars_laxMonoidal PresheafOfModules.PullbackMonoidal.isIso_pullback_oplax_tensorator PresheafOfModules.pullback_oplaxMonoidal PresheafOfModules.PullbackMonoidal.instPreservesColimitsOfSizeCompOppositeCommRingCatRingCatForget₂RingHomCarrierCarrierPb PresheafOfModules.pullback_monoidal' AlgebraicGeometry.SmoothOfRelativeDimension.fiberToSpecResidueField AlgebraicGeometry.SmoothOfRelativeDimension.pullback_snd AlgebraicGeometry.SmoothOfRelativeDimension.pullback_fst AlgebraicGeometry.SmoothOfRelativeDimension.smooth_one AlgebraicGeometry.SmoothProperCurve.isIntegral_pullback_Spec_field AlgebraicGeometry.IsProper.fiberToSpecResidueField AlgebraicCurve.CurveModel.isProper
attribute [-instance] AlgebraicCurve.CurveModel.isIntegral AlgebraicCurve.CurveModel.smooth AlgebraicCurve.Place.instIsScalarTowerSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Divisor.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instSMulAlgEquiv AlgebraicCurve.Place.instIsPrincipalIdealRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instIsDiscreteValuationRingSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Pic0.instDistribMulActionAlgEquiv AlgebraicCurve.Place.instAlgebraSubtypeMemValuationSubringToValuationSubring AlgebraicCurve.Place.instMulActionAlgEquiv AlgebraicCurve.Pic0.instSMulAlgEquiv AlgebraicCurve.IsCurveOver.instNontrivialKaehler AlgebraicCurve.IsCurveOver.instFreeKaehler AlgebraicCurve.IsCurveOver.toHasPrincipalDivisors AlgebraicCurve.IsCurveOver.instFiniteResidue AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallyInjectiveFunUliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsLocallySurjectiveFunUliftYonedaGluedToSheafOfIsLocallySurjectiveZariskiTopologyDescFunctorOppositeType AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsOpenImmersionToGlued AlgebraicGeometry.Scheme.LocalRepresentabilityULift.instIsIsoSheafZariskiTopologyTypeUliftYonedaGluedToSheaf AlgebraicGeometry.RelPicard.instIsOpenImmersionToGlued AlgebraicCurve.Place.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.Place.instIsTrivialOnWithZeroMultiplicativeIntAdicValuation AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia AlgebraicCurve.Place.instIsScalarTowerResidueFieldRestrictPushforward AlgebraicCurve.Place.instAlgebraResidueFieldRestrictPushforward AlgebraicCurve.Place.instIsLocalHomRestrictInclusion AlgebraicCurve.Place.instIsPrimeCenter AlgebraicCurve.Place.instIsFractionRingIntegralClosureAt AlgebraicCurve.Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.Place.instIsDedekindDomainIntegralClosureAt AlgebraicCurve.Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor AlgebraicCurve.Pic0.instModuleZModTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0 AlgebraicCurve.SemilinearAut.instSMulTorsion AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
attribute [-instance] AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup instDecEqAlgebraicClosureRat WeierstrassCurve.Affine.Point.instDistribMulActionAlgEquiv WeierstrassCurve.Affine.Point.instModuleZModTorsionBy WeierstrassCurve.Affine.Point.instSMulTorsionBy WeierstrassCurve.Affine.Point.instDistribMulActionTorsionBy WeierstrassCurve.Affine.Point.instSMulAlgEquiv WeierstrassCurve.Affine.Point.instSMulCommClassAlgEquivZModTorsionBy AlgebraicCurve.RationalFunctionField.instNontrivialSubtypeUnitsWithZeroMultiplicativeIntMemSubgroupValueGroupRatFuncValuationInftyValuation_definitions PresheafOfModules.ExteriorPower.instModulePresheafAb AlgebraicGeometry.RelEffCartierDiv.subsingleton_of_degree_zero AlgebraicGeometry.RelEffCartierDiv.isIso_subschemeIota_snd_of_degree_one AlgebraicGeometry.isIso_ker_graphOver_subschemeIota_snd AlgebraicGeometry.isClosedImmersion_graphOver AlgebraicGeometry.FGSubalgebra.instIsDirectedLe AlgebraicGeometry.FGSubalgebra.instQuasiSeparatedSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsCofilteredOpposite AlgebraicGeometry.FGSubalgebra.instIsAffineObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instNonempty AlgebraicGeometry.FGSubalgebra.instNonemptySubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instCompactSpaceCarrierCarrierCommRingCatObjOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsDirectedSubtypeLeSubalgebraContainsFrobeniusValuesG AlgebraicGeometry.FGSubalgebra.instIsAffineHomMapOppositeSchemeSpecDiagram AlgebraicGeometry.FGSubalgebra.instIsFiltered AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instNeg AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulInt AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAddCommGroup AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instAdd AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSub AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTop AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instSMulNat AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.instZero AlgebraicCurve.instHasLocalResidue_of_hasCanonicalLocalResidueK AlgebraicCurve.instHasCanonicalLocalResidueK_of_hasCanonicalLocalResidueKStar AlgebraicCurve.Place.finiteDimensional_adicCompletion instAlgebraSubtypeMemValuationSubring AlgebraicCurve.Place.isScalarTower_integers_integers ModularCurve.TateResidue.instAlgebraKAdicCompletionIntegers AlgebraicCurve.Place.continuousSMul_adicCompletionComap
attribute [-instance] AlgebraicCurve.Place.isScalarTower_integers_completion IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instDimensionLEOneSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.instLiesOverSubtypeAdicCompletionMemValuationSubringAdicCompletionIntegersCompletionIdealAsIdeal IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsPrincipalIdealRingSubtypeMemValuationSubringAdicCompletionIntegers IsDedekindDomain.HeightOneSpectrum.adicCompletion.instIsDiscreteValuationRingSubtypeMemSubringIntegerWithZeroMultiplicativeInt IsDedekindDomain.HeightOneSpectrum.instIsRankOneDiscreteWithZeroMultiplicativeIntAdicCompletionV_algebraicGeometry AlgebraicCurve.instHasCanonicalLocalResidueK AlgebraicCurve.Place.instAlgebra_restrictResidueField AlgebraicCurve.Place.instIsScalarTower_restrictResidueField AlgebraicCurve.instHasLocalResidue AlgebraicCurve.HasSeparableResidue.of_perfectField_of_isCurveOver AlgebraicCurve.HasSeparableResidue.of_perfectField AlgebraicCurve.Place.instIsLocalHom_restrictSubringHom AlgebraicCurve.instHasCanonicalLocalResidueKStar ModularCurve.CanonicalLocalResidue.isLocalRing_completion SheafOfModules.isIso_ihomModelToIhom AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltCechDifferential_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU
attribute [-instance] AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup ProjSpaceCech.GradedModule.sec.instAdd ProjSpaceCech.GradedModule.sec.instNeg ProjSpaceCech.GradedModule.addCommGroup₂ ProjSpaceCech.GradedModule.Frac.setoid ProjSpaceCech.GradedModule.modR ProjSpaceCech.GradedModule.sec.instModule ProjSpaceCech.GradedModule.sec.instAddCommGroup ProjSpaceCech.GradedModule.sec.instZero ProjSpaceCech.GradedModule.Presentation.fJ ProjSpaceCech.GradedModule.sec.instSMul ProjSpaceCech.Twist.H.module ProjSpaceCech.Idx.instFintype ProjSpaceCech.Twist.H.addCommGroup ProjSpaceCech.Idx.instDecidableEq ProjSpaceCech.Twist.Mon.instDecidableEq ProjSpaceCech.Twist.cochain.instAddCommGroup ProjSpaceCech.Twist.cochain.instModule AlgebraicGeometry.FGSubalgebra.tensorStage_directedSystem AlgebraicGeometry.RelEffCartierDiv.isClosedImmersion_subschemeι_resProdMap AlgebraicGeometry.RelEffCartierDiv.isOpenImmersion_resProdMap AlgebraicCurve.CurveModel.locallyOfFiniteType_gluedToBase AlgebraicCurve.CurveModel.isFractionRing_overlap AlgebraicCurve.CurveModel.isLocallyNoetherian_glued AlgebraicCurve.CurveModel.jacobsonSpace_glued AlgebraicCurve.CurveModel.isOpenImmersion_ι₀ AlgebraicCurve.CurveModel.isIntegral_glued AlgebraicCurve.CurveModel.quasiSeparated_gluedToBase AlgebraicCurve.CurveModel.compactSpace_glued AlgebraicCurve.CurveModel.isIntegral_adjoin_chartRing AlgebraicCurve.CurveModel.isFractionRing_overlap_functionField AlgebraicCurve.CurveModel.isProper_gluedToBase AlgebraicCurve.CurveModel.isOpenImmersion_ιU
attribute [-instance] AlgebraicCurve.CurveModel.isOpenImmersion_f₀ AlgebraicCurve.CurveModel.isOpenImmersion_fInf AlgebraicCurve.CurveModel.isOpenImmersion_ιInf AlgebraicCurve.CurveModel.algebra_overlap_functionField AlgebraicCurve.CurveModel.quasiCompact_gluedToBase AlgebraicCurve.CurveModel.algebraAdjoin AlgebraicCurve.CurveModel.isDedekindDomain_chartRing AlgebraicCurve.CurveModel.isIntegralClosure AlgebraicCurve.CurveModel.finite_chartRing AlgebraicCurve.CurveModel.centre_isPrime AlgebraicCurve.CurveModel.isFractionRing_chartRing AlgebraicCurve.CurveModel.finiteType_chartRing AlgebraicCurve.CurveModel.isNoetherianRing_chartRing AlgebraicCurve.CurveModel.isScalarTower_base_adjoin AlgebraicCurve.CurveModel.isScalarTower_adjoin AlgebraicCurve.CurveModel.chartRing_finitePresentation instTopologicallyFGOfFiniteType AlgebraicGeometry.ProjSpace.twistObj.addCommGroup AlgebraicGeometry.ProjSpace.twistFam.module AlgebraicGeometry.ProjSpace.twistObj.module AlgebraicGeometry.ProjSpace.twistObj.moduleSections AlgebraicGeometry.ProjSpace.twistFam.addCommGroup int_three_isPrime int_bot_isPrime
attribute [-simp] GoodReductionJacobian.relativeGroupLawOfGrpObj_inv GoodReductionJacobian.relativeGroupLawOfGrpObj_mul GoodReductionJacobian.overHomEquivSchemeHomOver_apply_coe GoodReductionJacobian.relativeGroupLawOfGrpObj_one GoodReductionJacobian.overHomEquivSchemeHomOver_symm_apply_left SheafOfModules.tensorUnit_eq AlgebraicGeometry.Scheme.Modules.tensorUnit_eq PresheafOfModules.InternalHom.presheaf_map_apply PresheafOfModules.InternalHom.curryFamily_app PresheafOfModules.InternalHom.add_app PresheafOfModules.InternalHom.smul_app PresheafOfModules.InternalHom.zero_app PresheafOfModules.ihomObj_map_val PresheafOfModules.ihomFunctor_map PresheafOfModules.InternalHom.restrict_app PresheafOfModules.InternalHom.postcomp_app PresheafOfModules.InternalHom.neg_app PresheafOfModules.curry'_app_val PresheafOfModules.InternalHom.presheaf_obj PresheafOfModules.ihomFunctor_obj PresheafOfModules.ihomObj_obj PresheafOfModules.InternalHom.sub_app PresheafOfModules.ihomMap_app_val AlgebraicGeometry.Scheme.Modules.tensorPow_zero AlgebraicGeometry.Scheme.Modules.tensorPow_succ AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RigidifiedLineBundle.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.injEq AlgebraicGeometry.Scheme.TwoAffineOpenCover.mk.sizeOf_spec AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U1 AlgebraicGeometry.Scheme.TwoAffineOpenCover.pullback_U0 TwoChartCech.Sections.mk.injEq TwoChartCech.Cover.mk.injEq TwoChartCech.GrothendieckComplex.mk.injEq TwoChartCech.Sections.mk.sizeOf_spec TwoChartCech.Cover.mk.sizeOf_spec
attribute [-simp] TwoChartCech.Cover.lineBundle_r0_apply TwoChartCech.GrothendieckComplex.mk.sizeOf_spec TwoChartCech.Cover.lineBundle_r1_apply CoherentBaseChange.TwoTermComplex.mk.sizeOf_spec CoherentBaseChange.TwoTermComplex.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq PresheafOfModules.freeεIso_hom_app PresheafOfModules.freeμIso_hom_app AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicCondition.mk.sizeOf_spec AlgebraicGeometry.RelPicard.RepresentsRelSubPic.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_snd
attribute [-simp] AlgebraicGeometry.SmoothProperCurve.sectionBaseChange_coe_fst AlgebraicCurve.CurveModel.mk.injEq AlgebraicCurve.CurveModel.mk.sizeOf_spec AlgebraicCurve.Place.mk.injEq AlgebraicCurve.Divisor.degree_single AlgebraicCurve.Divisor.smul_single AlgebraicCurve.Place.smul_toValuationSubring AlgebraicCurve.Place.heightOneSpectrum_asIdeal AlgebraicCurve.Place.coe_algebraMap AlgebraicCurve.Place.ord_one AlgebraicCurve.Place.coe_smulRingEquiv_apply AlgebraicCurve.Pic0.coe_degZeroSMulHom AlgebraicCurve.Place.deg_smul AlgebraicCurve.Pic0.mk_zero AlgebraicCurve.Place.mk.sizeOf_spec AlgebraicCurve.Divisor.degree_smul AlgebraicCurve.Pic0.mk_add AlgebraicCurve.Place.ord_zero AlgebraicCurve.Place.ofHeightOneSpectrum_toValuationSubring AlgebraicCurve.mulAdele_apply AlgebraicCurve.residuePairing_apply_coe AlgebraicCurve.mem_adeleBdd AlgebraicCurve.weilSmul_one AlgebraicCurve.diagonalHom_apply AlgebraicCurve.weilSmul_apply AlgebraicCurve.adeleSpaceMul_coe AlgebraicCurve.mulAdele_one AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U1 AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.injEq AlgebraicGeometry.SmoothProperCurve.FiniteMapData.mk.sizeOf_spec AlgebraicGeometry.SmoothProperCurve.FiniteMapData.twoAffineOpenCover_U0 AlgebraicGeometry.RelPicard.SubPicCondition.onClasses_mk AlgebraicGeometry.RelPicard.relSubPicPresheaf_map_coe CategoryTheory.Functor.OverTotal.ofFibre_fst CategoryTheory.Functor.overTotal_map_fst AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_J AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t' AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYoneda_toGlued_uliftYonedaGluedToSheaf_assoc AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_toGlued
attribute [-simp] AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_openCover_map AlgebraicGeometry.Scheme.LocalRepresentabilityULift.uliftYonedaGluedToSheaf_app_comp AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_V AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_t AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_U AlgebraicGeometry.Scheme.LocalRepresentabilityULift.glueData_f AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_P AlgebraicGeometry.RelPicard.pic0CandidateOfRepresentableBy_toBase AlgebraicGeometry.RelPicard.rigSection_snd AlgebraicGeometry.RelPicard.RigidifiedLineBundle.ofInvertible_L AlgebraicGeometry.RelPicard.rigSection_snd_assoc AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.injEq AlgebraicGeometry.RelPicard.SubPicGroupCondition.mk.sizeOf_spec AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal AlgebraicCurve.IsFrobeniusEndo.frobNormRingHom_apply ModularCurve.frobeniusPushforwardGeomLevelPic0_mk ModularCurve.coe_frobeniusGeomLevelEquiv_apply
attribute [-simp] ModularCurve.coe_frobeniusPushforwardGeomLevelDegZero ModularCurve.heckeFibreGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusGeomLevel_apply_coe ModularCurve.frobeniusPullbackGeomLevelPic0OfIsCurveOver_mk ModularCurve.coe_heckeFibreGeomLevelDegZero ModularCurve.coe_frobeniusPullbackGeomLevelDegZero ModularCurve.frobeniusPullbackGeomLevelPic0_mk ModularCurve.frobeniusPullbackGeomLevel_single ModularCurve.heckeFibreGeomLevelPic0_mk ModularCurve.frobeniusPushforwardGeomLevelPic0OfIsCurveOver_mk ModularCurve.frobeniusPushforwardGeomLevel_single ModularCurve.qExpandAlgC_apply AlgebraicCurve.Divisor.degree_pushforwardAlong AlgebraicCurve.Pic0.coe_degZeroCorrespondence AlgebraicCurve.Place.mem_fiberAlong AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.torsionRep_apply AlgebraicCurve.SemilinearAut.toRingAut_one AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul AlgebraicCurve.coe_frobeniusPushforwardDegZero AlgebraicCurve.IsFrobeniusEndo.coe_frobeniusPullbackDegZero ModularCurve.jExpansionAtQPowOverField_one ModularCurve.qExpand_coeff_mul ModularCurve.qExpandₐ_apply ModularCurve.jExpansionLevel_one ModularCurve.qExpand_single
attribute [-simp] ModularCurve.dedekindPsi_one ModularCurve.ModularPolynomialData.mk.sizeOf_spec ModularCurve.evalAtJ_X ModularCurve.ModularPolynomialData.mk.injEq ModularCurve.constantCoeff_jNum ModularCurve.constantCoeff_eisenstein4 ModularCurve.qExpand_C ModularCurve.coeff_jQExpansion_neg_one ModularCurve.constantCoeff_jNumeratorSeriesRat ModularCurve.reduceBivariateMod_C_X ModularCurve.laurentMap_coeff ModularCurve.reduceBivariateMod_X ModularCurve.laurentMap_single ModularCurve.evalAtJInt_X ModularCurve.evalAtJMod_X ModularCurve.jExpansionAtQPowZMod_one ModularCurve.aeval_heckeGen ModularCurve.coe_mTorsionGaloisRep_apply ModularCurve.eisensteinSystem_of_dvd ModularCurve.eisensteinSystem_of_not_dvd FreyPackage.mk.sizeOf_spec FreyPackage.mk.injEq WeierstrassCurve.Affine.Point.galoisRepModuleEnd_apply AlgebraicCurve.RationalFunctionField.placeInfty_toValuationSubring AlgebraicCurve.RationalFunctionField.placeEquivOption_placeInfty AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_some AlgebraicCurve.RationalFunctionField.placeEquivOption_placeOfPoint AlgebraicCurve.RationalFunctionField.placeEquivOption_symm_none AlgebraicCurve.Divisor.evalFun_zero AlgebraicCurve.Place.evalAt_one AlgebraicCurve.Place.differentialCoeff_zero AlgebraicCurve.Place.differentialCoeff_dCoord AlgebraicCurve.TranscendenceTower.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.injEq AlgebraicCurve.TranscendenceTower.mk.injEq AlgebraicCurve.PoleDivisorPackage.mk.sizeOf_spec AlgebraicCurve.IntegralBasisInLSpace.mk.sizeOf_spec AlgebraicCurve.PoleDivisorPackage.mk.injEq AlgebraicGeometry.RelPicard.thetaBundle_def AlgebraicGeometry.RelPicard.picardBundle_def
attribute [-simp] AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_ofRelEffDivisor AlgebraicGeometry.RelEffCartierDiv.toRelEffDivisor_I AlgebraicGeometry.mapOnProdOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.mk.sizeOf_spec AlgebraicGeometry.RelEffCartierDiv.mk.injEq AlgebraicGeometry.mapOnProdOver_snd AlgebraicGeometry.mapOnProdOver_fst AlgebraicGeometry.mapOnProdOver_snd_assoc AlgebraicGeometry.mapOnProdOver_id AlgebraicCurve.RelEffDivisor.mk.sizeOf_spec AlgebraicCurve.mapOnProd_fst AlgebraicCurve.mapOnProd_fst_assoc AlgebraicCurve.mapOnProd_snd AlgebraicCurve.UnivDivisorPack.mk.injEq AlgebraicCurve.RelEffDivisor.mk.injEq AlgebraicCurve.UnivDivisorPack.mk.sizeOf_spec AlgebraicCurve.mapOnProd_snd_assoc AlgebraicGeometry.Scheme.Modules.exteriorPower_obj PresheafOfModules.exteriorPower_map_ιMulti PresheafOfModules.ExteriorPower.appₗ_apply AlgebraicGeometry.prodKerGraph_one AlgebraicGeometry.fibrePowOver.proj_comp AlgebraicGeometry.prodKerGraph_zero AlgebraicGeometry.RelEffCartierDiv.empty_I AlgebraicGeometry.fibrePowOver.proj_comp_assoc AlgebraicGeometry.graphOver_fst_assoc AlgebraicGeometry.RelEffCartierDiv.toPoint_comp AlgebraicGeometry.RelEffCartierDiv.toPoint_comp_assoc AlgebraicGeometry.graphOver_fst AlgebraicGeometry.RelEffCartierDiv.ofPoint_I AlgebraicGeometry.graphOver_snd AlgebraicGeometry.graphOver_snd_assoc AlgebraicCurve.SymmetricPowerPackage.mk.sizeOf_spec AlgebraicCurve.SymmetricPowerPackage.mk.injEq AlgebraicGeometry.FGSubalgebra.cocone_ι_app_apply AlgebraicGeometry.RelPicard.fst_toProdSpec AlgebraicGeometry.RelPicard.toProdSpec_fst_assoc AlgebraicGeometry.RelPicard.pointsSubBasepointModule_cons AlgebraicGeometry.RelPicard.pointsSubBasepointModule_nil AlgebraicGeometry.RelPicard.fst_toProdSpec_assoc
attribute [-simp] AlgebraicGeometry.RelPicard.toProdSpec_fst AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.sub_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_restrictGlobalSections AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.add_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.sizeOf_spec AlgebraicGeometry.Scheme.IdealSheafData.coe_resLE AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.smul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_ofLE_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.ideal_range AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zero_app AlgebraicGeometry.Scheme.IdealSheafData.sectionRestrict_sectionRestrict AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.comp_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.neg_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.id_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.coe_mulRight_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.nsmul_app AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.mk.injEq AlgebraicGeometry.Scheme.IdealSheafData.IdealHom.zsmul_app AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.sizeOf_spec AlgebraicCurve.Place.CanonicalLocalResidueDataK.mk.injEq AlgebraicCurve.adeleSingle_coe AlgebraicCurve.kaehlerResidueTermKFam_apply AlgebraicCurve.Place.LocalResidueData.mk.injEq AlgebraicCurve.Place.LocalResidueData.mk.sizeOf_spec AlgebraicCurve.Place.placeCompletionIntegersComap_coe AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.sizeOf_spec AlgebraicCurve.Place.mem_simplePoleSubmodule AlgebraicCurve.Place.coe_uniformizerSubring ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.injEq AlgebraicCurve.Place.CoefficientFieldSection.mk.injEq AlgebraicCurve.Place.CanonicalLocalResidueDataS.mk.injEq ModularCurve.PlaceCompletion₃.CompletionResidueSection.mk.sizeOf_spec AlgebraicCurve.Place.CoefficientFieldSection.mk.sizeOf_spec AlgebraicCurve.Place.poleSubmodule_one AlgebraicCurve.Place.mem_poleSubmodule AlgebraicGeometry.Scheme.Modules.toUnitSection_ofUnitSection AlgebraicGeometry.Scheme.Modules.pullbackSection_def AlgebraicGeometry.Scheme.Modules.ofUnitSection_toUnitSection PresheafOfModules.InternalHom.IsSheafAux.appAt_toPresheafHom SheafOfModules.ihomSectionsEquivFamily_unit
attribute [-simp] AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_apply SheafOfModules.ihomEval_unit_app AlgebraicGeometry.Scheme.Modules.ihomEval_zero_right AlgebraicGeometry.Scheme.Modules.ihomEval_zero_left AlgebraicGeometry.Scheme.Modules.homOfFamily_app_apply SheafOfModules.unit_ihomSectionsEquivFamily AlgebraicGeometry.Scheme.Modules.familyOfHom_app AlgebraicGeometry.Scheme.Modules.restrictUnitIso_hom_app_apply AlgebraicGeometry.Scheme.Modules.restrictUnitIso_inv_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomOfFamily_app_apply AlgebraicGeometry.Scheme.Modules.restrictHomEquivFamily_symm_apply AlgebraicGeometry.Scheme.Modules.tensorSections_zero_right AlgebraicGeometry.Scheme.Modules.map_unitSection AlgebraicGeometry.Scheme.Modules.tensorSectionsBilin_apply AlgebraicGeometry.Scheme.Modules.tensorPowSection_zero AlgebraicGeometry.Scheme.Modules.tensorSections_zero_left AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_neg AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_zero AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_sub AlgebraicGeometry.Scheme.Modules.pullbackLocalSection_add AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq
attribute [-simp] ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq TwoChartCech.Mumford.dK_apply TwoChartCech.Mumford.ι0_apply TwoChartCech.Mumford.ι1_apply TwoChartCech.KerCoprod.dK_apply TwoChartCech.KerCoprod.ι1_apply TwoChartCech.KerCoprod.ι0_apply AlgebraicGeometry.tilde.functorCompPullbackSpecIso_app AlgebraicGeometry.RelPicard.algEquivZeroGroupCut_toSubPicCondition AlgebraicGeometry.RelPicard.LocallyOfFinitePresentation₂.stageHom_val AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_hom_app_coe AlgebraicGeometry.RelPicard.BaseChange.relSubPicPresheafRestrictIso_inv_app_coe AlgebraicGeometry.RelPicard.BaseChange.restrict_P AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp AlgebraicGeometry.RelEffCartierDiv.functor_map_fst AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_pullbackAlong AlgebraicGeometry.RelEffCartierDiv.IsUniversal.homEquiv_symm_apply AlgebraicGeometry.RelEffCartierDiv.IsUniversal.lift_comp_assoc AlgebraicGeometry.RelEffCartierDiv.supportedIn_top AlgebraicGeometry.RelEffCartierDiv.mem_supportedIn_iff AlgebraicGeometry.RelEffCartierDiv.supportedIn_top_eq AlgebraicGeometry.RelEffCartierDiv.restrictAlong_extendAlong AlgebraicGeometry.RelEffCartierDiv.extendAlong_I AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd AlgebraicGeometry.RelEffCartierDiv.restrictAlong_I AlgebraicGeometry.RelEffCartierDiv.extendAlong_restrictAlong AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_snd_assoc AlgebraicGeometry.RelEffCartierDiv.resProdMap_fst CoherentBaseChange.FibreH0Family.mk.sizeOf_spec CoherentBaseChange.FibreH0Family.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.injEq AlgebraicGeometry.Scheme.Modules.ProjPresentation.mk.sizeOf_spec AlgebraicCurve.CurveModel.coe_gInf AlgebraicCurve.CurveModel.coe_tInvChart AlgebraicCurve.CurveModel.ιInf_gluedToBase_assoc
attribute [-simp] AlgebraicCurve.CurveModel.ιInf_gluedToBase AlgebraicCurve.CurveModel.primeOfι₀_asIdeal AlgebraicCurve.CurveModel.coe_tChart AlgebraicCurve.CurveModel.ι₀_gluedToBase_assoc AlgebraicCurve.CurveModel.primeOfιInf_asIdeal AlgebraicCurve.CurveModel.ι₀_gluedToBase AlgebraicCurve.CurveModel.coe_parameterSubConst AlgebraicCurve.CurveModel.coe_primeEquivChartPlaces RegularLocalRingQuotientAscent.dualNumberFst_apply AlgebraicGeometry.ProjSpace.twistObj.mk.injEq AlgebraicGeometry.ProjSpace.twistObj.zero_val AlgebraicGeometry.ProjSpace.twistObj.add_val AlgebraicGeometry.ProjSpace.twist_res_val AlgebraicGeometry.ProjSpace.twist_smul_val AlgebraicGeometry.ProjSpace.twistGradeToObj_val AlgebraicGeometry.ProjSpace.twistObj.smul_val AlgebraicGeometry.ProjSpace.twistGradeEquiv_apply_val AlgebraicGeometry.ProjSpace.twistObj.mk.sizeOf_spec GoodReductionJacobian.RelativeGroupLaw.fibre_inv GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_coe GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_toBase GoodReductionJacobian.RelativeGroupLaw.fibre_mul GoodReductionJacobian.RelativeGroupLaw.fibrePointToBase_ofBase GoodReductionJacobian.RelativeGroupLaw.fibre_one GoodReductionJacobian.RelativeGroupLaw.fibrePointOfBase_coe AlgebraicGeometry.schemeFibreEndo_snd AlgebraicGeometry.schemeFibreEndo_fst

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

theorem GoodReductionJacobian.RelativeGroupLaw.eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (n : ℕ) (hn3 : 3 ≤ n) (hn : (n : K) ≠ 0) (σ : SchemeHomOver f f)
    (hσ : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
      NeronModelInfra.schemeHomOverComp (L.mul t x y) σ =
        L.mul t (NeronModelInfra.schemeHomOverComp x σ) (NeronModelInfra.schemeHomOverComp y σ))
    (m : ℕ) (hm : m ≠ 0) (hord : NeronModelInfra.schemeHomOverNpow σ m = NeronModelInfra.schemeHomOverId f)
    (hfix : ∀ x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f,
      L.IsTorsionPoint (𝟙 (Spec (CommRingCat.of K))) n x → NeronModelInfra.schemeHomOverComp x σ = x) :
    σ = NeronModelInfra.schemeHomOverId f := by p2m_exact_reverting @_root_.FermatProofs.S_GoodReductionJacobian_RelativeGroupLaw_eq_schemeHomOverId_of_schemeHomOverNpow_eq_of_forall_isTorsionPoint_of_three_le.solution
end
