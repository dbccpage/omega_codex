import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.ProductHeckeOperators
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.LevelChange
import Mathlib.Algebra.MonoidAlgebra.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.deprecated false
noncomputable section
open scoped Classical Pointwise
open Finset
namespace ArtinAllFieldsProofs.DiamondOperatorTwists
open ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N : ℕ} [Fact p.Prime] {K R ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R]
  {g : ι → Gen K} {η : ι → Polynomial R} {I : Ideal R}

variable (g) in
abbrev wp (j : ι) : Pl K := (g j).w

variable (p g) in
abbrev ord (j : ι) : ℕ := p ^ depth p (g j).w

variable (p N g) in
abbrev lvU (j : ι) : Subgroup (LG (wp g) N j) := Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.powUnits (Fld (wp g) j) (ord p g j))
variable (N g) in
abbrev lvT (j : ι) : Subgroup (LG (wp g) N j) := Loc.iwahoriSubgroupWithDiagonal (Fin N) (Loc.units (Fld (wp g) j))
variable (N g) in
abbrev lvM (j : ι) : Subgroup (LG (wp g) N j) := Loc.maxCompact (Fin N) (Fld (wp g) j)

variable (p N g) in
abbrev ChartIwahoriLevel : Subgroup (GA K N) := iwQ p N g
variable (N g) in
abbrev ChartIntermediateLevel : Subgroup (GA K N) := ProductLocalLevel (wp g) (lvT N g)
variable (N g) in
abbrev ChartLargeLevel : Subgroup (GA K N) := ProductLocalLevel (wp g) (lvM N g)

theorem JU_eq_JQ_lvU : ChartIwahoriLevel p N g = ProductLocalLevel (wp g) (lvU p N g) := rfl

variable (p N R g) in
abbrev ChartLevelModule : Type := GA K N ⧸ ProductLocalLevel (wp g) (lvU p N g) →₀ R

variable (p N R g) in
abbrev L (x : GA K N) : Module.End R (ChartLevelModule p N R g) := Loc.hk R _ _ x

theorem ord_dvd (j : ι) : ord p g j * ord p g j ∣ Ideal.absNorm (g j).w.asIdeal - 1 := by
  rw [← pow_add]
  exact (pow_dvd_pow p (by unfold depth; omega)).trans pow_padicValNat_dvd

theorem ord_dvd' (j : ι) : ord p g j ∣ Ideal.absNorm (g j).w.asIdeal - 1 := dvd_of_mul_right_dvd (ord_dvd j)

theorem tameU (j : ι) : Loc.IsTame (Loc.powUnits (Fld (wp g) j) (ord p g j)) := Loc.isTame_powUnits _ (ord_dvd' j)
theorem isTame_localUnits (j : ι) : Loc.IsTame (Loc.units (Fld (wp g) j)) := Loc.isTame_units_adic _

section chart
variable (h : IsChart p g η I)
include h

theorem ord_cast (j : ι) : ((ord p g j : ℕ) : R) = 0 := by
  have := Ideal.pow_mem_pow h.p_mem (depth p (g j).w)
  rw [h.deep j, Ideal.mem_bot] at this
  simpa using this

theorem isDeep_powUnits₂ (j : ι) : Loc.IsDeep R (Loc.powUnits (Fld (wp g) j) (ord p g j)) := Loc.isDeep_powUnits _ (ord_dvd j) (ord_cast h j)
theorem deepT (j : ι) : Loc.IsDeep R (Loc.units (Fld (wp g) j)) := Loc.isDeep_units_adic _ (ord_dvd' j) (ord_cast h j)

end chart

theorem finite_levelU_levelU : Fin' (wp g) (lvU p N g) (lvU p N g) := fun j y => Loc.finite_orbit (tameU j) (Loc.iwahori_le_maxCompact (tameU j)) le_rfl y
theorem finite_levelU_levelT : Fin' (wp g) (lvU p N g) (lvT N g) := fun j y => Loc.finite_orbit (isTame_localUnits j) (Loc.iwahori_le_maxCompact (tameU j)) le_rfl y
theorem finite_levelT_levelT : Fin' (wp g) (lvT N g) (lvT N g) := fun j y => Loc.finite_orbit (isTame_localUnits j) (Loc.iwahori_le_maxCompact (isTame_localUnits j)) le_rfl y
theorem finTM : Fin' (wp g) (lvT N g) (lvM N g) := fun j y =>
  Loc.finite_orbit (isTame_localUnits j) (Loc.iwahori_le_maxCompact (isTame_localUnits j)) (Loc.iwahori_le_maxCompact (isTame_localUnits j)) y
theorem finite_levelM_levelT : Fin' (wp g) (lvM N g) (lvT N g) := fun j y => Loc.finite_orbit (isTame_localUnits j) le_rfl le_rfl y

def IsMono (x : GA K N) : Prop := ∀ j, atPlace₂ (wp g j) x ∈ Loc.monomials (Fin N) (Fld (wp g) j)

variable (hw : Function.Injective (wp g))
include hw

theorem L_single (x a : GA K N) : L p N R g x (Finsupp.single (a : GA K N ⧸ _) 1) =
    T (wp g) (lvU p N g) hw fun j => Loc.hk R (lvU p N g j) (lvU p N g j) (atPlace₂ (wp g j) x) (Finsupp.single (atPlace₂ (wp g j) a : LG (wp g) N j ⧸ _) 1) :=
  hecke_single_eq_tensor_local (wp g) hw finite_levelU_levelU x a

theorem L_congr {x y : GA K N} (e : ∀ j, atPlace₂ (wp g j) x = atPlace₂ (wp g j) y) : L p N R g x = L p N R g y :=
  hom_ext (wp g) hw fun a => by simp only [L, hecke_tensor_eq_tensor_local (wp g) hw finite_levelU_levelU, e]

theorem L_mul (h : IsChart p g η I) {x y : GA K N} (hx : IsMono (g := g) x) (hy : IsMono (g := g) y) :
    L p N R g (x * y) = L p N R g y * L p N R g x :=
  hom_ext (wp g) hw fun a => by
    simp only [L, Module.End.mul_apply, hecke_tensor_eq_tensor_local (wp g) hw finite_levelU_levelU]
    congr 1; funext j
    rw [map_mul, Loc.hecke_mul_of_mem_monomials (isDeep_powUnits₂ h j) (hx j) (hy j)]; rfl

omit hw

theorem atPlace_diag_eq_localDiag (t : Fin N → (Af K)ˣ) (j : ι) : atPlace₂ (wp g j) (diag t) = Loc.diag fun i => Top.PrincipalSeries₂.cu (wp g j) (t i) :=
  Top.PrincipalSeries₂.cmp_diag t

theorem mono_diag (t : Fin N → (Af K)ˣ) : IsMono (g := g) (diag t) := fun j => by
  rw [atPlace_diag_eq_localDiag]; exact Loc.ApartmentLocalization.mono_diag _

def torHom (h : IsChart p g η I) : (Fin N → (Af K)ˣ) →* Module.End R (ChartLevelModule p N R g) where
  toFun t := L p N R g (diag t)
  map_one' := by rw [map_one]; exact Loc.hecke_eq_one_of_mem (one_mem _)
  map_mul' s t := by rw [mul_comm s t, map_mul]; exact L_mul h.inj h (mono_diag t) (mono_diag s)

def alg (h : IsChart p g η I) : MonoidAlgebra R (Fin N → (Af K)ˣ) →ₐ[R] Module.End R (ChartLevelModule p N R g) :=
  MonoidAlgebra.lift R _ _ (torHom h)

theorem alg_of (h : IsChart p g η I) (t : Fin N → (Af K)ˣ) : alg h (MonoidAlgebra.of R _ t) = L p N R g (diag t) :=
  MonoidAlgebra.lift_of _ _

variable (N g) in
def wx (hw : Function.Injective (wp g)) (σ : ι → Equiv.Perm (Fin N)) : GA K N := lift (wp g) hw fun j => Loc.perm (σ j)⁻¹

theorem localComponent_wx_eq_perm_inv (hw : Function.Injective (wp g)) (σ : ι → Equiv.Perm (Fin N)) (j : ι) : atPlace₂ (wp g j) (wx N g hw σ) = Loc.perm (σ j)⁻¹ :=
  localComponent_lift (wp g) hw _ j

theorem isMono_weylElement (hw : Function.Injective (wp g)) (σ : ι → Equiv.Perm (Fin N)) : IsMono (g := g) (wx N g hw σ) := fun j => by
  rw [localComponent_wx_eq_perm_inv hw]; exact Loc.ApartmentLocalization.mono_perm _

variable (p N R g) in
def W (hw : Function.Injective (wp g)) (σ : ι → Equiv.Perm (Fin N)) : Module.End R (ChartLevelModule p N R g) := L p N R g (wx N g hw σ)

theorem W_mul (h : IsChart p g η I) (σ τ : ι → Equiv.Perm (Fin N)) : W p N R g h.inj (σ * τ) = W p N R g h.inj σ * W p N R g h.inj τ := by
  rw [W, W, W, ← L_mul h.inj h (isMono_weylElement _ τ) (isMono_weylElement _ σ)]
  exact L_congr h.inj fun j => by rw [map_mul, localComponent_wx_eq_perm_inv, localComponent_wx_eq_perm_inv, localComponent_wx_eq_perm_inv, ← map_mul, Pi.mul_apply, mul_inv_rev]

theorem W_diag (h : IsChart p g η I) (σ : ι → Equiv.Perm (Fin N)) {s t : Fin N → (Af K)ˣ}
    (e : ∀ j i, Top.PrincipalSeries₂.cu (wp g j) (t i) = Top.PrincipalSeries₂.cu (wp g j) (s ((σ j) i))) :
    SemiconjBy (W p N R g h.inj σ) (L p N R g (diag t)) (L p N R g (diag s)) := by
  rw [SemiconjBy, W, ← L_mul h.inj h (mono_diag t) (isMono_weylElement _ σ), ← L_mul h.inj h (isMono_weylElement _ σ) (mono_diag s)]
  refine L_congr h.inj fun j => ?_
  rw [map_mul, map_mul, localComponent_wx_eq_perm_inv, atPlace_diag_eq_localDiag, atPlace_diag_eq_localDiag, Loc.ApartmentLocalization.perm_diag]
  congr 2
  funext i
  simpa [Equiv.Perm.inv_def] using e j i

variable (p N R g) in
def proj : ChartLevelModule p N R g →ₗ[R] GA K N ⧸ ChartIntermediateLevel N g →₀ R := Loc.hk R _ _ 1

theorem le_chartIntermediateLevel : ProductLocalLevel (wp g) (lvU p N g) ≤ ChartIntermediateLevel N g := fun x hx =>
  (mem_productLocalLevel_iff (wp g) (lvT N g)).2 fun j => iwahori_le_iwahori_units (tameU j) (isTame_localUnits j) ((mem_productLocalLevel_iff (wp g) (lvU p N g)).1 hx j)

theorem proj_single (a : GA K N) (c : R) : proj p N R g (Finsupp.single (a : GA K N ⧸ _) c) = Finsupp.single (a : GA K N ⧸ ChartIntermediateLevel N g) c :=
  Loc.hecke_single_of_le_of_mem le_chartIntermediateLevel (one_mem _) a c

variable (N R g) in
def projM : (GA K N ⧸ ChartIntermediateLevel N g →₀ R) →ₗ[R] GA K N ⧸ ChartLargeLevel N g →₀ R := Loc.hk R _ _ 1

theorem le_chartLargeLevel : ChartIntermediateLevel N g ≤ ChartLargeLevel N g := fun x hx =>
  (mem_productLocalLevel_iff (wp g) (lvM N g)).2 fun j => Loc.iwahori_le_maxCompact (isTame_localUnits j) ((mem_productLocalLevel_iff (wp g) (lvT N g)).1 hx j)

theorem projM_single (a : GA K N) (c : R) : projM N R g (Finsupp.single (a : GA K N ⧸ ChartIntermediateLevel N g) c) = Finsupp.single (a : GA K N ⧸ ChartLargeLevel N g) c :=
  Loc.hecke_single_of_le_of_mem le_chartLargeLevel (one_mem _) a c

theorem proj_W (hw : Function.Injective (wp g)) (σ : ι → Equiv.Perm (Fin N)) (f : ChartLevelModule p N R g) :
    proj p N R g (W p N R g hw σ f) = Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g hw σ) (proj p N R g f) := by
  refine LinearMap.congr_fun (f := proj p N R g ∘ₗ W p N R g hw σ) (g := Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g hw σ) ∘ₗ proj p N R g) ?_ f
  refine hom_ext (wp g) hw fun a => ?_
  simp only [LinearMap.comp_apply, proj, W, L, hecke_tensor_eq_tensor_local (wp g) hw finite_levelU_levelU, hecke_tensor_eq_tensor_local (wp g) hw finite_levelU_levelT, hecke_tensor_eq_tensor_local (wp g) hw finite_levelT_levelT]
  congr 1; funext j
  rw [localComponent_wx_eq_perm_inv, map_one]
  exact proj_weyl (tameU j) (isTame_localUnits j) (σ j) _

theorem sum_W_apply (h : IsChart p g η I) (f : GA K N ⧸ ChartIntermediateLevel N g →₀ R) (a : GA K N) :
    (∑ σ : ι → Equiv.Perm (Fin N), Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g h.inj σ) f) (a : GA K N ⧸ ChartIntermediateLevel N g) = projM N R g f (a : GA K N ⧸ ChartLargeLevel N g) := by
  suffices e : Finsupp.lapply (a : GA K N ⧸ ChartIntermediateLevel N g) ∘ₗ ∑ σ : ι → Equiv.Perm (Fin N), Loc.hk R (ChartIntermediateLevel N g) (ChartIntermediateLevel N g) (wx N g h.inj σ) =
      Finsupp.lapply (a : GA K N ⧸ ChartLargeLevel N g) ∘ₗ projM N R g by
    simpa [LinearMap.sum_apply, Finsupp.finset_sum_apply] using LinearMap.congr_fun e f
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring ?_
  induction z using QuotientGroup.induction_on with | H b =>
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.sum_apply, Finsupp.lapply_apply]
  rw [← T_single (wp g) h.inj (lvT N g) b]
  simp only [projM, hecke_tensor_eq_tensor_local (wp g) h.inj finite_levelT_levelT, hecke_tensor_eq_tensor_local (wp g) h.inj finTM, localComponent_wx_eq_perm_inv, map_one]
  rw [← T_sum (wp g) h.inj (lvT N g) (fun j (k : Equiv.Perm (Fin N)) =>
    Loc.hk R (lvT N g j) (lvT N g j) (Loc.perm k⁻¹) (Finsupp.single (atPlace₂ (wp g j) b : LG (wp g) N j ⧸ lvT N g j) 1)), T_apply, T_apply]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [toLoc_mk, toLoc_mk]
  have := LinearMap.congr_fun (Loc.up_down (Λ := R) (ι := Fin N) (deepT h j)) (Finsupp.single (atPlace₂ (wp g j) b : LG (wp g) N j ⧸ lvT N g j) 1)
  rw [LinearMap.sum_apply, LinearMap.comp_apply] at this
  refine (congrArg (fun v => v (atPlace₂ (wp g j) a : LG (wp g) N j ⧸ lvT N g j)) this.symm).trans ?_
  exact Loc.up_apply (isTame_localUnits j) _ _

end ArtinAllFieldsProofs.DiamondOperatorTwists
