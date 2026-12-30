import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.SumOverUnits

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem reduceModDivisor_zero (f : B.HDiv ka K) : reduceModDivisor f 0 = 0 := by
  funext w
  simp only [reduceModDivisor, Pi.zero_apply]
  rw [dif_pos w.1.1.zero_mem]
  exact map_zero _

def divisorQuotientAddChar {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} (hf : 0 ≤ f) : AddChar (divisorQuotientRing f) (EllAdicAlgClosure l) where
  toFun r := differentialAddChar ψ om pi K0 f (liftModDivisor f r)
  map_zero_eq_one' := by
    rw [differentialAddChar_congr hW ψ hpi hf (isIntegralOnSupport_liftModDivisor f 0) (b := 0) (fun w _ => w.1.zero_mem)
      (by rw [reduceModDivisor_liftModDivisor, reduceModDivisor_zero])]
    simp [differentialAddChar, scaledSupportFamily_zero]
  map_add_eq_mul' r s := by
    rw [← differentialAddChar_add]
    exact differentialAddChar_congr hW ψ hpi hf (isIntegralOnSupport_liftModDivisor f (r + s))
      (isIntegralOnSupport_add (isIntegralOnSupport_liftModDivisor f r) (isIntegralOnSupport_liftModDivisor f s))
      (by rw [reduceModDivisor_add (isIntegralOnSupport_liftModDivisor f r) (isIntegralOnSupport_liftModDivisor f s), reduceModDivisor_liftModDivisor, reduceModDivisor_liftModDivisor,
        reduceModDivisor_liftModDivisor])

theorem divisorQuotientAddChar_red {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} (hf : 0 ≤ f) {a : B.HPlace ka K → K}
    (ha : isIntegralOnSupport f a) : divisorQuotientAddChar hW ψ hpi hf (reduceModDivisor f a) = differentialAddChar ψ om pi K0 f a :=
  differentialAddChar_congr hW ψ hpi hf (isIntegralOnSupport_liftModDivisor f _) ha (reduceModDivisor_liftModDivisor f _)

def unitIdeleQuotientEquiv {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) :
    (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) ≃* (divisorQuotientRing f)ˣ :=
  (QuotientGroup.quotientMulEquivOfEq (ker_unitIdeleReduction hf hu).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (unitIdeleReduction_surjective hf))

theorem unitIdeleQuotientEquiv_mk {f : B.HDiv ka K} (hf : 0 ≤ f) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (x : UnitIdelesOneModDivisor (0 : B.HDiv ka K)) : unitIdeleQuotientEquiv hf hu (x : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) = unitIdeleReduction f x :=
  rfl

def unitIdeleQuotientChar {R : Type} [CommGroup R] {f : B.HDiv ka K} (ch : Ide ka K →* R) (hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1) :
    (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) →* R :=
  QuotientGroup.lift _ (ch.comp (UnitIdelesOneModDivisor 0).subtype) (fun x hx => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact hch x.1 (Subgroup.mem_subgroupOf.1 hx))

def divisorQuotientUnitChar {R : Type} [CommGroup R] {f : B.HDiv ka K} (hf : 0 ≤ f)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (ch : Ide ka K →* R) (hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1) :
    (divisorQuotientRing f)ˣ →* R :=
  (unitIdeleQuotientChar ch hch).comp (unitIdeleQuotientEquiv hf hu).symm.toMonoidHom

theorem divisorQuotientUnitChar_U {R : Type} [CommGroup R] {f : B.HDiv ka K} (hf : 0 ≤ f)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (ch : Ide ka K →* R) (hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1)
    (x : UnitIdelesOneModDivisor (0 : B.HDiv ka K)) : divisorQuotientUnitChar hf hu ch hch (unitIdeleReduction f x) = ch x.1 := by
  have e : (unitIdeleQuotientEquiv hf hu).symm (unitIdeleReduction f x) = (x : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [divisorQuotientUnitChar, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e, unitIdeleQuotientChar, QuotientGroup.lift_mk]
  rfl


theorem gaussSum_eq_mul_finsum_divisorQuotientRing_units {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K} {om : (B.HPlace ka K → K) →ₗ[ka] ka}
    (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (EllAdicAlgClosure l)) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) {f : B.HDiv ka K} (hf : 0 ≤ f)
    (hres : ∀ w : B.HPlace ka K, Finite (PlaceResidueField ka K w))
    (ch : Ide ka K →* (EllAdicAlgClosure l)ˣ) (hch : ∀ x ∈ UnitIdelesOneModDivisor f, ch x = 1) :
    GsD ψ om pi K0 ch f = (ch (piE pi (-K0 - f)) : EllAdicAlgClosure l) *
      ∑ᶠ r : (divisorQuotientRing f)ˣ, (divisorQuotientUnitChar hf (fun V => ⟨_, hpi V⟩) ch hch r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r := by
  have hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t := fun V => ⟨_, hpi V⟩
  set E := unitIdeleQuotientEquiv hf hu with hE
  have hR : Finite (divisorQuotientRing f) := finite_divisorQuotientRing f hu hres
  have hRu : Finite (divisorQuotientRing f)ˣ := Finite.of_injective (fun u : (divisorQuotientRing f)ˣ => (u : divisorQuotientRing f)) Units.val_injective
  have hQ : Finite (UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0)) := Finite.of_equiv _ E.symm.toEquiv
  set F : (divisorQuotientRing f)ˣ → EllAdicAlgClosure l := fun r => (divisorQuotientUnitChar hf hu ch hch r : EllAdicAlgClosure l) * divisorQuotientAddChar hW ψ hpi hf r with hF
  have hs : ∀ u : UnitIdelesOneModDivisor (0 : B.HDiv ka K) ⧸ (UnitIdelesOneModDivisor f).subgroupOf (UnitIdelesOneModDivisor 0),
      (ch (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1) : EllAdicAlgClosure l) *
        ψ (om (onF f.support (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1))) =
      (ch (piE pi (-K0 - f)) : EllAdicAlgClosure l) * F (E u) := by
    intro u
    have hEu : E u = unitIdeleReduction f u.out := by
      conv_lhs => rw [← QuotientGroup.out_eq' u]
      rfl
    have hon : onF f.support (piE pi (-K0 - f) * (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1) =
        scaledSupportFamily pi K0 f (ideleComponentFamily (u.out : UnitIdelesOneModDivisor (0 : B.HDiv ka K)).1) := by
      funext w; simp [onF, scaledSupportFamily, ideleComponentFamily]
    simp only [hF]
    rw [hEu, divisorQuotientUnitChar_U, map_mul, Units.val_mul, hon, unitIdeleReduction_val₂,
      divisorQuotientAddChar_red hW ψ hpi hf (int_of_allU forall_unit_of_unitIdelesOneModDivisor_zero f)]
    simp only [differentialAddChar]
    ring
  unfold GsD
  rw [finsum_congr hs, ← mul_finsum]
  congr 1
  exact finsum_comp_equiv E.toEquiv

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
