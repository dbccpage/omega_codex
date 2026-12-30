import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.Implications
import Gln.ArtinConjecture.GaloisFields.Families.ScalarOperators.OneFamily
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8_one
open ArtinGalois.Fam ArtinSoluble
open DworkFamily.St (Ql)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000
variable [CanP] {B : Base} {D : Datum B} {c : Coef B}

local instance : Fact B.p.Prime := B.fp

theorem cls_pt {H : Type} {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor C.loci φ0) {χ : Arith D}
    {x : 𝓕.TT →+* Ql B.p} (hx : 𝓕.Cl χ x) : 𝓕.toCmp.Cls C χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) :=
  ⟨hx.1, hx.2.1, hx.2.2⟩

theorem exists_appr {H : Type} {C : Cx D c H} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hF : FamilyThroughAnchorTheorems) (hC0 : C.FamilyComplexHypotheses)
    (𝓕 : FamilyThroughAnchor C.loci φ0) {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} (hx : 𝓕.Cl χ x) : ∃ Fs, 𝓕.Appr χ x Fs :=
  ((hF B D c H C 𝓕.can hC0).2 φ0 𝓕).1.2.2.2.2.elim fun _ h =>
    (h.2.2.2.1 χ (x.comp (algebraMap 𝓕.A 𝓕.TT)) (cls_pt 𝓕 hx)).1.elim fun Fs h' =>
      ⟨Fs, hx, h'.1, h'.2.mono fun _ h'' => h''.2⟩

variable {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)
variable {m : ℕ} {U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)} {u v a : 𝓕.HeckeRingScalarExtension}

theorem val_of_eq [IsDomain 𝓕.HeckeRingScalarExtension] (hv : v ≠ 0) (ha : u = a * v) (hp : AtPt 𝓕 m U u v) : 𝓕.Val m U a := by
  intro χ x Fs X z hA hX hz'
  refine (hp χ x Fs X hA hX).elim fun s h2 => h2.elim fun t h3 => ?_
  have hsa : s * a = t := mul_right_cancel₀ hv (by rw [mul_assoc, ← ha, h3.2.1])
  have h4 : X t / X s = X a := by rw [← hsa, map_mul, mul_div_cancel_left₀ _ h3.1]
  exact @Eq.subst (PadicComplexUltrapower B.p) (fun y => Ultra.HasLim z y) _ _ h4 (h3.2.2 z hz')

theorem val_unique {m : ℕ} {U : ∀ n, Matrix (Fin (𝔊.rk n (m + 1))) (Fin (𝔊.rk n (m + 1))) (Sbr D c n)} (hS : WeightRingProperties)
    (happr : ∀ χ x, 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs)
    (hdense : ∀ f : 𝓕.HeckeRingScalarExtension, (∀ X, 𝓕.ClW X → X f = 0) → f = 0) (hU : Scalar 𝔊 m U) {a b : 𝓕.HeckeRingScalarExtension}
    (ha : 𝓕.Val m U a) (hb : 𝓕.Val m U b) : b = a := by
  rw [← sub_eq_zero]
  refine hdense _ ?_
  rintro X ⟨χ, x, hx, hX⟩
  refine (happr χ x hx).elim fun Fs hA => (exists_z 𝓕 hS hU hA).elim fun z hz => ?_
  rw [map_sub, sub_eq_zero]
  exact (hb χ x Fs X z hA hX hz).unique (ha χ x Fs X z hA hX hz)

theorem exists_rank {H : Type} {C : Cx D c H} (hC0 : C.FamilyComplexHypotheses) (m : ℕ) :
    ∃ r, ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, C.loci.rk n (m + 1) = r :=
  hC0.rankBounded.elim fun R hR =>
    eventually_const (U := Filter.hyperfilter ℕ) (fun n => C.loci.rk n (m + 1)) (R (m + 1)) (fun n => hR n (m + 1))

theorem main_of [IsDomain 𝓕.HeckeRingScalarExtension] [IsIntegrallyClosed 𝓕.HeckeRingScalarExtension] [IsIntegrallyClosed 𝓕.TT] {r : ℕ} (hO : CoefficientRingProperties) (hS : WeightRingProperties)
    (happr : ∀ χ x, 𝓕.Cl χ x → ∃ Fs, 𝓕.Appr χ x Fs)
    (hpt : ∀ χ x, 𝓕.Cl χ x → ∃! X : 𝓕.HeckeRingScalarExtension →+* PadicComplexUltrapower B.p, 𝓕.Ext x X)
    (hdense : ∀ f : 𝓕.HeckeRingScalarExtension, (∀ X, 𝓕.ClW X → X f = 0) → f = 0)
    (hdenseT : ∀ h : 𝓕.TT, h ≠ 0 → ∃ χ x Fs, 𝓕.Appr χ x Fs ∧ x h ≠ 0) (hU : Scalar 𝔊 m U)
    (hr : ∀ᶠ n in ArtinGalois.Fam.NatHyperfilter₂, 𝔊.rk n (m + 1) = r) (hv : v ≠ 0)
    (huv : IsDefinedOverCoefficientRing 𝔊 m U → u ∈ 𝓕.toW.range ∧ v ∈ 𝓕.toW.range) (hp : AtPt 𝓕 m U u v) :
    (∃! a, 𝓕.Val m U a) ∧ (IsDefinedOverCoefficientRing 𝔊 m U → ∀ a, 𝓕.Val m U a → a ∈ 𝓕.toW.range) := by
  refine (exists_rel 𝓕 hO hS happr hdense hU hr hp).elim fun A hA => ?_
  refine (integral_div r A u v hv hA).elim fun a ha => ?_
  have hval := val_of_eq 𝓕 hv ha hp
  refine ⟨⟨a, hval, fun b hb => val_unique 𝓕 hS happr hdense hU hval hb⟩, fun hOv b hb => ?_⟩
  rw [val_unique 𝓕 hS happr hdense hU hval hb]
  refine (huv hOv).1.elim fun u' hu' => (huv hOv).2.elim fun v' hv0 => ?_
  subst hu' hv0
  have hv' : v' ≠ 0 := fun h => hv (by rw [h, map_zero])
  refine (exists_relation_over_coefficientRing 𝓕 hO hS hpt hdenseT hU hr hp hOv).elim fun A' hA' => ?_
  refine (integral_div r A' u' v' hv' hA').elim fun a' ha' => ?_
  refine ⟨a', mul_right_cancel₀ hv ?_⟩
  rw [← ha, ha', map_mul]

end ArtinGaloisProofs.F8_one

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8_one
open DworkFamily.St (Ql)
set_option maxHeartbeats 400000

theorem scalarOperatorValueTheorem_holds : ArtinGalois.Fam.FamilyTraceImplication := by
  intro _ hUp hO hS hF h0 hT B D c 𝔊 φ0 𝓕 m hm U hU
  have := B.fp
  obtain ⟨H, C, rfl, hC0, -⟩ := hUp.spec B D c 𝔊 𝓕.ok.1 𝓕.can
  have h := h0 B D c C.loci φ0 𝓕
  have hf := (hF B D c H C 𝓕.can hC0).2 φ0 𝓕
  haveI := h.1
  haveI := h.2.1
  haveI := hf.2.2.2.2.2.2.1
  refine (hT B D c C.loci φ0 𝓕 m hm U hU).elim fun u h1 => h1.elim fun v h2 => ?_
  refine (exists_rank hC0 m).elim fun r hr => ?_
  exact main_of 𝓕 hO hS (fun _ _ hx => exists_appr hF hC0 𝓕 hx) h.2.2.2.2.1 h.2.2.2.2.2 hf.2.2.2.2.2.2.2.2.2.1
    hU hr h2.1 h2.2.1 h2.2.2

end ArtinGalois.Fam
