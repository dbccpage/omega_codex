import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.TorsionModule
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.AutomorphismPowers
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.Statement
import Gln.AnabelianGeometry.Foundations.TraceFormula.KummerCoverTrace.NontrivialCover
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main

noncomputable section

namespace PadicSections
namespace G
namespace PicTorsionGaloisRepresentation

open PadicSections.B PicZeroTorsionModule ConstantCompositumField GeometricGaloisGroup ConstantPreservingAutPower

attribute [local instance] PicZeroTorsionZModModule

section Lin

variable {Om F : Type} [Field Om] [Field F] [Algebra Om F] (hd : PlaceDegreeAutInvariant.{0})
  (l : ℕ) [NeZero l]

def PicTorsionPushLinear (s : ConstantPreservingAut₃ Om F) : Module.End (ZMod l) (Pic0Tors Om F l) :=
  (Pic0Tors.push hd s l).toZModLinearMap l

theorem picTorsionPushLinear_apply (s : ConstantPreservingAut₃ Om F) (x : Pic0Tors Om F l) :
    PicTorsionPushLinear hd l s x = Pic0Tors.push hd s l x := rfl

theorem picTorsionPushLinear_comp (s t u : ConstantPreservingAut₃ Om F) (h : ∀ z, u.σ z = s.σ (t.σ z)) :
    PicTorsionPushLinear hd l u = PicTorsionPushLinear hd l s * PicTorsionPushLinear hd l t :=
  LinearMap.ext fun x => pic0Tors_push_comp hd s t u h l x

theorem picTorsionPushLinear_id (s : ConstantPreservingAut₃ Om F) (h : ∀ z, s.σ z = z) : PicTorsionPushLinear hd l s = 1 :=
  LinearMap.ext fun x => tors_id hd s h l x

theorem picTorsionPushLinear_inv_comp (s : ConstantPreservingAut₃ Om F) : PicTorsionPushLinear hd l s.inv * PicTorsionPushLinear hd l s = 1 := by
  rw [← picTorsionPushLinear_comp hd l s.inv s PadicSections.V.CPDesc_id (fun z => (s.σ.symm_apply_apply z).symm)]
  exact picTorsionPushLinear_id hd l _ (fun z => rfl)

theorem picTorsionPushLinear_comp_inv (s : ConstantPreservingAut₃ Om F) : PicTorsionPushLinear hd l s * PicTorsionPushLinear hd l s.inv = 1 := by
  rw [← picTorsionPushLinear_comp hd l s s.inv PadicSections.V.CPDesc_id (fun z => (s.σ.apply_symm_apply z).symm)]
  exact picTorsionPushLinear_id hd l _ (fun z => rfl)

theorem kAutPower_inv_apply_eq_symm (s : ConstantPreservingAut₃ Om F) (m : ℕ) (z : F) :
    (KAutPower s.inv m).σ z = (KAutPower s m).σ.symm z := by
  apply (KAutPower s m).σ.injective
  rw [RingEquiv.apply_symm_apply, kAutPower_apply, kAutPower_apply]
  have : Function.LeftInverse (⇑s.σ) (⇑s.inv.σ) := fun w => s.σ.apply_symm_apply w
  exact this.iterate m z

theorem picTorsionPushLinear_pow (s : ConstantPreservingAut₃ Om F) (m : ℕ) :
    PicTorsionPushLinear hd l (KAutPower s m) = PicTorsionPushLinear hd l s ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact picTorsionPushLinear_id hd l _ (fun z => rfl)
  | succ m ih =>
    rw [pow_succ', ← ih]
    exact picTorsionPushLinear_comp hd l s (KAutPower s m) (KAutPower s (m + 1)) (fun z => rfl)

def TraceFormulaAtModulus (Om F : Type) [Field Om] [Field F] [Algebra Om F] (hd : PlaceDegreeAutInvariant.{0})
    (τ : ConstantPreservingAut₃ Om F) (Q' n : ℕ) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module (ZMod n) M] (e : M ≃+ Pic0Tors Om F n)
    (T : M →ₗ[ZMod n] M),
    (∀ x : M, T (e.symm (Pic0Tors.push hd τ n (e x))) = Q' • x) →
    {V : HPlace Om F | HPlace.push τ V = V}.Finite ∧
      ((Nat.card {V : HPlace Om F // HPlace.push τ V = V} : ℕ) : ZMod n) =
        1 + (Q' : ZMod n) - LinearMap.trace (ZMod n) M T

theorem traceFormula_mod_prime_single_frobenius (htf : FrobeniusTraceFormula.TraceFormulaModPrimePower) [IsAlgClosed Om] (hF : B.IsFunField Om F) (Q' : ℕ)
    (τ : ConstantPreservingAut₃ Om F) (hQ' : ∃ d : ℕ, 1 ≤ d ∧ Q' = ringChar Om ^ d)
    (hτQ : ∀ a : Om, τ.σ (algebraMap Om F a) = algebraMap Om F a ^ Q')
    (horb : ∀ x : F, {y | ∃ m : ℕ, (⇑τ.σ)^[m] x = y}.Finite) (hl : l.Prime) (hl0 : (l : Om) ≠ 0) :
    {V : HPlace Om F | HPlace.push τ V = V}.Finite ∧
      ((Nat.card {V : HPlace Om F // HPlace.push τ V = V} : ℕ) : ZMod l) =
        1 + (Q' : ZMod l) - LinearMap.trace (ZMod l) _ ((Q' : ZMod l) • PicTorsionPushLinear hd l τ.inv) := by
  have h := htf Om F inferInstance hF hd Q' τ hQ' hτQ horb l 1 hl le_rfl hl0
  have h1 : TraceFormulaAtModulus Om F hd τ Q' (l ^ 1) := h
  have h2 : TraceFormulaAtModulus Om F hd τ Q' l := (pow_one l) ▸ h1
  apply h2 (Pic0Tors Om F l) (AddEquiv.refl _) ((Q' : ZMod l) • PicTorsionPushLinear hd l τ.inv)
  intro x
  change ((Q' : ZMod l) • PicTorsionPushLinear hd l τ.inv) (Pic0Tors.push hd τ l x) = Q' • x
  rw [LinearMap.smul_apply, ← picTorsionPushLinear_apply hd l τ, ← Module.End.mul_apply, picTorsionPushLinear_inv_comp,
    Module.End.one_apply, Nat.cast_smul_eq_nsmul]

end Lin

end PicTorsionGaloisRepresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace PicTorsionGaloisRepresentation

open PadicSections.B KummerReductionSourceData LFunctionModPrime PicZeroTorsionModule ConstantCompositumField GeometricGaloisGroup ConstantPreservingAutPower

attribute [local instance] PicZeroTorsionZModModule

variable {kk K L1 : Type} [Field kk] [Field K] [Algebra kk K] [Field L1]
  [Algebra (AlgebraicClosure kk) L1] (hd : PlaceDegreeAutInvariant.{0}) (l : ℕ) [NeZero l]

def PicTorsionGaloisAction (ι : K →+* L1) :
    (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) →* Module.End (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) where
  toFun σ := PicTorsionPushLinear hd l (GaloisToKAut ι σ)
  map_one' := picTorsionPushLinear_id hd l _ (fun z => rfl)
  map_mul' σ τ := picTorsionPushLinear_comp hd l _ _ _ (fun z => rfl)

theorem picTorsionGaloisAction_apply (ι : K →+* L1) (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    PicTorsionGaloisAction hd l ι σ = PicTorsionPushLinear hd l (GaloisToKAut ι σ) := rfl

theorem picTorsionGaloisRepresentation_comm (ι : K →+* L1) (y : L1) (b : K) (hb : b ≠ 0) (d : ℕ) (hd1 : 1 ≤ d)
    (hy : y ^ d = ι b) (hF : B.IsFunField (AlgebraicClosure kk) L1)
    (hgen : Algebra.adjoin (AlgebraicClosure kk) (Set.range ι ∪ {y}) = ⊤)
    (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (hs : ∀ x, s.σ (ι x) = ι x)
    (e : ℕ) (he : ∀ a : AlgebraicClosure kk, s.σ (algebraMap _ L1 a) = algebraMap _ L1 a ^ e)
    (hde : ∀ a : AlgebraicClosure kk, a ^ d = 1 → a ^ e = a)
    (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    PicTorsionPushLinear hd l s.inv * PicTorsionGaloisAction hd l ι σ = PicTorsionGaloisAction hd l ι σ * PicTorsionPushLinear hd l s.inv := by
  rw [picTorsionGaloisAction_apply,
    ← picTorsionPushLinear_comp hd l s.inv (GaloisToKAut ι σ) (PadicSections.V.CPDesc_comp s.inv (GaloisToKAut ι σ)) (fun z => rfl),
    ← picTorsionPushLinear_comp hd l (GaloisToKAut ι σ) s.inv (PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) s.inv) (fun z => rfl)]
  congr 1
  apply PadicSections.V.functionFieldAut_ext₂
  ext z
  change s.σ.symm (σ z) = σ (s.σ.symm z)
  apply s.σ.injective
  rw [RingEquiv.apply_symm_apply]
  have := commute_apply_of_geoL ι y b hb d hd1 hy hF hgen s hs e he hde (GaloisToKAut ι σ) (galoisToKAut_geo ι σ)
    (s.σ.symm z)
  change _ = s.σ ((GaloisToKAut ι σ).σ (s.σ.symm z))
  rw [this, RingEquiv.apply_symm_apply]
  rfl

theorem picTorsionGaloisRepresentation_tau_inv (ι : K →+* L1) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1) (m : ℕ)
    (σ : L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) :
    PicTorsionPushLinear hd l (PadicSections.V.CPDesc_comp (GaloisToKAut ι σ) (KAutPower s m)).inv =
      PicTorsionPushLinear hd l s.inv ^ m * PicTorsionGaloisAction hd l ι σ⁻¹ := by
  rw [← picTorsionPushLinear_pow, picTorsionGaloisAction_apply]
  apply picTorsionPushLinear_comp
  intro z
  rw [kAutPower_inv_apply_eq_symm]
  rfl

theorem PhJ_eq_smul_picTorsionPushLinear {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData kk p) {Q : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (y : L1) (s : ConstantPreservingAut₃ (AlgebraicClosure kk) L1)
    (x : Pic0Tors (AlgebraicClosure kk) L1 l) :
    PhJ hd om io y s x = (((Q : ZMod l) * ioT io (om.om (chL y s))) • PicTorsionPushLinear hd l s.inv) x := by
  unfold PhJ
  rw [LinearMap.smul_apply, picTorsionPushLinear_apply, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]

def PicTorsionCharacterPart (ι : K →+* L1) (ch : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) →* (ZMod l)ˣ) :
    Submodule (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) where
  carrier := {x | ∀ σ, PicTorsionGaloisAction (kk := kk) hd l ι σ x = (ch σ : ZMod l) • x}
  add_mem' := fun {a b} ha hb σ => by rw [map_add, ha σ, hb σ, smul_add]
  zero_mem' := fun σ => by rw [map_zero, smul_zero]
  smul_mem' := fun c x hx σ => by rw [map_smul, hx σ, smul_comm]

theorem picTorsionCharacterPart_eq {p : ℕ} [Fact p.Prime] (om : TeichmullerMapData kk p) {Q : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ι : K →+* L1)
    (hι : ∀ a : kk, ι (algebraMap kk K a) = algebraMap _ L1 (algebraMap kk (AlgebraicClosure kk) a))
    (y : L1) (ch : (L1 ≃ₐ[ConstantFieldCompositum (kk := kk) ι] L1) →* (ZMod l)ˣ)
    (hch : ∀ σ, (ch σ : ZMod l) = ioT io (om.om (chL y (GaloisToKAut ι σ)))) :
    (PicTorsionCharacterPart hd l ι ch : Set (Pic0Tors (AlgebraicClosure kk) L1 l)) = Jch hd om io ι y := by
  ext x
  constructor
  · intro hx g hg
    have h1 := hx (GeometricAutToGalois ι hι g hg)
    rw [picTorsionGaloisAction_apply, galoisToKAut_ofGeo, hch, galoisToKAut_ofGeo, picTorsionPushLinear_apply] at h1
    rw [h1, ← Nat.cast_smul_eq_nsmul (ZMod l), ZMod.natCast_zmod_val]
  · intro hx σ
    have h1 := hx (GaloisToKAut ι σ) (galoisToKAut_geo ι σ)
    rw [picTorsionGaloisAction_apply, picTorsionPushLinear_apply, h1, hch, ← Nat.cast_smul_eq_nsmul (ZMod l),
      ZMod.natCast_zmod_val]

end PicTorsionGaloisRepresentation
end G
end PadicSections

namespace PadicSections
namespace G
namespace PicTorsionGaloisRepresentation

open PadicSections.B PicZeroTorsionModule

attribute [local instance] PicZeroTorsionZModModule

theorem finite_and_finrank_pic0Tors_eq_two_mul_genus (kk : Type) [Field kk] [Finite kk] {L1 : Type} [Field L1]
    [Algebra (AlgebraicClosure kk) L1] (hF : B.IsFunField (AlgebraicClosure kk) L1) (l : ℕ)
    [hl' : Fact l.Prime] [NeZero l] (hl0 : (l : AlgebraicClosure kk) ≠ 0) (g : ℕ)
    (hg : B.IsGenus (AlgebraicClosure kk) L1 g) :
    Module.Finite (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) ∧
      Module.finrank (ZMod l) (Pic0Tors (AlgebraicClosure kk) L1 l) = 2 * g := by
  have hl := hl'.out
  obtain ⟨hfin, hcard⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure (AlgebraicClosure kk) L1 (KummerGaloisCharacter.isAlgebraicOverFiniteField_closure_of_finite kk) hF g hg l
    hl.one_lt.le hl0
  refine ⟨Module.Finite.of_finite, ?_⟩
  haveI := Fintype.ofFinite (Pic0Tors (AlgebraicClosure kk) L1 l)
  have h1 := Module.card_eq_pow_finrank (K := ZMod l) (V := Pic0Tors (AlgebraicClosure kk) L1 l)
  rw [ZMod.card, ← Nat.card_eq_fintype_card, hcard] at h1
  exact (Nat.pow_right_injective hl.two_le h1).symm

end PicTorsionGaloisRepresentation
end G
end PadicSections
