import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.Defs
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.PolynomialReduction
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.CoefficientsFromValues
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.IntegralNorm
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.BasisLift
import Gln.AnabelianGeometry.Foundations.Curves.NormPolynomial.Determinant

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial IntermediateField

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

section R
variable (G : GoodRed E O F Fb) (t : F)

def IntegralAdjoinSubring : Subring (IntermediateField.adjoin E ({t} : Set F)) :=
  G.A.toSubring.comap (algebraMap (IntermediateField.adjoin E ({t} : Set F)) F)

def IntegralAdjoinConstHom : O →+* IntegralAdjoinSubring G t :=
  ((algebraMap E (IntermediateField.adjoin E ({t} : Set F))).comp O.subtype).codRestrict
    (IntegralAdjoinSubring G t) fun c => (G.int_iff c).2 c.2

variable {G t}

def IntegralAdjoinEval (ht : t ∈ G.A) : O[X] →+* IntegralAdjoinSubring G t :=
  Polynomial.eval₂RingHom (IntegralAdjoinConstHom G t) ⟨⟨t, mem_adjoin_simple_self E t⟩, ht⟩

theorem coe_integralAdjoinEval (ht : t ∈ G.A) (p : O[X]) :
    (((IntegralAdjoinEval ht p : IntegralAdjoinSubring G t) : IntermediateField.adjoin E ({t} : Set F)) : F) =
      p.eval₂ ((algebraMap E F).comp O.subtype) t := by
  have h := Polynomial.hom_eval₂ p (IntegralAdjoinConstHom G t)
    ((algebraMap (IntermediateField.adjoin E ({t} : Set F)) F).comp (IntegralAdjoinSubring G t).subtype)
    ⟨⟨t, mem_adjoin_simple_self E t⟩, ht⟩
  have hc : ((algebraMap (IntermediateField.adjoin E ({t} : Set F)) F).comp
      (IntegralAdjoinSubring G t).subtype).comp (IntegralAdjoinConstHom G t) = (algebraMap E F).comp O.subtype := by
    ext c; rfl
  rw [hc] at h
  exact h

def IntegralAdjoinReduction (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) :
    IntegralAdjoinSubring G t →+*
      IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb) where
  toFun y := ⟨G.res ⟨((y : IntermediateField.adjoin E ({t} : Set F)) : F), y.2⟩, by
    have := red_mem_adjoin_red G ht htr _ (y : IntermediateField.adjoin E ({t} : Set F)).2 y.2
    rwa [Defs_red_mem G (show ((y : IntermediateField.adjoin E ({t} : Set F)) : F) ∈ G.A from y.2)] at this⟩
  map_one' := Subtype.ext (map_one G.res)
  map_mul' a b := Subtype.ext (map_mul G.res ⟨_, a.2⟩ ⟨_, b.2⟩)
  map_zero' := Subtype.ext (map_zero G.res)
  map_add' a b := Subtype.ext (map_add G.res ⟨_, a.2⟩ ⟨_, b.2⟩)

theorem coe_integralAdjoinReduction (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) (y : IntegralAdjoinSubring G t) :
    ((IntegralAdjoinReduction ht htr y : _) : Fb) =
      G.red ((y : IntermediateField.adjoin E ({t} : Set F)) : F) :=
  (Defs_red_mem G (show ((y : IntermediateField.adjoin E ({t} : Set F)) : F) ∈ G.A from y.2)).symm

theorem integralAdjoinReduction_ev (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) (p : O[X]) :
    ((IntegralAdjoinReduction ht htr (IntegralAdjoinEval ht p) : _) : Fb) =
      (p.map (IsLocalRing.residue O)).eval₂ (algebraMap (IsLocalRing.ResidueField O) Fb) (G.red t) := by
  rw [coe_integralAdjoinReduction, coe_integralAdjoinEval, ← coe_eval_goodRedConstHom G p ⟨t, ht⟩,
    Defs_red_mem G (Subtype.property _), Subtype.coe_eta, res_eval_goodRedConstHom,
    ← Defs_red_mem G ht]

end R


theorem coe_aeval_adjoinSimple_gen {t : F} (p : E[X]) :
    ((aeval (AdjoinSimple.gen E t) p : IntermediateField.adjoin E ({t} : Set F)) : F) = aeval t p := by
  rw [← IntermediateField.coe_val, ← Polynomial.aeval_algHom_apply]
  rfl

open MvPolynomial in
theorem exists_integral_norm_polynomial : NormPolynomialReduction := by
  intro E _ O F _ _ Fb _ _ hc G t ht htr hfin hfinb hrk s ph hphA hphI
  classical
  have : Infinite E := by have := hc.1; infer_instance
  set K := IntermediateField.adjoin E ({t} : Set F) with hK
  set Kb := IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb) with hKb
  obtain ⟨n, bw, bb, hB⟩ := exists_lifted_basis_of_reduction G ht htr hfin hfinb hrk
  have htE := transcendental_of_transcendental_red G hc.1 ht htr
  let R := IntegralAdjoinSubring G t
  let M : Fin (s + 1) → Matrix (Fin n) (Fin n) R := fun r i j =>
    ⟨Algebra.leftMulMatrix bw (ph r) i j, show _ ∈ IntegralAdjoinSubring G t from (hB _ (hphA r) i j).1⟩
  let Φ := AffinePencilDet M
  have hval : ∀ x : Fin s → K, eval x (Φ.map R.subtype) =
      Algebra.norm K (ph 0 + ∑ r, algebraMap K F (x r) * ph r.succ) := by
    intro x; rw [eval_map_affinePencilDet, norm_affine_eq_det_leftMulMatrix bw]; rfl
  have hV : ∀ c : Fin s → E, eval (fun r => algebraMap E K (c r)) (Φ.map R.subtype) ∈
      LinearMap.range (aeval (R := E) (AdjoinSimple.gen E t)).toLinearMap := by
    intro c
    rw [hval]
    have hint : IsIntegral (Algebra.adjoin E ({t} : Set F))
        (ph 0 + ∑ r, algebraMap K F (algebraMap E K (c r)) * ph r.succ) := by
      refine (hphI 0).add (IsIntegral.sum _ fun r _ => IsIntegral.mul ?_ (hphI r.succ))
      have : algebraMap K F (algebraMap E K (c r)) =
          algebraMap (Algebra.adjoin E ({t} : Set F)) F (algebraMap E _ (c r)) := rfl
      rw [this]
      exact isIntegral_algebraMap
    obtain ⟨p, hp⟩ := exists_norm_eq_aeval_of_isIntegral htE _ hint
    refine ⟨p, Subtype.ext ?_⟩
    show ((aeval (AdjoinSimple.gen E t) p : K) : F) = _
    rw [coe_aeval_adjoinSimple_gen]; exact hp.symm
  have hcoef : ∀ μ, ∃ P : O[X], IntegralAdjoinEval ht P = Φ.coeff μ := by
    intro μ
    have h1 := coeff_mem_of_forall_eval_mem _ (Φ.map R.subtype) hV μ
    rw [CompatibilityTheory.MvPolynomial.coeff_map] at h1
    obtain ⟨p, hp⟩ := h1
    have hpF : aeval t p = (((Φ.coeff μ : R) : K) : F) := by
      rw [← coe_aeval_adjoinSimple_gen]; exact congrArg Subtype.val hp
    have hO := coeff_mem_of_aeval_mem G ht htr p (hpF ▸ (Φ.coeff μ).2)
    obtain ⟨P, hP⟩ := (Polynomial.lifts_iff_coeff_lifts (f := O.subtype) p).2
      (fun n => ⟨⟨_, hO n⟩, rfl⟩)
    have hP' : P.map O.subtype = p := by simpa using hP
    refine ⟨P, Subtype.ext (Subtype.ext ?_)⟩
    rw [coe_integralAdjoinEval, ← Polynomial.eval₂_map, hP', ← Polynomial.aeval_def, hpF]
  choose P hP using hcoef
  let Ψ : MvPolynomial (Fin s) O[X] := ∑ μ ∈ Φ.support, monomial μ (P μ)
  have hΨ : Ψ.map (IntegralAdjoinEval ht) = Φ := by
    ext μ
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ Φ.support
    · rw [Finset.sum_eq_single μ (fun b _ hb => by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hb])
        (fun h => absurd hμ h), CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl, hP]
    · rw [Finset.sum_eq_zero (fun b hb => by
        rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg (fun h => hμ (by rw [← h]; exact hb))]), map_zero,
        CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hμ]
  let Th : Polynomial (MvPolynomial (Fin s) O) :=
    eval₂ (Polynomial.mapRingHom (C : O →+* MvPolynomial (Fin s) O)) (fun r => Polynomial.C (X r)) Ψ
  refine ⟨Th, fun c => ?_, fun cb => ?_⟩
  · have hext : (Polynomial.eval₂RingHom ((algebraMap E F).comp O.subtype) t).comp
        ((Polynomial.mapRingHom (MvPolynomial.eval c)).comp
          (eval₂Hom (Polynomial.mapRingHom (C : O →+* MvPolynomial (Fin s) O))
            (fun r => Polynomial.C (X r)))) =
        (algebraMap K F).comp ((MvPolynomial.eval (fun r => algebraMap E K (c r))).comp
          (MvPolynomial.map (R.subtype.comp (IntegralAdjoinEval ht)))) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        have hid : (MvPolynomial.eval c).comp (C : O →+* MvPolynomial (Fin s) O) = RingHom.id O := by
          ext a; simp
        simp only [RingHom.comp_apply, eval₂Hom_C, MvPolynomial.map_C, MvPolynomial.eval_C,
          Polynomial.coe_mapRingHom, Polynomial.map_map, hid, Polynomial.map_id,
          Polynomial.coe_eval₂RingHom]
        exact (coe_integralAdjoinEval ht p).symm
      · intro r
        simp only [RingHom.comp_apply, eval₂Hom_X', MvPolynomial.map_X, MvPolynomial.eval_X,
          Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C]
        rfl
    have h := RingHom.congr_fun hext Ψ
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom,
      coe_eval₂Hom] at h
    refine h.trans ?_
    rw [← MvPolynomial.map_map, hΨ, hval]
    congr 2
  · have hext2 : (Polynomial.eval₂RingHom (algebraMap (IsLocalRing.ResidueField O) Fb) (G.red t)).comp
        ((Polynomial.mapRingHom (MvPolynomial.eval cb)).comp
          ((Polynomial.mapRingHom (MvPolynomial.map (IsLocalRing.residue O))).comp
            (eval₂Hom (Polynomial.mapRingHom (C : O →+* MvPolynomial (Fin s) O))
              (fun r => Polynomial.C (X r))))) =
        (algebraMap Kb Fb).comp ((MvPolynomial.eval
          (fun r => algebraMap (IsLocalRing.ResidueField O) Kb (cb r))).comp
          (MvPolynomial.map ((IntegralAdjoinReduction ht htr).comp (IntegralAdjoinEval ht)))) := by
      apply MvPolynomial.ringHom_ext
      · intro p
        have hid : (MvPolynomial.eval cb).comp ((MvPolynomial.map (IsLocalRing.residue O)).comp
            (C : O →+* MvPolynomial (Fin s) O)) = IsLocalRing.residue O := by
          ext a; simp
        simp only [RingHom.comp_apply, eval₂Hom_C, Polynomial.coe_mapRingHom, Polynomial.map_map,
          Polynomial.coe_eval₂RingHom, MvPolynomial.map_C, MvPolynomial.eval_C]
        rw [hid]
        exact (integralAdjoinReduction_ev ht htr p).symm
      · intro r
        simp only [RingHom.comp_apply, eval₂Hom_X', MvPolynomial.map_X, MvPolynomial.eval_X,
          Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C]
        rfl
    have h := RingHom.congr_fun hext2 Ψ
    simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom,
      coe_eval₂Hom] at h
    refine h.trans ?_
    rw [← MvPolynomial.map_map, hΨ, eval_map_affinePencilDet]
    have hrho : ∀ r i j, IntegralAdjoinReduction ht htr (M r i j) =
        Algebra.leftMulMatrix bb (G.red (ph r)) i j := fun r i j =>
      Subtype.ext (by rw [coe_integralAdjoinReduction]; exact (hB _ (hphA r) i j).2)
    simp only [hrho]
    have key := norm_affine_eq_det_leftMulMatrix bb (fun r => G.red (ph r))
      (fun r => algebraMap (IsLocalRing.ResidueField O) Kb (cb r))
    have hfam : AffineFunctionFamily (fun r => G.red (ph r)) cb = G.red (ph 0) + ∑ r : Fin s,
        algebraMap Kb Fb (algebraMap (IsLocalRing.ResidueField O) Kb (cb r)) * G.red (ph r.succ) := by
      unfold AffineFunctionFamily
      simp only [← IsScalarTower.algebraMap_apply]
    rw [hfam, key]
    rfl

end G
end PadicSections
