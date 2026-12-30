import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FourierWhittakerDifference
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SupercuspidalType.GlobalCuspidality
import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.Twists.TwistedForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ConverseCuspidality
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.Proofs₂.MirabolicExpansionPart1 (blk_apply uni_add uni_qs map_uni cont_uni)

variable {k : Type} [Field k] [NumberField k] {m i : ℕ}

open GeneralLinearForms.Proofs₂.LocalUnipotentCuspidality (finEmbed_blockUnipotent)

theorem main : St_base → SimpleTypeUnipotentRadicalConj → GeneralLinearForms.ArchimedeanConverse.CuspidalOfLocalType := by
  intro hb h5 k _ _ _ m v δ ϖ D hL hU hc hQ hE
  refine ⟨hQ, fun i h0 hi g => ?_⟩
  obtain ⟨x, hJ, hχ⟩ := h5 k m v δ ϖ hL hU (gv v g) i h0 hi
  have hcm : g * finitePlaceEmbedding v ((gv v g)⁻¹ * uni x * gv v g) = uni (fun p => ev v (x p)) * g := by
    rw [← finEmbed_blockUnipotent]
    have C := hb.cmp k m
    apply C.ext
    · rw [map_mul glInfiniteComponent, map_mul glInfiniteComponent, (C.jF v _).1, (C.jF v _).1, mul_one, one_mul]
    · intro w
      rw [map_mul (gv w), map_mul (gv w)]
      by_cases hw : w = v
      · subst hw
        rw [(C.jF _ _).2.1, (C.jF _ _).2.1]
        group
      · rw [(C.jF v _).2.2 w hw, (C.jF v _).2.2 w hw, mul_one, one_mul]
  let F : (Blk m i → Ad k) → ℂ := fun y => D (uni y * g)
  have hFc : Continuous F := hc.comp (cont_uni.mul continuous_const)
  have hFp : Per F := by
    intro ξ y
    show D (uni (ra ξ + y) * g) = D (uni y * g)
    have e : (uni (ra ξ) : G k m) = rat (uni ξ) := (map_uni _ ξ).symm
    rw [uni_add, mul_assoc, e]
    exact hQ _ _ (uni_qs hi.le ξ)
  have hs := (hb.avg k (Blk m i)).shift F (fun p => ev v (x p)) hFc hFp
  have he : (fun y => F (y + fun p => ev v (x p))) =
      fun y => chi v δ ϖ 1 ((gv v g)⁻¹ * uni x * gv v g) * F y := by
    funext y
    show D (uni (y + _) * g) = _
    rw [uni_add, mul_assoc, ← hcm, ← mul_assoc]
    refine hE 1 _ _ hJ ?_
    have hd : (uni x : GL (Fin m) (v.adicCompletion k)).val.det = 1 := by
      have := GeneralLinearForms.Proofs₂.IwahoriTwistedForm.det_uni (n := m) x
      simpa using congrArg Units.val this
    rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, hd, mul_one, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  have hm : ∀ c : ℂ, avg (fun y => c * F y) = c * avg F := fun c => by
    simp only [avg]; exact integral_const_mul _ _
  rw [he, hm] at hs
  have h1 : (chi v δ ϖ 1 ((gv v g)⁻¹ * uni x * gv v g) - 1) * avg F = 0 := by
    rw [sub_mul, hs, one_mul, sub_self]
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hχ)

end GeneralLinearForms.Proofs₂.ConverseCuspidality
