import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.TestVectorFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem uni_one {R : Type} [CommRing R] : Uni (1 : GL (Fin m) R) := fun a b _ => by simp [Matrix.one_apply]

theorem uni_of (hb : AdeleComponentProperties k) (Y : G k m) (h1 : glInfiniteComponent Y = 1) (h2 : ∀ v, Uni (gv v Y)) : Uni Y := fun a b hab => by
  refine hb.ext _ _ ?_ fun v => ?_
  · have : pinf (Y.val a b) = (glInfiniteComponent Y).val a b := rfl
    rw [this, h1]
    split_ifs with e <;> simp [Matrix.one_apply, e]
  · have : pv v (Y.val a b) = (gv v Y).val a b := rfl
    rw [this, h2 v a b hab]
    split_ifs <;> simp

theorem localPart_det (v : Pl k) (g : G k m) : pv v (GeneralLinearGroup.det g).val = ((gv v g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem infinitePart_det₃ (g : G k m) : pinf (GeneralLinearGroup.det g).val = ((glInfiniteComponent g).val).det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem norm_det_integralGL₂ (hb : AdeleComponentProperties k) (v : Pl k) (κ : GL (Fin m) (v.adicCompletion k)) (h : κ ∈ KO v m) : ‖κ.val.det‖ = 1 := by
  obtain ⟨κ₀, rfl⟩ := h
  rw [← Matrix.GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
  set u := GeneralLinearGroup.det κ₀
  have h1 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 u.val.2
  have h2 : ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 (u⁻¹).val.2
  have h3 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ *
      ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  show ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ = 1
  nlinarith [norm_nonneg ((u : v.adicCompletionIntegers k) : v.adicCompletion k),
    norm_nonneg ((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)]

theorem logNormDet_eq_zero_of_integral (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (x : G k m) (h1 : glInfiniteComponent x = 1) (h2 : ∀ v, gv v x ∈ KO v m) : lnd x = 0 := by
  unfold lnd
  rw [hl.fin _ ∅ (by rw [infinitePart_det₃, h1]; simp) (fun v _ => by rw [localPart_det]; exact norm_det_integralGL₂ hb v _ (h2 v))]
  simp

theorem near_K (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (S : Finset (Pl k)) (x : G k m) (h1 : glInfiniteComponent x = 1) (h2 : ∀ v, gv v x ∈ KO v m)
    (h3 : ∀ v ∈ S, gv v x = 1) : Near (S : Set (Pl k))ᶜ 0 1 x := by
  refine ⟨by rw [h1]; simp, fun v hv => h3 v (by simpa using hv), fun v => ⟨h2 v, fun a b => ?_⟩⟩
  rw [Units.val_one, map_one, norm_one, Matrix.sub_apply, sub_eq_add_neg]
  refine ((hb.nrm v _).2.2 _).2.trans (max_le (((hc.ko v _).1 (h2 v)) a b).1 ?_)
  rw [norm_neg, Matrix.one_apply]
  split_ifs <;> simp

theorem mv {α : Type} (hm : MatApi (Ad k) m) (F : G k m → α) (hF : IsInvariantUnipotentTrivialColumns 0 F) (t : Fin m → (Ad k)ˣ) (u h : G k m) (hu : Uni u) :
    F (dg t * (u * h)) = F (dg t * h) := by
  have : dg t * (u * h) = (dg t * u * (dg t)⁻¹) * (dg t * h) := by group
  rw [this]
  exact hF _ _ ((hm.z0 _).2.1.1 (GeneralLinearForms.Proofs₂.MirabolicFactorization.conj_uni t u hu))

end GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting
