import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TwoPlaceValues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.ActionOnDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.DivisorFromOrders
import Gln.AnabelianGeometry.Foundations.Curves.RigidGeometry.ResidueDiscs.Equivariance

noncomputable section

namespace PadicSections
namespace G
namespace TwoPlaceCocycleData

open B V FrobeniusTraceConstantExtension
set_option linter.unusedSectionVars false

variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [IsAlgClosed Om]
  [Algebra K Om] [Field F] [Algebra Om F] [Algebra K F]

structure Ctx (n : ℕ) (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F) (eta xP : HPlace Om F)
    (cP : HPlace k K → HPlace Om F) (ev : F → Om) (P0 P1 : HPlace k K) (g : F) (E : HDiv Om F)
    (Tl : Pic0Tors k K n → DegreeZeroDivisors k K) (tl : Pic0Tors k K n → K)
    (T : (Om ≃ₐ[K] Om) → Pic0Tors k K n) (v : (Om ≃ₐ[K] Om) → F) : Prop where
  hF : IsFunField Om F
  inj : Function.Injective cP
  fc : ∀ σ P, HPlace.push (act σ) (cP P) = cP P
  fe : ∀ σ, HPlace.push (act σ) eta = eta
  fx : ∀ σ, HPlace.push (act σ) xP = xP
  ex : eta ≠ xP
  ec : ∀ P, eta ≠ cP P ∧ xP ≠ cP P
  dc : ∀ (f : K) (D : HDiv k K), f ≠ 0 → IsDivOf k K f D →
    IsDivOf Om F (algebraMap K F f) (conDiv cP D)
  cm : ∀ σ τ (z : F), (act (σ * τ)).σ z = (act σ).σ ((act τ).σ z)
  ed : TorsionEvaluationData n act eta xP cP ev P0 P1 g E Tl tl
  hT : ∀ σ τ, T (σ * τ) = T σ + T τ
  hv : ∀ σ, v σ ≠ 0 ∧ IsDivOf Om F (v σ) (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K))

namespace Ctx

variable {n : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {ev : F → Om} {P0 P1 : HPlace k K} {g : F} {E : HDiv Om F}
  {Tl : Pic0Tors k K n → DegreeZeroDivisors k K} {tl : Pic0Tors k K n → K}
  {T : (Om ≃ₐ[K] Om) → Pic0Tors k K n} {v : (Om ≃ₐ[K] Om) → F}
  (C : Ctx n act eta xP cP ev P0 P1 g E Tl tl T v)
include C

theorem eP (P : HPlace k K) : eta ≠ cP P := (C.ec P).1

theorem unit_of {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D) (h1 : D eta = 0)
    (h2 : D (cP P0) = 0) : UnitAt2 eta (cP P0) f :=
  ⟨TwoPlaceUnits.val_one C.hF hf eta h1, TwoPlaceUnits.val_one C.hF hf (cP P0) h2⟩

theorem ev_const {c : Om} (hc : c ≠ 0) : ev (algebraMap Om F c) = 1 :=
  TwoPlaceUnits.ev_const eta (cP P0) ev C.ed.2.1 hc

theorem ev_eq {f f' : F} {D : HDiv Om F} (hf0 : f ≠ 0) (hf'0 : f' ≠ 0) (hf : IsDivOf Om F f D)
    (hf' : IsDivOf Om F f' D) (hu : UnitAt2 eta (cP P0) f) : ev f' = ev f := by
  have hq : IsDivOf Om F (f' * f⁻¹) 0 := by
    have := PadicSections.K.HyperellipticPrincipalDivisors.div_mul hf' (PadicSections.K.HyperellipticPrincipalDivisors.div_inv hf)
    rwa [add_neg_cancel] at this
  obtain ⟨c, hc⟩ := TwoPlaceUnits.const C.hF hq
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact mul_ne_zero hf'0 (inv_ne_zero hf0) hc.symm
  have e : f' = algebraMap Om F c * f := by rw [hc, inv_mul_cancel_right₀ hf0]
  rw [e, C.ed.2.2.1 _ _ (TwoPlaceUnits.unit_const eta (cP P0) hc0) hu, C.ev_const hc0, one_mul]

theorem unit_mul {f f' : F} (hf : UnitAt2 eta (cP P0) f) (hf' : UnitAt2 eta (cP P0) f') :
    UnitAt2 eta (cP P0) (f * f') :=
  ⟨by rw [map_mul, hf.1, hf'.1, one_mul], by rw [map_mul, hf.2, hf'.2, one_mul]⟩

theorem unit_pow {f : F} (hf : UnitAt2 eta (cP P0) f) (m : ℕ) : UnitAt2 eta (cP P0) (f ^ m) :=
  ⟨by rw [map_pow, hf.1, one_pow], by rw [map_pow, hf.2, one_pow]⟩

theorem ev_pow {f : F} (hf : UnitAt2 eta (cP P0) f) (m : ℕ) : ev (f ^ m) = ev f ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap Om F), C.ev_const one_ne_zero]
  | succ m ih => rw [pow_succ, C.ed.2.2.1 _ _ (C.unit_pow hf m) hf, ih, pow_succ]

end Ctx

namespace Ctx

variable {n : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {ev : F → Om} {P0 P1 : HPlace k K} {g : F} {E : HDiv Om F}
  {Tl : Pic0Tors k K n → DegreeZeroDivisors k K} {tl : Pic0Tors k K n → K}
  {T : (Om ≃ₐ[K] Om) → Pic0Tors k K n} {v : (Om ≃ₐ[K] Om) → F}
  (C : Ctx n act eta xP cP ev P0 P1 g E Tl tl T v)
include C

theorem unit_act {f : F} (hf : UnitAt2 eta (cP P0) f) (σ : Om ≃ₐ[K] Om) :
    UnitAt2 eta (cP P0) ((act σ).σ f) := by
  constructor
  · have h := (HPlace.push_eq_iff (act σ) eta ((act σ).σ f) 1).2 (by
      rw [RingEquiv.symm_apply_apply, map_one, hf.1, map_one])
    rwa [C.fe σ, map_one] at h
  · have h := (HPlace.push_eq_iff (act σ) (cP P0) ((act σ).σ f) 1).2 (by
      rw [RingEquiv.symm_apply_apply, map_one, hf.2, map_one])
    rwa [C.fc σ, map_one] at h

theorem E_eta : E eta = 0 := C.ed.2.2.2.2.2.2.2.1
theorem E_P0 : E (cP P0) = 0 := C.ed.2.2.2.2.2.2.2.2.1
theorem lift_map_zero : Tl 0 = 0 := C.ed.2.2.2.2.2.2.2.2.2.2.1

theorem con_eta (D : HDiv k K) : conDiv cP D eta = 0 :=
  AutActionConstantPlaces.con_off cP D fun P => C.eP P

theorem vunit (σ : Om ≃ₐ[K] Om) : UnitAt2 eta (cP P0) (v σ) := by
  refine C.unit_of (C.hv σ).2 ?_ ?_
  · rw [Finsupp.sub_apply, Finsupp.sub_apply, AutActionConstantPlaces.push_at _ _ (C.fe σ), C.E_eta,
      C.con_eta]
    simp
  · rw [Finsupp.sub_apply, Finsupp.sub_apply, AutActionConstantPlaces.push_at _ _ (C.fc σ P0), C.E_P0,
      AutActionConstantPlaces.con_at cP C.inj, (C.ed.2.2.2.2.2.2.2.2.2.1 (T σ)).2.1]
    simp

theorem ev_v_mul_of_eq_zero (σ η : Om ≃ₐ[K] Om) (hη : T η = 0) :
    ev (v (σ * η)) = ev (v σ) * σ (ev (v η)) := by
  have hA : IsDivOf Om F (v σ * (act σ).σ (v η))
      (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K) +
        HDiv.push (act σ) (HDiv.push (act η) E - E - conDiv cP (Tl (T η) : HDiv k K))) :=
    PadicSections.K.HyperellipticPrincipalDivisors.div_mul (C.hv σ).2 (PadicSections.K.isDivOf_push₅ (act σ) (C.hv η).2)
  have hD : HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K) +
        HDiv.push (act σ) (HDiv.push (act η) E - E - conDiv cP (Tl (T η) : HDiv k K)) =
      HDiv.push (act (σ * η)) E - E - conDiv cP (Tl (T (σ * η)) : HDiv k K) := by
    rw [hη, C.lift_map_zero, C.hT, hη, add_zero, AutActionConstantPlaces.div_mul act C.cm]
    simp only [map_sub, ZeroMemClass.coe_zero, map_zero, sub_zero]
    abel
  rw [hD] at hA
  have hu := C.unit_mul (C.vunit σ) (C.unit_act (C.vunit η) σ)
  rw [C.ev_eq (mul_ne_zero (C.hv σ).1 ((act σ).σ.map_ne_zero_iff.2 (C.hv η).1)) (C.hv _).1 hA
    (C.hv _).2 hu, C.ed.2.2.1 _ _ (C.vunit σ) (C.unit_act (C.vunit η) σ),
    C.ed.2.2.2.1 σ _ (C.vunit η)]
end Ctx

namespace Ctx

variable {n : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {ev : F → Om} {P0 P1 : HPlace k K} {g : F} {E : HDiv Om F}
  {Tl : Pic0Tors k K n → DegreeZeroDivisors k K} {tl : Pic0Tors k K n → K}
  {T : (Om ≃ₐ[K] Om) → Pic0Tors k K n} {v : (Om ≃ₐ[K] Om) → F}
  (C : Ctx n act eta xP cP ev P0 P1 g E Tl tl T v)
include C

theorem v_comm (σ τ : Om ≃ₐ[K] Om) :
    ev (v σ) * σ (ev (v τ)) * ev (v (τ * σ)) = ev (v τ) * τ (ev (v σ)) * ev (v (σ * τ)) := by
  have hA := PadicSections.K.HyperellipticPrincipalDivisors.div_mul (PadicSections.K.HyperellipticPrincipalDivisors.div_mul (C.hv σ).2
    (PadicSections.K.isDivOf_push₅ (act σ) (C.hv τ).2)) (C.hv (τ * σ)).2
  have hB := PadicSections.K.HyperellipticPrincipalDivisors.div_mul (PadicSections.K.HyperellipticPrincipalDivisors.div_mul (C.hv τ).2
    (PadicSections.K.isDivOf_push₅ (act τ) (C.hv σ).2)) (C.hv (σ * τ)).2
  rw [map_sub, map_sub, AutActionConstantPlaces.con_push _ cP (C.fc σ), ← AutActionConstantPlaces.div_mul act C.cm] at hA
  rw [map_sub, map_sub, AutActionConstantPlaces.con_push _ cP (C.fc τ), ← AutActionConstantPlaces.div_mul act C.cm] at hB
  rw [C.hT τ σ, add_comm (T τ) (T σ), ← C.hT σ τ] at hA
  have hD : HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K) +
      (HDiv.push (act (σ * τ)) E - HDiv.push (act σ) E - conDiv cP (Tl (T τ) : HDiv k K)) +
      (HDiv.push (act (τ * σ)) E - E - conDiv cP (Tl (T (σ * τ)) : HDiv k K)) =
      HDiv.push (act τ) E - E - conDiv cP (Tl (T τ) : HDiv k K) +
      (HDiv.push (act (τ * σ)) E - HDiv.push (act τ) E - conDiv cP (Tl (T σ) : HDiv k K)) +
      (HDiv.push (act (σ * τ)) E - E - conDiv cP (Tl (T (σ * τ)) : HDiv k K)) := by abel
  rw [hD] at hA
  have huA := C.unit_mul (C.unit_mul (C.vunit σ) (C.unit_act (C.vunit τ) σ)) (C.vunit (τ * σ))
  have huB := C.unit_mul (C.unit_mul (C.vunit τ) (C.unit_act (C.vunit σ) τ)) (C.vunit (σ * τ))
  have h0 : ∀ a b : Om ≃ₐ[K] Om, v a * (act a).σ (v b) * v (b * a) ≠ 0 := fun a b =>
    mul_ne_zero (mul_ne_zero (C.hv a).1 ((act a).σ.map_ne_zero_iff.2 (C.hv b).1)) (C.hv _).1
  have e := C.ev_eq (h0 σ τ) (h0 τ σ) hA hB huA
  rw [C.ed.2.2.1 _ _ (C.unit_mul (C.vunit τ) (C.unit_act (C.vunit σ) τ)) (C.vunit _),
    C.ed.2.2.1 _ _ (C.vunit τ) (C.unit_act (C.vunit σ) τ), C.ed.2.2.2.1 τ _ (C.vunit σ),
    C.ed.2.2.1 _ _ (C.unit_mul (C.vunit σ) (C.unit_act (C.vunit τ) σ)) (C.vunit _),
    C.ed.2.2.1 _ _ (C.vunit σ) (C.unit_act (C.vunit τ) σ), C.ed.2.2.2.1 σ _ (C.vunit τ)] at e
  exact e.symm

end Ctx

namespace Ctx

variable {n : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {ev : F → Om} {P0 P1 : HPlace k K} {g : F} {E : HDiv Om F}
  {Tl : Pic0Tors k K n → DegreeZeroDivisors k K} {tl : Pic0Tors k K n → K}
  {T : (Om ≃ₐ[K] Om) → Pic0Tors k K n} {v : (Om ≃ₐ[K] Om) → F}
  (C : Ctx n act eta xP cP ev P0 P1 g E Tl tl T v)
include C

omit C in
theorem div_pow' {f : F} {D : HDiv Om F} (hf : IsDivOf Om F f D) (m : ℕ) :
    IsDivOf Om F (f ^ m) (m • D) := by
  induction m with
  | zero => exact fun V t _ => by simp
  | succ m ih => rw [pow_succ, succ_nsmul]; exact PadicSections.K.HyperellipticPrincipalDivisors.div_mul ih hf

theorem unitAt2_function : UnitAt2 eta (cP P0) g := by
  refine C.unit_of C.ed.2.2.2.2.2.2.1 ?_ ?_
  · simp only [Finsupp.sub_apply, Finsupp.smul_apply, C.E_eta, smul_zero, sub_zero]
    rw [Finsupp.single_eq_of_ne C.ex, Finsupp.single_eq_of_ne (C.eP P1)]
    simp
  · simp only [Finsupp.sub_apply, Finsupp.smul_apply, C.E_P0, smul_zero, sub_zero]
    rw [Finsupp.single_eq_of_ne (C.ec P0).2.symm,
      Finsupp.single_eq_of_ne (fun h => C.ed.1 (C.inj h))]
    simp

theorem tl_ne_zero (x : Pic0Tors k K n) : tl x ≠ 0 := (C.ed.2.2.2.2.2.2.2.2.2.1 x).2.2.1

theorem isDivOf_tl_conDiv (x : Pic0Tors k K n) :
    IsDivOf Om F (algebraMap K F (tl x)) (conDiv cP (n • (Tl x : HDiv k K))) :=
  C.dc _ _ (C.tl_ne_zero x) (C.ed.2.2.2.2.2.2.2.2.2.1 x).2.2.2

theorem unitAt2_torsionFunction (x : Pic0Tors k K n) : UnitAt2 eta (cP P0) (algebraMap K F (tl x)) := by
  refine C.unit_of (C.isDivOf_tl_conDiv x) (C.con_eta _) ?_
  rw [AutActionConstantPlaces.con_at cP C.inj, Finsupp.smul_apply, (C.ed.2.2.2.2.2.2.2.2.2.1 x).2.1, smul_zero]

theorem g_rel (σ : Om ≃ₐ[K] Om) :
    σ (ev g) * ev (algebraMap K F (tl (T σ))) * ev (v σ) ^ n = ev g := by
  have hA := PadicSections.K.HyperellipticPrincipalDivisors.div_mul (PadicSections.K.HyperellipticPrincipalDivisors.div_mul
    (PadicSections.K.isDivOf_push₅ (act σ) C.ed.2.2.2.2.2.2.1) (C.isDivOf_tl_conDiv (T σ)))
    (div_pow' (C.hv σ).2 n)
  have hD : HDiv.push (act σ) (Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E) +
      conDiv cP (n • (Tl (T σ) : HDiv k K)) +
      n • (HDiv.push (act σ) E - E - conDiv cP (Tl (T σ) : HDiv k K)) =
      Finsupp.single xP 1 - Finsupp.single (cP P1) 1 - n • E := by
    simp only [map_sub, map_nsmul, HDiv.push, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single]
    rw [show HPlace.push (act σ) xP = xP from C.fx σ, show HPlace.push (act σ) (cP P1) = cP P1
      from C.fc σ P1]
    simp only [smul_sub]
    abel
  rw [hD] at hA
  have hu := C.unit_mul (C.unit_mul (C.unit_act C.unitAt2_function σ) (C.unitAt2_torsionFunction (T σ)))
    (C.unit_pow (C.vunit σ) n)
  have h0 : (act σ).σ g * algebraMap K F (tl (T σ)) * v σ ^ n ≠ 0 :=
    mul_ne_zero (mul_ne_zero ((act σ).σ.map_ne_zero_iff.2 C.ed.2.2.2.2.2.1)
      ((map_ne_zero _).2 (C.tl_ne_zero _))) (pow_ne_zero _ (C.hv σ).1)
  have e := C.ev_eq h0 C.ed.2.2.2.2.2.1 hA C.ed.2.2.2.2.2.2.1 hu
  rw [C.ed.2.2.1 _ _ (C.unit_mul (C.unit_act C.unitAt2_function σ) (C.unitAt2_torsionFunction (T σ)))
    (C.unit_pow (C.vunit σ) n), C.ed.2.2.1 _ _ (C.unit_act C.unitAt2_function σ) (C.unitAt2_torsionFunction (T σ)),
    C.ed.2.2.2.1 σ _ C.unitAt2_function, C.ev_pow (C.vunit σ)] at e
  exact e.symm

end Ctx

namespace Ctx

variable {n : ℕ} {act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F} {eta xP : HPlace Om F}
  {cP : HPlace k K → HPlace Om F} {ev : F → Om} {P0 P1 : HPlace k K} {g : F} {E : HDiv Om F}
  {Tl : Pic0Tors k K n → DegreeZeroDivisors k K} {tl : Pic0Tors k K n → K}
  {T : (Om ≃ₐ[K] Om) → Pic0Tors k K n} {v : (Om ≃ₐ[K] Om) → F}
  (C : Ctx n act eta xP cP ev P0 P1 g E Tl tl T v)
include C

theorem T_one : T 1 = 0 := by
  have h := C.hT 1 1
  rw [mul_one] at h
  exact left_eq_add.1 h

theorem ev_ne {f : F} (hf : UnitAt2 eta (cP P0) f) : ev f ≠ 0 := (C.ed.2.1 f hf).1

theorem v_one : ev (v 1) = 1 := by
  have h := C.ev_v_mul_of_eq_zero 1 1 C.T_one
  rw [mul_one, AlgEquiv.one_apply] at h
  have h0 := C.ev_ne (C.vunit 1)
  exact (mul_eq_left₀ h0).1 h.symm

theorem ev_algebraMap_tl_zero : ev (algebraMap K F (tl 0)) = 1 := by
  rw [C.ed.2.2.2.2.2.2.2.2.2.2.2, map_one, ← map_one (algebraMap Om F), C.ev_const one_ne_zero]

theorem ev_K (x : Pic0Tors k K n) : ∃ c : k, c ≠ 0 ∧ ev (algebraMap K F (tl x)) =
    algebraMap K Om (algebraMap k K c) * algebraMap K Om (tl x) :=
  C.ed.2.2.2.2.1 _ (C.unitAt2_torsionFunction x)

end Ctx

end TwoPlaceCocycleData
end G
end PadicSections
