import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.WeilDeligne.InertiaInvariantTraces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t}

theorem c_deligne (H : Ctx L R a ε par) (F : St_factors v t ε) (P : St_parts t) (M : St_flat v t ε) (C : St_classes t) : St_deligne v t ε := by
  refine ⟨fun n D β E w j f d => ?_, fun n D β E β₀ E₀ s f f₀ => ?_⟩ <;> obtain ⟨σ, a, -⟩ := P.parts n _ ((C.classes n).1.le ⟨D, rfl⟩) <;>
    have b := DeligneLc.parts_dual (fun n φ h => (F.closed n n φ φ h h).1) a
  · obtain ⟨_, ν, _, _, e⟩ := BoundedParameterInverseRoots.exists_measure t
    let g : CompletionLanglandsSubgroup t := ⟨(w.1, 1), w.2⟩
    rw [← M.mean _ _ _ _ (g ^ j)⁻¹ j b f (by rw [BoundedParameterInverseRoots.deg_inv, BoundedParameterInverseRoots.deg_pow, d]; ring), Deligne.cosetMean, e, ← map_pow, ← DeligneLc.mean_trace D ν, DeligneLc.duals_sum (by simp)]
    refine congrArg _ (funext fun τ => Eq.trans ?_ ((C.kernel n D σ ((g ^ j)⁻¹ * BoundedParameterInverseRoots.inl τ)⁻¹ a).trans ?_))
    · rw [_root_.mul_inv_rev, inv_inv]
      rfl
    · simp only [Finsupp.sum, Finset.sum_apply, Pi.mul_apply, BoundedParameterInverseRoots.nu_inv, neg_neg, dual]
  · rw [funext fun g => C.trace n D σ g a, ← DeligneLc.flat_dual] at f₀
    exact M.monodromy _ _ _ _ _ _ s b f f₀

end GeneralLinearForms.LocalBijection
