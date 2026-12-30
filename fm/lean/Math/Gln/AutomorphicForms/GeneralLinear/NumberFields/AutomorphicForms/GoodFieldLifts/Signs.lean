import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.TensorInduction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLifts.AsaiLifts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Main

open NumberField Filter RamanujanSelberg Matrix
open QuaternionForms (WeilGroup)
open SemidirectProduct (inl inr)
open Function (minimalPeriod)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open ComplexEmbedding InfinitePlace

open GeneralLinearForms.Twisted.Signs
open scoped GeneralLinearForms.Twisted.AsaiTensorInduction

theorem s_signs (R : Family) (A : ArchFamily) (K : Type) [Field K] [NumberField K] (fu : FunctorialOnAdmissible K R) (fi : FunctorialInfOnAdmissible K A) : TensorInductionOnAdmissible K R A ∧ AsaiOnAdmissible K R A := by
  refine ⟨fun E _ _ _ f δ h o => ?_, fun E _ _ _ c d hc f δ s h o hs => ?_⟩
  · obtain ⟨N, _, _, _, _, m, r, Y, γ, ex, co, hr, sl, it⟩ := GoodFieldTensorInduction.pack wreathRulesAndCycleRepresentatives_holds (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) s_cyc R K E fu h o
    refine ⟨Y, γ, it, fun τ w hτ hw => ?_⟩
    obtain ⟨u, rfl, hu⟩ := ex _ τ
    obtain ⟨g, e⟩ := fi N (Twisted.AsaiTensorInduction.dat K N h) (fun _ => o) m r Y γ co it.1 sl u w
    obtain ⟨G, v⟩ := g fun _ => hτ
    refine (e G v).trans ((hr.carry G conjugate _ (Twisted.AsaiTensorInduction.comp_inj u) _ hu (fun x => RingHom.ext fun y => (v.1 (x y)).trans (by rw [ac_outer hw]; rfl)) _ (reps hτ)
      (fun t k => A t δ (w ^ k)) (v.2 ())).trans ?_)
    rw [Finset.prod_image fun a _ b _ e => by rw [← mk_embedding a, e, mk_embedding]]
    simp only [period]
  · obtain ⟨_, -, all⟩ := Twisted.AsaiLift.two d hc
    obtain ⟨m, r, Y, γ, co, t, sl, ia⟩ := GoodFieldAsaiLifts.pack (tensorPower_ten_holds wreathRulesAndCycleRepresentatives_holds) R K E fu c d hc h o hs
    refine ⟨Y, γ, ia, fun τ w hτ hw => ?_⟩
    obtain ⟨g, e⟩ := fi E (Twisted.AsaiLift.dat K h) (fun _ => o) m r Y γ co ia.1 sl τ w
    obtain ⟨G, v⟩ := g fun _ => hτ
    refine (e G v).trans ((Twisted.AsaiLift.val hc all t G (P := IsReal τ) ?_ (fun x k => A (τ.comp (x : E →+* E)) δ (w ^ k)) (v.2 ())).trans (by simp only [pow_one]; rfl))
    rw [ComplexEmbedding.isReal_iff, RingHom.ext_iff, AlgEquiv.ext_iff]
    exact forall_congr' fun y => (Eq.congr_left ((v.1 y).trans (by rw [ac_outer hw]; rfl)).symm).trans τ.injective.eq_iff

end GeneralLinearForms.GoodFieldModel
