import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.ExactLift
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

namespace GeneralLinearForms.Twisted
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local

theorem s_exInf_of (wr : WreathRulesAndCycleRepresentatives) (dec : St_dec) (cls : St_cls) (sat : St_sat) : St_exInf := fun M P A h n gv K N _ _ _ _ _ _ D m r Y γ cr hY s τ w => by
  unfold RealPlace.Gives at gv
  beta_reduce at gv
  obtain ⟨G⟩ := Par.exists_global M h.rules D
  obtain ⟨φ, γ', tφ, eφ⟩ := G.sys m r cr
  obtain ⟨br, cl⟩ := cls wr dec M h (s_par wr M h)
  obtain ⟨Y', hY', s'⟩ := sat dec M h br K N D m r γ' ((M.aut K _).2 ⟨φ, tφ⟩) (G.exact wr h.well r tφ eφ)
  replace tφ : M.Tr φ γ := ((h.rules K).2.2.1.congr _ _ _ tφ).2 <| by
    filter_upwards [(cl K N D).ae, hY.2, hY'.2] with v g a a'
    obtain ⟨Q, rfl⟩ := (s_fr K N).onto v
    obtain ⟨σ, hσ⟩ := (s_fr K N).ex Q
    obtain ⟨F, hF, -⟩ := (cl K N D).ex Q _ 1 σ (g Q rfl).1 (by rwa [pow_one])
    exact ((s' Q _ F (g Q rfl).1 hF _).1 a').1.trans ((s Q _ F (g Q rfl).1 hF _).1 a).1.symm
  obtain ⟨z, rfl⟩ := (P.b N).surjective τ
  obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective z
  have a₀ := n.comp K N (algebraMap K N) z (z * G.y₀) fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy₀]
  have a := fun i x => n.comp _ N (D.em i x) z (z * G.y i x) fun a => by rw [map_mul, AlgEquiv.mul_apply, G.hy]
  have mem : (ac w).comp ((P.b N z).comp (algebraMap K N)) = (P.b N z).comp (algebraMap K N) → (z * G.y₀)⁻¹ * P.ι w * (z * G.y₀) ∈ M.H K := fun e => by
    rw [a₀, ← n.act] at e
    rw [mul_assoc]
    exact QuotientGroup.eq.1 ((P.b K).injective e).symm
  have v : ∀ u : (z * G.y₀)⁻¹ * P.ι w * (z * G.y₀) ∈ M.H K, D.ValueInf A (P.b N z) w (G.P ⟨_, u⟩) := fun u =>
    ⟨RingHom.congr_fun ((n.comp N N ((G.P ⟨_, u⟩).right : N →+* N) z _ (G.gal z _ u)).trans (n.act ..)),
      fun i x k e => by beta_reduce; rw [a, gv _ _ _ (G.tr i), map_pow]; exact G.cy z _ u i x k e⟩
  refine ⟨fun o => ⟨_, v (mem ?_)⟩, fun F hF => ?_⟩
  · unfold ac
    split_ifs with c
    exacts [o c, rfl]
  · have u := mem (RingHom.ext fun b => (hF.1 _).symm.trans (congrArg _ (F.right.commutes b)))
    have e : (G.P ⟨_, u⟩).right = F.right := AlgEquiv.ext fun b => (P.b N z).injective (((v u).1 b).trans (hF.1 b).symm)
    beta_reduce
    rw [← Par.trace_conj r ((wr.1 ..).conj _ _ e fun i x k h => ((v u).2 i x k h).trans (hF.2 i x k (e ▸ h)).symm), ← eφ, a₀, gv _ _ _ tφ]
    exact dite_eq_left u

end GeneralLinearForms.Twisted
