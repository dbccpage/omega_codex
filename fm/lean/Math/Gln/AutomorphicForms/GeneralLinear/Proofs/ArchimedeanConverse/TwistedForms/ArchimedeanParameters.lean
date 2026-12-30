import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.ExponentAdditivity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GammaFactors.ParameterSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualReal

open NumberField RamanujanSelberg Filter Complex MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker
open GeneralLinearForms.Proofs₂.PoleCountAdditivity (eig)
open GeneralLinearForms.Proofs₂.GammaFactorParameterSum (IsobaricSumOfMultiset sum_get)
open GeneralLinearForms.Proofs₂.SelfDualMeasureReal (sdR)

theorem par {F : Type} [Field F] [NumberField F] (f : Form F) (h : Eigen f) : ∃ (S : Finset (Pl F)) (a : Pl F → Multiset ℂ), Par f S a := by
  have hf : {v : Pl F | ¬ ∃ a, Sat v f.φ a}.Finite := h
  refine ⟨hf.toFinset, fun v => if hv : ∃ a, Sat v f.φ a then hv.choose else 0, fun v hv => ?_⟩
  have hv' : ∃ a, Sat v f.φ a := by
    by_contra hc; exact hv (hf.mem_toFinset.2 hc)
  simp only [dif_pos hv']
  exact hv'.choose_spec

theorem main : ConverseTheoremPreliminaries.ParameterListTensorRules → ArchimedeanParameters.St_vec → ArchimedeanParameters.St_cs → ArchimedeanModels.PrincipalSeriesModelExists → ExponentsAtInfinityAdditive := by
  intro tf hvec hcs hmod F _ _ _ _ A P τ hA hisl ⟨p, h1, h2, h3, _⟩ S c d a b m hPd
  have hp : ∀ f τ, Eigen f → p f τ = pR (P f τ) := by
    intro f τ hf
    obtain ⟨S', a', hPar⟩ := par f hf
    obtain ⟨M, 𝒰, -, hCS, hne, -⟩ := hcs F f S' a' hPar
    obtain ⟨L, hL, -⟩ := hmod F ℝ volume (F →+* ℂ) A 1 f M 𝒰 sdR (Or.inl rfl) hCS hne
    rw [hvec F A volume p sdR hA h1 h2 f L τ hf hL, hisl f L τ hf hL]
  have hW : ∀ᶠ v in cofinite, ∃ a b, Sat v c.φ a ∧ Sat v d.φ b ∧ (IsobaricSumOfMultiset m).HasIsobaricSatakeParameters v (ten a b) := by
    have : ∀ᶠ v in cofinite, v ∉ S := S.finite_toSet.compl_mem_cofinite
    filter_upwards [this] with v hv
    refine ⟨a v, b v, hPd.1 v hv, hPd.2.1 v hv, fun i => (m.toList.get i).2.2 v, fun i => hPd.2.2.1 _ (Multiset.mem_toList.1 (List.get_mem _ _)) v hv, ?_⟩
    rw [hPd.2.2.2 v hv]
    have := sum_get m fun x => (x.2.2 v).map fun z : ℂ => z * ((q v ^ (-(-x.1)) : ℝ) : ℂ)
    show shiftedSatakeUnion m v = ∑ i : Fin m.toList.length, ((m.toList.get i).2.2 v).map fun z : ℂ => z * ((q v ^ (-(-(m.toList.get i).1)) : ℝ) : ℂ)
    rw [this]
    simp only [neg_neg]
    rfl
  have h := h3 c d (IsobaricSumOfMultiset m) hW τ
  rw [hp c τ (eig hPd.1), hp d τ (eig hPd.2.1), ← (tf.r (P c τ) (P d τ) 0).2.2.2.2.2.2.2] at h
  rw [← h]
  have hs := sum_get m fun x => (p x.2.1 τ).map (· + ((-x.1 : ℝ) : ℂ))
  show _ = ∑ i : Fin m.toList.length, (p (m.toList.get i).2.1 τ).map (· + ((-(m.toList.get i).1 : ℝ) : ℂ))
  rw [hs]
  unfold lsm pR
  rw [Multiset.map_bind]
  show _ = (m.map _).join
  unfold Multiset.bind
  congr 1
  refine Multiset.map_congr rfl fun x hx => ?_
  rw [hp x.2.1 τ (eig (hPd.2.2.1 x hx))]
  unfold pR shR
  rw [Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; push_cast; ring

end GeneralLinearForms.Proofs₂.TwistedArchimedeanParameters
