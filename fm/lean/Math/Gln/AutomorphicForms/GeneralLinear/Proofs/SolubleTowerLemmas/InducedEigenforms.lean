import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SolubleInducedEigenforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.WeakTransferTowers GeneralLinearForms.WhittakerRays GeneralLinearForms.SolubleTowerLemmas

theorem eig {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (e : Form E) (Y : RealIsobaricSum F) (h : IsWeakInduction e Y) (i : Fin Y.r) : Eigen (Y.f i) := by
  obtain ⟨b, _, h2⟩ := h
  exact h2.mono fun v hv => by
    obtain ⟨b', hb, _⟩ := hv
    exact ⟨b' i, hb i⟩

end GeneralLinearForms.Proofs₂.SolubleInducedEigenforms
