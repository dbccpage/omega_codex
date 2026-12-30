import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportLift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.LatticeMatrixRestriction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportLiftTwist
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.TransportFromSymmetry

namespace AbsoluteGrothendieck.TransportRankOne.Pair
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 Filter Topology AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_transport_lift_of_block_atEveryPrime (hEx : GenusZeroDataExistAtEveryPrime p) (hEm : EmbeddingStatement p) (hH1 : GaussFieldAbelConverse.TateTwistH1VanishingCpAtEveryPrime) {X : CtxAtEveryPrime p}
    {M M' M1 M1' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} {z1 : PtAtEveryPrime M1} {z1' : PtAtEveryPrime M1'} (s : StepAtEveryPrime z z')
    (s1 : StepAtEveryPrime z1 z1') (t : TrAtEveryPrime z z1) (y' : SymAtEveryPrime M' M1') (N' : Matrix (Fin (M1'.d + 1)) (Fin (M'.d + 1)) ℂ_[p])
    (hσ : y'.σ = t.y.σ) (hφ : ∀ v ∈ M'.V, y'.φ v = t.y.φ v) (hL' : y'.Lat z' z1' N') (hB : s.Blk s1 N') :
    ∃ t' : TrAtEveryPrime z' z1', t'.y = y' ∧ t'.N = N' ∧ s.Compat s1 t t' := by
  obtain ⟨N'', hn'', h1, h2⟩ := hL'.2.1
  have hθ0 : ∀ j, (s1.φ.comp t.γ.toRingHom) (z.G.θ j) =
      ∑ l, z1'.G.θ l * z1'.G.io (N' l (s.ι j)) := by
    intro j
    show s1.φ (t.γ (z.G.θ j)) = _
    rw [t.γ_θ, map_sum, sum_eq_sum_embedding_of_eq_zero s1.ι (fun l => z1'.G.θ l * z1'.G.io (N' l (s.ι j))) (fun l hl => by
      rw [hB l (s.ι j) ⟨fun h => absurd h hl, fun h => absurd ⟨j, rfl⟩ h⟩, map_zero, mul_zero])]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, s1.φ_θ, s1.mapCompEmbedding, latticeMatrix_block_eq_atEveryPrime s s1 t y' N' hσ hφ hL' hB]
  obtain ⟨φ', hφ'n, hφ'ψ, hφ'θ, hφ's⟩ := (hEm _ _ z'.G z1'.G y'.σ N' N'' hL'.1 hn'' h2).2 (M.d + 1) z.G
    s.ι s.φ (s1.φ.comp t.γ.toRingHom) s.φ_norm s.mapCompEmbedding s.φ_θ
    (fun a => (s1.φ_norm _).trans (t.γ_norm a))
    (fun a => by
      show s1.φ (t.γ (z.G.io a)) = _
      rw [t.mapEmbeddingEqSmul, s1.mapCompEmbedding, hσ]) hθ0
  have hγio : ∀ a, φ' (z'.G.io a) = z1'.G.io (y'.σ • a) := fun a => by
    rw [← s.mapCompEmbedding, hφ'ψ]
    show s1.φ (t.γ (z.G.io a)) = _
    rw [t.mapEmbeddingEqSmul, s1.mapCompEmbedding, hσ]
  obtain ⟨t0, ht0, -⟩ := exists_transport_of_latticeMatrix₂_atEveryPrime hEx hEm hH1 X X M' M1' z' z1' y' N' hL'
  obtain ⟨H0, hH0o, hH0⟩ := t0.ha
  rw [ht0] at hH0
  obtain ⟨Ht, hHto, hHt⟩ := t.ha
  obtain ⟨Hy, hHyo, hHyle, -, hHy⟩ := t.y.tw
  obtain ⟨Hy', hHyo', hHyle', -, hHy'⟩ := y'.tw
  obtain ⟨-, -, act', c', up', U', hP', -, -⟩ := M'.ex
  set W : Subgroup (padicInertiaSubgroup p) := Ht ⊓ H0 ⊓ Hy ⊓ Hy' ⊓ act'.G with hW
  have hWo : IsOpen (W : Set (padicInertiaSubgroup p)) := by
    rw [hW, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf, Subgroup.coe_inf]
    exact (((hHto.inter hH0o).inter hHyo).inter hHyo').inter act'.G_open
  refine ⟨⟨y', N', hL', RingEquiv.ofBijective φ' ⟨φ'.injective, hφ's h1⟩, hφ'n, hγio, hφ'θ,
    Function.extend s.ι t.a t0.a, ⟨W, hWo, fun τ hτ j' => ?_⟩⟩, rfl, rfl,
    ⟨hσ, hφ, hB, fun x => hφ'ψ x, fun j => s.ι.injective.extend_apply t.a t0.a j⟩⟩
  obtain ⟨⟨⟨⟨hτt, hτ0⟩, hτy⟩, hτy'⟩, hτG⟩ := hτ
  by_cases hj : ∃ j, s.ι j = j'
  · obtain ⟨j, rfl⟩ := hj
    rw [s.ι.injective.extend_apply t.a t0.a j, s.hc]
    have hu' : y'.u τ ∈ M'.V := (hHy' ⟨τ, hHyle' hτy'⟩ hτy').1
    rw [← s.hπ _ hu']
    have e := symmetry_twist_eq_of_step_atEveryPrime (z1' := z1') hEx s t y' hσ hφ act' hP' Hy Hy' hHy hHy' ⟨τ, hHyle' hτy'⟩ hτy hτy' hτG
    simp only at e
    rw [e]
    exact hHt τ hτt j
  · rw [Function.extend_apply' _ _ _ hj]
    exact hH0 τ hτ0 j'

end

end AbsoluteGrothendieck.TransportRankOne.Pair
