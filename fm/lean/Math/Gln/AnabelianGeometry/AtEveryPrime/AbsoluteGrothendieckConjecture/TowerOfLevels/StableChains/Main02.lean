import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Main02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.ChangeOfBasis02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.NormalSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.ActionOnForms02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.Induction02


namespace AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
open AbsoluteGrothendieck.LevelTower.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl
variable {p : ℕ} [Fact p.Prime]

theorem sc_core (hI : InAtEveryPrime p) (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (b : sc_B0 A) : stableStepOfAnyDepth₂ b := by
  classical
  intro L k _
  obtain ⟨M', z', s, hk, hM', hz', -⟩ := hI.stepEx X A L.M L.z L.alg k
  have hkeep : ∀ e ∈ b.E0, ∀ w ∈ M'.V, cjAtEveryPrime e w ∈ M'.V := fun e he w hw => cj_mem_of_isModPowerKernel₄ hI L s.hV he hw
  choose N1 hN1 using sc_law_ex hI L s hM'
  obtain ⟨U', hU', hl⟩ := id hz'
  obtain ⟨U2, Γ', hU2, hle, hle0, hn, hf, hmem⟩ := sc_gam b M'.V M'.ex.1 hkeep U' hU'
  let σ : b.E0 →* padicAbsGaloisGroup p :=
    { toFun := fun e => glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A), map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hold := fun (e : b.E0) a =>
    semilinearMatrix_rows_iota s (fun v hv => (L.N_eq e e.2 v hv).2) (hN1 e) (hkeep e e.2) a
  obtain ⟨P, N, hP, hPι, hfix, hint, hblk, hrel⟩ := sc_blocks s.ι σ Γ' N1
    (fun e e' => sc_law_mul (hN1 e) (hN1 e') (hN1 (e * e')) (hkeep e' e'.2))
    (fun e he => sc_law_one (hN1 e) ((hmem e).1 he).1 (hl _ (hle ((hmem e).1 he).2)))
    (fun e a => (hold e a).2) (fun e a a' => by rw [(hold e a).1]; exact L.N_int e e.2 a a')
  obtain ⟨c, h1, h2, hc, halg⟩ := sc_change z' hz' P hP U2 hU2 fun u hu =>
    hfix ⟨SemidirectProduct.inr ⟨u, b.U0_le (hle0 hu)⟩, (b.mem0 _).2 ⟨one_mem _, hle0 hu⟩⟩
      ((hmem _).2 ⟨one_mem _, hu⟩)
  have hcι : ∀ a, c (s.ι a) = z'.c (s.ι a) := fun a => by simp [hc, hPι]
  refine ⟨⟨M', ⟨c, h1, h2, z'.G⟩, hM', halg, fun e => if h : e ∈ b.E0 then N ⟨e, h⟩ else 0,
    fun e he i j => ?_, fun e he v hv => ⟨hkeep e he v hv, ?_⟩⟩,
    ⟨s.k, s.hV, s.π, s.hπ, s.ι, fun j a => ?_, s.φ, s.φ_norm, s.mapCompEmbedding, s.φ_θ⟩, hk, fun e he l j h => ?_⟩
  · rw [dif_pos he]
    exact hint _ i j
  · rw [dif_pos he]
    exact sc_law_conj (z' := ⟨c, h1, h2, z'.G⟩) (hN1 ⟨e, he⟩) hc (hrel ⟨e, he⟩) v hv
  · change form (c (s.ι j)) a = _
    rw [hcι]
    exact s.hc j a
  · change (if h : e ∈ b.E0 then N ⟨e, h⟩ else 0) l j = 0
    rw [dif_pos he]
    exact hblk _ l j h

theorem sc_ScEx (hI : InAtEveryPrime p) : StableStepChainsExistAtEveryPrime p := sc_ScEx_of_core (sc_core hI)

end

end AbsoluteGrothendieck.LevelTower.ScAtEveryPrime
