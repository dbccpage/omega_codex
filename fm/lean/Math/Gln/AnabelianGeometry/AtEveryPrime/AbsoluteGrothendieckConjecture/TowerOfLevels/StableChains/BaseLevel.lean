import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StableChains.BaseLevel
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement


namespace AbsoluteGrothendieck.W77.ScAtEveryPrime
open AbsoluteGrothendieck.W77.Sc
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sc_alg_smul {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X} (z z' : PtAtEveryPrime M) (t : Fin (M.d + 1) → ℂ_[p])
    (ht : ∀ l (σ : padicAbsGaloisGroup p), σ • t l = t l) (hc : ∀ l, z'.c l = t l • z.c l) (h : z.Alg A) :
    z'.Alg A := by
  obtain ⟨U, hU, hU2⟩ := h
  refine ⟨U, hU, fun u hu v hv => ⟨(hU2 u hu v hv).1, fun j => ?_⟩⟩
  have h7 : ∀ a b : ℂ_[p], (u : padicAbsGaloisGroup p) • (a * b) = (u : padicAbsGaloisGroup p) • a * (u : padicAbsGaloisGroup p) • b :=
    fun a b => smul_mul' (u : padicAbsGaloisGroup p) a b
  rw [hc, form_smul, form_smul, (hU2 u hu v hv).2 j, h7, ht]
  ring

theorem sc_alg_scale {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (J : Set (Fin (M.d + 1))) (N : ℕ)
    (h : z.Alg A) : (z.scale J N).Alg A := by
  classical
  refine sc_alg_smul z _ (fun l => if l ∈ J then (1 : ℂ_[p]) else (p : ℂ_[p]) ^ N) (fun _ σ => ?_)
    (fun l => rfl) h
  split_ifs
  · exact smul_one σ
  · exact sc_fix_pow σ N

theorem sc_deep_step (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'}
    (s : StepAtEveryPrime z z') (hk : 1 ≤ s.k) (hM : M.IsFull) (hM' : M'.IsFull) : DeepAtEveryPrime p M' :=
  ⟨hM', hI.perf X A M' hn hM', M, s.k, hM, hk, s.hV⟩

theorem sc_first (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) :
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), DeepAtEveryPrime p M ∧ z.Alg A := by
  obtain ⟨M, -, hM⟩ := (hI.ex.2.2.2 X).1 ⊤ isOpen_univ
  obtain ⟨z, hz⟩ := ((hI.ex.2.2.2 X).2.2 M).2.2.1 A hM
  obtain ⟨M', z', s, hk, hM', hz', -⟩ := hI.stepEx X A M z hz 1
  exact ⟨M', z', sc_deep_step hI A hn s hk.ge hM hM', hz'⟩

theorem sc_base (hI : InAtEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) :
    ∃ (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), DeepAtEveryPrime p M ∧ z.Alg A ∧ z.Level := by
  obtain ⟨M, z, hD, hz⟩ := sc_first hI A hn
  obtain ⟨M', z', ⟨hD', hz'⟩, hl⟩ := hI.nc X (fun M z => DeepAtEveryPrime p M ∧ z.Alg A) (fun M z hq => by
    refine ⟨hq.1, Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩⟩
    obtain ⟨M', z', s, hsk, hM', hz', hst⟩ := hI.stepEx X A M z hq.2 k
    refine ⟨M', z', s, hsk, hM', hst hq.1.1, Filter.Eventually.of_forall fun N => ?_⟩
    exact ⟨sc_deep_step hI A hn s (hsk ▸ hk) hq.1.1 hM', sc_alg_scale z' _ N hz'⟩) M z ⟨hD, hz⟩
  exact ⟨M', z', hD', hz', hl⟩

end

end AbsoluteGrothendieck.W77.ScAtEveryPrime
