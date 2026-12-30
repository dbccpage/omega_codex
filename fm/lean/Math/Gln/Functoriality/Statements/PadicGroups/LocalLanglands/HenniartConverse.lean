import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Functoriality.Statements.Statements.LocalLanglands.Consistency
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF CharactersWithLocalConditions SymmetricPowerDeduction.Loc
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCorrespondence
namespace HenniartConverseTheorem
open LocalHarmonicAnalysis.Ja
variable {x : LF} {n m : ℕ}
theorem valuationEval_one : AutomorphicRepresentationsGL.evq x.v 1 = 1 := funext fun s => by simp [AutomorphicRepresentationsGL.evq]
theorem eps_ne {𝓘 : Set ((ℂ → ℂ) × (ℂ → ℂ))} {ε : ℂ → ℂ} (h : HasLocalFactors x 𝓘 (AutomorphicRepresentationsGL.evq x.v 1) (AutomorphicRepresentationsGL.evq x.v 1) ε) (s : ℂ) : ε s ≠ 0 := by
  have G : AutomorphicRepresentationsGL.GeneratesLFactorIdeal x.v (Prod.snd '' 𝓘) 1 :=
    ⟨by simp, by
      rintro _ ⟨Ψ, m, rfl⟩
      obtain ⟨e, e', -, a, -⟩ := h.2.2 Ψ m
      exact ⟨e', PairFunctionalEquation.quot_eq.1 a⟩, let ⟨Ψ, a, b⟩ := h.2.1; ⟨Ψ, a, PairFunctionalEquation.quot_eq.1 b⟩⟩
  obtain ⟨f, hf⟩ := span_quot G
    { carrier := {e' | ∃ f : ℂ → ℂ, ∀ s, e' (1 - s) = ε s * f s}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, b⟩ ⟨c, d⟩ => ⟨a + c, fun s => by simp [b, d, mul_add]⟩
      smul_mem' := fun c e ⟨a, b⟩ => ⟨c • a, fun s => by simp [b, mul_left_comm]⟩ } (by
      rintro _ ⟨Ψ, m, rfl⟩ e q
      obtain ⟨e₁, e₂, -, a, b⟩ := h.2.2 Ψ m
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.quot_uniq q (PairFunctionalEquation.quot_eq.1 a)]
      exact ⟨e₁, b⟩)
  intro z
  have := hf s
  simp [z] at this
open LanglandsQuotientUniqueness in
theorem iso_of (I : GenericInducedData) (h0 : ModelNonempty) (h8 : JPt) (h9 : JPa) (h10 : FEu) (x : LF) (D : Ms x) (n : ℕ) (σ σ' : Irr x n)
    (hn : 2 ≤ n) (hs : σ.SC) (hs' : σ'.SC)
    (H : ∀ m (τ : Irr x m), 0 < m → m < n → τ.SC → ∃ ε, HasLocalLAndEpsilonFactors D σ τ 1 1 ε ∧ HasLocalLAndEpsilonFactors D σ' τ 1 1 ε) : σ.Iso σ' := by
  obtain ⟨M⟩ := h0 x
  have gp : WeilDeligneTheory.GoodPsi M.pt (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) := ⟨D.cont.comp M.tp.cont, fun h => D.ne (AddChar.ext _ _ fun b => by
    obtain ⟨a, rfl⟩ := M.c.surjective b
    exact DFunLike.congr_fun h a)⟩
  have n0 : 0 < n := by omega
  have S : ∀ {k} (τ : Irr x k), 0 < k → τ.SC → AutomorphicRepresentationsGL.SC τ.rp := fun τ k0 h => ⟨k0, I.good x _ τ, (I.sc x _ τ).1 h⟩
  have S' : ∀ {k} (τ : Irr x k), 0 < k → τ.SC → AutomorphicRepresentationsGL.SC (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) := fun τ k0 h =>
    ⟨k0, M.tp.good (I.good x _ τ), (I.scM x M _ τ).1 h⟩
  have E : ∀ {m} {ρ : Irr x n} {τ : Irr x m} {P Pd e ε}, 0 < m → m < n → ρ.SC → τ.SC → HasLocalLAndEpsilonFactors D ρ τ 1 1 ε →
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull M.c ρ.rp) (AutomorphicRepresentationsGL.Ld.pull M.c τ.rp) (AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ) P Pd e → e = ε := by
    intro m ρ τ P Pd e ε m0 hm hρ hτ L A
    have le' := M.tp.symm.le A
    rw [pull_pull, pull_pull, pullAddChar_symm_pullAddChar] at le'
    have c1 := S ρ n0 hρ
    have c2 := S τ m0 hτ
    have g1 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c1
    have g2 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c2
    have lo := h9 x D.ψ n m ρ τ P Pd e D.cont D.ne m0 ((I.gen x n ρ D.ψ D.cont D.ne).2 g1)
      ((I.gen x m τ D.ψ D.cont D.ne).2 g2) le'
    have l2 := (h8 x D n m ρ τ _ _ _).1 L
    rw [← valuationEval_one (x := x)] at l2
    have ne : ∀ s, e s ≠ 0 := fun s => by
      obtain ⟨c, f, c0, k⟩ := LocalHarmonicAnalysis.Ja.mono_LE c1.2.1 c2.2.1 D.cont D.ne g1 g2 le'
      rw [k]
      refine mul_ne_zero c0 ?_
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ x.v))]
      exact Complex.exp_ne_zero _
    have ne' : ∀ s, ε s ≠ 0 := fun s => by
      obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x m τ
      intro z
      exact eps_ne ((l2 ω hω).1 hm) s (by simp [z])
    have P0 : P.eval 0 = 1 ∧ Pd.eval 0 = 1 := by
      rcases le' with ⟨_, l⟩ | ⟨l, _⟩ | ⟨l, _⟩
      · exact ⟨l.1.1, l.2.1.1⟩
      · omega
      · omega
    exact (h10 x D.ψ n m ρ τ P Pd 1 1 e ε m0 hm.le lo l2 P0.1 P0.2 (by simp) (by simp) ne ne').2.2
  have key := LocalHarmonicAnalysis.henniartLocalConverseTheorem_of_gamma_multiplicativity LocalHarmonicAnalysis.j31 M.pt n _ _ _ hn (S' σ n0 hs) (S' σ' n0 hs') gp
    fun m τ' l k P Pd e P' Pd' e' A B => by
      obtain ⟨τ, rfl⟩ := I.exM x M m τ' k.2.1
      have hτ : τ.SC := (I.scM x M m τ).2 k.2.2
      obtain ⟨ε, a, b⟩ := H m τ k.1 l hτ
      rw [E k.1 l hs hτ a A, E k.1 l hs' hτ b B]
  exact (I.isoM x M n σ σ').2 key
theorem gen_of (I : GenericInducedData) {τ : Irr x m} (m0 : 0 < m) (h : τ.SC) : τ.Generic := fun ψ hc h1 =>
  (I.gen x m τ ψ hc h1).2 (LocalHarmonicAnalysis.Ja.sc_gen hc h1 (show AutomorphicRepresentationsGL.SC τ.rp from ⟨m0, I.good x _ τ, (I.sc x _ τ).1 h⟩)) ψ hc h1
theorem le_one (I : GenericInducedData) (h8 : JPt) (h9 : JPa) (D : Ms x) {σ : Irr x n} {τ : Irr x m} (hs : σ.SC) (m0 : 0 < m) (hm : m < n)
    (gt : τ.Generic) : ∃ ε, HasLocalLAndEpsilonFactors D σ τ 1 1 ε := by
  have c1 : AutomorphicRepresentationsGL.SC σ.rp := ⟨by omega, I.good x _ σ, (I.sc x _ σ).1 hs⟩
  have g1 := LocalHarmonicAnalysis.Ja.sc_gen D.cont D.ne c1
  have gs := (I.gen x n σ D.ψ D.cont D.ne).2 g1
  have g2 := (I.gen x m τ D.ψ D.cont D.ne).1 gt
  obtain ⟨Λ, S⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic D.cont D.ne (I.good x n σ) g1
  obtain ⟨Λ', S'⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic D.cont D.ne (I.good x m τ) g2
  have F := S'.flip
  obtain ⟨ω, -, hω⟩ := I.auxiliary_fact₂ x m τ
  have sg : AutomorphicRepresentationsGL.centralCharacterNegOne τ.rp ≠ 0 := by
    rw [PairFunctionalEquation.sgn_eq I hω]
    exact (ω (-1)).ne_zero
  obtain ⟨ε, L⟩ := LocalHarmonicAnalysis.Ja.exists_lEpsilonFactorsOfLt_cuspidal S (LocalHarmonicAnalysis.Ja.hasTrivialJacquetModules_of_supercuspidal c1.2.2) F.s F.w F.ne (LocalHarmonicAnalysis.Ja.u1_of F) sg hm
  have lo := h9 x D.ψ n m σ τ 1 1 ε D.cont D.ne m0 gs gt (Or.inl ⟨hm, L⟩)
  rw [valuationEval_one] at lo
  exact ⟨ε, (h8 x D n m σ τ _ _ _).2 lo⟩
end HenniartConverseTheorem
open HenniartConverseTheorem in
theorem converse (I : GenericInducedData) (h0 : ModelNonempty) (h8 : JPt) (h9 : JPa) (h10 : FEu) : Converse := by
  intro x D n σ hs
  refine ⟨fun m τ m0 hm => ⟨fun h => gen_of I m0 h, le_one I h8 h9 D hs m0 hm⟩,
    fun σ' hn hs' H => iso_of I h0 h8 h9 h10 x D n σ σ' hn hs hs' H⟩
end LocalCorrespondence
end
