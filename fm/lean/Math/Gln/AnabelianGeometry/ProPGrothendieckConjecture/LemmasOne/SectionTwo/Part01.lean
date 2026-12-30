import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionTwo.Part07
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 2400000 in
theorem en_of (pk : FewLogarithmsOnPart) (bf : ObstructionBilinear) (nl : TorsionRankAndQuaternionAction) (up : PullbacksCommuteWithFrobenius) (p0 : P0) : ObstructionVanishes := by
  intro l hl Ω κ _ _ b a ε k Λ F _ _ M τ r S X M' r' S' X' n₀ n' Φ Φ' sp sp' _ lk rl ad V _ _ _ m n ι g j dV hg hι fu nf hz
  replace pk := pk l Ω κ b a ε k Λ F M τ r S X sp.2.1 V m n ι g dV hg hι fu nf
  obtain ⟨_, h⟩ : ∃ _ : Module ℂ_[l] S.K, ∀ (s : ℂ_[l]) (y : S.K), s • y = S.C.c s * y := ⟨.compHom _ S.C.c, fun _ _ => rfl⟩
  choose P hP using fun v i => sectionTwo_lemma5 Φ' h bf lk (ι i v) (hι i v).1
  obtain ⟨e, he⟩ := sectionTwo_lemma4 Φ' h rl
  obtain ⟨j₀, li⟩ := fu
  obtain ⟨J, rk⟩ := exists_le_finrank_span_theta_log (Λ := Λ) (j := fun q => ∑ i, (j₀ q i).1 ∘ₗ ι i) dV (fun σ o => ⟨(hg σ o).1, fun q => en_eq (hg σ o).2 fun i => (sectionTwo_lemma10 sp _ (j₀ q i).2).2 σ o⟩) li
  obtain ⟨N₁, n1, ν, h1, h2⟩ := exists_integer_relations_sum_eq_smul (sectionTwo_lemma1 ι sp ad) (enL S) (sectionTwo_lemma2 sp) (fun z u o => pk z u (sectionTwo_lemma3 h o)) he (enT S') Φ'.J' P (fun s γ t v i => hP v i s γ t) (enT Λ.E.toSv (0, 0)) (theta_log_mem_span_pushPull X' nl up p0 sp') (fun q : J => j₀ q) rk j
    fun γ v => (r_th γ _).trans ((congrArg (fun y => po (S'.C.co y) γ) (hz v)).trans (congrArg (po · γ) (map_zero S'.C.co)))
  obtain ⟨N₂, n2, φ, u, w⟩ := sectionTwo_lemma6 (X := X) (X' := X') Φ' bf lk ν h1
  exact ⟨φ, _, mul_ne_zero n2 n1, u, fun v y => w _ _ (ι · v) y (h2 v)⟩
end ProPGrothendieck.ProPGrothendieckLemmas
