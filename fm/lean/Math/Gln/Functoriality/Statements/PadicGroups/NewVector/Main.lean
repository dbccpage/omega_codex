import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.Defs
import Gln.Functoriality.Statements.AutomorphicForms.LocalGlobal.Satake
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.UnramifiedPrincipalSeries
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SegmentSubmodule
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Polynomial
noncomputable section
namespace WeilDeligneDictionary.NewVectorWeilDeligne
variable {x : LF} {n : ℕ}
theorem q_eq (M : LocalFieldModel x) : SymplecticTransfer.qv M.pt.v = (x.q : ℝ) := M.tp.q
theorem characterParameter_one (p : WeilDeligneTheory.Pt) : WeilDeligneTheory.parameterOfQuasicharacter p 1 = {((WeilDeligneTheory.locOf p).one, 0)} := by
  rw [WeilDeligneTheory.parameterOfQuasicharacter, WeilDeligneTheory.parameterOfCharacter, LocalLanglandsCorrespondence.ga.dec_eq (n := 1) (M := {(WeilDeligneTheory.trivialIrreducibleWeilCharacter p.k p.P, 0)}) ((LocalCoefficients.wlf.rc.ch1 p _).2 ⟨1, continuous_const, rfl⟩)]
  · rfl
  · rw [LocalLanglandsCorrespondence.ga.reciprocityChar_one_eq_triv]
    simp [LocalLanglandsCorrespondence.ga.chi, WeilDeligneTheory.trivialIrreducibleWeilCharacter]
theorem mem_mirabolicCongruenceSubgroup_model_iff (M : LocalFieldModel x) (l : ℕ) (g : LocalHarmonicAnalysis.MirabolicRankinSelberg.GG n M.pt.v) :
    g ∈ GenericNewVector.KOne M.pt.v n l ↔ AutomorphicRepresentationsGL.Ld.gm M.c g ∈ MirabolicCongruenceSubgroup x n l := by
  have hk := (RamanujanSelberg.hkL x.F n x.v).1
  have e : ∀ a b : Fin n, ‖(AutomorphicRepresentationsGL.Ld.gm M.c g).val a b - (1 : Matrix (Fin n) (Fin n) x.K) a b‖ =
      ‖g.val a b - (1 : Matrix (Fin n) (Fin n) M.pt.K) a b‖ := fun a b => by
    have o : M.c ((1 : Matrix (Fin n) (Fin n) M.pt.K) a b) = (1 : Matrix (Fin n) (Fin n) x.K) a b := by
      rcases eq_or_ne a b with rfl | h
      · rw [one_apply_eq, one_apply_eq, map_one]
      · rw [one_apply_ne h, one_apply_ne h, map_zero]
    rw [← M.tp.nrm (g.val a b - _), map_sub, AutomorphicRepresentationsGL.Ld.gm_val, o]
  unfold GenericNewVector.KOne MirabolicCongruenceSubgroup
  simp only [Set.mem_ofPred_eq, e, q_eq]
  refine and_congr ?_ Iff.rfl
  rw [hk]
  exact M.tp.map_mem_integralGL_iff₃.symm
theorem mem_fixed (M : LocalFieldModel x) (σ : Irr x n) (l : ℕ) (y : σ.V) :
    y ∈ fixed σ l ↔ ∀ g ∈ GenericNewVector.KOne M.pt.v n l, (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).π g y = y := by
  have k : y ∈ fixed σ l ↔ ∀ k ∈ MirabolicCongruenceSubgroup x n l, σ.π k y = y := by
    simp [fixed, Submodule.mem_iInf, sub_eq_zero]
  rw [k]
  constructor
  · exact fun h g hg => h _ ((mem_mirabolicCongruenceSubgroup_model_iff M l g).1 hg)
  · intro h k hk
    obtain ⟨g, rfl⟩ := AutomorphicRepresentationsGL.Ld.gm_surj (c := M.c) k
    exact h g ((mem_mirabolicCongruenceSubgroup_model_iff M l g).2 hk)
theorem newVector_hypotheses_hold : EpsilonFactorProperties := LocalCorrespondence.parameterFacts_of flat Fin1.pEps pIso Fin1.pDual Fin1.parameterTensorCompat_holds local_langlands_aux_statement_holds LocalCorrespondence.Fin0.modelNonempty_holds
theorem level0 (M : LocalFieldModel x) {D : Ms x} {ψ : AddChar M.pt.K Circle} (hD : AutomorphicRepresentationsGL.Ld.pψ M.c D.ψ = ψ) (u : SymplecticTransfer.Unram M.pt.v ψ) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 := by
  have e : ∀ b, D.ψ (M.c b) = ψ b := fun b => by rw [← hD]; rfl
  constructor
  · intro a ha
    obtain ⟨b, rfl⟩ := M.c.surjective a
    rw [e]
    refine u.1 b ?_
    rw [← M.tp.nrm]
    simpa using ha
  · intro d hd
    by_contra h
    obtain ⟨b, h1, h2⟩ := u.2
    refine h2 ?_
    rw [← e]
    refine hd _ ?_
    rw [M.tp.nrm]
    rw [q_eq] at h1
    refine h1.trans ?_
    have q1 : (1 : ℝ) ≤ x.q := by
      rw [← q_eq M]; exact (SymplecticTransfer.one_lt_residueCard₇ M.pt.v).le
    have : (1 : ℤ) ≤ d := by omega
    simpa using zpow_le_zpow_right₀ q1 this
theorem cond_uniq {V : WD x n} {f f' : ℕ} (h : IsCond V f) (h' : IsCond V f') : f = f' := by
  obtain ⟨⟨L, t⟩, a⟩ := h
  have := (a L t).symm.trans (h'.2 L t)
  exact_mod_cast this
theorem data (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (Md : LocalCorrespondence.MOD) {a ε r} (h : IsLocalLanglandsData a ε r) (C : Conductor ε) (σ : Irr x n) (f : ℕ) (hn : 0 < n)
    (gs : σ.Generic) (hf : IsCond (r x n σ) f) : ∃ (M : LocalFieldModel x) (ψ : AddChar M.pt.K Circle) (P Pd : ℂ[X]) (c : ℂ),
      Continuous ψ ∧ SymplecticTransfer.Unram M.pt.v ψ ∧ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).Good ∧ AutomorphicRepresentationsGL.Generic (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ ∧ c ≠ 0 ∧
      AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) (LocalCoefficients.chr M.pt 1) ψ P Pd (fun s => c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs M.pt.v s ^ (f : ℤ)) := by
  obtain ⟨M⟩ := LocalCorrespondence.Fin0.modelNonempty_holds x
  obtain ⟨ψ0, g0⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi M.pt
  obtain ⟨c0, h0⟩ := SymplecticTransfer.exists_conductor ψ0 g0.1 g0.2
  have u : SymplecticTransfer.Unram M.pt.v (BaseChangeAndInduction.S1.sh ψ0 (-c0)) := BaseChangeAndInduction.S1.sh_unr h0
  have hc : Continuous (BaseChangeAndInduction.S1.sh ψ0 (-c0)) := BaseChangeAndInduction.S1.sh_cont g0.1
  have G : WeilDeligneTheory.GoodPsi M.pt (BaseChangeAndInduction.S1.sh ψ0 (-c0)) := ⟨hc, BaseChangeAndInduction.S1.unr_ne u⟩
  obtain ⟨D, hD⟩ := newVector_hypotheses_hold.goodx x M _ G
  obtain ⟨Φ, hΦ⟩ := newVector_hypotheses_hold.phi x
  obtain ⟨f', c, hf', c1, e⟩ := C x D n (r x n σ) Φ 0 hΦ (level0 M hD u)
  obtain rfl := cond_uniq hf hf'
  have gd := (genericity_on_models x M n σ).2.1
  have gen := ((genericity_on_models x M n σ).2.2 S _ G).1 gs
  have c2 : Continuous (1 : M.pt.Kˣ →* ℂˣ) := continuous_const
  have g1 : (LocalCoefficients.chr M.pt 1).Good := BaseChangeAndInduction.good_chr c2
  have e1 : AutomorphicRepresentationsGL.Generic (LocalCoefficients.chr M.pt 1) (BaseChangeAndInduction.S1.sh ψ0 (-c0)) := BaseChangeAndInduction.S1.generic_of_rank_one₂ g1 G.1 G.2
  obtain ⟨P, Pd, η, le⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds M.pt n 1 _ _ _ hn one_pos gd g1 G gen e1
  have pe := ((LocalCoefficients.recs S).1 M.pt).pair n 1 _ _ _ P Pd η hn one_pos gd g1 G gen e1 le
  have o : AutomorphicRepresentationsGL.rec' M.pt (Fin 1) (LocalCoefficients.chr M.pt 1) = {((WeilDeligneTheory.locOf M.pt).one, 0)} :=
    (((LocalCoefficients.recs S).1 M.pt).gl1 1 c2).trans (characterParameter_one _)
  have ag := Md a ε r h x M
  have hη : η = fun s => c * LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs M.pt.v s ^ (f : ℤ) := funext fun s => by
    rw [(pe s).2.2, o, (LocalCoefficients.wlf.laws _).tensorParameter_one, ← ag.2.2 n σ, ← hD, ← newVector_hypotheses_hold.eps x M ε D n _ Φ s ag.2.1 hΦ, e s]
    congr 1
    rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, q_eq, zpow_natCast, ← Complex.cpow_nat_mul]
    simp
  exact ⟨M, _, P, Pd, c, hc, u, gd, gen, c1, hη ▸ le⟩
theorem finrank_of (σ : Irr x n) (l : ℕ) (Λ : σ.V →ₗ[ℂ] ℂ) (y : σ.V) (y0 : Λ y ≠ 0) (ym : y ∈ fixed σ l)
    (inj : ∀ z ∈ fixed σ l, Λ z = 0 → z = 0) : Module.finrank ℂ (fixed σ l) = 1 := by
  refine finrank_eq_one (⟨y, ym⟩ : fixed σ l) (fun e => y0 ?_) fun w => ?_
  · have : y = 0 := congrArg Subtype.val e
    rw [this, map_zero]
  · refine ⟨Λ w.1 / Λ y, Subtype.ext ?_⟩
    have z : (w.1 - (Λ w.1 / Λ y) • y) ∈ fixed σ l := (fixed σ l).sub_mem w.2 ((fixed σ l).smul_mem _ ym)
    have := inj _ z (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ y0, sub_self])
    exact (sub_eq_zero.1 this).symm
theorem top_of (M : LocalFieldModel x) (σ : Irr x n) (l : ℕ)
    (h : ∀ y : σ.V, y ≠ 0 → ∀ g ∈ GenericNewVector.KOne M.pt.v n l, (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp).π g y = y) : fixed σ l = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun y => (mem_fixed M σ l y).2 ?_
  by_cases y0 : y = 0
  · intro g _
    subst y0
    exact map_zero (σ.π (AutomorphicRepresentationsGL.Ld.gm M.c g))
  · exact h y y0
end WeilDeligneDictionary.NewVectorWeilDeligne
end
end
section
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Polynomial
noncomputable section
namespace WeilDeligneDictionary
open NewVectorWeilDeligne
theorem newVector : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → LocalCorrespondence.MOD → GenericNewVector.NewVectorTheorem → NewOne → AdditiveCharacterLevelComparison → (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → Conductor ε) →
    ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → NewVector r := by
  intro S Md Nw No _ Cn a ε r h x n σ f hn gs hf
  obtain ⟨M, ψ, P, Pd, c, hc, u, gd, gen, c0, le⟩ := data S Md h (Cn a ε r h) σ f hn gs hf
  rcases n with _ | k
  · exact absurd hn (lt_irrefl 0)
  rcases k with _ | k
  · obtain ⟨χ, -, ⟨e, -⟩⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one gd
    have key := No M.pt (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ P Pd c f gd hc u c0 le
    have fr : Module.finrank ℂ σ.V = 1 := (LinearEquiv.finrank_eq e).symm.trans (Module.finrank_self ℂ)
    refine ⟨?_, fun l hl => ?_⟩
    · rw [top_of M σ f fun y y0 => (key f y y0).2 le_rfl, finrank_top, fr]
    · refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
      by_contra y0
      exact absurd ((key l y y0).1 ((mem_fixed M σ l y).1 hy)) (not_le.2 hl)
  · obtain ⟨Λ, W⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc (BaseChangeAndInduction.S1.unr_ne u) gd gen
    have key := Nw M.pt (k + 1) (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp) ψ Λ P Pd c f ⟨Nat.succ_pos k, W, u, le, c0⟩ f rfl
    obtain ⟨⟨y, y0, hy⟩, key⟩ := key
    refine ⟨finrank_of σ f Λ y y0 ((mem_fixed M σ f y).2 hy) fun z hz e =>
      (key f z ((mem_fixed M σ f z).1 hz)).2 rfl e, fun l hl => ?_⟩
    refine (Submodule.eq_bot_iff _).2 fun z hz => ?_
    exact (key l z ((mem_fixed M σ l z).1 hz)).1 hl
end WeilDeligneDictionary
end
end
