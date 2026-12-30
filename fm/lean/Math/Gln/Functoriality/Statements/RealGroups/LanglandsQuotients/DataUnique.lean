import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.Statements.Statements.LanglandsQuotients.ParameterUniqueness
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
section
open Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace InducedModule.LanglandsDataUniqueness
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.Lr.L
open SymmetricPowerDeduction (RI)
open scoped Classical
theorem lim2 {𝕜 : Type} [RCLike 𝕜] (hE : Ext 𝕜) (hM : Mon 𝕜) (hG : LocalHarmonicAnalysis.Lr.GK 𝕜) (hP : Psi 𝕜) (hI : LocalHarmonicAnalysis.Lr.Inv 𝕜) (hB : Big 𝕜)
    {n : ℕ} {χ χ' : Fin n → 𝕜 → ℂ} {ν ν' : Fin n → ℝ} {P P' : Submodule ℂ (G 𝕜 n → ℂ)} {S S' : Subgroup (G 𝕜 n)}
    (A : Adm χ ν P S) (A' : Adm χ' ν' P' S') (l : InducedModule.SharesMatrixCoefficients P P') (l' : InducedModule.SharesMatrixCoefficients P' P) :
    ν = ν' ∧ ∀ j (h : Brk ν j), ∃ F : G 𝕜 j → ℂ, F ≠ 0 ∧
      Coef (fun a x => (χ (Fin.castLE h.1 a) x)⁻¹) F ∧ Coef (fun a x => (χ' (Fin.castLE h.1 a) x)⁻¹) F := by
  obtain ⟨p₀, h0', f₀, h0, n0, k⟩ := l'
  obtain ⟨q₀, g0', g₀, g0, n0', k'⟩ := l
  have s := fun j => side (j := j) hE hM hG hP hI hB A A' h0 h0' n0 k
  have s' := fun j => side (j := j) hE hM hG hP hI hB A' A g0 g0' n0' k'
  have e : ν = ν' := funext fun i => (wellFounded_lt (α := Fin n)).induction (C := fun i => ν i = ν' i) i fun i ih =>
    le_antisymm (le_of_antitone_of_sj_le A.anti A'.anti (fun j b => (s j b).1) i ih) (le_of_antitone_of_sj_le A'.anti A.anti (fun j b => (s' j b).1) i fun c h => (ih c h).symm)
  refine ⟨e, fun j b => ?_⟩
  obtain ⟨v, v', J, J', c1, c2, c3, c4, e1, e2, nz, q⟩ := (s j b).2 e
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le b.1
  have a := coef_of (χ := fun a x => (χ a x)⁻¹) (fun a => by simp [(A.qc a).one]) c1 c3 e1
  have a' := coef_of (χ := fun a x => (χ' a x)⁻¹) (fun a => by simp [(A'.qc a).one]) c2 c4 e2
  simp only [← q] at a'
  refine ⟨_, fun z => nz ?_, a, a'⟩
  have := congrFun z 1
  rwa [map_one, map_one, one_mul] at this
theorem uqC {n : ℕ} {a a' : Fin n → ℤ × ℂ} (a1 : Antitone fun i => (a i).2.re) (a1' : Antitone fun i => (a' i).2.re)
    (l : InducedModule.SharesMatrixCoefficients (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) (PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2))
    (l' : InducedModule.SharesMatrixCoefficients (PrincipalSeriesSubmodule₂ fun i => chC (a' i).1 (a' i).2) (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2)) :
    Finset.univ.val.map a = Finset.univ.val.map a' := by
  have h5 : ComplexCommonCoefficientExponents := complexExponents_of_iwasawaLebesgueMeasure iwasawaLebesgueMeasure_holds
  have A := admissible_principalSeries_complex (fun i => (a i).1) _ a1
  have A' := admissible_principalSeries_complex (fun i => (a' i).1) _ a1'
  obtain ⟨e, L⟩ := lim2 LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk psi LocalHarmonicAnalysis.Lr.inv big A A' l l'
  have iv : ∀ k u (x : ℂ), x ≠ 0 → (chC k u x)⁻¹ = chC (-k) (-u) x := fun k u x hx =>
    inv_eq_of_mul_eq_one_right ((chC_mul _ _ _ _ hx).trans (by simp [chC]))
  refine Multiset.ext.2 fun y => ?_
  have := lev a1 (f := fun i => if -(a i).2 + (-(a i).1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0)
    (f' := fun i => if -(a' i).2 + (-(a' i).1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0) (fun j b => by
      obtain ⟨F, f0, c, c'⟩ := L j b
      have := h5 j _ _ _ _ F f0 (coef_congr (fun _ => iv _ _) c) (coef_congr (fun _ => iv _ _) c')
      rw [← cnt_sum, ← cnt_sum, this]) y.2.re
  have k : ∀ b : ℤ × ℂ, (if b.2.re = y.2.re then if -b.2 + (-b.1 : ℤ) / 2 = -y.2 + (-y.1 : ℤ) / 2 then 1 else 0 else 0) =
      if b = y then 1 else 0 := fun b => by
    rw [← ite_and]
    refine if_congr ⟨fun ⟨p, q⟩ => ?_, by rintro rfl; simp⟩ rfl rfl
    have a := congrArg Complex.re q
    have c := congrArg Complex.im q
    simp [p] at a c
    exact Prod.ext a (Complex.ext p c)
  rw [cnt_sum, cnt_sum]
  simp only [k] at this
  refine this.trans (sum_congr rfl fun i _ => ?_)
  rw [congrFun e i, k]
theorem uqR {n : ℕ} {β β' : SymplecticTransfer.Blocks n} {a ε a' ε'} (a0 : InducedModule.Card β a) (a0' : InducedModule.Card β' a')
    (a1 : Antitone fun i => (a i).2) (a1' : Antitone fun i => (a' i).2)
    (l : InducedModule.SharesMatrixCoefficients (realStandardModule β a ε) (realStandardModule β' a' ε')) (l' : InducedModule.SharesMatrixCoefficients (realStandardModule β' a' ε') (realStandardModule β a ε)) :
    Finset.univ.val.map a = Finset.univ.val.map a' := by
  have h5 : RealCommonCoefficientExponents := zetaR iwasawaLebesgueMeasure_holds
  obtain ⟨S, A⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β a ε a0 a1
  obtain ⟨S', A'⟩ := LocalHarmonicAnalysis.Lr.admissible_real LocalHarmonicAnalysis.Lr.ext LocalHarmonicAnalysis.Lr.inv n β' a' ε' a0' a1'
  obtain ⟨e, L⟩ := lim2 LocalHarmonicAnalysis.Lr.ext mon LocalHarmonicAnalysis.Lr.gk psi LocalHarmonicAnalysis.Lr.inv big A A' l l'
  have iv : ∀ (β : SymplecticTransfer.Blocks n) a ε i (x : ℝ), x ≠ 0 → (realInducingCharacter β a ε i x)⁻¹ = chR (InducingCharacterData β a ε i).1 (-(InducingCharacterData β a ε i).2) x :=
    fun β a ε i x hx => inv_eq_of_mul_eq_one_right (by
      rw [realInducingCharacter_eq_realCharacter, chR_mul _ _ _ _ hx, realChar_congr_mod_two (e' := 0) (by omega) (add_neg_cancel _) hx]; simp [chR])
  have Z := fun j b => let ⟨F, f0, c, c'⟩ := L j b
    h5 j _ _ _ _ F f0 (coef_congr (fun _ => iv _ _ _ _) c) (coef_congr (fun _ => iv _ _ _ _) c')
  have key : ∀ (F : ℕ × ℂ → ℕ) (x : ℝ), (∀ j (b : Brk (fun i => (a (β.blk i)).2) j),
      ∑ i : Fin j, F (InducingCharacterData β a ε (Fin.castLE b.1 i)) = ∑ i : Fin j, F (InducingCharacterData β' a' ε' (Fin.castLE b.1 i))) →
      ∑ b, GG (fun y p => if y = x then F p else 0) (a b) (ε b) =
        ∑ b, GG (fun y p => if y = x then F p else 0) (a' b) (ε' b) := fun F x H => by
    rw [← sum_inducingCharacterData_eq_sum_blocks ε a0, ← sum_inducingCharacterData_eq_sum_blocks ε' a0']
    refine (lev A.anti (f := fun i => F (InducingCharacterData β a ε i)) (f' := fun i => F (InducingCharacterData β' a' ε' i)) H x).trans
      (sum_congr rfl fun i _ => ?_)
    rw [congrFun e i]
  refine ext2 (fun y => y.1.isRight) ?_ ?_
  · rintro ⟨_ | ⟨k, t⟩, x⟩ hy
    · simp at hy
    have := key (fun p => if -p.2 = -(x + t * Complex.I + ((k : ℕ) : ℂ) / 2) then 1 else 0) x fun j b => by
      rw [← cnt_sum, ← cnt_sum, (Z j b).1]
    simp only [GG1] at this
    rw [cnt_sum, cnt_sum]; exact this
  · rintro ⟨⟨d, t⟩ | _, x⟩ hy
    swap
    · simp at hy
    refine ⟨g2 d t x, ?_, ?_⟩
    · rintro ⟨c | c, y⟩ hz
      · exact if_congr Iff.rfl rfl rfl
      · simp at hz
    have := key (fun p => if ∃ m : ℤ, -p.2 + p.1 = (-(x + t * Complex.I) + d.toNat) + 2 * m then 1 else 0) x fun j b => by
      rw [← card_filter, ← card_filter]; exact (Z j b).2 _
    simp only [GG2] at this
    simp only [Multiset.map_map]; exact this
end InducedModule.LanglandsDataUniqueness
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.LanglandsDataUniqueness
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂ span_principalSeriesKFinite)
open AutomorphicRepresentationsGL.Loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem isFinitelyGeneratedGK_of_surjective {P P' : Submodule ℂ (GLFunction n 𝕜)} {A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜} (hP : IsGK P) (F : IsFinitelyGeneratedGK P)
    (h : IsGKModuleMap (.id _) P P' A) (s : ∀ f ∈ P', ∃ f' ∈ P, A f' = f) : IsFinitelyGeneratedGK P' := by
  obtain ⟨U, u1, u2, u3, u4⟩ := F
  have : FiniteDimensional ℂ (U.map A) := inferInstance
  refine ⟨U.map A, ?_, this, ?_, fun Q q1 q2 q3 => le_antisymm q1 fun f hf => ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (h f (u1 hf)).1
  · rintro k hk _ ⟨f, hf, rfl⟩
    exact ⟨rt k f, u3 k hk f hf, (h f (u1 hf)).2.1 k hk⟩
  · have e : P ⊓ Q.comap A = P := u4 _ inf_le_left (fun f hf => ?_) (le_inf u1 fun f hf => q3 ⟨f, hf, rfl⟩)
    · obtain ⟨f', h1, rfl⟩ := s f hf
      exact (e.ge h1).2
    · obtain ⟨a, b⟩ := hf
      obtain ⟨c, d, r, l⟩ := hP f a
      obtain ⟨-, -, r', l'⟩ := q2 _ b
      refine ⟨c, d, fun k hk => ⟨r k hk, ?_⟩, fun X => ⟨l X, ?_⟩⟩
      · show A (rt k f) ∈ Q
        rw [(h f a).2.1 k hk]; exact r' k hk
      · show A (lieDerivativeAlong (.id _) X f) ∈ Q
        rw [show A (lieDerivativeAlong (.id _) X f) = lieDerivativeAlong (.id _) X (A f) from funext fun g => (lD_eq_of_hasDerivAt ((h f a).2.2 X g)).symm]; exact l' X
theorem nrm_chR (e : Fin n → ℕ) (u : Fin n → ℂ) : Nrm (fun i => chR (e i) (u i)) fun i => (u i).re := fun a x hx => by
  rw [LocalHarmonicAnalysis.Lr.F.norm_realCharacter _ _ hx]; simp [LocalHarmonicAnalysis.Lr.dk]
theorem nrm_chC (k : Fin n → ℤ) (u : Fin n → ℂ) : Nrm (fun i => chC (k i) (u i)) fun i => (u i).re := fun a x hx => by
  rw [LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ hx, show LocalHarmonicAnalysis.Lr.dk ℂ = 2 from Complex.finrank_real_complex]; simp
theorem isFinitelyGeneratedGK_stdR (fl : Flat) (fg : PrincipalSeriesFinitelyGenerated) {β : SymplecticTransfer.Blocks n} {a ε} (c : Card β a) : IsFinitelyGeneratedGK (realStandardModule β a ε) := by
  obtain ⟨e, u, A, -, h, s⟩ := fl n β a ε c
  exact isFinitelyGeneratedGK_of_surjective LocalHarmonicAnalysis.Lr.D.isGK_PR (fg ℝ n _ _ (fun _ => LocalHarmonicAnalysis.Lr.P.qcR _ _) (nrm_chR e u)) h s
theorem gkC (χ : Fin n → ℂ → ℂ) : IsGK (PrincipalSeriesSubmodule₂ χ) := span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
theorem gkR {β : SymplecticTransfer.Blocks n} {a ε} : IsGK (realStandardModule β a ε) := realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard
end InducedModule.LanglandsDataUniqueness
namespace InducedModule
open LanglandsDataUniqueness
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂ span_principalSeriesKFinite)
open AutomorphicRepComparison (Fa Fin' IsIrreducibleAdelicSubquotient SubquotientReceivesModule)
theorem uqLoc : LocalParameterUniqueness := ⟨fun n β β' a ε a' ε' c c' x x' l l' => uqR c c' x x' l l', fun n a a' x x' l l' => uqC x x' l l'⟩
theorem parameterUniquenessImplication_holds : ParameterUniquenessImplication := fun fl fg l0 ul ug K _ _ n W V hS hF => by
  refine ⟨fun w φ φ' h h' => ?_, fun w φ φ' h h' => ?_⟩
  · obtain ⟨β, a, ε, c, x, rfl, r⟩ := h
    obtain ⟨β', a', ε', c', x', rfl, r'⟩ := h'
    have Q := (ug K n W V hS hF).1 w
    have qc : ∀ (β : SymplecticTransfer.Blocks n) a ε i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (chR (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1 (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2) := fun _ _ _ _ => LocalHarmonicAnalysis.Lr.P.qcR _ _
    obtain ⟨N, h1, h2, h3⟩ := Q _ _ gkR gkR (isFinitelyGeneratedGK_stdR fl fg c) r r'
    obtain ⟨N', h1', h2', h3'⟩ := Q _ _ gkR gkR (isFinitelyGeneratedGK_stdR fl fg c') r' r
    exact ul.1 n β β' a ε a' ε' c c' x x'
      (l0 ℝ n _ _ (fun i => ⟨qc β a ε i, qc β' a' ε' i⟩) _ (LocalHarmonicAnalysis.Lr.P.std_le β a ε) _ (LocalHarmonicAnalysis.Lr.P.std_le β' a' ε') gkR gkR N' h1' h2' h3')
      (l0 ℝ n _ _ (fun i => ⟨qc β' a' ε' i, qc β a ε i⟩) _ (LocalHarmonicAnalysis.Lr.P.std_le β' a' ε') _ (LocalHarmonicAnalysis.Lr.P.std_le β a ε) gkR gkR N h1 h2 h3)
  · obtain ⟨a, x, rfl, r⟩ := h
    obtain ⟨a', x', rfl, r'⟩ := h'
    rw [span_principalSeriesKFinite] at r r'
    have Q := (ug K n W V hS hF).2 w
    have fin : ∀ a : Fin n → ℤ × ℂ, IsFinitelyGeneratedGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := fun a =>
      fg ℂ n _ _ (fun _ => LocalHarmonicAnalysis.Lr.G.qcC _ _) (nrm_chC (fun i => (a i).1) fun i => (a i).2)
    have qc : ∀ (a : Fin n → ℤ × ℂ) i, LocalHarmonicAnalysis.Lr.IsQuasiCharacter₂ (chC (a i).1 (a i).2) := fun _ _ => LocalHarmonicAnalysis.Lr.G.qcC _ _
    obtain ⟨N, h1, h2, h3⟩ := Q _ _ (gkC _) (gkC _) (fin a) r r'
    obtain ⟨N', h1', h2', h3'⟩ := Q _ _ (gkC _) (gkC _) (fin a') r' r
    exact ul.2 n a a' x x'
      (l0 ℂ n _ _ (fun i => ⟨qc a i, qc a' i⟩) _ le_rfl _ le_rfl (gkC _) (gkC _) N' h1' h2' h3')
      (l0 ℂ n _ _ (fun i => ⟨qc a' i, qc a i⟩) _ le_rfl _ le_rfl (gkC _) (gkC _) N h1 h2 h3)
end InducedModule
end
end
