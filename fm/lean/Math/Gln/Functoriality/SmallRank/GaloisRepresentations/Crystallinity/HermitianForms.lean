import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.ClassFieldTheory.CMExtension.ArtinMap
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.UnitaryTraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.UnitaryGroupStatement
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.HermitianTwoPlaceSignature
open UnitaryTraceFormula UnitaryTraceFormula.HermitianFormFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

section
open AutomorphyLiftingStatement DefiniteUnitaryGroup WeilDeligneTheory.F WeilDeligneTheory.A WithZero
theorem ex_z (hU : UnitaryLift.Unr E) (t : Eˣ) (ht : star (t : E) = t)
    (he : ∀ u, AutomorphyLiftingStatement.conjPlace E u = u → Even (log (u.valuation E (t : E)))) :
    ∃ z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ, star z.val * z.val = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) t := by
  obtain ⟨k, hk⟩ := UnitaryTraceComparison.CMClassFieldTheory.ad_norm (UnitaryLift.cA E) hU (Units.map (algebraMap E (AutomorphyLiftingStatement.Ad E)).toMonoidHom t) (by
    change (UnitaryLift.cA E).c (algebraMap E (AutomorphyLiftingStatement.Ad E) t) = algebraMap E (AutomorphyLiftingStatement.Ad E) t
    rw [(UnitaryLift.cA E).ext, show IsCMField.complexConj E t = t from ht]) fun u hu => by
    change Even (log (Valued.v (algebraMap E (Ew E u) (t : E))))
    rw [v_alg]
    exact he u hu
  exact ⟨k, hk.symm⟩
end

theorem ex_c2 (hU : UnitaryLift.Unr E) (i₀ i₁ : AutomorphicRepresentationsGL.CP E) (h : i₀ ≠ i₁) :
    ∃ (c : E) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ), star c = c ∧ c ≠ 0 ∧ star z.val * z.val = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) c ∧
      ∃ ρ : AutomorphicRepresentationsGL.CP E → ℝ, (∀ i, AutomorphicRepresentationsGL.coE i c = ρ i) ∧ ρ i₀ < 0 ∧ ρ i₁ < 0 ∧ ∀ i, i ≠ i₀ → i ≠ i₁ → 0 < ρ i := by
  have h' : i₀.1 ≠ i₁.1 := fun e => h (Subtype.ext e)
  let ε : (E →+* ℂ) → ℝ := fun φ => if InfinitePlace.mk φ = i₀.1 ∨ InfinitePlace.mk φ = i₁.1 then -1 else 1
  obtain ⟨t, η, t1, t2, t3, t4⟩ := UnitaryTraceComparison.CMClassFieldTheory.par_b hU (fun _ => 0) (by simp) ε
    (fun φ => by simp only [ε]; split_ifs <;> norm_num) (fun φ φ' e => by simp only [ε, e]) {i₀.1} (by simp)
  have he : ∀ u, AutomorphyLiftingStatement.conjPlace E u = u → Even (WithZero.log (u.valuation E (t : E))) := fun u hu => by simpa using t3 u hu
  have η1 : η = 1 := by
    refine t2.resolve_right fun e => UnitaryTraceComparison.CMClassFieldTheory.par_a hU (t : E) t.ne_zero t1 he {i₁.1} (by simp) fun φ => ?_
    have := t4 φ
    subst e
    simp only [ε, Finset.mem_singleton] at this ⊢
    by_cases a : InfinitePlace.mk φ = i₀.1
    · have b : InfinitePlace.mk φ ≠ i₁.1 := fun b => h' (a.symm.trans b)
      simpa [a, h'] using this
    · by_cases b : InfinitePlace.mk φ = i₁.1
      · simpa [b, h'.symm] using this
      · simpa [a, b] using this
  subst η1
  obtain ⟨z, hz⟩ := ex_z hU t t1 he
  have hm : ∀ i : AutomorphicRepresentationsGL.CP E, InfinitePlace.mk (AutomorphicRepresentationsGL.coE i) = i.1 := fun i => InfinitePlace.mk_embedding i.1
  have hs : ∀ i : AutomorphicRepresentationsGL.CP E, 0 < (AutomorphicRepresentationsGL.coE i (t : E)).re * ε (AutomorphicRepresentationsGL.coE i) := fun i => by simpa using t4 (AutomorphicRepresentationsGL.coE i)
  refine ⟨t, z, t1, t.ne_zero, hz, fun i => (AutomorphicRepresentationsGL.coE i (t : E)).re, fun i => ?_, ?_, ?_, fun i a b => ?_⟩
  · have e : star (AutomorphicRepresentationsGL.coE i (t : E)) = AutomorphicRepresentationsGL.coE i (t : E) := by rw [← complexEmbedding_star₂, t1]
    exact (Complex.conj_eq_iff_re.1 e).symm
  · have := hs i₀
    simp only [ε, hm] at this
    simpa using this
  · have := hs i₁
    simp only [ε, hm] at this
    simpa using this
  · have := hs i
    simp only [ε, hm] at this
    have a' : i.1 ≠ i₀.1 := fun e => a (Subtype.ext e)
    have b' : i.1 ≠ i₁.1 := fun e => b (Subtype.ext e)
    simpa [a', b'] using this

theorem ex_X2 {n : ℕ} (d : DiagonalHermitianEntries E n) (c : E) (z : (AutomorphicRepresentationsGL.FiniteAdeles₄ E)ˣ) (hz : star z.val * z.val = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) c)
    (hd : ∀ j, d.1 j = if j = 0 then c else 1) :
    ∃ X : SimpleTraceFormula.GF E (n + 1), X.valᴴ * X.val = (DiagonalFormMatrix d).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
  let f := algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := Matrix.diagonal fun j => if j = 0 then z.val else 1
  have hM : Mᴴ * M = (DiagonalFormMatrix d).map f := by
    simp only [M]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, DiagonalFormMatrix, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    simp only [hd, Pi.star_apply]
    split_ifs
    · exact hz
    · simp [f]
  have hDi : (DiagonalFormInverse d).map f * (DiagonalFormMatrix d).map f = 1 := by
    rw [← Matrix.map_mul, Di_mul_Dg_eq_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have l : ((DiagonalFormInverse d).map f * Mᴴ) * M = 1 := by rw [Matrix.mul_assoc, hM, hDi]
  exact ⟨⟨M, (DiagonalFormInverse d).map f * Mᴴ, mul_eq_one_comm.1 l, l⟩, hM⟩

theorem frm (hU : UnitaryLift.Unr E) (b : ℕ) (i₀ i₁ : AutomorphicRepresentationsGL.CP E) (h01 : i₀ ≠ i₁) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : Algebra E 𝔅) (_ : StarRing 𝔅) (_ : StarModule E 𝔅) (_ : FiniteDimensional E 𝔅)
    (A : Arc (E := E) 𝔅 (b + 1)) (q : HermitianMatrixFrame A), Emb A ∧ ∃ j₀ j₁, A.φ j₀ = AutomorphicRepresentationsGL.coE i₀ ∧ A.φ j₁ = AutomorphicRepresentationsGL.coE i₁ ∧ A.p j₀ = b ∧ A.p j₁ = b ∧
      ∀ j, j ≠ j₀ → j ≠ j₁ → ∀ p, A.sg j p = 1 := by
  obtain ⟨c, z, hc, c0, hz, ρ, hρ, hn₀, hn₁, hp⟩ := ex_c2 hU i₀ i₁ h01
  let d : DiagonalHermitianEntries E b := ⟨fun j => if j = 0 then c else 1, fun j => by
    beta_reduce; split_ifs <;> simp [hc], fun j => by
    beta_reduce; split_ifs <;> simp [c0]⟩
  have ρ0 : ∀ i, 0 < |ρ i| := fun i => abs_pos.2 (by
    by_cases h : i = i₀
    · rw [h]; exact hn₀.ne
    · by_cases h' : i = i₁
      · rw [h']; exact hn₁.ne
      · exact (hp i h h').ne')
  let r : AutomorphicRepresentationsGL.CP E → Fin (b + 1) → ℝ := fun i j => if j = 0 then √|ρ i| else 1
  have hr : ∀ i j, 0 < r i j := fun i j => by
    simp only [r]
    split_ifs
    · simpa using ρ0 i
    · simp
  let s : AutomorphicRepresentationsGL.CP E → Fin (b + 1) → ℤˣ := fun i j => if (i = i₀ ∨ i = i₁) ∧ j = 0 then -1 else 1
  have hs : ∀ i j, AutomorphicRepresentationsGL.coE i (d.1 j) = ((s i j : ℤ) : ℂ) * (r i j : ℂ) ^ 2 := fun i j => by
    simp only [d, r, s]
    by_cases hj : j = 0
    · simp only [hj, if_true, and_true, hρ]
      rw [← Complex.ofReal_pow, Real.sq_sqrt (abs_nonneg _)]
      by_cases h : i = i₀
      · subst h
        simp [abs_of_neg hn₀]
      · by_cases h' : i = i₁
        · subst h'
          simp [abs_of_neg hn₁]
        · simp [h, h', abs_of_pos (hp i h h')]
    · simp [hj]
  obtain ⟨X, hX⟩ := ex_X2 d c z hz fun _ => rfl
  have hcard : ∀ i, (i = i₀ ∨ i = i₁) → (Finset.univ.filter fun a => s i a = 1).card = b := fun i hi => by
    have e : (Finset.univ.filter fun a => s i a = 1) = Finset.univ.erase (0 : Fin (b + 1)) := Finset.ext fun a => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, s, hi]
      by_cases ha : a = 0 <;> simp [ha, Units.ext_iff]
    rw [e, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  refine ⟨TwistedInvolutionMatrixAlgebra d, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, arc r hr s hs,
    mf r hr s hs X hX, fun i => (congrArg InfinitePlace.embedding (InfinitePlace.mk_embedding (Subtype.val (p := _) i))).symm,
    i₀, i₁, rfl, rfl, hcard _ (Or.inl rfl), hcard _ (Or.inr rfl), fun i h h' p => ?_⟩
  show s i p = 1
  simp only [s]
  rw [if_neg fun e => e.1.elim h h']
end Crystallinity.HermitianTwoPlaceSignature
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.EvenRankHermitianForm
section
open UnitaryBaseChange LocalHarmonicAnalysis BaseChangeAndInduction SP UnitaryBaseChange.ArchimedeanProductCochain UnitaryTraceFormula
theorem prodE (hK : KugaInequality) (hI : IsotypicCasimirEigenvalue) (hCS : UnitaryFactorCohomology.CasimirScalarOnIrreducible) {N : ℕ} (hS : UnitarySymmetricSpaceOneFactor N) {I : Type} [Fintype I]
    [dec : DecidableEq I] (k : ℕ) (hV : UnitaryFactorCohomology.V2 N k) (sg : I → Fin N → ℤˣ)
    {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (a : I → Fin N → ℤ) (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i))
    (hAP : ∀ i, (IsArithmeticProgressionArrangement k fun t => -((a i t : ℂ) + AutomorphicRepresentationsGL.rhoB N t)) ∨ ∀ p, sg i p = 1) :
    ∃ (ι κ δ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ)
      (_ : DecidableEq δ) (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) (I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ) (D : ℕ),
      UnitarySymmetricSpaceAlgebraic sg ξ S w ∧ (∀ x i, S.r x i = (x i).1.val) ∧
      D = ∑ i, Fintype.card {p : Fin N × Fin N // sg i p.1 ≠ sg i p.2} / 2 ∧
      ∀ (X : SymplecticTransfer.URep (∀ i, UnitaryWhittaker.UC (sgM (sg i)))) (Y : ∀ i, SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM (sg i)))),
        (∀ j, Iso (Y j) ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (sgM (sg i))) j)
          (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (sgM (sg i))) j))) →
        ∀ c, IsHarmonicCochain₂ w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0 := by
  letI lo : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain rfl : dec = lo.toDecidableEq := Subsingleton.elim _ _
  choose ι κ f1 f2 f3 f4 S w sb B C hC hθ hs hell htr hI1 using fun i => hS (sg i) (d i) (ξ i) (a i) (hw i)
  letI : ∀ i, MeasurableSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => borel _
  haveI : ∀ i, BorelSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => ⟨rfl⟩
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Sym.pi S 1 (Or.inl rfl) hs, Sym.CoefficientSystem.pi S 1 (Or.inl rfl) hs w, ∑ i, Fintype.card (ι i) / 2,
    ⟨fun x => ?_, fun x => funext fun i => hθ i (x i), rfl, fun x hx h => ?_, fun x => ?_, ?_⟩,
    fun x i => (hC i).r_eq (x i), Finset.sum_congr rfl fun i _ => ?_, fun X Y hY c hc p hp => ?_⟩
  · rw [Sym.pi_mem_K]; exact forall_congr' fun i => (hC i).K_iff (x i)
  · exact Sym.pi_ell S 1 _ hs x fun i => hell i _ ((Sym.pi_mem_K S 1 _ hs).1 hx i) (h i)
  · rw [Sym.CoefficientSystem.pi_trace]; exact Finset.prod_congr rfl fun i _ => by rw [hI1, one_mul, htr]
  · rw [Sym.CoefficientSystem.pi_I]; exact pm_eq_one_of_forall_eq_one _ hI1
  · rw [(B i).card]
    exact congrArg (· / 2) (Fintype.card_congr (Equiv.subtypeEquivRight fun p => not_congr ((hC i).sg_eq p.1 p.2)))
  · choose c0 hc0 using fun i => hCS N (sg i) _ _ (S i) (hC i).r_eq (hC i).K_iff (Y i)
    refine deg S 1 _ hs w (ur X) hK c0 (fun i => hI _ _ _ _ (S i) (Y i) _ _ (hc0 i) (hY i)) (fun i e => ?_) c hc p hp
    rcases hAP i with h | h
    · exact hV _ _ _ _ _ _ (S i) (w i) (B i) (C i) (hC i) h (Y i) _ (e ▸ hc0 i) (hY i)
    · intro c _ p hp
      have z : Fintype.card (ι i) = 0 := by
        rw [(B i).card, Fintype.card_eq_zero_iff]
        exact ⟨fun p => p.2 (((hC i).sg_eq p.1.1 p.1.2).2 (by rw [h, h]))⟩
      have := Finset.card_le_univ p.1
      omega
end
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.AnisotropicLatticeDatum
def OnePlaceSignatureProperty (k₀ b : ℕ) : Prop := ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = b + 1 → ∀ i₀, A.p i₀ = 1 → (∃ i, i ≠ i₀) →
  (∀ i ≠ i₀, ∀ p, A.sg i p = 1) → ∀ l : AlgebraicWeight₂ A,
  (∃ (c : ℤ) (k : ℕ), k₀ ≤ k ∧ ∀ j : Fin N, l.a (A.φ i₀) j = c - ((k : ℤ) - 1) * j) → ∃ M, TrU M l
theorem gP1 (h0 : LocalInputs₃) (b : ℕ) (hb : Even b) : ∃ k₀, 1 ≤ k₀ ∧ OnePlaceSignatureProperty k₀ b := by
  have hG := UnitaryTraceFormula.gLU
  have hC : AnisotropicCocompactness := UnitaryTraceFormula.cOC
  obtain ⟨k1, h1⟩ := UnitaryFactorCohomology.V1_of UnitaryBaseChange.stV (b + 1)
  refine ⟨k1 + 1, by omega, fun E _ _ N 𝔅 _ _ _ _ _ A q hN hNb i₀ hp ⟨i1, hi1⟩ hall l ⟨c, k, hk, e'⟩ => ?_⟩
  subst hNb
  have hSo := h0.2.2.2.2.1
  have hS := hSo E 𝔅 (b + 1) A hN
  obtain ⟨-, -, lgH, lgF, -, lpF, -⟩ := hS
  haveI := ConjSelfDualComponents.locallyCompactGroup_archUnitary A
  haveI := ConjSelfDualComponents.locallyCompactGroup_archLinear A
  have hap : IsArithmeticProgressionArrangement k fun t => -((l.a (A.φ i₀) t : ℂ) + AutomorphicRepresentationsGL.rhoB (b + 1) t) := by
    refine ⟨-(c : ℝ) - (b : ℝ) / 2, finCongr (Fintype.card_fin _).symm, fun t => ?_⟩
    simp only [e', AutomorphicRepresentationsGL.rhoB, finCongr_apply_coe]
    push_cast
    ring
  obtain ⟨ι, κ, δ, _, _, _, _, _, _, S, w, D, hU, hr, hDe, hX⟩ := prodE kuga_inequality isotypic_casimir_eigenvalue UnitaryFactorCohomology.casimirScalarOnIrreducible_holds (unitarySymmetricSpace_one_factor _) k
    (UnitaryFactorCohomology.V2_of (h1 _ (by omega))) A.sg l.ξ (fun i => l.a (A.φ i)) l.hw fun i => by
      by_cases h : i = i₀
      · subst h; exact Or.inl hap
      · exact Or.inr (hall i h)
  obtain ⟨g, hset, hsmt, h𝒩, hθ, hcomp, hdg⟩ := hG h0 hC fla E (b + 1) 𝔅 A q hN ⟨i1, hall i1 hi1⟩ l ι κ δ S w hU hr
  have II : w.I * w.I = 1 := by rw [hU.I1, one_mul]
  obtain ⟨M, i, I, H, -, -, htr⟩ := aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition A.ArchimedeanUnitaryProduct _ ι κ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) δ g S w lpF hsmt II 1 id hset.th
  have hdeg : ∀ y p, p.1.card ≠ D → i y p = 0 := fun y p hp => HarmonicCochainDegreeSign.of_span H p (fun Zs hZ y hy => by
    obtain ⟨X, hXi, hO, hYs⟩ := hcomp Zs hZ
    choose Y hYi hYo using hYs
    exact hdg M i I H Zs X hZ hXi hO D (hX X Y hYo) y hy p hp) y
  have hDb : D = b := by
    rw [hDe, Finset.sum_eq_single i₀ (fun i _ h => ?_) (fun h => (h (Finset.mem_univ _)).elim),
      card_sign_ne_pairs_eq_two_mul (A.sg i₀) (by simp) hp]
    · omega
    · have : IsEmpty {p : Fin (b + 1) × Fin (b + 1) // A.sg i p.1 ≠ A.sg i p.2} :=
        ⟨fun p => p.2 (by rw [hall i h, hall i h])⟩
      simp
  have hI : I = 1 := by
    have := HarmonicCochainDegreeSign.I_eq g w hθ hU.s hU.I1 H D hdeg
    rwa [hDb, hb.neg_one_pow, one_smul] at this
  have := g.hf
  refine ⟨M, H.hm, fun μ hμ => ?_⟩
  obtain ⟨r, hr0, rfl⟩ := UnitaryTraceIdentity.haar_eq g.μf μ
  refine ⟨inferInstance, fun f hlcc reg => ?_⟩
  obtain ⟨prp, fin⟩ := h0.2.2.2.2.2 h0.2.2.2.1 hSo E (b + 1) 𝔅 A q hN
  obtain ⟨V, hV, hKV, hgeo⟩ := (UnitaryTraceFormula.geo eulerPoincare_lefschetz_one hSo E 𝔅 (b + 1) A hN prp fin _ ι κ δ).2 g S w _ hset f hlcc reg
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have key := (hid _ hlcc (by rw [h𝒩]; intro U hU; exact hU.elim)).symm.trans (hgeo Φ hΦ hsupp)
  rw [hI, one_mul] at key
  unfold trR
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf lpF M H.hm.1 _ hlcc r hr0, UnitaryTraceIdentity.finiteTrace_smul _ _ (by exact_mod_cast hr0), sigU_smul, AlgebraicWeight₂.χ, ← key]
end Crystallinity.EvenRankHermitianForm
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical ENNReal NNReal Matrix.Norms.Operator
open NumberField MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.HermitianTwoPlaceSignature
section
open UnitaryBaseChange LocalHarmonicAnalysis BaseChangeAndInduction SP UnitaryBaseChange.ArchimedeanProductCochain UnitaryTraceFormula
theorem prodE (hK : KugaInequality) (hI : IsotypicCasimirEigenvalue) (hCS : UnitaryFactorCohomology.CasimirScalarOnIrreducible) {N : ℕ} (hS : UnitarySymmetricSpaceOneFactor N) {I : Type} [Fintype I]
    [dec : DecidableEq I] (k : I → ℕ) (hV : ∀ i, UnitaryFactorCohomology.V2 N (k i)) (sg : I → Fin N → ℤˣ)
    {d : I → ℕ} (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ) (a : I → Fin N → ℤ) (hw : ∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i))
    (hAP : ∀ i, (IsArithmeticProgressionArrangement (k i) fun t => -((a i t : ℂ) + AutomorphicRepresentationsGL.rhoB N t)) ∨ ∀ p, sg i p = 1) :
    ∃ (ι κ δ : Type) (_ : Fintype ι) (_ : LinearOrder ι) (_ : Fintype κ) (_ : DecidableEq κ) (_ : Fintype δ)
      (_ : DecidableEq δ) (S : Sym (∀ i, UnitaryWhittaker.UC (sgM (sg i))) (I → Matrix (Fin N) (Fin N) ℂ) ι κ) (w : S.CoefficientSystem δ) (D : ℕ),
      UnitarySymmetricSpaceAlgebraic sg ξ S w ∧ (∀ x i, S.r x i = (x i).1.val) ∧
      D = ∑ i, Fintype.card {p : Fin N × Fin N // sg i p.1 ≠ sg i p.2} / 2 ∧
      ∀ (X : SymplecticTransfer.URep (∀ i, UnitaryWhittaker.UC (sgM (sg i)))) (Y : ∀ i, SymplecticTransfer.URep (UnitaryWhittaker.UC (sgM (sg i)))),
        (∀ j, Iso (Y j) ((ur X).comp (MonoidHom.mulSingle (fun i => UnitaryWhittaker.UC (sgM (sg i))) j)
          (continuous_mulSingle (A := fun i => UnitaryWhittaker.UC (sgM (sg i))) j))) →
        ∀ c, IsHarmonicCochain₂ w (ur X) c → ∀ p, p.1.card ≠ D → c p = 0 := by
  letI lo : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain rfl : dec = lo.toDecidableEq := Subsingleton.elim _ _
  choose ι κ f1 f2 f3 f4 S w sb B C hC hθ hs hell htr hI1 using fun i => hS (sg i) (d i) (ξ i) (a i) (hw i)
  letI : ∀ i, MeasurableSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => borel _
  haveI : ∀ i, BorelSpace (UnitaryWhittaker.UC (sgM (sg i))) := fun i => ⟨rfl⟩
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Sym.pi S 1 (Or.inl rfl) hs, Sym.CoefficientSystem.pi S 1 (Or.inl rfl) hs w, ∑ i, Fintype.card (ι i) / 2,
    ⟨fun x => ?_, fun x => funext fun i => hθ i (x i), rfl, fun x hx h => ?_, fun x => ?_, ?_⟩,
    fun x i => (hC i).r_eq (x i), Finset.sum_congr rfl fun i _ => ?_, fun X Y hY c hc p hp => ?_⟩
  · rw [Sym.pi_mem_K]; exact forall_congr' fun i => (hC i).K_iff (x i)
  · exact Sym.pi_ell S 1 _ hs x fun i => hell i _ ((Sym.pi_mem_K S 1 _ hs).1 hx i) (h i)
  · rw [Sym.CoefficientSystem.pi_trace]; exact Finset.prod_congr rfl fun i _ => by rw [hI1, one_mul, htr]
  · rw [Sym.CoefficientSystem.pi_I]; exact pm_eq_one_of_forall_eq_one _ hI1
  · rw [(B i).card]
    exact congrArg (· / 2) (Fintype.card_congr (Equiv.subtypeEquivRight fun p => not_congr ((hC i).sg_eq p.1 p.2)))
  · choose c0 hc0 using fun i => hCS N (sg i) _ _ (S i) (hC i).r_eq (hC i).K_iff (Y i)
    refine deg S 1 _ hs w (ur X) hK c0 (fun i => hI _ _ _ _ (S i) (Y i) _ _ (hc0 i) (hY i)) (fun i e => ?_) c hc p hp
    rcases hAP i with h | h
    · exact hV i _ _ _ _ _ _ (S i) (w i) (B i) (C i) (hC i) h (Y i) _ (e ▸ hc0 i) (hY i)
    · intro c _ p hp
      have z : Fintype.card (ι i) = 0 := by
        rw [(B i).card, Fintype.card_eq_zero_iff]
        exact ⟨fun p => p.2 (((hC i).sg_eq p.1.1 p.1.2).2 (by rw [h, h]))⟩
      have := Finset.card_le_univ p.1
      omega
end
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryTraceFormula UnitaryTraceFormula.AnisotropicLatticeDatum
theorem card_ne_sign_pairs {b : ℕ} (s : Fin (b + 1) → ℤˣ) (hp : (Finset.univ.filter fun a => s a = 1).card = b) :
    Fintype.card {p : Fin (b + 1) × Fin (b + 1) // s p.1 ≠ s p.2} = 2 * b := by
  have h1 : (Finset.univ.filter fun a => -s a = 1).card = 1 := by
    have e : (Finset.univ.filter fun a => -s a = 1) = Finset.univ.filter fun a => ¬ s a = 1 := Finset.filter_congr fun a _ => by
      rcases Int.units_eq_one_or (s a) with h | h <;> simp [h, Units.ext_iff]
    have c := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (b + 1)))) (fun a => s a = 1)
    rw [e]
    simp only [Finset.card_univ, Fintype.card_fin, hp] at c
    omega
  rw [← card_sign_ne_pairs_eq_two_mul (fun a => -s a) (fun a => by simp) h1]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun p => by simp)
theorem gP2 (h0 : LocalInputs₃) (b : ℕ) : ∃ k₀, 1 ≤ k₀ ∧ ForallCMAlgebraFrames fun E _ _ N 𝔅 _ _ _ _ _ A q => N = b + 1 → Emb A →
    ∀ (i₀ i₁ : AutomorphicRepresentationsGL.CP E) j₀ j₁, j₀ ≠ j₁ → A.φ j₀ = AutomorphicRepresentationsGL.coE i₀ → A.φ j₁ = AutomorphicRepresentationsGL.coE i₁ → A.p j₀ = b → A.p j₁ = b →
    (∃ j, j ≠ j₀ ∧ j ≠ j₁) → (∀ j, j ≠ j₀ → j ≠ j₁ → ∀ p, A.sg j p = 1) → ∀ l : AlgebraicWeight₂ A, Crystallinity.IsArithmeticProgressionAt k₀ (wt l) i₀ → Crystallinity.IsArithmeticProgressionAt k₀ (wt l) i₁ →
    ∃ M, TrU M l := by
  have hG := UnitaryTraceFormula.gLU
  have hC : AnisotropicCocompactness := UnitaryTraceFormula.cOC
  obtain ⟨k1, h1⟩ := UnitaryFactorCohomology.V1_of UnitaryBaseChange.stV (b + 1)
  refine ⟨k1 + 1, by omega, fun E _ _ N 𝔅 _ _ _ _ _ A q hN hNb hE i₀ i₁ j₀ j₁ hj hφ₀ hφ₁ hp₀ hp₁ ⟨i1, hi0, hi1⟩ hall l
    ⟨c, k, hk, e₀⟩ ⟨c', k', hk', e₁⟩ => ?_⟩
  subst hNb
  have hSo := h0.2.2.2.2.1
  have hS := hSo E 𝔅 (b + 1) A hN
  obtain ⟨-, -, lgH, lgF, -, lpF, -⟩ := hS
  haveI := ConjSelfDualComponents.locallyCompactGroup_archUnitary A
  haveI := ConjSelfDualComponents.locallyCompactGroup_archLinear A
  have hap : ∀ (j : A.I) (i : AutomorphicRepresentationsGL.CP E) (c : ℤ) (k : ℕ), A.φ j = AutomorphicRepresentationsGL.coE i → (∀ t : Fin (b + 1), wt l i t = c - ((k : ℤ) - 1) * t) →
      IsArithmeticProgressionArrangement k fun t => -((l.a (A.φ j) t : ℂ) + AutomorphicRepresentationsGL.rhoB (b + 1) t) := fun j i c k hj e' => by
    refine ⟨-(c : ℝ) - (b : ℝ) / 2, finCongr (Fintype.card_fin _).symm, fun t => ?_⟩
    have e2 : l.a (A.φ j) t = c - ((k : ℤ) - 1) * t := by rw [hj]; exact e' t
    simp only [e2, AutomorphicRepresentationsGL.rhoB, finCongr_apply_coe]
    push_cast
    ring
  let kf : A.I → ℕ := fun i => if i = j₀ then k else k'
  obtain ⟨ι, κ, δ, _, _, _, _, _, _, S, w, D, hU, hr, hDe, hX⟩ := prodE kuga_inequality isotypic_casimir_eigenvalue UnitaryFactorCohomology.casimirScalarOnIrreducible_holds (unitarySymmetricSpace_one_factor _) kf
    (fun i => UnitaryFactorCohomology.V2_of (h1 _ (by simp only [kf]; split_ifs <;> omega))) A.sg l.ξ (fun i => l.a (A.φ i)) l.hw fun i => by
      by_cases h : i = j₀
      · subst h
        exact Or.inl (by simpa [kf] using hap i i₀ c k hφ₀ e₀)
      · by_cases h' : i = j₁
        · subst h'
          exact Or.inl (by simpa [kf, h] using hap i i₁ c' k' hφ₁ e₁)
        · exact Or.inr (hall i h h')
  obtain ⟨g, hset, hsmt, h𝒩, hθ, hcomp, hdg⟩ := hG h0 hC fla E (b + 1) 𝔅 A q hN ⟨i1, hall i1 hi0 hi1⟩ l ι κ δ S w hU hr
  have II : w.I * w.I = 1 := by rw [hU.I1, one_mul]
  obtain ⟨M, i, I, H, -, -, htr⟩ := aut eulerPoincareExists_holds eulerPoincare_casimir_eigenvalue eulerPoincare_homotopic_id eulerPoincare_decomposition A.ArchimedeanUnitaryProduct _ ι κ (UnitaryBaseChange.FiniteAdelicUnitaryGroup₃ E 𝔅) δ g S w lpF hsmt II 1 id hset.th
  have hdeg : ∀ y p, p.1.card ≠ D → i y p = 0 := fun y p hp => HarmonicCochainDegreeSign.of_span H p (fun Zs hZ y hy => by
    obtain ⟨X, hXi, hO, hYs⟩ := hcomp Zs hZ
    choose Y hYi hYo using hYs
    exact hdg M i I H Zs X hZ hXi hO D (hX X Y hYo) y hy p hp) y
  have hDb : D = b + b := by
    rw [hDe, Finset.sum_eq_add j₀ j₁ hj (fun i _ h => ?_) (fun h => (h (Finset.mem_univ _)).elim)
      (fun h => (h (Finset.mem_univ _)).elim), card_ne_sign_pairs (A.sg j₀) hp₀, card_ne_sign_pairs (A.sg j₁) hp₁]
    · omega
    · have : IsEmpty {p : Fin (b + 1) × Fin (b + 1) // A.sg i p.1 ≠ A.sg i p.2} :=
        ⟨fun p => p.2 (by rw [hall i h.1 h.2, hall i h.1 h.2])⟩
      simp
  have hI : I = 1 := by
    have := HarmonicCochainDegreeSign.I_eq g w hθ hU.s hU.I1 H D hdeg
    rwa [hDb, (Even.add_self b).neg_one_pow, one_smul] at this
  have := g.hf
  refine ⟨M, H.hm, fun μ hμ => ?_⟩
  obtain ⟨r, hr0, rfl⟩ := UnitaryTraceIdentity.haar_eq g.μf μ
  refine ⟨inferInstance, fun f hlcc reg => ?_⟩
  obtain ⟨prp, fin⟩ := h0.2.2.2.2.2 h0.2.2.2.1 hSo E (b + 1) 𝔅 A q hN
  obtain ⟨V, hV, hKV, hgeo⟩ := (UnitaryTraceFormula.geo eulerPoincare_lefschetz_one hSo E 𝔅 (b + 1) A hN prp fin _ ι κ δ).2 g S w _ hset f hlcc reg
  obtain ⟨Φ, hΦ, hsupp, hid⟩ := htr V hV hKV
  have key := (hid _ hlcc (by rw [h𝒩]; intro U hU; exact hU.elim)).symm.trans (hgeo Φ hΦ hsupp)
  rw [hI, one_mul] at key
  unfold trR
  rw [HaarMeasureScaling.convolutionOperator_smul_measure g.μf lpF M H.hm.1 _ hlcc r hr0, UnitaryTraceIdentity.finiteTrace_smul _ _ (by exact_mod_cast hr0), sigU_smul, AlgebraicWeight₂.χ, ← key]
end Crystallinity.HermitianTwoPlaceSignature
end
end
section
open scoped NumberField Matrix Classical
open NumberField
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
theorem frameTwoNegativePlaces₂ : FrameTwoNegativePlaces := fun E _ _ _ hU b i₀ i₁ h => HermitianTwoPlaceSignature.frm hU b i₀ i₁ h
theorem gP2 : EulerPoincareTraceIsTraceReduction := fun h0 b => HermitianTwoPlaceSignature.gP2 h0 b
end Crystallinity
end
end
