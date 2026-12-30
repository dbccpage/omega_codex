import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.RealPlace
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem realGamma_mul_succ_eq_I_mul_complexGamma (e : ℕ) (u s : ℂ) : gR e u s * gR (e + 1) u s = I * gC 0 u s := by
  have h : I ^ (e % 2) * I ^ ((e + 1) % 2) = I := by
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · rw [h, show (e + 1) % 2 = 1 by omega]; simp
    · rw [h, show (e + 1) % 2 = 0 by omega]; simp
  have key : ∀ a b c d : ℂ, I ^ (e % 2) * a / c * (I ^ ((e + 1) % 2) * b / d) = I * (a * b / (c * d)) := fun a b c d => by
    calc _ = (I ^ (e % 2) * I ^ ((e + 1) % 2)) * (a * b / (c * d)) := by ring
      _ = _ := by rw [h]
  simp only [gR, gC, Int.natAbs_zero, pow_zero, one_mul, ← AutomorphicTensorProduct.ComplexGammaQuotient.iR_mul_iR_succ_eq_iC e]
  exact key _ _ _ _
theorem archFE_congr_of_meromorphic_eq {K : Type} [Field K] [NumberField K] {n : ℕ} {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ K (n + 1) → ℂ)} {ρ : Cusp K (Fin n)} {α : ℝ}
    {g₀ G : ℂ → ℂ} (hA : ArchFE 𝒲 ρ α g₀) (hG : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt G s) (e : MeromorphicEq g₀ G) :
    ArchFE 𝒲 ρ α G := by
  obtain ⟨w, c, w0, f, H⟩ := hA
  refine ⟨w, c, w0, f, fun ν hν W hW => ?_⟩
  obtain ⟨M, Md, m1, m2, m3⟩ := H ν hν W hW
  refine ⟨M, Md, m1, m2, fun s h1 h2 => ?_⟩
  have op : IsOpen {s : ℂ | α < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have c1 : ContinuousAt M s := (m1.1.differentiableAt (op.mem_nhds h1)).continuousAt
  have c2 : ContinuousAt (fun s => Md (1 - s)) s := by
    have : α < (1 - s).re := by simp; linarith
    have d := (m2.1.differentiableAt (op.mem_nhds this)).continuousAt
    exact ContinuousAt.comp (f := fun s : ℂ => 1 - s) d (by fun_prop)
  have c3 : ContinuousAt (fun s => G s * M s) s := (hG s h1 h2).mul c1
  have ev : ∀ᶠ t in 𝓝[≠] s, Md (1 - t) = G t * M t := by
    have s1 : ∀ᶠ t in 𝓝 s, α < t.re ∧ t.re < 1 - α := by
      filter_upwards [op.mem_nhds h1, (isOpen_lt Complex.continuous_re continuous_const).mem_nhds h2] with t a b
      exact ⟨a, b⟩
    filter_upwards [BaseChangeAndInduction.meromorphicEq_iff.1 e s, nhdsWithin_le_nhds s1] with t a b
    rw [m3 t b.1 b.2, a]
  exact tendsto_nhds_unique_of_eventuallyEq (c2.tendsto.mono_left nhdsWithin_le_nhds) (c3.tendsto.mono_left nhdsWithin_le_nhds) ev
theorem nz_ev {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : f ≠ 0) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  exact (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire hf (z := z) hz).ne
theorem xy_fin {x y G : ℂ → ℂ} (dx : Differentiable ℂ x) (dy : Differentiable ℂ y) (y0 : y ≠ 0) (e : MeromorphicEq (x / y) G) (s : ℂ)
    (hG : ContinuousAt G s) : x s = G s * y s := by
  have ev : ∀ᶠ t in 𝓝[≠] s, x t = G t * y t := by
    filter_upwards [BaseChangeAndInduction.meromorphicEq_iff.1 e s, BaseChangeAndInduction.ev_cod.1 (nz_ev dy y0) s] with t a b
    rw [← a, Pi.div_apply, div_mul_cancel₀ _ b]
  exact tendsto_nhds_unique_of_eventuallyEq (dx.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.mul dy.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds) ev
theorem re_zero {l : ℤ} {z : ℂ} (h1 : |z.re| < 1 / 2) (h2 : ∃ m : ℤ, 2 * (z + (l : ℂ) / 2).re = m) : z.re = 0 := by
  obtain ⟨m, hm⟩ := h2
  have e : 2 * z.re = ((m - l : ℤ) : ℝ) := by
    have : (z + (l : ℂ) / 2).re = z.re + (l : ℝ) / 2 := by simp
    rw [this] at hm
    push_cast; linarith
  rw [abs_lt] at h1
  have a : ((m - l : ℤ) : ℝ) < 1 := by linarith
  have b : (-1 : ℝ) < ((m - l : ℤ) : ℝ) := by linarith
  have a' : m - l < 1 := by exact_mod_cast a
  have b' : -1 < m - l := by exact_mod_cast b
  have : m - l = 0 := by omega
  rw [this] at e
  simpa using e
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem gP_eq_prod_gC [IsEmpty (RP K)] {m : ℕ} (e : RP K → Fin n → ℕ) (u l z) (e' : RP K → Fin m → ℕ) (u' l' z') (s : ℂ) :
    gP e u l z e' u' l' z' s = ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s := by
  simp [gP]
theorem ind_half [IsEmpty (CP K)] (π : Cusp K (Fin n)) (hT : TpA π) : ∃ (e : RP K → Fin n → ℕ) (u : RP K → Fin n → ℂ),
    RankinSelbergTheory.Ind π e u 0 0 ∧ ∀ w i, ∃ m : ℤ, 2 * (u w i).re = m := by
  have hr : ∀ w : RP K, ∃ (e : Fin n → ℕ) (u : Fin n → ℂ), (∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chR (e i) (u i)),
      IsGK P ∧ Maps (jR w) P π.1) ∧ ∀ i, ∃ m : ℤ, 2 * (u i).re = m := fun w => by
    obtain ⟨β, a, ε, -, -, he, m⟩ := (LocalHarmonicAnalysis.parR_iff π w _).2 rfl
    have hz : ∀ i, (a i).2 = 0 := fun i => hT.1 w _ ((LocalHarmonicAnalysis.parR_iff π w _).2 rfl) _ (by
      rw [he]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    refine ⟨fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1, fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2, ⟨_, ?_, Loc.realStandardModule_eq_span β a ε ▸ Loc.isLieKModule_span_standard, m⟩, fun i => ?_⟩
    · exact Submodule.span_le.2 fun _ h => Submodule.subset_span ((funext (LocalHarmonicAnalysis.Lr.G.realInducingCharacter_eq_realCharacter β a ε) :) ▸ h.1)
    · have h0 := hz (β.blk i)
      simp only [LocalHarmonicAnalysis.Lr.G.InducingCharacterData]
      rcases hh : a (β.blk i) with ⟨c | c, x⟩
      · rw [hh] at h0
        obtain rfl : x = 0 := h0
        exact ⟨0, by simp⟩
      · rw [hh] at h0
        obtain rfl : x = 0 := h0
        dsimp only
        split_ifs
        · exact ⟨((c.1 : ℕ) : ℤ), by simp; ring⟩
        · exact ⟨-((c.1 : ℕ) : ℤ), by simp; ring⟩
  choose e u h1 h2 using hr
  exact ⟨e, u, ⟨h1, fun w => isEmptyElim w⟩, h2⟩
end
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
section
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality.InductionCentralCharacter
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem const_eq {P κ : ℂ} {x y GT G0 G1 : ℂ → ℂ} {x' y' : ℕ → ℂ → ℂ} (dy : Differentiable ℂ y) (y0 : y ≠ 0)
    (dy' : ∀ j, Differentiable ℂ (y' j)) (y0' : ∀ j, y' j ≠ 0) (e : MeromorphicEq (x / y) GT) (e0 : MeromorphicEq (x' 0 / y' 0) G0)
    (e1 : MeromorphicEq (x' 1 / y' 1) G1) (m : BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero GT) (ek : MeromorphicEq (fun s => G0 s * G1 s) fun s => κ * GT s)
    (H : ∀ s, P * x s * ∏ j ∈ Finset.range 2, y' j s = (∏ j ∈ Finset.range 2, x' j s) * y s) : P = κ := by
  have ev : ∀ᶠ s in codiscrete ℂ, y s ≠ 0 ∧ y' 0 s ≠ 0 ∧ y' 1 s ≠ 0 ∧ GT s ≠ 0 ∧ (x / y) s = GT s ∧ (x' 0 / y' 0) s = G0 s ∧
      (x' 1 / y' 1) s = G1 s ∧ G0 s * G1 s = κ * GT s := by
    filter_upwards [nz_ev dy y0, nz_ev (dy' 0) (y0' 0), nz_ev (dy' 1) (y0' 1), m.ne, e, e0, e1, ek] with s a b c d f g h i
    exact ⟨a, b, c, d, f, g, h, i⟩
  obtain ⟨s, a, b, c, d, f, g, h, i⟩ := (BaseChangeAndInduction.ev_cod.1 ev 0).exists
  have hs := H s
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at hs
  rw [Pi.div_apply, div_eq_iff a] at f
  rw [Pi.div_apply, div_eq_iff b] at g
  rw [Pi.div_apply, div_eq_iff c] at h
  rw [f, g, h] at hs
  have : (P - κ) * (GT s * y s * y' 0 s * y' 1 s) = 0 := by linear_combination hs + (y s * y' 0 s * y' 1 s) * i
  rcases mul_eq_zero.1 this with t | t
  · exact sub_eq_zero.1 t
  · exact absurd t (mul_ne_zero (mul_ne_zero (mul_ne_zero d a) b) c)
theorem complexGamma_sign_mul {e : ℤ} (he : e = 1 ∨ e = -1) (x : ℤ) (u s : ℂ) : gC (e * x) u s = gC x u s := by
  rcases he with rfl | rfl
  · simp
  · rw [neg_one_mul, InductionCentralCharacter.complexGammaFactor_neg]
theorem embeddingSign_eq_one_or_neg_one {L : Type} [Field L] [NumberField L] (σ : L →+* ℂ) (w : CP L) : sg σ w = 1 ∨ sg σ w = -1 := by
  rw [sg]; split_ifs <;> simp
theorem rel_F {I : Type} [Fintype I] {l₁ l₂ : I → ℤ} {z₁ z₂ : I → ℂ} (hp : pE l₁ z₁ = pE l₂ z₂) (hq : parametersMinusHalfWeight l₁ z₁ = parametersMinusHalfWeight l₂ z₂) :
    MeromorphicEq (fun s => ∏ i, gC (l₁ i) (z₁ i) s) fun s => ∏ i, gC (l₂ i) (z₂ i) s :=
  (prod_F _ _).trans (by rw [hp, hq]; exact (prod_F _ _).symm)
theorem pE_neg_eq_qE {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ) : pE (fun i => -l i) z = parametersMinusHalfWeight l z := by
  simp [pE, parametersMinusHalfWeight, sub_eq_add_neg, neg_div]
theorem qE_neg_eq_pE {I : Type} [Fintype I] (l : I → ℤ) (z : I → ℂ) : parametersMinusHalfWeight (fun i => -l i) z = pE l z := by
  simp [pE, parametersMinusHalfWeight, sub_eq_add_neg, neg_div]
theorem pz_map_eq_pE {I : Type} [Fintype I] (A : I → ℤ × ℂ) :
    pz (Finset.univ.val.map A) = pE (fun i => (A i).1) fun i => (A i).2 := by
  simp [pz, pE, Multiset.map_map, Function.comp_def]
theorem qz_map_eq_qE {I : Type} [Fintype I] (A : I → ℤ × ℂ) :
    antiholomorphicExponents (Finset.univ.val.map A) = parametersMinusHalfWeight (fun i => (A i).1) fun i => (A i).2 := by
  simp [antiholomorphicExponents, parametersMinusHalfWeight, Multiset.map_map, Function.comp_def]
theorem pz_ngm_map_eq_qE {I : Type} [Fintype I] (A : I → ℤ × ℂ) : pz (BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map A)) = parametersMinusHalfWeight (fun i => (A i).1) fun i => (A i).2 := by
  rw [BaseChangeAndInduction.Ar.pPart_negWeight, qz_map_eq_qE]
section
variable {k k' : Fld} [NumberField k] [NumberField k'] [IsTotallyComplex k] [IsTotallyComplex k'] {n : ℕ}
theorem rel_c {h : k ≤ k'} {ρ : Cusp k (Fin n)} {T : Cusp k' (Fin n)} (hi : ∀ φ : k' →+* ℂ, T.inf φ = ρ.inf (φ.comp (incl h)))
    (u : CP k) (τ : k' →+* ℂ) (hτ : τ.comp (incl h) = u.1.embedding) (AT Aρ : Fin n → ℤ × ℂ)
    (hT : T.parC (pl τ) = Finset.univ.val.map AT) (hρ : ρ.parC u = Finset.univ.val.map Aρ) :
    pE (fun i => (AT i).1) (fun i => (AT i).2) = pE (fun i => sg τ (pl τ) * (Aρ i).1) (fun i => (Aρ i).2) ∧
    parametersMinusHalfWeight (fun i => (AT i).1) (fun i => (AT i).2) = parametersMinusHalfWeight (fun i => sg τ (pl τ) * (Aρ i).1) (fun i => (Aρ i).2) := by
  have f1 := hi τ
  have f2 := hi (conjugation₂ τ)
  rw [hτ] at f1
  rw [show (conjugation₂ τ).comp (incl h) = conjugation₂ u.1.embedding by rw [← hτ]; rfl] at f2
  have r1 : ρ.parameterAtEmbedding u.1.embedding = Finset.univ.val.map Aρ := by
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ ρ _ u (InfinitePlace.mk_embedding u.1), if_pos rfl, hρ]
  have r2 : ρ.parameterAtEmbedding (conjugation₂ u.1.embedding) = BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map Aρ) := by
    rw [← r1]; exact BaseChangeAndInduction.Ar.embeddingParam_conjugate₂ ρ _
  have t1 : T.parameterAtEmbedding τ = if τ = (pl τ).1.embedding then Finset.univ.val.map AT else BaseChangeAndInduction.Ar.negateWeights₃ (Finset.univ.val.map AT) := by
    rw [BaseChangeAndInduction.Ar.embeddingParam_eq_ite₂ T τ (pl τ) rfl, hT]
  have t2 : T.parameterAtEmbedding (conjugation₂ τ) = BaseChangeAndInduction.Ar.negateWeights₃ (T.parameterAtEmbedding τ) := BaseChangeAndInduction.Ar.embeddingParam_conjugate₂ T _
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, r1] at f1
  rw [BaseChangeAndInduction.Ar.infChar_eq_pPart_param, BaseChangeAndInduction.Ar.infChar_eq_pPart_param, r2, t2] at f2
  rw [sg]
  by_cases c : τ = (pl τ).1.embedding
  · rw [if_pos c] at t1 ⊢
    rw [t1] at f1 f2
    rw [pz_map_eq_pE, pz_map_eq_pE] at f1
    rw [pz_ngm_map_eq_qE, pz_ngm_map_eq_qE] at f2
    simpa using And.intro f1 f2
  · rw [if_neg c] at t1 ⊢
    rw [t1] at f1 f2
    rw [BaseChangeAndInduction.Ar.negMultiset_negMultiset, pz_map_eq_pE, pz_ngm_map_eq_qE] at f2
    rw [pz_ngm_map_eq_qE, pz_map_eq_pE] at f1
    have e1 : (fun i => (-1 : ℤ) * (Aρ i).1) = fun i => -(Aρ i).1 := by simp
    rw [e1, pE_neg_eq_qE, qE_neg_eq_pE]
    exact ⟨f2, f1⟩
end
end TotallyRealFunctoriality.InductionCentralCharacter
end
end
