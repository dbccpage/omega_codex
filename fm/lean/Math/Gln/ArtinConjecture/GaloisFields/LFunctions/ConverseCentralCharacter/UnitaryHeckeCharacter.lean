import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseCentralCharacter.RealBlocks
set_option autoImplicit false
open NumberField Filter Complex
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers.N SymmetricPowerDeduction.Loc SolubleTowers.Cv SolubleTowers.SmallParameters
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArtinGalois.Par ArtinGalois.Pair
namespace ArtinGaloisProofs.ConverseArchimedeanParameters

def UnitaryHeckeCharacterOfDeterminant : Prop := ArtinGalois.LocalGlobalInputs.Lent2 → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.AutomorphicParameterComparison.Lent → ArtinGalois.AutomorphicParameterComparison.FamilyOperationsComparison → ArtinGalois.LocalGlobalCompatibilityInputs.Main → ArtinGalois.E.Ops →
  ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (k : Fld) [NumberField k] (F : Type) [Field F] [NumberField F] (σ : k ≃+* F) (n : ℕ) (φ : Fam F), φ.n = n + 1 →
  ArtinGalois.Par.Small φ → HasAutomorphicDeterminant r φ → ∀ (φX : AutomorphicRepresentation.Fam F φ.n) (φ₀ : TotallyRealAndCMFunctoriality.Fam k), ArtinGalois.ConverseCentralCharacter.ParFacts σ n φ φX φ₀ →
    ∃ ω : Hecke k, UH ω ∧ ArchimedeanWhittakerTheory.UHe ω ∧
      (∀ v D, IsLocalDatumOfParameter (ptV k v) (ψv v) (φ₀.fin v) D → (D.map R).sum = φ₀.fin v → ccM (D.bind supp) = lch ω v) ∧
      (∀ w (x : ℝˣ), (ω.re w x : ℂ) = AutomorphicRepresentationsGL.chR (if (detReal (φ₀.re w)).1 = 1 then 0 else 1) (detReal (φ₀.re w)).2 x) ∧
      ∀ w (z : ℂˣ), (ω.co w z : ℂ) = AutomorphicRepresentationsGL.chC (detComplex (φ₀.co w)).1 (detComplex (φ₀.co w)).2 z

theorem exists_complex_block_decomposition (m : ℕ) (P : Multiset (ℤ × ℂ)) (hm : P.card = m) (hs : ∀ c ∈ P, |c.2.re| < 1 / 2) :
    ∃ (l : Fin m → ℤ) (z : Fin m → ℂ), CyclicBaseChange.C.prC l z = P ∧ ∀ i, |(z i).re| < 1 / 2 := by
  obtain ⟨L, rfl⟩ : ∃ L : List (ℤ × ℂ), (L : Multiset (ℤ × ℂ)) = P := Quot.exists_rep P
  simp only [Multiset.coe_card] at hm
  subst hm
  refine ⟨fun i => (L.get i).1, fun i => (L.get i).2, ?_, fun i => hs _ (by simp)⟩
  unfold CyclicBaseChange.C.prC
  rw [Fin.univ_val_map]
  simp

theorem complexDet_principal {m : ℕ} (l : Fin m → ℤ) (z : Fin m → ℂ) : detComplex (CyclicBaseChange.C.prC l z) = (∑ i, l i, ∑ i, z i) := by
  unfold detComplex CyclicBaseChange.C.prC
  rw [← Finset.sum_eq_multiset_sum]
  ext <;> simp [Prod.fst_sum, Prod.snd_sum]

theorem realCharacter_eq_parity (N : ℕ) (u : ℂ) (x : ℝˣ) :
    AutomorphicRepresentationsGL.chR N u x = AutomorphicRepresentationsGL.chR (if (-1 : ℤ) ^ N = 1 then 0 else 1) u x := by
  have hx : (x : ℝ) ≠ 0 := x.ne_zero
  have s2 : ((SignType.sign (x : ℝ) : ℝ) : ℂ) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne hx with h | h
    · simp [sign_neg h]
    · simp [sign_pos h]
  unfold AutomorphicRepresentationsGL.chR
  rcases Nat.even_or_odd' N with ⟨t, rfl | rfl⟩
  · rw [if_pos (by rw [pow_mul]; simp), pow_mul, s2, one_pow, pow_zero]
  · rw [if_neg (by rw [pow_succ, pow_mul]; simp), pow_succ, pow_mul, s2, one_pow, one_mul, pow_one]


section place
variable {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] (σ : k ≃+* F)

theorem comp_emb (w : InfinitePlace k) :
    (w.embedding.comp σ.symm.toRingHom).comp σ.toRingHom = w.embedding := by
  ext x; simp

theorem re_place (φ : Fam F) (φ₀ : TotallyRealAndCMFunctoriality.Fam k)
    (h3 : ∀ (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) (h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal),
      φ₀.re ⟨_, h'⟩ = φ.re (InfinitePlace.mk τ) h) (w : RP k) :
    ∃ (w' : InfinitePlace F) (hw' : w'.IsReal), φ₀.re w = φ.re w' hw' := by
  set τ : F →+* ℂ := w.1.embedding.comp σ.symm.toRingHom with hτ
  have hmk : InfinitePlace.mk (τ.comp σ.toRingHom) = w.1 := by rw [hτ, comp_emb, InfinitePlace.mk_embedding]
  have h' : (InfinitePlace.mk (τ.comp σ.toRingHom)).IsReal := hmk ▸ w.2
  have hr : ComplexEmbedding.IsReal w.1.embedding := InfinitePlace.isReal_iff.1 w.2
  have h : (InfinitePlace.mk τ).IsReal := by
    rw [InfinitePlace.isReal_mk_iff]; exact hr.comp _
  have := h3 τ h h'
  rw [show (⟨_, h'⟩ : RP k) = w from Subtype.ext hmk] at this
  exact ⟨_, h, this⟩

theorem atEm_emb (φ₀ : TotallyRealAndCMFunctoriality.Fam k) (w : CP k) : AdmissibleField.In.atEm φ₀ w.1.embedding = φ₀.co w := by
  have hnr : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [InfinitePlace.mk_embedding]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  unfold AdmissibleField.In.atEm
  rw [dif_neg hnr, if_pos (by rw [InfinitePlace.mk_embedding])]
  congr 1
  exact Subtype.ext (InfinitePlace.mk_embedding _)

theorem co_place (φ : Fam F) (φ₀ : TotallyRealAndCMFunctoriality.Fam k)
    (h4 : ∀ (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsComplex), AdmissibleField.In.atEm φ₀ (τ.comp σ.toRingHom) =
      if τ = (InfinitePlace.mk τ).embedding then φ.co (InfinitePlace.mk τ) h else AdmissibleField.In.cjC (φ.co (InfinitePlace.mk τ) h))
    (w : CP k) :
    ∃ (w' : InfinitePlace F) (hw' : w'.IsComplex), φ₀.co w = φ.co w' hw' ∨ φ₀.co w = AdmissibleField.In.cjC (φ.co w' hw') := by
  set τ : F →+* ℂ := w.1.embedding.comp σ.symm.toRingHom with hτ
  have h : (InfinitePlace.mk τ).IsComplex := by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_mk_iff]
    intro hr
    have : ComplexEmbedding.IsReal w.1.embedding := by rw [← comp_emb σ w.1]; exact hr.comp _
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (InfinitePlace.isReal_iff.2 this)
  have := h4 τ h
  have e2 : AdmissibleField.In.atEm φ₀ (τ.comp σ.toRingHom) = φ₀.co w := by rw [hτ, comp_emb, atEm_emb]
  rw [e2] at this
  refine ⟨_, h, ?_⟩
  split_ifs at this
  · exact Or.inl this
  · exact Or.inr this
end place

theorem archOm_of (hB : UnitaryHeckeCharacterOfDeterminant) : ArtinGalois.ConverseCentralCharacter.CentralCharacterArchimedeanData := by
  unfold ArtinGalois.ConverseCentralCharacter.CentralCharacterArchimedeanData
  intro L2 Lc Le Bo Mn Op a ε r hL k _ F _ _ σ n φ hn hsm hdet φX φ₀ hPF
  obtain ⟨ω, hU, hUe, hcc, hre, hco⟩ := hB L2 Lc Le Bo Mn Op a ε r hL k F σ n φ hn hsm hdet φX φ₀ hPF
  obtain ⟨-, -, h3, h4, -, -⟩ := hPF
  have hR : ∀ w : RP k, ((φ₀.re w).map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = n + 1 ∧ ∀ c ∈ φ₀.re w, |c.2| < 1 / 2 := by
    intro w
    obtain ⟨w', hw', e⟩ := re_place σ φ φ₀ h3 w
    rw [e, ← hn]
    exact ⟨φ.dimR w' hw', (hsm.2.1 w' hw').1⟩
  have hC : ∀ w : CP k, (φ₀.co w).card = n + 1 ∧ ∀ c ∈ φ₀.co w, |c.2.re| < 1 / 2 := by
    intro w
    obtain ⟨w', hw', e | e⟩ := co_place σ φ φ₀ h4 w
    · rw [e, ← hn]
      exact ⟨φ.dimC w' hw', (hsm.2.2 w' hw').1⟩
    · rw [e, ← hn]
      refine ⟨by simp [AdmissibleField.In.cjC, φ.dimC w' hw'], ?_⟩
      intro c hc
      simp only [AdmissibleField.In.cjC, Multiset.mem_map] at hc
      obtain ⟨c', hc', rfl⟩ := hc
      exact (hsm.2.2 w' hw').1 c' hc'
  choose e kk c1 hbd hp2 hb1 hblk hd1 hd2 using fun w => exists_real_block_decomposition (n + 1) (φ₀.re w) (hR w).1 (hR w).2
  choose l c2 hpc hb2 using fun w => exists_complex_block_decomposition (n + 1) (φ₀.co w) (hC w).1 (hC w).2
  refine ⟨ω, e, l, kk, (c1, c2), hU, hUe, hcc, fun w i h => hbd w i h, fun w i j h hj => hp2 w i j h hj,
    fun i => ⟨fun w => hb1 w i, fun w => hb2 w i⟩, ?_, fun w => (hblk w).symm, fun w => (hpc w).symm⟩
  refine UnitaryWhittaker.ArchimedeanExponentAgreement.cen_of ω e l (ArchimedeanWhittakerTheory.R.bp kk (c1, c2)) (fun w x => ?_) (fun w x => ?_)
  · rw [hre w x, hd1 w, hd2 w, realCharacter_eq_parity (∑ a, e w a)]
    rfl
  · rw [hco w x, ← hpc w, complexDet_principal]
    rfl

end ArtinGaloisProofs.ConverseArchimedeanParameters
