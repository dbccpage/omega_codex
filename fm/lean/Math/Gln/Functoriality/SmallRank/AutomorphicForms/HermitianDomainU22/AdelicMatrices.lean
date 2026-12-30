import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.SiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.HermitianDomainU22.BorelElements
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem cplx (w : InfinitePlace F) : w.IsComplex := IsTotallyComplex.isComplex w

def infinitePlaceHom (w : InfinitePlace F) : AdeleRingProduct F →+* ℂ := eC ⟨w, cplx w⟩

theorem continuous_infinitePlaceHom₂ (w : InfinitePlace F) : Continuous (infinitePlaceHom w) := LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent _

def adelicMatrixAtPlace₂ (w : InfinitePlace F) (g : GL RankFourIndex (AdeleRingProduct F)) : Matrix RankFourIndex RankFourIndex ℂ := g.val.map (infinitePlaceHom w)

theorem adelicMatrixAtPlace_mul₂ (w : InfinitePlace F) (g h : GL RankFourIndex (AdeleRingProduct F)) : adelicMatrixAtPlace₂ w (g * h) = adelicMatrixAtPlace₂ w g * adelicMatrixAtPlace₂ w h := by
  simp only [adelicMatrixAtPlace₂, Units.val_mul]; exact Matrix.map_mul

theorem infinitePlaceHom_star₂ (w : InfinitePlace F) (x : AdeleRingProduct F) : infinitePlaceHom w (star x) = star (infinitePlaceHom w x) := rfl

theorem conjTranspose_map_infinitePlaceHom₂ (w : InfinitePlace F) (M : Matrix RankFourIndex RankFourIndex (AdeleRingProduct F)) : Mᴴ.map (infinitePlaceHom w) = (M.map (infinitePlaceHom w))ᴴ := by
  ext i j; simp [conjTranspose_apply, infinitePlaceHom_star₂]

theorem splitForm_map_infinitePlaceHom₂ (w : InfinitePlace F) : (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)).map (infinitePlaceHom w) = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [UnitaryLift.EvenFormMatrix, Sfm, Matrix.one_apply]

theorem matC_mul_splitForm_mul_conjTranspose (w : InfinitePlace F) (g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F))) :
    adelicMatrixAtPlace₂ w g.1 * Sfm ℂ * (adelicMatrixAtPlace₂ w g.1)ᴴ = Sfm ℂ := by
  have h := congrArg (fun M => M.map (infinitePlaceHom w)) g.2
  simp only [Matrix.map_mul, conjTranspose_map_infinitePlaceHom₂, splitForm_map_infinitePlaceHom₂] at h
  exact h

theorem matC_mul_conjTranspose_eq_one (w : InfinitePlace F) {k : GL RankFourIndex (AdeleRingProduct F)} (hk : k ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F RankFourIndex) :
    adelicMatrixAtPlace₂ w k * (adelicMatrixAtPlace₂ w k)ᴴ = 1 :=
  (LocalHarmonicAnalysis.FlathNumberField.mem_adelicMaximalCompact_iff.1 hk).1.2 ⟨w, cplx w⟩

theorem matC_rational_eq_map_embedding (w : InfinitePlace F) (γ : GL RankFourIndex F) :
    adelicMatrixAtPlace₂ w (GeneralLinearGroup.map (φK F) γ) = γ.val.map w.embedding := rfl

theorem infinitePlaceHom_eA_eq_exp (w : InfinitePlace F) (τ : ℝ) : infinitePlaceHom w (LocalHarmonicAnalysis.FlathNumberField.eA τ) = (Real.exp τ : ℂ) := rfl

theorem matC_eq_diagonal_exp (w : InfinitePlace F) {a : GL RankFourIndex (AdeleRingProduct F)} {t : RankFourIndex → ℝ}
    (ha : a.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : adelicMatrixAtPlace₂ w a = diagonal fun i => (Real.exp (t i) : ℂ) := by
  rw [adelicMatrixAtPlace₂, ha]; ext i j; by_cases h : i = j
  · subst h; simp [infinitePlaceHom_eA_eq_exp]
  · simp [h]

theorem up_blk (w : InfinitePlace F) {ω : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F))} (h : UnitaryWhittaker.Up (UnitaryWhittaker.unitaryDatumH F 2).wt ω) :
    (adelicMatrixAtPlace₂ w ω.1).toBlocks₂₁ = 0 ∧ adelicMatrixAtPlace₂ w ω.1 (Sum.inl 1) (Sum.inl 0) = 0 := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [toBlocks₂₁, adelicMatrixAtPlace₂, Matrix.map_apply, Matrix.of_apply, Matrix.zero_apply]
    rw [show ω.1.val (Sum.inr i) (Sum.inl j) = 0 from h _ _ (by
      have := i.2; have := j.2; simp only [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB, Sum.elim_inl, Sum.elim_inr]; omega), map_zero]
  · simp only [adelicMatrixAtPlace₂, Matrix.map_apply]
    rw [show ω.1.val (Sum.inl 1) (Sum.inl 0) = 0 from h _ _ (by simp [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB]), map_zero]

abbrev finPart : GL RankFourIndex (AdeleRingProduct F) →* GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))

theorem map_star_mul (f : AdeleRingProduct F →+* ℂ) (hf : ∀ x, f (star x) = star (f x)) (A B : Matrix RankFourIndex RankFourIndex (AdeleRingProduct F)) :
    (A * B * Aᴴ).map f = A.map f * B.map f * (A.map f)ᴴ := by
  rw [Matrix.map_mul, Matrix.map_mul]; congr 1; ext i j; simp [conjTranspose_apply, hf]

theorem glue (gw : InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ) (hg : ∀ w, gw w * Sfm ℂ * (gw w)ᴴ = Sfm ℂ) :
    ∃ g : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)), (∀ w, adelicMatrixAtPlace₂ w g.1 = gw w) ∧ finPart g.1 = 1 := by
  classical
  let G : Matrix RankFourIndex RankFourIndex (AdeleRingProduct F) := fun i j =>
    ((fun _ => if i = j then 1 else 0, fun c => gw c.1 i j), if i = j then 1 else 0)
  have hC : ∀ w : InfinitePlace F, G.map (infinitePlaceHom w) = gw w := fun w => by ext i j; rfl
  have hF : G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]
    by_cases h : i = j <;> simp [G, h, Matrix.one_apply]
  have hG : G * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) * Gᴴ = UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) := by
    refine Matrix.ext fun i j => ?_
    refine LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => absurd (cplx w.1) (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (fun w => ?_) ?_
    · have e := congrArg (fun M => M i j) (map_star_mul (infinitePlaceHom w.1) (infinitePlaceHom_star₂ w.1) G (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)))
      simp only [hC, splitForm_map_infinitePlaceHom₂, hg] at e
      have e2 := congrArg (fun M => M i j) (splitForm_map_infinitePlaceHom₂ (F := F) w.1)
      exact e.trans e2.symm
    · have e3 : Gᴴ.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) = (G.map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))ᴴ := by
        ext a b; rfl
      have e : (G * UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F) * Gᴴ).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) =
          (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)).map (RingHom.snd (ArchimedeanCompletionProduct F) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
        rw [Matrix.map_mul, Matrix.map_mul, e3, hF]; simp
      exact congrArg (fun M => M i j) e
  refine ⟨UnitaryLift.mkU UnitaryLift.evenFormMatrix_mul_self G hG, fun w => hC w, ?_⟩
  exact Units.ext (Matrix.ext fun i j => congrArg (fun M => M i j) hF)

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eR)
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

def BoundedDenominatorsOnCompacts (F : Type) [Field F] [NumberField F] : Prop := ∀ C : Set (GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F)), IsCompact C →
  ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ γ : GL RankFourIndex F, GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ ∈ C → ∀ i j,
    (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧ ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j

def BoundedDenominatorFiniteCosets₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (Γ : Subgroup (GL RankFourIndex F)) Λ n, Arith Γ Λ n → ∀ N : 𝓞 F, N ≠ 0 →
    ∃ G₁ : Finset (GL RankFourIndex F), (∀ g ∈ G₁, IsUni g) ∧ ∀ γ : GL RankFourIndex F, IsUni γ →
      (∀ i j, (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧ ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j) →
        ∃ g ∈ G₁, g⁻¹ * γ ∈ Γ

def IsBorelUnitary (M : Matrix RankFourIndex RankFourIndex ℂ) : Prop :=
  M.toBlocks₂₁ = 0 ∧ M (Sum.inl 1) (Sum.inl 0) = 0 ∧ M * Sfm ℂ * Mᴴ = Sfm ℂ

def InSiegelSet₂ (K : Set (InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ)) (c : ℝ) (ζ : PlacewiseMatrixTwo F) : Prop :=
  ∃ M ∈ K, ∃ s : Fin 2 → ℝ, -c ≤ s 1 ∧ s 1 - s 0 ≤ 2 * c ∧ ∀ w, ζ w = zetaPt (M w) s

def SiegelSetSequences₂ (F : Type) [Field F] [NumberField F] [IsCMField F] : Prop :=
  ∀ (K : Set (InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ)) (c : ℝ), IsCompact K → (∀ M ∈ K, ∀ w, IsBorelUnitary (M w)) →
    ∀ ζ : ℕ → PlacewiseMatrixTwo F, (∀ m, InSiegelSet₂ K c (ζ m)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ ζ₀, InDom ζ₀ ∧ Tendsto (ζ ∘ φ) atTop (𝓝 ζ₀)) ∨ ∃ δ, IsStandardSeq (ζ ∘ φ) δ)

theorem splitForm_mul_self₄ : Sfm ℂ * Sfm ℂ = 1 := UnitaryLift.evenFormMatrix_mul_self

theorem transpose_cmConj_map_embedding (γ : GL RankFourIndex F) (w : InfinitePlace F) :
    ((γ.val.map (cmConj F))ᵀ).map w.embedding = (γ.val.map w.embedding)ᴴ := by
  ext i j; simp [cmConj, conjTranspose_apply, IsCMField.complexEmbedding_complexConj]

omit [NumberField F] [IsCMField F] in
theorem splitForm_map_embedding₃ (w : InfinitePlace F) : (Sfm F).map w.embedding = Sfm ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Sfm, Matrix.one_apply]

theorem uni_of_place (γ : GL RankFourIndex F) (w : InfinitePlace F)
    (h : γ.val.map w.embedding * Sfm ℂ * (γ.val.map w.embedding)ᴴ = Sfm ℂ) : IsUni γ := by
  set M := γ.val.map w.embedding
  have h1 : M * (Sfm ℂ * Mᴴ * Sfm ℂ) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, splitForm_mul_self₄]
  have h2 : Mᴴ * Sfm ℂ * M = Sfm ℂ := by
    have h3 := mul_eq_one_comm.1 h1
    have h4 := congrArg (Sfm ℂ * ·) h3
    simp only [← Matrix.mul_assoc, splitForm_mul_self₄, Matrix.one_mul, Matrix.mul_one] at h4
    exact h4
  apply Matrix.map_injective w.embedding.injective
  show (((γ.val.map (cmConj F))ᵀ * Sfm F * γ.val)).map w.embedding = (Sfm F).map w.embedding
  rw [Matrix.map_mul, Matrix.map_mul, transpose_cmConj_map_embedding, splitForm_map_embedding₃]
  exact h2

theorem row_place {γ : GL RankFourIndex F} (hγ : IsUni γ) (w : InfinitePlace F) :
    γ.val.map w.embedding * Sfm ℂ * (γ.val.map w.embedding)ᴴ = Sfm ℂ := by
  set M := γ.val.map w.embedding
  have h0 : Mᴴ * Sfm ℂ * M = Sfm ℂ := by
    have := congrArg (fun A => A.map w.embedding) hγ
    simp only [Matrix.map_mul, transpose_cmConj_map_embedding, splitForm_map_embedding₃] at this
    exact this
  have h1 : (Sfm ℂ * Mᴴ * Sfm ℂ) * M = 1 := by
    rw [Matrix.mul_assoc (Sfm ℂ * Mᴴ), show Sfm ℂ * Mᴴ * (Sfm ℂ * M) = Sfm ℂ * (Mᴴ * Sfm ℂ * M) by
      simp only [Matrix.mul_assoc], h0, splitForm_mul_self₄]
  have h3 := mul_eq_one_comm.1 h1
  have h4 := congrArg (· * Sfm ℂ) h3
  simp only [Matrix.mul_assoc, splitForm_mul_self₄, Matrix.one_mul, Matrix.mul_one] at h4
  simpa only [Matrix.mul_assoc] using h4

theorem uni_inv {g : GL RankFourIndex F} (hg : IsUni g) : IsUni g⁻¹ := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace F) := inferInstance
  apply uni_of_place _ w
  set M := g.val.map w.embedding
  set Mi := (g⁻¹).val.map w.embedding
  have hM := row_place hg w
  have h1 : Mi * M = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have h2 : M * Mi = 1 := mul_eq_one_comm.1 h1
  have e : Mi * Sfm ℂ * Miᴴ = Mi * (M * Sfm ℂ * Mᴴ) * Miᴴ := by rw [hM]
  rw [e]
  calc Mi * (M * Sfm ℂ * Mᴴ) * Miᴴ = (Mi * M) * Sfm ℂ * (Mi * M)ᴴ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = Sfm ℂ := by rw [h1]; simp

theorem finPart_rational₂ (γ : GL RankFourIndex F) :
    finPart (GeneralLinearGroup.map (φK F) γ) = GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ := rfl

theorem finPart_eq_one_of_diagonal {a : GL RankFourIndex (AdeleRingProduct F)} {t : RankFourIndex → ℝ} (ha : a.val = diagonal fun i => LocalHarmonicAnalysis.FlathNumberField.eA (t i)) : finPart a = 1 := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  show (a.val i j).2 = (1 : Matrix RankFourIndex RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) i j
  rw [ha]; by_cases h : i = j
  · subst h; simp [LocalHarmonicAnalysis.FlathNumberField.eA]
  · simp [h]

theorem continuous_finPart₃ : Continuous (finPart (F := F)) := SymplecticTransfer.glMap_cont continuous_snd

theorem continuous_matC (w : InfinitePlace F) : Continuous fun g : GL RankFourIndex (AdeleRingProduct F) => adelicMatrixAtPlace₂ w g :=
  Units.continuous_val.matrix_map (continuous_infinitePlaceHom₂ w)

def archimedeanAdeleCharacter (w : InfinitePlace F) : ArchimedeanCompletionProduct F →ₐ[ℝ] ℂ :=
  (Pi.evalAlgHom ℝ (fun _ : AutomorphicRepresentationsGL.CP F => ℂ) ⟨w, cplx w⟩).comp (AlgHom.snd ℝ _ _)

theorem detProd_ne_zero₂ {h : PlacewiseMatrixTwo F} (hh : ∀ w, (h w).det ≠ 0) : detProd h ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w _ => hh w

theorem siegel_property_of_reductions₂ (hD : BoundedDenominatorsOnCompacts F) (hFin : BoundedDenominatorFiniteCosets₂ F) (hS : SiegelSetSequences₂ F) (hU : UnitaryLift.Unr F) : TSiegA F := by
  classical
  intro Γ Λ n hA
  obtain ⟨Ω, c, hΩ, hcov⟩ := UnitaryWhittaker.tSieg F RankFourIndex (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) (UnitaryWhittaker.unitaryDatumH F 2) hU
  let Φ : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) → (InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ) := fun ω w => adelicMatrixAtPlace₂ w ω.1
  have hΦ : Continuous Φ := continuous_pi fun w => (continuous_matC w).comp continuous_subtype_val
  have hBor : ∀ ω ∈ Ω, ∀ w, IsBorelUnitary (adelicMatrixAtPlace₂ w ω.1) := fun ω hω w =>
    ⟨(up_blk w (hΩ.2 ω hω)).1, (up_blk w (hΩ.2 ω hω)).2, matC_mul_splitForm_mul_conjTranspose w ω⟩
  have hK : ∀ M ∈ Φ '' Ω, ∀ w, IsBorelUnitary (M w) := by
    rintro M ⟨ω, hω, rfl⟩ w; exact hBor ω hω w
  obtain ⟨w0⟩ : Nonempty (InfinitePlace F) := inferInstance
  let C : Set (GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := (fun p : GL RankFourIndex (AdeleRingProduct F) × GL RankFourIndex (AdeleRingProduct F) => finPart p.1 * finPart p.2) ''
    ((Subtype.val '' Ω) ×ˢ (LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F RankFourIndex : Set (GL RankFourIndex (AdeleRingProduct F))))
  have hC : IsCompact C := ((hΩ.1.image continuous_subtype_val).prod (LocalHarmonicAnalysis.FlathNumberField.isCompact_adelicMaximalCompact₂ (archimedeanAdeleCharacter w0))).image
    ((continuous_finPart₃.comp continuous_fst).mul (continuous_finPart₃.comp continuous_snd))
  obtain ⟨N, hN, hNd⟩ := hD C hC
  obtain ⟨G₁, hG₁u, hG₁⟩ := hFin Γ Λ n hA N hN
  refine ⟨G₁.image (·⁻¹), {ζ | InSiegelSet₂ (Φ '' Ω) c ζ}, ⟨?_, ?_, ?_, fun ζ hζ => hS _ c (hΩ.1.image hΦ) hK ζ hζ⟩⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    exact uni_inv (hG₁u g' hg')
  · rintro ζ ⟨M, ⟨ω, hω, rfl⟩, s, -, -, hs⟩ w
    rw [hs w]; exact zetaPt_mem_domain _ (hBor ω hω w).1 (hBor ω hω w).2.2 s
  · intro Z hZ
    choose gw hgd hgu h hhd hh using fun w => secFrame (Z w) (hZ w)
    obtain ⟨g, hgC, hgF⟩ := glue gw hgu
    obtain ⟨γ', hγ', t, ω, hω, a, k, hk, he, ha, hcone⟩ := hcov g
    obtain ⟨γ, hγ⟩ := (Subgroup.mem_subgroupOf.1 hγ')
    have hk' : k.1 ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ F RankFourIndex := Subgroup.mem_subgroupOf.1 hk
    have hγu : IsUni γ := by
      apply uni_of_place γ w0
      have := matC_mul_splitForm_mul_conjTranspose w0 γ'
      rwa [← hγ, matC_rational_eq_map_embedding] at this
    have hfin : GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ ∈ C := by
      refine ⟨(ω.1, k.1), ⟨⟨ω, hω, rfl⟩, hk'⟩, ?_⟩
      have e := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) => finPart x.1) he
      simp only [Subgroup.coe_mul, map_mul, hgF, mul_one, finPart_eq_one_of_diagonal ha] at e
      rw [← finPart_rational₂, hγ, e]
    obtain ⟨r, hr, hrΓ⟩ := hG₁ γ hγu (hNd γ hfin)
    set s : Fin 2 → ℝ := fun i => t (Sum.inl i) - t (Sum.inr i)
    choose h3 h3d h3e using fun w => borel_diagonal_mul_baseFrame (adelicMatrixAtPlace₂ w ω.1) (hBor ω hω w).1 (hBor ω hω w).2.2 t
    choose h2 h2d h2e using fun w => k_base (adelicMatrixAtPlace₂ w k.1) (matC_mul_conjTranspose_eq_one w hk') (matC_mul_splitForm_mul_conjTranspose w k)
    refine ⟨r⁻¹ * γ, hrΓ, r⁻¹, Finset.mem_image_of_mem _ hr, fun w => zetaPt (adelicMatrixAtPlace₂ w ω.1) s,
      ⟨_, ⟨ω, hω, rfl⟩, s, ?_, ?_, fun w => rfl⟩, fun w => h3 w * h2 w * (h w)⁻¹, detProd_ne_zero₂ fun w => ?_, ?_⟩
    · have := hcone (Sum.inl 1) (Sum.inr 1) (by simp [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB])
      simp only [s]; linarith
    · have h1 := hcone (Sum.inl 0) (Sum.inl 1) (by simp [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB])
      have h2 := hcone (Sum.inr 1) (Sum.inr 0) (by simp [UnitaryWhittaker.unitaryDatumH, SymplecticTransfer.wtB])
      simp only [s]; linarith
    · rw [det_mul, det_mul]
      exact mul_ne_zero (mul_ne_zero (h3d w) (h2d w)) (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 (hhd w))).ne_zero
    · funext w
      have e1 : γ.val.map w.embedding * gw w = adelicMatrixAtPlace₂ w ω.1 * diagonal (fun i => (Real.exp (t i) : ℂ)) * adelicMatrixAtPlace₂ w k.1 := by
        have := congrArg (fun x : UnitaryLift.UG (UnitaryLift.EvenFormMatrix 2 (AdeleRingProduct F)) => adelicMatrixAtPlace₂ w x.1) he
        simp only [Subgroup.coe_mul, adelicMatrixAtPlace_mul₂] at this
        rw [← hγ, matC_rational_eq_map_embedding, hgC w, matC_eq_diagonal_exp w ha] at this
        exact this
      have e2 : γ.val.map w.embedding * Z w * h w = fromRows (zetaPt (adelicMatrixAtPlace₂ w ω.1) s) 1 * h3 w * h2 w := by
        rw [Matrix.mul_assoc, ← hh w, ← Matrix.mul_assoc, e1, Matrix.mul_assoc _ (adelicMatrixAtPlace₂ w k.1), h2e w,
          ← Matrix.mul_assoc, h3e w]
      have hu : IsUnit (h w).det := isUnit_iff_ne_zero.2 (hhd w)
      simp only [actF, changeFrame₃, standardFrame₂, Units.val_mul, Matrix.map_mul]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (fromRows _ _), ← Matrix.mul_assoc (fromRows _ _), ← e2]
      rw [Matrix.mul_assoc (γ.val.map w.embedding * Z w), Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
open AdelicSymplecticBasics (Pl toV)
variable {F : Type} [Field F] [NumberField F]

theorem exists_denominator_of_isCompact (K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) (hK : IsCompact K) :
    ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ x : F, algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x ∈ K → ∀ v : Pl F, ‖toV v ((N : F) * x)‖ ≤ 1 := by
  classical
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_subset_integralOutside_of_isCompact hK
  have hB : ∀ v : Pl F, ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ K, ‖AutomorphicRepresentationsGL.ev v y‖ ≤ B := fun v => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (AutomorphicRepresentationsGL.ev_cont v).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun y hy => (hB y hy).trans (le_max_left _ _)⟩
  choose B hB0 hBK using hB
  choose d hd0 hd using fun v : Pl F => SymplecticTransfer.exists_small v (B v)
  refine ⟨∏ v ∈ T, d v, Finset.prod_ne_zero_iff.2 fun v _ => hd0 v, fun x hx v => ?_⟩
  have hNle : ∀ u, ‖toV u ((∏ v ∈ T, d v : 𝓞 F) : F)‖ ≤ 1 := fun u => SymplecticTransfer.norm_toCompletion_integer_le_one _
  have hx' : ‖toV v x‖ = ‖AutomorphicRepresentationsGL.ev v (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ := by rw [AutomorphicRepresentationsGL.ev_alg]
  rw [map_mul, norm_mul]
  by_cases hv : v ∈ T
  · have e : ((∏ u ∈ T, d u : 𝓞 F) : F) = (d v : F) * ((∏ u ∈ T.erase v, d u : 𝓞 F) : F) := by
      rw [← Finset.mul_prod_erase T d hv]; push_cast; rfl
    rw [e, map_mul, norm_mul, hx']
    have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (∏ u ∈ T.erase v, d u)
    have h2 := hBK v _ hx
    have h3 := hd v
    calc ‖toV v (d v : F)‖ * ‖toV v ((∏ u ∈ T.erase v, d u : 𝓞 F) : F)‖ * ‖AutomorphicRepresentationsGL.ev v (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖
        ≤ ‖toV v (d v : F)‖ * 1 * B v := by gcongr
      _ ≤ 1 := by rw [mul_one]; exact h3
  · rw [hx']
    exact mul_le_one₀ (hNle v) (norm_nonneg _) (hT hx v hv)

theorem pden : BoundedDenominatorsOnCompacts F := by
  intro C hC
  let K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := ⋃ p : RankFourIndex × RankFourIndex, ((fun g : GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => g.val p.1 p.2) '' C ∪
    (fun g : GL RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F) => (g⁻¹).val p.1 p.2) '' C)
  have hK : IsCompact K := isCompact_iUnion fun p =>
    (hC.image ((Units.continuous_val (M := Matrix RankFourIndex RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2)).union
      (hC.image ((Units.continuous_coe_inv (M := Matrix RankFourIndex RankFourIndex (AutomorphicRepresentationsGL.FiniteAdeles₄ F))).matrix_elem p.1 p.2))
  obtain ⟨N, hN0, hN⟩ := exists_denominator_of_isCompact K hK
  refine ⟨N, hN0, fun γ hγ i j => ⟨LocalHarmonicAnalysis.Red.int_of (hN _ ?_), LocalHarmonicAnalysis.Red.int_of (hN _ ?_)⟩⟩
  · exact Set.mem_iUnion.2 ⟨(i, j), Or.inl ⟨_, hγ, rfl⟩⟩
  · refine Set.mem_iUnion.2 ⟨(i, j), Or.inr ⟨_, hγ, ?_⟩⟩
    show ((GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) γ)⁻¹).val i j = _
    rw [← map_inv]; rfl

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
variable {F : Type} [Field F] [NumberField F]

def IsIntegralVector₅ (v : RankFourIndex → F) : Prop := ∀ i, ∃ a : 𝓞 F, (a : F) = v i

theorem isIntegralVector_add₃ {u v : RankFourIndex → F} (hu : IsIntegralVector₅ u) (hv : IsIntegralVector₅ v) : IsIntegralVector₅ (u + v) := fun i => by
  obtain ⟨a, ha⟩ := hu i; obtain ⟨b, hb⟩ := hv i
  exact ⟨a + b, by rw [Pi.add_apply, ← ha, ← hb]; push_cast; rfl⟩

theorem isIntegralVector_smul₂ (a : 𝓞 F) {v : RankFourIndex → F} (hv : IsIntegralVector₅ v) : IsIntegralVector₅ ((a : F) • v) := fun i => by
  obtain ⟨b, hb⟩ := hv i
  exact ⟨a * b, by rw [Pi.smul_apply, smul_eq_mul, ← hb]; push_cast; rfl⟩

theorem isIntegralVector_smul_of_dvd₂ {d c : 𝓞 F} (h : d ∣ c) {v : RankFourIndex → F} (hv : IsIntegralVector₅ ((d : F) • v)) : IsIntegralVector₅ ((c : F) • v) := by
  obtain ⟨e, rfl⟩ := h
  have := isIntegralVector_smul₂ e hv
  rw [smul_smul, mul_comm] at this
  convert this using 2; push_cast; ring

theorem exists_integer_eq_mul (x : F) : ∃ d : 𝓞 F, d ≠ 0 ∧ ∃ a : 𝓞 F, (a : F) = d * x := by
  obtain ⟨a, d, hd, e⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  refine ⟨d, hd0, a, ?_⟩
  have hd' : algebraMap (𝓞 F) F d ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 F) F)]; exact hd0
  rw [← e, mul_div_cancel₀ _ hd']

theorem smul_O (a : 𝓞 F) (v : RankFourIndex → F) : a • v = (a : F) • v := by
  funext i; rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]; rfl

theorem lattice_exists_smul_isIntegralVector_of_fg (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hfg : Λ.FG) :
    ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ v ∈ Λ, IsIntegralVector₅ ((c : F) • v) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  choose d hd0 a ha using fun (s : RankFourIndex → F) (i : RankFourIndex) => exists_integer_eq_mul (s i)
  refine ⟨∏ s ∈ S, ∏ i, d s i, Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i _ => hd0 s i, ?_⟩
  intro v hv
  rw [← hS] at hv
  induction hv using Submodule.span_induction with
  | mem s hs =>
    intro i
    obtain ⟨e, he⟩ : d s i ∣ ∏ s ∈ S, ∏ i, d s i :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans (Finset.dvd_prod_of_mem _ hs)
    refine ⟨e * a s i, ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, he]; push_cast; linear_combination (e : F) * ha s i
  | zero => intro i; exact ⟨0, by simp⟩
  | add x y _ _ hx hy => rw [smul_add]; exact isIntegralVector_add₃ hx hy
  | smul r x _ hx => rw [smul_O, smul_comm]; exact isIntegralVector_smul₂ r hx

theorem coe_integer_smul_mem (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (d : 𝓞 F) {w : RankFourIndex → F} (hw : w ∈ Λ) : (d : F) • w ∈ Λ := by
  rw [← smul_O]; exact Λ.smul_mem d hw

theorem lattice_exists_smul_mem_of_span_eq_top (Λ : Submodule (𝓞 F) (RankFourIndex → F)) (hsp : Submodule.span F (Λ : Set (RankFourIndex → F)) = ⊤) :
    ∃ c : 𝓞 F, c ≠ 0 ∧ ∀ x, IsIntegralVector₅ x → (c : F) • x ∈ Λ := by
  classical
  let L' : Submodule F (RankFourIndex → F) :=
    { carrier := {v | ∃ d : 𝓞 F, d ≠ 0 ∧ (d : F) • v ∈ Λ}
      zero_mem' := ⟨1, one_ne_zero, by simpa using Λ.zero_mem⟩
      add_mem' := by
        rintro u v ⟨d1, h1, hu⟩ ⟨d2, h2, hv⟩
        refine ⟨d1 * d2, mul_ne_zero h1 h2, ?_⟩
        have e : ((d1 * d2 : 𝓞 F) : F) • (u + v) = (d2 : F) • ((d1 : F) • u) + (d1 : F) • ((d2 : F) • v) := by
          funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
        rw [e]; exact Λ.add_mem (coe_integer_smul_mem Λ d2 hu) (coe_integer_smul_mem Λ d1 hv)
      smul_mem' := by
        rintro f v ⟨d, hd, hv⟩
        obtain ⟨e, he, a, ha⟩ := exists_integer_eq_mul f
        refine ⟨e * d, mul_ne_zero he hd, ?_⟩
        have e2 : ((e * d : 𝓞 F) : F) • (f • v) = (a : F) • ((d : F) • v) := by
          funext i; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; rw [ha]; ring
        rw [e2]; exact coe_integer_smul_mem Λ a hv }
  have hle : Submodule.span F (Λ : Set (RankFourIndex → F)) ≤ L' :=
    Submodule.span_le.2 fun v hv => ⟨1, one_ne_zero, by simpa using hv⟩
  rw [hsp] at hle
  choose d hd0 hd using fun k : RankFourIndex => hle (Submodule.mem_top (x := Pi.single k (1 : F)))
  refine ⟨∏ k, d k, Finset.prod_ne_zero_iff.2 fun k _ => hd0 k, fun x hx => ?_⟩
  choose a ha using hx
  have e1 : ((∏ k, d k : 𝓞 F) : F) • x =
      ∑ k, ((a k * ∏ j ∈ Finset.univ.erase k, d j : 𝓞 F) : F) • ((d k : F) • Pi.single k (1 : F)) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_apply, Ne.symm hk])
      (by simp)]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    rw [← ha i, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i)]; push_cast; ring
  rw [e1]; exact Submodule.sum_mem _ fun k _ => coe_integer_smul_mem Λ _ (hd k)

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem isIntegralVector_mulVec₄ (A : Matrix RankFourIndex RankFourIndex (𝓞 F)) {x : RankFourIndex → F} (hx : IsIntegralVector₅ x) :
    IsIntegralVector₅ (A.map (fun a => (a : F)) *ᵥ x) := by
  choose x0 hx0 using hx
  intro i
  refine ⟨(A *ᵥ x0) i, ?_⟩
  simp only [mulVec, dotProduct, Matrix.map_apply, ← hx0]
  push_cast; rfl

theorem uni_mul {a b : GL RankFourIndex F} (ha : IsUni a) (hb : IsUni b) : IsUni (a * b) := by
  unfold IsUni at *
  rw [Units.val_mul, Matrix.map_mul, transpose_mul]
  calc (b.val.map (cmConj F))ᵀ * (a.val.map (cmConj F))ᵀ * Sfm F * (a.val * b.val)
      = (b.val.map (cmConj F))ᵀ * ((a.val.map (cmConj F))ᵀ * Sfm F * a.val) * b.val := by
        simp only [Matrix.mul_assoc]
    _ = Sfm F := by rw [ha, hb]

theorem step {Λ : Submodule (𝓞 F) (RankFourIndex → F)} {cA cB N : 𝓞 F} (hA : ∀ v ∈ Λ, IsIntegralVector₅ ((cA : F) • v))
    (hB : ∀ x, IsIntegralVector₅ x → (cB : F) • x ∈ Λ) (hcA : cA ≠ 0) (hN : N ≠ 0) (m : ℕ)
    (γ γ' : GL RankFourIndex F) (Bi : Matrix RankFourIndex RankFourIndex (𝓞 F)) (hBi : (N : F) • (γ'⁻¹).val = Bi.map (fun a => (a : F)))
    (b : Matrix RankFourIndex RankFourIndex (𝓞 F))
    (hb : (N : F) • (γ.val - γ'.val) = ((m : F) * cB * cA * N * N) • b.map (fun a => (a : F))) :
    ∀ v ∈ Λ, ∃ v' ∈ Λ, (γ'⁻¹ * γ).val *ᵥ v - v = m • v' := by
  intro v hv
  set u := (cA : F) • v with hu
  have hw : IsIntegralVector₅ (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)) :=
    isIntegralVector_mulVec₄ Bi (isIntegralVector_mulVec₄ b (hA v hv))
  refine ⟨(cB : F) • (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)), hB _ hw, ?_⟩
  have e0 : (γ'⁻¹ * γ).val *ᵥ v - v = (γ'⁻¹).val *ᵥ ((γ.val - γ'.val) *ᵥ v) := by
    have e1 : (γ'⁻¹).val * γ'.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, mulVec_mulVec, e1, one_mulVec, Units.val_mul]
  have hN' : (N : F) ≠ 0 := by exact_mod_cast hN
  have hcA' : (cA : F) ≠ 0 := by exact_mod_cast hcA
  have hk : (N : F) * N * cA ≠ 0 := mul_ne_zero (mul_ne_zero hN' hN') hcA'
  apply smul_right_injective _ hk
  simp only
  rw [e0]
  calc ((N : F) * N * cA) • ((γ'⁻¹).val *ᵥ ((γ.val - γ'.val) *ᵥ v))
      = ((N : F) • (γ'⁻¹).val) *ᵥ (((N : F) • (γ.val - γ'.val)) *ᵥ u) := by
        simp only [hu, smul_mulVec, mulVec_smul, smul_smul]; congr 1; ring
    _ = ((m : F) * cB * cA * N * N) • (Bi.map (fun a => (a : F)) *ᵥ (b.map (fun a => (a : F)) *ᵥ u)) := by
        rw [hBi, hb, smul_mulVec, mulVec_smul]
    _ = _ := by rw [← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]; congr 1; ring

theorem adelicMatrices_finiteness_holds : BoundedDenominatorFiniteCosets₂ F := by
  classical
  intro Γ Λ n hA N hN
  obtain ⟨m, hm, hcong⟩ := hA.cong
  obtain ⟨cA, hcA, hA'⟩ := lattice_exists_smul_isIntegralVector_of_fg Λ hA.fg
  obtain ⟨cB, hcB, hB'⟩ := lattice_exists_smul_mem_of_span_eq_top Λ hA.span
  set M : 𝓞 F := (m : 𝓞 F) * cB * cA * N * N with hMd
  have hm' : (m : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hM : M ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hm' hcB) hcA) hN) hN
  have : Finite (𝓞 F ⧸ Ideal.span {M}) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (by rwa [Ne, Ideal.span_singleton_eq_bot])
  let X := {γ : GL RankFourIndex F // IsUni γ ∧ ∀ i j, (∃ a : 𝓞 F, (a : F) = N * γ.val i j) ∧
    ∃ a : 𝓞 F, (a : F) = N * (γ⁻¹).val i j}
  let key : X → (RankFourIndex → RankFourIndex → 𝓞 F ⧸ Ideal.span {M}) := fun γ i j =>
    Ideal.Quotient.mk _ ((γ.2.2 i j).1.choose)
  let rep : Set.range key → GL RankFourIndex F := fun q => (q.2.choose).1
  have hfin : (Set.range rep).Finite := Set.finite_range rep
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro g hg
    obtain ⟨q, rfl⟩ := hfin.mem_toFinset.1 hg
    exact q.2.choose.2.1
  · intro γ hγu hγN
    let x : X := ⟨γ, hγu, hγN⟩
    let q : Set.range key := ⟨key x, x, rfl⟩
    refine ⟨rep q, hfin.mem_toFinset.2 ⟨q, rfl⟩, ?_⟩
    have hyx : key q.2.choose = key x := q.2.choose_spec
    set y := q.2.choose
    apply hcong _ (uni_mul (uni_inv y.2.1) hγu)
    obtain ⟨Bi, hBi⟩ : ∃ Bi : Matrix RankFourIndex RankFourIndex (𝓞 F), (N : F) • (y.1⁻¹).val = Bi.map (fun a => (a : F)) :=
      ⟨fun i j => (y.2.2 i j).2.choose, by
        ext i j; simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]; exact (y.2.2 i j).2.choose_spec.symm⟩
    have hdiff : ∀ i j, ∃ b : 𝓞 F, b * M = (x.2.2 i j).1.choose - (y.2.2 i j).1.choose := fun i j => by
      have := congrFun (congrFun hyx i) j
      exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 this.symm)
    choose b hb using hdiff
    refine step hA' hB' hcA hN m γ y.1 Bi hBi (fun i j => b i j) ?_
    ext i j
    have h1 := (x.2.2 i j).1.choose_spec
    have h2 := (y.2.2 i j).1.choose_spec
    have h3 := congrArg (fun z : 𝓞 F => (z : F)) (hb i j)
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul]
    simp only [hMd] at h3
    push_cast at h3
    rw [mul_sub, ← h1, ← h2, ← h3]
    show _ = (_ : F) * ((b i j : 𝓞 F) : F)
    ring

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel

theorem exists_subseq_tendsto_nhds_or_atTop (x : ℕ → ℝ) (a : ℝ) (ha : ∀ m, a ≤ x m) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ((∃ L, Tendsto (x ∘ φ) atTop (𝓝 L)) ∨ Tendsto (x ∘ φ) atTop atTop) := by
  by_cases h : ∃ B, ∃ᶠ m in atTop, x m ≤ B
  · obtain ⟨B, hB⟩ := h
    obtain ⟨φ, hφ, hφB⟩ := extraction_of_frequently_atTop hB
    obtain ⟨L, -, ψ, hψ, hL⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc a B) (x := x ∘ φ)
      fun n => ⟨ha _, hφB n⟩
    exact ⟨φ ∘ ψ, hφ.comp hψ, Or.inl ⟨L, hL⟩⟩
  · simp only [not_exists, Filter.not_frequently, not_le] at h
    exact ⟨id, strictMono_id, Or.inr (tendsto_atTop.2 fun B => (h B).mono fun m hm => hm.le)⟩

theorem zetaPt_apply₂ (M : Matrix RankFourIndex RankFourIndex ℂ) (s : Fin 2 → ℝ) (i j : Fin 2) :
    zetaPt M s i j = ∑ k, (-(M (Sum.inl i) (Sum.inl k) * (Real.exp (s k) : ℂ)) + M (Sum.inl i) (Sum.inr k)) *
      star (M (Sum.inl j) (Sum.inl k)) := by
  simp [zetaPt, mul_apply, toBlocks₁₁, toBlocks₁₂, conjTranspose_apply, diagonal_apply]

def zeroFirstExponent (s : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, s 1]

theorem zetaPt_eq_zeroFirstExponent_of_ne (M : Matrix RankFourIndex RankFourIndex ℂ) (h10 : M (Sum.inl 1) (Sum.inl 0) = 0) (s : Fin 2 → ℝ) (i j : Fin 2)
    (hij : ¬ (i = 0 ∧ j = 0)) : zetaPt M s i j = zetaPt M (zeroFirstExponent s) i j := by
  rw [zetaPt_apply₂, zetaPt_apply₂]
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, zeroFirstExponent]

theorem zetaPt_zero_zero (M : Matrix RankFourIndex RankFourIndex ℂ) (s : Fin 2 → ℝ) :
    zetaPt M s 0 0 = zetaPt M (zeroFirstExponent s) 0 0 - ((Complex.normSq (M (Sum.inl 0) (Sum.inl 0)) * (Real.exp (s 0) - 1) : ℝ) : ℂ) := by
  rw [zetaPt_apply₂, zetaPt_apply₂]
  simp only [Fin.sum_univ_two, zeroFirstExponent, Matrix.cons_val_zero, Matrix.cons_val_one, Real.exp_zero]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [Complex.star_def]
  ring

theorem posDef2 (A : Matrix (Fin 2) (Fin 2) ℂ) (hH : A.IsHermitian) (h0 : 0 < (A 0 0).re)
    (hd : Complex.normSq (A 0 1) < (A 0 0).re * (A 1 1).re) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hH fun x hx => ?_
  have him := hH.im_star_dotProduct_mulVec_self x
  have h10 : A 1 0 = star (A 0 1) := (hH.apply 1 0).symm
  have h00 : (A 0 0).im = 0 := by
    have := hH.apply 0 0; rw [Complex.star_def] at this; exact Complex.conj_eq_iff_im.1 this
  have h11 : (A 1 1).im = 0 := by
    have := hH.apply 1 1; rw [Complex.star_def] at this; exact Complex.conj_eq_iff_im.1 this
  have key : (star x ⬝ᵥ (A *ᵥ x)).re = (A 0 0).re * ((x 0).re ^ 2 + (x 0).im ^ 2) +
      (A 1 1).re * ((x 1).re ^ 2 + (x 1).im ^ 2) + 2 * ((x 0).re * ((A 0 1).re * (x 1).re - (A 0 1).im * (x 1).im) +
      (x 0).im * ((A 0 1).re * (x 1).im + (A 0 1).im * (x 1).re)) := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, h10, Complex.mul_re, Complex.mul_im, h00, h11]; ring
  rw [Complex.lt_def]
  refine ⟨?_, by simpa using him.symm⟩
  rw [Complex.zero_re, key]
  rw [Complex.normSq_apply] at hd
  set p := (A 0 0).re
  set r := (A 1 1).re
  set q1 := (A 0 1).re
  set q2 := (A 0 1).im
  set a1 := (x 0).re
  set a2 := (x 0).im
  set b1 := (x 1).re
  set b2 := (x 1).im
  have iden : p * (p * (a1 ^ 2 + a2 ^ 2) + r * (b1 ^ 2 + b2 ^ 2) + 2 * (a1 * (q1 * b1 - q2 * b2) + a2 * (q1 * b2 + q2 * b1)))
      = (p * a1 + (q1 * b1 - q2 * b2)) ^ 2 + (p * a2 + (q1 * b2 + q2 * b1)) ^ 2 +
        (p * r - (q1 * q1 + q2 * q2)) * (b1 ^ 2 + b2 ^ 2) := by ring
  by_cases hb : 0 < b1 ^ 2 + b2 ^ 2
  · have : 0 < p * (p * (a1 ^ 2 + a2 ^ 2) + r * (b1 ^ 2 + b2 ^ 2) +
        2 * (a1 * (q1 * b1 - q2 * b2) + a2 * (q1 * b2 + q2 * b1))) := by
      rw [iden]; have := mul_pos (sub_pos.2 hd) hb; positivity
    exact pos_of_mul_pos_right this h0.le
  · have hb1 : b1 = 0 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
    have hb2 : b2 = 0 := by nlinarith [sq_nonneg b1, sq_nonneg b2]
    have hx1 : x 1 = 0 := Complex.ext hb1 hb2
    have hx0 : x 0 ≠ 0 := fun h => hx (by funext i; fin_cases i <;> simp [h, hx1])
    have ha : 0 < a1 ^ 2 + a2 ^ 2 := by
      have := Complex.normSq_pos.2 hx0; rw [Complex.normSq_apply] at this; nlinarith
    rw [hb1, hb2]; nlinarith

theorem mul_diagonal_mul_conjTranspose_zero_zero (P : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℝ) :
    (P * diagonal (fun i => (d i : ℂ)) * Pᴴ) 0 0 = ((d 0 * Complex.normSq (P 0 0) + d 1 * Complex.normSq (P 0 1) : ℝ) : ℂ) := by
  simp [mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply]
  rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]; ring

theorem mul_diagonal_mul_conjTranspose_zero_one (P : Matrix (Fin 2) (Fin 2) ℂ) (h10 : P 1 0 = 0) (d : Fin 2 → ℝ) :
    (P * diagonal (fun i => (d i : ℂ)) * Pᴴ) 0 1 = P 0 1 * star (P 1 1) * (d 1 : ℂ) := by
  simp [mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply, h10]; ring

theorem mul_diagonal_mul_conjTranspose_one_one (P : Matrix (Fin 2) (Fin 2) ℂ) (h10 : P 1 0 = 0) (d : Fin 2 → ℝ) :
    (P * diagonal (fun i => (d i : ℂ)) * Pᴴ) 1 1 = ((d 1 * Complex.normSq (P 1 1) : ℝ) : ℂ) := by
  simp [mul_apply, Fin.sum_univ_two, diagonal_apply, conjTranspose_apply, h10]
  rw [Complex.normSq_eq_conj_mul_self]; ring

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel

theorem continuous_zetaPt₂ : Continuous (fun p : Matrix RankFourIndex RankFourIndex ℂ × (Fin 2 → ℝ) => zetaPt p.1 p.2) := by
  have e : (fun p : Matrix RankFourIndex RankFourIndex ℂ × (Fin 2 → ℝ) => zetaPt p.1 p.2) = fun p => fun i j =>
      ∑ k, (-(p.1 (Sum.inl i) (Sum.inl k) * (Real.exp (p.2 k) : ℂ)) + p.1 (Sum.inl i) (Sum.inr k)) *
        star (p.1 (Sum.inl j) (Sum.inl k)) := by
    funext p; funext i j; exact zetaPt_apply₂ p.1 p.2 i j
  rw [e]
  refine continuous_pi fun i => continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_
  have h1 : ∀ a b : RankFourIndex, Continuous fun p : Matrix RankFourIndex RankFourIndex ℂ × (Fin 2 → ℝ) => p.1 a b := fun a b =>
    (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  have h2 : Continuous fun p : Matrix RankFourIndex RankFourIndex ℂ × (Fin 2 → ℝ) => (Real.exp (p.2 k) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_apply k).comp continuous_snd))
  exact (((h1 _ _).mul h2).neg.add (h1 _ _)).mul (h1 _ _).star

theorem zetaPt_sub_conjTranspose₂ (M : Matrix RankFourIndex RankFourIndex ℂ) (s : Fin 2 → ℝ) :
    zetaPt M s - (zetaPt M s)ᴴ = M.toBlocks₁₂ * M.toBlocks₁₁ᴴ - M.toBlocks₁₁ * M.toBlocks₁₂ᴴ := by
  have hd : (diagonal fun i => (Real.exp (s i) : ℂ))ᴴ = diagonal fun i => (Real.exp (s i) : ℂ) := by
    rw [diagonal_conjTranspose]; congr 1; funext i; exact Complex.conj_ofReal _
  rw [zetaPt, conjTranspose_mul, conjTranspose_add, conjTranspose_neg, conjTranspose_mul, hd,
    conjTranspose_conjTranspose, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_add, Matrix.mul_neg]
  simp only [Matrix.mul_assoc]; abel

theorem zetaPt_sub_conjTranspose_indep₂ (M : Matrix RankFourIndex RankFourIndex ℂ) (s t : Fin 2 → ℝ) :
    zetaPt M s - (zetaPt M s)ᴴ = zetaPt M t - (zetaPt M t)ᴴ := by rw [zetaPt_sub_conjTranspose₂, zetaPt_sub_conjTranspose₂]

theorem bdd_of_tendsto {ι : Type} [Fintype ι] (f : ℕ → ι → ℂ) (L : ι → ℂ)
    (h : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (L i))) : ∃ C : ℝ, ∀ n i, ‖f n i‖ ≤ C := by
  classical
  have hb : ∀ i, ∃ C : ℝ, ∀ n, ‖f n i‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 (Metric.isBounded_range_of_tendsto _ (h i))
    exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩
  choose C hC using hb
  refine ⟨∑ i, max (C i) 0, fun n i => (hC i n).trans ((le_max_left (C i) 0).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => max (C i) 0) (fun j _ => le_max_right _ _) (Finset.mem_univ i)

theorem shifted_minors_pos {α β γ d0 d1 R a g B T : ℝ} (ha : 0 < a) (hg : 0 < g) (hα : a ≤ α) (hγ : g ≤ γ) (hαB : α ≤ B)
    (hβ0 : 0 ≤ β) (hβB : β ≤ B) (hγB : γ ≤ B) (hT : 4 * |R| * B + 1 ≤ a * g * T) (hT2 : |R| + 1 ≤ a * T)
    (hT0 : 1 ≤ T) (h0 : T ≤ d0) (h1 : T ≤ d1) :
    0 < d0 * α + d1 * β - R ∧ β * γ * d1 ^ 2 < (d0 * α + d1 * β - R) * (d1 * γ - R) := by
  have hR := le_abs_self R
  have hR' := neg_abs_le R
  have hd0 : 0 < d0 := by linarith
  have hd1 : 0 < d1 := by linarith
  have hαpos : 0 < α := by linarith
  have hγpos : 0 < γ := by linarith
  constructor
  · nlinarith [mul_le_mul h0 hα ha.le hd0.le, mul_nonneg hd1.le hβ0]
  · have e : (d0 * α + d1 * β - R) * (d1 * γ - R) - β * γ * d1 ^ 2 = d0 * d1 * (α * γ) - R * (d0 * α + d1 * β + d1 * γ) + R ^ 2 := by
      ring
    have k1 : d0 * d1 * (a * g) ≤ d0 * d1 * (α * γ) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul hα hγ hg.le hαpos.le) (by positivity)
    have k2 : R * (d0 * α + d1 * β + d1 * γ) ≤ |R| * (d0 * B + 2 * (d1 * B)) := by
      have : d0 * α + d1 * β + d1 * γ ≤ d0 * B + 2 * (d1 * B) := by nlinarith
      calc R * (d0 * α + d1 * β + d1 * γ) ≤ |R| * (d0 * α + d1 * β + d1 * γ) :=
            mul_le_mul_of_nonneg_right hR (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left this (abs_nonneg R)
    have k3 : d0 * (a * g * T) + d1 * (a * g * T) ≤ 2 * (d0 * d1 * (a * g)) := by
      have hag : 0 ≤ a * g := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hd0.le hag), mul_le_mul_of_nonneg_left h0 (mul_nonneg hd1.le hag)]
    have k4 : d0 * (4 * |R| * B + 1) + d1 * (4 * |R| * B + 1) ≤ d0 * (a * g * T) + d1 * (a * g * T) := by
      nlinarith [mul_le_mul_of_nonneg_left hT hd0.le, mul_le_mul_of_nonneg_left hT hd1.le]
    have hB0 : 0 ≤ B := by linarith
    nlinarith [sq_nonneg R, abs_nonneg R, mul_nonneg (abs_nonneg R) hB0]

theorem diag_ne {M : Matrix RankFourIndex RankFourIndex ℂ} (hB : IsBorelUnitary M) :
    M (Sum.inl 0) (Sum.inl 0) ≠ 0 ∧ M (Sum.inl 1) (Sum.inl 1) ≠ 0 := by
  obtain ⟨h1, -⟩ := blk_rel M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂ (blk_eq M hB.1 ▸ hB.2.2)
  have hd := det_ne_of_mul h1
  rw [det_fin_two] at hd
  have h10 : M.toBlocks₁₁ 1 0 = 0 := hB.2.1
  rw [h10, mul_zero, sub_zero] at hd
  exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

theorem zetaPt_one_one_re_neg {M : Matrix RankFourIndex RankFourIndex ℂ} (hB : IsBorelUnitary M) (s : Fin 2 → ℝ) : (zetaPt M s 1 1).re < 0 := by
  have h := (zetaPt_mem_domain M hB.1 hB.2.2 s).diag_pos (i := 1)
  have h2 := (Complex.lt_def.1 h).1
  simp [conjTranspose_apply] at h2
  linarith

theorem posDef_neg_zetaPt_add_conjTranspose_sub {M : Matrix RankFourIndex RankFourIndex ℂ} (hB : IsBorelUnitary M) (s : Fin 2 → ℝ) (R : ℝ)
    (h0 : 0 < 2 * Real.exp (s 0) * Complex.normSq (M (Sum.inl 0) (Sum.inl 0)) +
      2 * Real.exp (s 1) * Complex.normSq (M (Sum.inl 0) (Sum.inl 1)) - R)
    (h1 : Complex.normSq (M (Sum.inl 0) (Sum.inl 1)) * Complex.normSq (M (Sum.inl 1) (Sum.inl 1)) *
      (2 * Real.exp (s 1)) ^ 2 < (2 * Real.exp (s 0) * Complex.normSq (M (Sum.inl 0) (Sum.inl 0)) +
      2 * Real.exp (s 1) * Complex.normSq (M (Sum.inl 0) (Sum.inl 1)) - R) *
      (2 * Real.exp (s 1) * Complex.normSq (M (Sum.inl 1) (Sum.inl 1)) - R)) :
    (-(zetaPt M s + (zetaPt M s)ᴴ) - (R : ℂ) • 1).PosDef := by
  rw [neg_zetaPt_add_conjTranspose₂ M hB.1 hB.2.2 s, smul_one_eq_diagonal]
  have h10 : M.toBlocks₁₁ 1 0 = 0 := hB.2.1
  set P := M.toBlocks₁₁ with hP
  have hH : (P * diagonal (fun i => ((2 * Real.exp (s i) : ℝ) : ℂ)) * Pᴴ - diagonal fun _ => (R : ℂ)).IsHermitian := by
    refine IsHermitian.sub (isHermitian_mul_mul_conjTranspose _ ?_) ?_
    · exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
    · exact isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  refine posDef2 _ hH ?_ ?_
  · rw [Matrix.sub_apply, mul_diagonal_mul_conjTranspose_zero_zero P (fun i => 2 * Real.exp (s i)), diagonal_apply_eq]
    simp only [Complex.sub_re, Complex.ofReal_re]
    exact h0
  · rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply, mul_diagonal_mul_conjTranspose_zero_zero P (fun i => 2 * Real.exp (s i)), mul_diagonal_mul_conjTranspose_zero_one P h10,
      mul_diagonal_mul_conjTranspose_one_one P h10]
    simp only [diagonal_apply_eq, diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide), sub_zero]
    rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def, Complex.normSq_conj]
    simp only [Complex.sub_re, Complex.ofReal_re]
    rw [show ∀ x y z : ℝ, x * y * (z * z) = x * y * z ^ 2 from fun x y z => by ring]
    exact h1

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField Matrix Filter Topology
open scoped ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformisedCompactification
namespace UnitaryTwoTwoBorel
variable {F : Type} [Field F] [NumberField F] [IsCMField F]

theorem s_tend {s : ℕ → Fin 2 → ℝ} {L0 L1 : ℝ} (h0 : Tendsto (fun n => s n 0) atTop (𝓝 L0))
    (h1 : Tendsto (fun n => s n 1) atTop (𝓝 L1)) : Tendsto s atTop (𝓝 ![L0, L1]) :=
  tendsto_pi_nhds.2 fun i => by fin_cases i; exacts [h0, h1]

theorem tendsto_zetaPt₂ {Mq : ℕ → Matrix RankFourIndex RankFourIndex ℂ} {Ml : Matrix RankFourIndex RankFourIndex ℂ} {sq : ℕ → Fin 2 → ℝ} {sl : Fin 2 → ℝ}
    (hM : Tendsto Mq atTop (𝓝 Ml)) (hs : Tendsto sq atTop (𝓝 sl)) :
    Tendsto (fun n => zetaPt (Mq n) (sq n)) atTop (𝓝 (zetaPt Ml sl)) := by
  have h := (continuous_zetaPt₂.tendsto' (Ml, sl) (zetaPt Ml sl) rfl).comp (hM.prodMk_nhds hs)
  exact h

theorem ent_tend {f : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {l : Matrix (Fin 2) (Fin 2) ℂ} (h : Tendsto f atTop (𝓝 l))
    (i j : Fin 2) : Tendsto (fun n => f n i j) atTop (𝓝 (l i j)) :=
  ((continuous_apply j).tendsto _).comp (((continuous_apply i).tendsto _).comp h)

theorem tendsto_zeroFirstExponent {s : ℕ → Fin 2 → ℝ} {L1 : ℝ} (h1 : Tendsto (fun n => s n 1) atTop (𝓝 L1)) :
    Tendsto (fun n => zeroFirstExponent (s n)) atTop (𝓝 ![0, L1]) :=
  s_tend (s := fun n => zeroFirstExponent (s n)) (by simp [zeroFirstExponent]) (by simpa [zeroFirstExponent] using h1)

theorem isKlingenStandardSeq_zetaPt (Mq : ℕ → InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ) (Ml : InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ)
    (hM : ∀ w, Tendsto (fun n => Mq n w) atTop (𝓝 (Ml w))) (hB : ∀ n w, IsBorelUnitary (Mq n w)) (hBl : ∀ w, IsBorelUnitary (Ml w))
    (sq : ℕ → Fin 2 → ℝ) (L1 : ℝ) (h0 : Tendsto (fun n => sq n 0) atTop atTop)
    (h1 : Tendsto (fun n => sq n 1) atTop (𝓝 L1)) :
    IsKlingenStandardSeq (fun n w => zetaPt (Mq n w) (sq n)) (fun w => zetaPt (Ml w) ![0, L1] 1 1) := by
  have hΨ : ∀ w, Tendsto (fun n => zetaPt (Mq n w) (zeroFirstExponent (sq n))) atTop (𝓝 (zetaPt (Ml w) ![0, L1])) :=
    fun w => tendsto_zetaPt₂ (hM w) (tendsto_zeroFirstExponent h1)
  obtain ⟨C, hC⟩ := bdd_of_tendsto (ι := InfinitePlace F × Fin 2 × Fin 2)
    (fun n p => zetaPt (Mq n p.1) (zeroFirstExponent (sq n)) p.2.1 p.2.2) (fun p => zetaPt (Ml p.1) ![0, L1] p.2.1 p.2.2)
    (fun p => ent_tend (hΨ p.1) p.2.1 p.2.2)
  refine ⟨fun n w => zetaPt_mem_domain _ (hB n w).1 (hB n w).2.2 _, fun w => zetaPt_one_one_re_neg (hBl w) _, fun w => ?_,
    ⟨C, fun n w => ⟨?_, ?_, ?_⟩⟩, fun w => ?_⟩
  · refine (ent_tend (hΨ w) 1 1).congr fun n => ?_
    exact (zetaPt_eq_zeroFirstExponent_of_ne _ (hB n w).2.1 _ 1 1 (by decide)).symm
  · rw [zetaPt_eq_zeroFirstExponent_of_ne _ (hB n w).2.1 _ 0 1 (by decide)]; exact hC n (w, 0, 1)
  · rw [zetaPt_eq_zeroFirstExponent_of_ne _ (hB n w).2.1 _ 1 0 (by decide)]; exact hC n (w, 1, 0)
  · rw [zetaPt_zero_zero]
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact (Complex.abs_im_le_norm _).trans (hC n (w, 0, 0))
  · have hre : Tendsto (fun n => (zetaPt (Mq n w) (zeroFirstExponent (sq n)) 0 0).re) atTop (𝓝 ((zetaPt (Ml w) ![0, L1] 0 0).re)) :=
      (Complex.continuous_re.tendsto _).comp (ent_tend (hΨ w) 0 0)
    have hα : Tendsto (fun n => Complex.normSq (Mq n w (Sum.inl 0) (Sum.inl 0))) atTop
        (𝓝 (Complex.normSq (Ml w (Sum.inl 0) (Sum.inl 0)))) :=
      (Complex.continuous_normSq.tendsto _).comp
        (((continuous_apply _).tendsto _).comp (((continuous_apply _).tendsto _).comp (hM w)))
    have hαp : 0 < Complex.normSq (Ml w (Sum.inl 0) (Sum.inl 0)) := Complex.normSq_pos.2 (diag_ne (hBl w)).1
    have hexp : Tendsto (fun n => Real.exp (sq n 0) - 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp h0)
    have hprod := hre.add_atBot (tendsto_neg_atTop_atBot.comp (hα.pos_mul_atTop hαp hexp))
    refine hprod.congr fun n => ?_
    rw [zetaPt_zero_zero (Mq n w) (sq n)]
    simp only [Function.comp, Complex.sub_re, Complex.ofReal_re]
    ring

theorem tendsto_normSq_entry {Mq : ℕ → Matrix RankFourIndex RankFourIndex ℂ} {Ml : Matrix RankFourIndex RankFourIndex ℂ} (hM : Tendsto Mq atTop (𝓝 Ml)) (a b : RankFourIndex) :
    Tendsto (fun n => Complex.normSq (Mq n a b)) atTop (𝓝 (Complex.normSq (Ml a b))) :=
  (Complex.continuous_normSq.tendsto _).comp (((continuous_apply b).tendsto _).comp (((continuous_apply a).tendsto _).comp hM))

theorem isSiegelStandardSeq_zetaPt (Mq : ℕ → InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ) (Ml : InfinitePlace F → Matrix RankFourIndex RankFourIndex ℂ)
    (hM : ∀ w, Tendsto (fun n => Mq n w) atTop (𝓝 (Ml w))) (hB : ∀ n w, IsBorelUnitary (Mq n w)) (hBl : ∀ w, IsBorelUnitary (Ml w))
    (sq : ℕ → Fin 2 → ℝ) (h0 : Tendsto (fun n => sq n 0) atTop atTop)
    (h1 : Tendsto (fun n => sq n 1) atTop atTop) : IsSiegelStandardSeq (fun n w => zetaPt (Mq n w) (sq n)) := by
  refine ⟨fun n w => zetaPt_mem_domain _ (hB n w).1 (hB n w).2.2 _, ?_, fun w R => ?_⟩
  · have hz : ∀ w, Tendsto (fun n => zetaPt (Mq n w) 0 - (zetaPt (Mq n w) 0)ᴴ) atTop
        (𝓝 (zetaPt (Ml w) 0 - (zetaPt (Ml w) 0)ᴴ)) := fun w => by
      have h := tendsto_zetaPt₂ (hM w) (tendsto_const_nhds (x := (0 : Fin 2 → ℝ)))
      exact h.sub (((continuous_id.matrix_conjTranspose).tendsto _).comp h)
    obtain ⟨C, hC⟩ := bdd_of_tendsto (ι := InfinitePlace F × Fin 2 × Fin 2)
      (fun n p => (zetaPt (Mq n p.1) 0 - (zetaPt (Mq n p.1) 0)ᴴ) p.2.1 p.2.2) _ (fun p => ent_tend (hz p.1) p.2.1 p.2.2)
    exact ⟨C, fun n w i j => by rw [zetaPt_sub_conjTranspose_indep₂ _ (sq n) 0]; exact hC n (w, i, j)⟩
  · have hα := tendsto_normSq_entry (hM w) (Sum.inl 0) (Sum.inl 0)
    have hβ := tendsto_normSq_entry (hM w) (Sum.inl 0) (Sum.inl 1)
    have hγ := tendsto_normSq_entry (hM w) (Sum.inl 1) (Sum.inl 1)
    set αl := Complex.normSq (Ml w (Sum.inl 0) (Sum.inl 0))
    set βl := Complex.normSq (Ml w (Sum.inl 0) (Sum.inl 1))
    set γl := Complex.normSq (Ml w (Sum.inl 1) (Sum.inl 1))
    have hαp : 0 < αl := Complex.normSq_pos.2 (diag_ne (hBl w)).1
    have hγp : 0 < γl := Complex.normSq_pos.2 (diag_ne (hBl w)).2
    have hβ0 : 0 ≤ βl := Complex.normSq_nonneg _
    set a := αl / 2
    set g := γl / 2
    have ha : 0 < a := by positivity
    have hg : 0 < g := by positivity
    set B := αl + βl + γl + 1
    set T := max 1 (max ((4 * |R| * B + 1) / (a * g)) ((|R| + 1) / a))
    have hT0 : 1 ≤ T := le_max_left _ _
    have hT : 4 * |R| * B + 1 ≤ a * g * T := by
      have := (div_le_iff₀ (by positivity)).1 ((le_max_left _ _).trans (le_max_right 1 _) :
        (4 * |R| * B + 1) / (a * g) ≤ T)
      linarith
    have hT2 : |R| + 1 ≤ a * T := by
      have := (div_le_iff₀ ha).1 ((le_max_right _ _).trans (le_max_right 1 _) : (|R| + 1) / a ≤ T)
      linarith
    have hd0 : Tendsto (fun n => 2 * Real.exp (sq n 0)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp h0).const_mul_atTop two_pos
    have hd1 : Tendsto (fun n => 2 * Real.exp (sq n 1)) atTop atTop :=
      (Real.tendsto_exp_atTop.comp h1).const_mul_atTop two_pos
    filter_upwards [hα.eventually (lt_mem_nhds (half_lt_self hαp)), hγ.eventually (lt_mem_nhds (half_lt_self hγp)),
      hα.eventually (gt_mem_nhds (show αl < B by linarith)), hβ.eventually (gt_mem_nhds (show βl < B by linarith)),
      hγ.eventually (gt_mem_nhds (show γl < B by linarith)), tendsto_atTop.1 hd0 T, tendsto_atTop.1 hd1 T]
      with n e1 e2 e3 e4 e5 e6 e7
    obtain ⟨k0, k1⟩ := shifted_minors_pos ha hg e1.le e2.le e3.le (Complex.normSq_nonneg _) e4.le e5.le hT hT2 hT0 e6 e7
    exact posDef_neg_zetaPt_add_conjTranspose_sub (hB n w) (sq n) R k0 k1

theorem psub : SiegelSetSequences₂ F := by
  intro K c hK hKB ζ hζ
  choose M hMK s hs1 hs2 hζe using hζ
  obtain ⟨Ml, hMlK, φ1, hφ1, hMl⟩ := hK.tendsto_subseq hMK
  have hBl : ∀ w, IsBorelUnitary (Ml w) := hKB Ml hMlK
  have hB : ∀ n w, IsBorelUnitary (M n w) := fun n => hKB (M n) (hMK n)
  have hMw : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop → ∀ w,
      Tendsto (fun n => M (φ1 (ψ n)) w) atTop (𝓝 (Ml w)) :=
    fun ψ hψ w => ((continuous_apply w).tendsto _).comp (hMl.comp hψ)
  obtain ⟨φ2, hφ2, hcase⟩ := exists_subseq_tendsto_nhds_or_atTop (fun n => s (φ1 n) 1) (-c) (fun n => hs1 _)
  rcases hcase with ⟨L1, hL1⟩ | hinf
  · obtain ⟨lb, hlb⟩ := hL1.bddBelow_range
    have ha : ∀ n, lb - 2 * c ≤ s (φ1 (φ2 n)) 0 := fun n => by
      have e1 : lb ≤ s (φ1 (φ2 n)) 1 := hlb ⟨n, rfl⟩
      have e2 := hs2 (φ1 (φ2 n))
      linarith
    obtain ⟨φ3, hφ3, hcase2⟩ := exists_subseq_tendsto_nhds_or_atTop (fun n => s (φ1 (φ2 n)) 0) _ ha
    have hψ : Tendsto (φ2 ∘ φ3) atTop atTop := (hφ2.comp hφ3).tendsto_atTop
    have hs1c : Tendsto (fun n => s (φ1 (φ2 (φ3 n))) 1) atTop (𝓝 L1) := hL1.comp hφ3.tendsto_atTop
    have hζφ : ζ ∘ (φ1 ∘ φ2 ∘ φ3) = fun n w => zetaPt (M (φ1 (φ2 (φ3 n))) w) (s (φ1 (φ2 (φ3 n)))) := by
      funext n w; exact hζe _ w
    refine ⟨φ1 ∘ φ2 ∘ φ3, hφ1.comp (hφ2.comp hφ3), ?_⟩
    rw [hζφ]
    rcases hcase2 with ⟨L0, hL0⟩ | hinf0
    · exact Or.inl ⟨fun w => zetaPt (Ml w) ![L0, L1], fun w => zetaPt_mem_domain _ (hBl w).1 (hBl w).2.2 _,
        tendsto_pi_nhds.2 fun w => tendsto_zetaPt₂ (hMw _ hψ w) (s_tend hL0 hs1c)⟩
    · exact Or.inr ⟨some _, isKlingenStandardSeq_zetaPt (fun n w => M (φ1 (φ2 (φ3 n))) w) Ml (hMw _ hψ) (fun n w => hB _ w) hBl
        (fun n => s (φ1 (φ2 (φ3 n)))) L1 hinf0 hs1c⟩
  · have hζφ : ζ ∘ (φ1 ∘ φ2) = fun n w => zetaPt (M (φ1 (φ2 n)) w) (s (φ1 (φ2 n))) := by
      funext n w; exact hζe _ w
    refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, Or.inr ⟨none, ?_⟩⟩
    rw [hζφ]
    have h0 : Tendsto (fun n => s (φ1 (φ2 n)) 0) atTop atTop :=
      tendsto_atTop_mono (fun n => by have := hs2 (φ1 (φ2 n)); simp only [Function.comp]; linarith)
        (tendsto_atTop_add_const_right _ (-(2 * c)) hinf)
    exact isSiegelStandardSeq_zetaPt (fun n w => M (φ1 (φ2 n)) w) Ml (hMw _ hφ2.tendsto_atTop) (fun n w => hB _ w) hBl
      (fun n => s (φ1 (φ2 n))) h0 hinf

end UnitaryTwoTwoBorel
end UniformisedCompactification
end
end
section
open NumberField
namespace UniformisedCompactification

theorem sgA (F : Type) [Field F] [NumberField F] [IsCMField F] (hU : UnitaryLift.Unr F) : TSiegA F :=
  UnitaryTwoTwoBorel.siegel_property_of_reductions₂ UnitaryTwoTwoBorel.pden UnitaryTwoTwoBorel.adelicMatrices_finiteness_holds UnitaryTwoTwoBorel.psub hU

end UniformisedCompactification
end
