import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.Convolution
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.Eigenfunctions
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.Capelli.CuspidalDatum
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.SmoothAtComplexPlace
open NumberField ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.A12.CapelliOperator
section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ} {f : RamanujanSelberg.G k r → ℂ}
theorem der_sph {v : RamanujanSelberg.Pl k} {y} (h : ∀ g, f (g * RamanujanSelberg.finitePlaceEmbedding v y) = f g) (l) : ∀ g, der l f (g * RamanujanSelberg.finitePlaceEmbedding v y) = der l f g := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
    have c (t : ℝ) : RamanujanSelberg.finitePlaceEmbedding v y * flow a t = flow a t * RamanujanSelberg.finitePlaceEmbedding v y := e.injective (by
      rw [map_mul, map_mul, (RamanujanSelberg.isoB k r e he).2.1, flow, map_complexPlaceEmbedding he ⟨a.1, IsTotallyComplex.isComplex _⟩]
      exact Prod.ext ((one_mul _).trans (mul_one _).symm) ((mul_one _).trans (one_mul _).symm))
    intro g
    simp only [der_cons, mul_assoc, c]
    simp only [← mul_assoc, ih]
theorem coreH (Z : Fix k r) {β : RamanujanSelberg.G k r → ℂ} (hβ : IsSmoothAtInfinity₃ fun g => β g⁻¹) (cs : HasCompactSupport β) (hf : IsSmoothAtInfinity₃ f)
    {p : InfinitePlace k} {s u c τ : ℂ} (hτ : τ ≠ 0) (eq : Z.R β (capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u f - c • f) = τ • f)
    (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) {W} {l : UnitaryConverseTheorem.Lev r} {B : SymplecticTransfer.URep (UnitaryConverseTheorem.L1 k l)} {H} (hH : IsEquivariantMapToSections W B H) (hW : ∀ l, der l f ∘ e.symm ∈ W)
    (ℓ : B.E →L[ℂ] ℂ) : IsSmoothAtInfinity₃ ((fun a => ℓ (H (f ∘ e.symm) a)) ∘ e) ∧
      (capOp (TwistedTraceFormula.S.eH s (complexPlaceInclusion₂ p)) u ((fun a => ℓ (H (f ∘ e.symm) a)) ∘ e) = c • (fun a => ℓ (H (f ∘ e.symm) a)) ∘ e →
        ∀ l, (fun g => ℓ (H (der l f ∘ e.symm) (e g))) = 0) := by
  refine core Z hβ cs hf hτ eq (W.comap (LinearMap.funLeft ℂ ℂ e.symm)) hW
    (LinearMap.funLeft ℂ ℂ e ∘ₗ ℓ.toLinearMap.compLeft _ ∘ₗ H ∘ₗ LinearMap.funLeft ℂ ℂ e.symm)
    (fun φ h => ℓ.continuous.comp ((hH.2 _ h).1.comp e.continuous)) fun φ h γ cγ sγ m => ?_
  have := Z.h
  have : BorelSpace (RamanujanSelberg.G k r) := ⟨rfl⟩
  have : BorelSpace (UnitaryConverseTheorem.GLAdeles k r) := ⟨rfl⟩
  have me : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hφ := hH.2 (φ ∘ e.symm) h
  have key := hφ.2.2.2 (Z.μ.map e) (γ ∘ e.symm) inferInstance (cγ.comp e.symm.continuous) (sγ.comp_homeomorph e.symm.toHomeomorph)
  simp only [me.integral_map, Function.comp_apply, map_mul, ContinuousMulEquiv.symm_apply_apply] at key
  funext g
  refine (congrArg ℓ (congrFun (key m) (e g))).trans ?_
  rw [← ℓ.integral_comp_comm]
  · simp only [map_smul, ← map_mul]; rfl
  · exact (cγ.smul (hφ.1.comp (continuous_const.mul e.continuous))).integrable_of_hasCompactSupport sγ.smul_right
theorem capOp_zero {H : Type} [Group H] (j : GL (Fin r) ℂ →* H) (s u : ℂ) : capOp (TwistedTraceFormula.S.eH s j) u 0 = 0 := by
  refine Finset.sum_eq_zero fun σ _ => smul_eq_zero_of_right _ ?_
  induction List.finRange r with
  | nil => rfl
  | cons b L ih => rw [List.foldr_cons, ih, smul_zero]; funext g; simp [TwistedTraceFormula.S.eH, AutomorphicRepresentationsGL.lieDerivativeAlong]
end
open TwistedTraceFormula.S.UnipotentInvariantGelfandOperators in
theorem af3 (I : ArtinGalois.BaseChangeLemmaOfInputs.In) (FO : ArtinGalois.BaseChangeLemmaOfInputs.FormOps) (T : ArtinGalois.AutomorphicAnalyticInputs.Tree) (SG : SatakeG) (MO : ModOf) (ha : ArtinGalois.AdelicMeasuresSpectralDensities.CuspidalSupportExists) (hb : ArtinGalois.AdelicMeasuresSpectralDensities.CuspidalExponentExists)
    (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] {r : ℕ} (Z : Fix k r) (hr : 0 < r) {Sg x S} {f β : RamanujanSelberg.G k r → ℂ} (σ : k →+* ℂ) {u τ : ℂ}
    (hf : IsSmoothAutomorphicModerateGrowth f) (hE : IsHeckeEigenfunctionAt Sg x f) (ne : f ≠ 0) (hX : IsDatumOfIsobaricSum Sg r S x) (hβ : IsAdelicTestFunction₂ Sg β)
    (eq : Z.R β (capOp (TwistedTraceFormula.S.eH (sg σ) (complexPlaceInclusion₂ (InfinitePlace.mk σ))) u f - (∏ i, ((formInfinitesimalCharacter (S.f i) σ).map (u - ·)).prod) • f) = τ • f) : τ = 0 := by
  by_contra hτ
  obtain ⟨e, he⟩ := RamanujanSelberg.exists_adelicModelComparison k r
  obtain ⟨t, V, ht, hx, fV, hV, cl, -⟩ := MO k r Z hr Sg x f e he hf hE ne
  have m l : der l f ∘ e.symm ∈ V.map (LinearMap.funLeft ℂ ℂ e.symm) := ⟨_, (cl f fV).2.1 l, rfl⟩
  have eig l : EigU Sg t (der l f ∘ e.symm) := eigenfunction_of_mem_of_spherical hV (m l) fun v hv y hy g => by
    simp only [Function.comp_apply, map_mul, ← (RamanujanSelberg.isoB k r e he).2.1, ContinuousMulEquiv.symm_apply_apply]
    exact der_sph ((hE.2 v hv).2.1 y hy) l _
  obtain ⟨W, hW, mW, gen⟩ := exists_module_span_eigenfunctions hV _ m eig ⟨[], fun h => ne (e.symm.surjective.injective_comp_right h)⟩
  obtain ⟨l, ρ, R, H0, hH0, hB⟩ := ha k r Sg t W hr hW
  obtain ⟨s, H, hH, hs⟩ := hb k r Sg t W l ρ R H0 hr ht hW hH0
  have C := coreH Z hβ.2.1 hβ.2.2.1 hf.1 hτ eq e hH mW
  obtain ⟨L, hL⟩ := gen _ H hH
  obtain ⟨a, hL⟩ := Function.ne_iff.1 hL
  obtain ⟨g, rfl⟩ := e.surjective a
  obtain ⟨ℓ, hℓ⟩ := TwistedTraceFormula.S.dual_ne hL
  refine hℓ (congrFun ((C ℓ).2 ?_ L) g)
  by_cases z : H (f ∘ e.symm) = 0
  · rw [show (fun a => ℓ (H (f ∘ e.symm) a)) ∘ e = 0 by rw [z]; exact funext fun _ => ℓ.map_zero, capOp_zero, smul_zero]
  have h0 := hH.2 (f ∘ e.symm) (mW [])
  obtain ⟨z, hI⟩ := exists_induced_of_exponent h0.1 z h0.2.1 (hs _ (mW []))
  have nr (w : InfinitePlace k) : ¬ w.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w)
  have cap := capOp_ind hI hB (fun w => (nr _ w.2).elim) (fun w a ℓ => by
    obtain ⟨F, h1, h2⟩ := smoothAt_of_iterated_derivatives (C ℓ).1 w.1 (e.symm a)
    refine ⟨F, h1, fun g => Eq.trans ?_ (h2 g)⟩
    simp only [Function.comp_apply, map_mul, map_complexPlaceEmbedding he, ContinuousMulEquiv.apply_symm_apply]) (nr (InfinitePlace.mk σ)) ℓ hr u
  rw [datum I FO T SG k hr hX ht hx hI fun ℓ => eigenfunction_map (f := f ∘ e.symm) (ℓ.toLinearMap.compLeft _ ∘ₗ H)
    (fun g a => congrArg ℓ (congrFun (h0.2.2.1 g) a)) (eig [])] at cap
  refine (capOp_comp e.toMonoidHom _ _ _ _).trans ?_
  rw [show e.toMonoidHom.comp (complexPlaceInclusion₂ (InfinitePlace.mk σ)) = AutomorphicRepresentationsGL.jC (complexPlaceOfEmbedding₃ (nr (InfinitePlace.mk σ))) from
    MonoidHom.ext (map_complexPlaceEmbedding he (complexPlaceOfEmbedding₃ (nr _))), cap]
  simp only [Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, sub_eq_add_neg]
  rfl
theorem _root_.ArtinSoluble.X.A12.capelliSpectral_holds : ArtinGalois.BaseChangeLemmaOfInputs.AutomorphicFormReductionThree := by
  intro I FO T SG MO ha hb k _ _ r Z hr Sg x S f β p cj u τ hf hE ne hX hβ
  dsimp only
  intro eq
  rw [capelli_eq] at eq
  cases cj
  · refine af3 I FO T SG MO ha hb k Z hr p.embedding (u := u) hf hE ne hX hβ ?_
    simpa only [TwistedTraceFormula.S.UnipotentInvariantGelfandOperators.sg, InfinitePlace.mk_embedding, if_true, Bool.false_eq_true, if_false, dE_eq_eH_neg_I] using eq
  · refine af3 I FO T SG MO ha hb k Z hr (ComplexEmbedding.conjugate p.embedding) (u := u) hf hE ne hX hβ ?_
    have n : ComplexEmbedding.conjugate p.embedding ≠ p.embedding := InfinitePlace.isComplex_iff.1 (IsTotallyComplex.isComplex p)
    simpa only [TwistedTraceFormula.S.UnipotentInvariantGelfandOperators.sg, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, if_true, n, if_false, dE_conj_eq_eH_I] using eq
end ArtinSoluble.X.A12.CapelliOperator
