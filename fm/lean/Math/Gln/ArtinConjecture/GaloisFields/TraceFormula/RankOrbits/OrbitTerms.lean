import Gln.ArtinConjecture.GaloisFields.TraceFormula.RankOrbits.IntegralSumInterchange
import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.ConjugationMeasure
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.RankOrbits
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.Vn ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.KA ArtinGaloisProofs.LowerMinorVanishing
variable {k : Fld} [NumberField k] [IsCMField k]

def rankOrbitIntegrand (g : GlobalChoices k) (N r : ℕ) (Φ : RamanujanSelberg.G k N → ℂ) (a : GL (Fin r) k) (d y : RamanujanSelberg.G k N) : ℂ :=
  if y ∈ AdelicUpperUnipotent k N then Φ (g.act (gQ (sCirc (cmComplexConjugation k) N r a.val)) (y * d)) * ((g.Z N).χ y * (g.Z N).χ d)⁻¹ else 0

theorem mem_adelicUnipotent_of_adelicStabiliser {N r : ℕ} (g : GlobalChoices k) {h : RamanujanSelberg.G k N} (hh : StA g N r h) : h ∈ AdelicUpperUnipotent k N := by
  have : h ∈ ({u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} : Set (RamanujanSelberg.G k N)) := ⟨hh.2.1, hh.2.2.1⟩
  rw [← coe_adelicUnipotent_eq] at this
  exact this

theorem rankOrbitIntegrand_stabiliser_mul (g : GlobalChoices k) (hcc : ∀ x, g.c (g.c x) = x) {N r : ℕ} (hN : 2 * r < N) (Φ : RamanujanSelberg.G k N → ℂ)
    (a : GL (Fin r) k) (d : RamanujanSelberg.G k N) (h : RamanujanSelberg.G k N) (hh : StA g N r h) (y : RamanujanSelberg.G k N) :
    rankOrbitIntegrand g N r Φ a d (h * y) = rankOrbitIntegrand g N r Φ a d y := by
  have hhU := mem_adelicUnipotent_of_adelicStabiliser g hh
  unfold rankOrbitIntegrand
  by_cases hy : y ∈ AdelicUpperUnipotent k N
  · rw [if_pos ((AdelicUpperUnipotent k N).mul_mem hhU hy), if_pos hy, mul_assoc, act_mul, act_rankRepresentative_adelicStabiliser g hN a h hh, unipotentCharacter_mul g hhU hy,
      unipotentCharacter_adelicStabiliser_eq_one g hcc h hh, one_mul]
  · have : h * y ∉ AdelicUpperUnipotent k N := fun e => hy (by simpa using (AdelicUpperUnipotent k N).mul_mem ((AdelicUpperUnipotent k N).inv_mem hhU) e)
    rw [if_neg this, if_neg hy]

theorem a_term (hY : ArtinGalois.AutomorphicHeckeAnalysis.StabiliserUnfolding₂.StabiliserUnfoldingENNReal) (hC : ArtinGalois.AutomorphicHeckeAnalysis.ConjMeasurableEmbedding.ConjPreservesMeasureEmbedding) (g : GlobalChoices k) {N r : ℕ} (hr1 : 1 ≤ r) (hN : 2 * r < N)
    (hcc : ∀ x, g.c (g.c x) = x) {D : Set (RamanujanSelberg.Ad k)} (hD : IsAddFundamentalDomain (kA k) D g.μ) (Φ : RamanujanSelberg.G k N → ℂ)
    (a : GL (Fin r) k) (x₁ x₃ : AdelicUpperUnipotent k r)
    (hmeas : ∀ q : RankSectionQuotient k N r, AEStronglyMeasurable
      (fun c => rankOrbitIntegrand g N r Φ a (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ q.out.1 * yfull N r c)) (sectionBoxMeasure g N r D))
    (hfin : ∫⁻ c, ∑' q : RankSectionQuotient k N r, ‖rankOrbitIntegrand g N r Φ a (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ q.out.1 * yfull N r c)‖ₑ
      ∂(sectionBoxMeasure g N r D) ≠ ∞) :
    ∫ c, ∑' q : RankSectionQuotient k N r, rankOrbitIntegrand g N r Φ a (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ q.out.1 * yfull N r c) ∂(sectionBoxMeasure g N r D) =
      g.H N r Φ ab ((g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r)) *
        (((g.Z r).χ x₁)⁻¹ * ((g.Z r).χ x₃)⁻¹) := by
  set d := dg N r (x₁ : RamanujanSelberg.G k r) x₃ with hd
  set A' := (g.bar (x₃ : RamanujanSelberg.G k r))⁻¹ * Matrix.GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) a * (x₁ : RamanujanSelberg.G k r) with hA'
  obtain ⟨-, heq⟩ := hY k g N r hr1 hN hcc D hD (rankOrbitIntegrand g N r Φ a d) (rankOrbitIntegrand_stabiliser_mul g hcc hN Φ a d) hmeas hfin
  have heq' : (∫ c, ∑' q : RankSectionQuotient k N r, rankOrbitIntegrand g N r Φ a d (gQ q.out.1 * yfull N r c) ∂(sectionBoxMeasure g N r D)) =
      ∫ b, rankOrbitIntegrand g N r Φ a d (ubA g N r b) ∂(bM g N r) := heq
  rw [heq']
  obtain ⟨T, hT0, hTe, hTu0⟩ := hC k g N r hr1 hN x₁ x₃
  have hT : MeasurePreserving T (bM g N r) (bM g N r) := hT0
  have hTu : ∀ b, ubA g N r (T b) = d⁻¹ * ubA g N r b * d := hTu0
  set G : ((QL.InertMiddleCoordinates N r → AntiInvariantAdeles g.c) × (QL.OffBlockIndex N r → RamanujanSelberg.Ad k)) → ℂ := fun b =>
    Φ (g.act (GlobalChoices.un ((blockSwapMatrix N r).map (algebraMap k (RamanujanSelberg.Ad k)))) (bd N r A' * ubA g N r b)) * ((g.Z N).χ (ubA g N r b))⁻¹ *
      (((g.Z r).χ x₁)⁻¹ * ((g.Z r).χ x₃)⁻¹) with hG
  have hpt : (fun b => rankOrbitIntegrand g N r Φ a d (ubA g N r b)) = fun b => G (T b) := by
    funext b
    unfold rankOrbitIntegrand
    rw [if_pos (show ubA g N r b ∈ AdelicUpperUnipotent k N from yfull_mem _), act_rankRepresentative_blockDiagonal g hcc hN a x₁ x₃ (ubA g N r b), ← hTu b, hG]
    simp only
    rw [hTu b, show ubA g N r b = yfull N r (fun p => (b.1 p).1, b.2) from rfl, chi_conj g N r hN x₁ x₃, hd,
      unipotentCharacter_blockDiagonal g hN x₁ x₃, mul_inv, mul_inv]
    ring
  rw [hpt, hT.integral_comp hTe G, hG, integral_mul_const]
  congr 1
  have hab : ab A' = 1 := abOne_holds k r a ⟨(g.bar (x₃ : RamanujanSelberg.G k r))⁻¹, (AdelicUpperUnipotent k r).inv_mem (bar_mem g x₃)⟩ x₁
  unfold GlobalChoices.H
  rw [hab, Complex.ofReal_one, Complex.one_cpow, one_mul]
  rfl

theorem countable_GL (r : ℕ) : Countable (GL (Fin r) k) := by
  have : Countable (Matrix (Fin r) (Fin r) k) := inferInstanceAs (Countable (Fin r → Fin r → k))
  exact Function.Injective.countable (f := fun u : GL (Fin r) k => (u : Matrix (Fin r) (Fin r) k)) Units.val_injective

theorem countable_rankSectionQuotient (N r : ℕ) : Countable (RankSectionQuotient k N r) := by
  have : Countable (Matrix (Fin N) (Fin N) k) := inferInstanceAs (Countable (Fin N → Fin N → k))
  exact Function.Surjective.countable (f := fun y : {y : Matrix (Fin N) (Fin N) k // IsRankSectionMatrix N r y} => (Quot.mk _ y : RankSectionQuotient k N r))
    (fun q => Quot.exists_rep q)

theorem gQy_mem {N r : ℕ} (q : RankSectionQuotient k N r) : gQ q.out.1 ∈ RationalGeneralLinear k N ∧ gQ q.out.1 ∈ AdelicUpperUnipotent k N := by
  have hy := q.out.2
  have hu : IsUnit q.out.1 := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [det_eq_one_of_isRankSectionMatrix hy]; exact isUnit_one)
  refine ⟨adelicOfRational_mem_rationalGL hu, ?_⟩
  have h : gQ q.out.1 ∈ ({u : RamanujanSelberg.G k N | IsUnitriangularOverRing (u : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))} : Set (RamanujanSelberg.G k N)) := by
    show IsUnitriangularOverRing ((gQ q.out.1 : RamanujanSelberg.G k N) : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k))
    rw [val_adelicOfRational hu]
    exact ⟨fun i => by rw [map_apply, hy.1.1 i, map_one], fun i j hij => by rw [map_apply, hy.1.2 i j hij, map_zero]⟩
  rw [← coe_adelicUnipotent_eq] at h
  exact h

theorem orbitTerm_eq_rankOrbitIntegrand (g : GlobalChoices k) {N r : ℕ} (Φ : RamanujanSelberg.G k N → ℂ) (a : GL (Fin r) k) (q : RankSectionQuotient k N r) (x₁ x₃ : AdelicUpperUnipotent k r)
    (c : YCo k N r) :
    Φ (g.act (gQ (sCirc (cmComplexConjugation k) N r a.val)) (gQ q.out.1 * (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃))) *
        ((g.Z N).χ (yfull N r c * dg N r (x₁ : RamanujanSelberg.G k r) x₃))⁻¹ =
      rankOrbitIntegrand g N r Φ a (dg N r (x₁ : RamanujanSelberg.G k r) x₃) (gQ q.out.1 * yfull N r c) := by
  obtain ⟨h1, h2⟩ := gQy_mem q
  unfold rankOrbitIntegrand
  rw [if_pos ((AdelicUpperUnipotent k N).mul_mem h2 (yfull_mem c)), mul_assoc, unipotentCharacter_mul g (yfull_mem c) (blockDiagonal_mem_adelicUnipotent x₁ x₃),
    unipotentCharacter_mul g h2 (yfull_mem c), chi_rat g h1 h2, one_mul]

end ArtinGaloisProofs.RankOrbits
