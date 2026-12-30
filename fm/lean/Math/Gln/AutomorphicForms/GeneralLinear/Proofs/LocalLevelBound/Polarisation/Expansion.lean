import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.Polarisation.FunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Sesquilinearity
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.CoefficientLowerBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelPolarisation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions GeneralLinearForms.LocalLevelBound GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm

variable {k : Type} [Field k] [NumberField k]

theorem levMono {n : ℕ} {M₁ M : (Ad k)ˣ} {x : G k n → ℂ} (h : Lev Set.univ M₁ x) (hle : ∀ u, ‖pv u M.val‖ ≤ ‖pv u M₁.val‖) : Lev Set.univ M x :=
  fun y g hy => h y g ⟨hy.1, hy.2.1, fun u => ⟨(hy.2.2 u).1, fun a b => ((hy.2.2 u).2 a b).trans (hle u)⟩⟩

theorem level_singleton_of_level_univ {n : ℕ} {M : (Ad k)ˣ} {x : G k n → ℂ} (h : Lev Set.univ M x) (v : Pl k) : Lev {v} M x :=
  fun y g hy => h y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩

theorem emLin {n : ℕ} {v : Pl k} {M : (Ad k)ˣ} {φ x y : G k n → ℂ} (hx : x ∈ LevelPartOfTranslateSpan v M φ) (hy : y ∈ LevelPartOfTranslateSpan v M φ) (u : ℂ) : x + u • y ∈ LevelPartOfTranslateSpan v M φ :=
  ⟨(spn {v} φ).add_mem hx.1 ((spn {v} φ).smul_mem u hy.1), fun z g hz => by
    show x (g * z) + u • y (g * z) = x g + u • y g
    rw [hx.2 z g hz, hy.2 z g hz]⟩

theorem opLin (hfsum : TruncatedOperatorFiniteSum) (hlevj : LevelIffLocalLevel) [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (M : (Ad k)ˣ) (φ : G k n → ℂ)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) (e : ℤ) :
    (∀ x ∈ LevelPartOfTranslateSpan v M φ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x ∈ spn {v} φ) ∧
    ∀ x ∈ LevelPartOfTranslateSpan v M φ, ∀ y ∈ LevelPartOfTranslateSpan v M φ, ∀ u : ℂ, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) (x + u • y) = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x + u • LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) y := by
  have ht0 : pv v M.val ≠ 0 := (M.isUnit.map (pv v)).ne_zero
  obtain ⟨m, -, hm⟩ := hfsum k v n μ (pv v M.val) e ht0 Ψ hΨ
  have hOn : ∀ y : GL (Fin n) (v.adicCompletion k), IsTrivialOffPlaces {v} (finitePlaceEmbedding v y) := by
    intro y
    obtain ⟨j1, -, j3⟩ := (LaurentCoefficientVanishing.cmp k n).jF v y
    exact ⟨j1, fun w hw => j3 w (by simpa using hw)⟩
  have hI : ∀ x ∈ LevelPartOfTranslateSpan v M φ, ∀ g, LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x g = m.sum fun y c => c * x (g * finitePlaceEmbedding v y) :=
    fun x hx g => hm (G k n) (finitePlaceEmbedding v) x ((hlevj k v n M x).1 hx.2) g
  refine ⟨fun x hx => ?_, fun x hx y hy u => ?_⟩
  · have : LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x = ∑ y ∈ m.support, m y • fun g => x (g * finitePlaceEmbedding v y) := by
      funext g; rw [hI x hx g, Finsupp.sum, Finset.sum_apply]; rfl
    rw [this]
    exact Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (translate_mem_translateSpan {v} φ x _ (hOn y) hx.1)
  · funext g
    show _ = LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x g + u * LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) y g
    rw [hI _ (emLin hx hy u) g, hI x hx g, hI y hy g]
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    show m z * (x (g * finitePlaceEmbedding v z) + u * y (g * finitePlaceEmbedding v z)) = _
    ring

theorem sesquilinear_expansion_add_smul (hfsum : TruncatedOperatorFiniteSum) (hlevj : LevelIffLocalLevel) (hpi : St_pi) [AdeleTopologyProperties k] (v : Pl k) (n : ℕ) (hn : 0 < n) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (M : (Ad k)ˣ) (φ : G k n → ℂ)
    (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (hAu : ∀ a ∈ spn {v} φ, Au ω a)
    (Ψ : Mx n (v.adicCompletion k) → ℂ) (hΨ : Ψ ∈ TsF (v.adicCompletion k) n) (x y : G k n → ℂ) (hx : x ∈ LevelPartOfTranslateSpan v M φ) (hy : y ∈ LevelPartOfTranslateSpan v M φ) (u : ℂ) (e : ℤ) :
    tc v μ Ψ (x + u • y) e = TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x) x 1 + conj u * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) x) y 1
      + u * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) y) x 1 + u * conj u * TranslatedInnerProduct (LocalMatrixIntegral μ (finitePlaceEmbedding v) (restrictToDetValuation e Ψ) y) y 1 := by
  obtain ⟨hmem, hlin⟩ := opLin hfsum hlevj v n μ M φ Ψ hΨ e
  obtain ⟨p1, p2, p3, p4⟩ := matrixCoefficient_one_sesquilinear hpi hn ω hω (spn {v} φ) hAu
  have hV := spn {v} φ
  unfold tc
  rw [hlin x hx y hy u]
  have a1 := hmem x hx
  have a2 := hmem y hy
  have s2 := (spn {v} φ).smul_mem u a2
  have sy := (spn {v} φ).smul_mem u hy.1
  rw [p1 _ _ _ a1 s2 ((spn {v} φ).add_mem hx.1 sy), p3 _ _ _ a1 hx.1 sy, p3 _ _ _ s2 hx.1 sy, p4 u _ _ a1 hy.1, p2 u _ _ a2 hx.1, p4 u _ _ s2 hy.1, p2 u _ _ a2 hy.1]
  ring

end GeneralLinearForms.Proofs₂.LocalLevelPolarisation
