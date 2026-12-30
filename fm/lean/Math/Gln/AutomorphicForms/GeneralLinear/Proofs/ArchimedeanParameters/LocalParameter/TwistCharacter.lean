import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RankOne
import Gln.AutomorphicForms.GeneralLinear.SatakeUniqueness.Statement
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.LocalCharactersTwists
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.LevelProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.DeterminantMap

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
variable {k : Type} [Field k] [NumberField k]

theorem cls (htw : IwahoriForms.TwistIsCuspForm) (hU : IwahoriForms.HeckeCharacterAlmostUnramified) (hsat : SatakeUniqueness.SatakeParametersUnique₂) (f : Form k) (gφ : G k f.n → ℂ) (gh : IsCuspForm gφ)
    (θ : (Ad k)ˣ →* ℂ) (hθ : IsChar θ)
    (hS : ∀ᶠ u in cofinite, ∃ a e, Sat u f.φ a ∧ e ≠ 0 ∧ IsUnramifiedWithValueAt θ u e⁻¹ ∧ Sat u gφ (a.map (· * e)))
    (v : G k f.n → ℂ) (hv : InCuspidalClass ⟨f.n, f.pos, gφ, gh⟩ v) : InCuspidalClass f fun y => v y * θ (GeneralLinearGroup.det y) := by
  obtain ⟨hc, hsame, M, hM, hL⟩ := hv
  obtain ⟨M', hM', hL'⟩ := (hU k θ hθ).2 f.n
  refine ⟨(htw k _ v θ hθ).1 hc, ?_, M * M', RankinSelbergLevelProduct.levelCondition_mul hM hM', fun y g hy => ?_⟩
  · filter_upwards [hS, hsame] with u ⟨a, e, h1, he, h2, h3⟩ ⟨b, hb1, hb2⟩
    have hb : b = a.map (· * e) := hsat k ⟨f.n, f.pos, gφ, gh⟩ u _ _ hb1 h3
    refine ⟨a, h1, ?_⟩
    have := (htw k _ v θ hθ).2 u b e⁻¹ hb2 h2
    rw [hb, Multiset.map_map] at this
    have e1 : a.map ((fun z => z * e⁻¹) ∘ fun z => z * e) = a := by
      conv_rhs => rw [← Multiset.map_id a]
      exact Multiset.map_congr rfl fun z _ => by simp [mul_assoc, he]
    rw [e1] at this
    exact this
  · exact congrArg₂ (· * ·) ((RankinSelbergLevelProduct.lev_mul hM' hL).1 y g hy) ((RankinSelbergLevelProduct.lev_mul hM hL').2 y g hy)

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

theorem det_place_embedding (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) {n : ℕ} (y : GL (Fin n) 𝕜) :
    (GeneralLinearGroup.det (jA A i y : G k n)).val = 1 + infiniteInclusion (A.s i (y.val.det - 1)) := by
  rw [GeneralLinearGroup.val_det_apply]
  show ((emb infiniteInclusion (emb (A.s i) y) : GL (Fin n) (Ad k)) : Matrix (Fin n) (Fin n) (Ad k)).det = _
  rw [UniformiserCompatibilityProof.det_emb, UniformiserCompatibilityProof.det_emb, add_sub_cancel_left]

theorem eta_rel (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (m : ℕ) (hm : m = 1) (φ : G k m → ℂ) (hne : φ ≠ 0) (η : (Ad k)ˣ →* ℂ)
    (hη : ∀ z g, φ (blockScalarDiagonal m z * g) = η z * φ g) (x : CharacterEntry) (hr : ∀ (t : GL (Fin m) 𝕜) g, φ (g * jA A i t) = ch x (dt t) * φ g)
    {n : ℕ} (y : GL (Fin n) 𝕜) : η (GeneralLinearGroup.det (jA A i y : G k n)) = ch x (dt y) := by
  subst hm
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 0 := by
    by_contra h; push Not at h; exact hne (funext h)
  have e0 : dt (blockScalarDiagonal 1 (dt y) : GL (Fin 1) 𝕜) = dt y := by
    apply Units.ext
    simp [dt, blockScalarDiagonal, Matrix.det_fin_one]
  have e1 : GeneralLinearGroup.det (jA A i (blockScalarDiagonal 1 (dt y)) : G k 1) = GeneralLinearGroup.det (jA A i y : G k n) := by
    apply Units.ext
    rw [det_place_embedding, det_place_embedding]
    have : (blockScalarDiagonal 1 (dt y) : GL (Fin 1) 𝕜).val.det = y.val.det := congrArg Units.val e0
    rw [this]
  have h1 := hr (blockScalarDiagonal 1 (dt y)) g
  rw [TwistsOfForms.gl_one_mul_comm₇, TwistsOfForms.gl_one_eq_dia_det (jA A i (blockScalarDiagonal 1 (dt y)) : G k 1), hη, e1, e0] at h1
  exact mul_right_cancel₀ hg h1

end GeneralLinearForms.Proofs₂.DeterminantCharacterTwist
