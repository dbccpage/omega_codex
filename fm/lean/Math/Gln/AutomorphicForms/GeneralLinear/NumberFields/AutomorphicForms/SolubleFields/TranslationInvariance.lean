import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ConverseSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Gauge
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.Gluing
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.TranslationFactor

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

namespace Invariant
open GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.LongWeylElement
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {S : Finset (Pl k)} {a a' : G k m → ℂ} {W : G k (m + 1) → ℂ} {x : G k m}

lemma wq (h : IsWhittakerTypeWeight S 1 a) : ArchimedeanConverse.IsWhittakerWeight S a := by
  obtain ⟨C, c, H⟩ := Proofs₂.ConverseWeightClass.exists_bound_lastRow_on_support (adelicAnalysis_aux_three_holds k m) reductionTheory_matrix_holds h
  exact ⟨h.dep, fun y g u o => by simpa using h.eqv y g u o, h.lev, C, fun g n v hv => (pi_norm_le_iff_of_nonneg c).2 (H g n v hv)⟩

lemma dd (F : ConverseTheoremPreliminaries.Fam S 1 W) (o : IsTrivialOffPlaces S x) (h : G k m) : DD W (fun g => a (g * x)) (fun g => a' (g * transposeInverse₃ x)) h = DD W a a' (h * x) := by
  have M := (reductionTheory_matrix_holds (Ad k) (m + 1)).map
  have f : ∀ g, W (g * up m.le_succ x) = W g := fun g => F.1 _ _
    (by rw [map_mul, show glInfiniteComponent (up m.le_succ x) = up m.le_succ (glInfiniteComponent x) from (M _ pinf).2.1 _ _ _, o.1, map_one, mul_one])
    fun v hv => by rw [map_mul, show gv v (up m.le_succ x) = up m.le_succ (gv v x) from (M _ (pv v)).2.1 _ _ _, o.2 v hv, map_one, mul_one]
  simp only [DD, sumOverUnipotentCosets, rs, du, invTranspose_mul₁₁, map_mul, invTranspose_blockEmbed, invTranspose_invTranspose₉, ← mul_assoc, f]
end Invariant

open GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.ConverseAutomorphy₂ in
theorem s_invariant {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] {r : ℕ} {E : Setting k} (D : Data E r) : St_invariant D := by
  intro a a' ⟨w, w', e⟩ ty W hW
  have hb := s_converseTheoremPreliminaries_St_base
  have F : ∀ W ∈ D.family, ConverseTheoremPreliminaries.Fam D.S 1 W := fun W h => ((s_gauge D W h).2.2.2.1 W ⟨1, by simp⟩).2
  have o : IsTrivialOffPlaces D.S (finitePlaceEmbedding E.u (blockScalarDiagonal 1 E.ϖ) : G k r) := on_mono (Finset.singleton_subset_iff.2 D.mem) (on_j hb.cmp _ _)
  have w₀ := Proofs₂.WhittakerSeriesGluing.wt_tr hb converseParameterLists_wl_holds w (finitePlaceEmbedding E.u (blockScalarDiagonal 1 E.ϖ))
  obtain ⟨c, ⟨M, hM, M1, G⟩, hk⟩ := weightedGluing_holds D _ _ ⟨w₀, Proofs₂.WhittakerSeriesGluing.wt_tr hb converseParameterLists_wl_holds w' _,
    fun V h => funext fun g => (Invariant.dd (F V h) o g).trans (congrFun (e V h) _)⟩ W hW
  obtain ⟨M', -, le, T⟩ := Invariant.tw D.two hM D.mem E.level E.unr (fun u x g j _ => ty.1 u x g j) ((hb.cmp k r).jF _ _).2.1 (Invariant.wq w) o
  obtain ⟨-, N, hN, I⟩ := mirabolic_translates_holds k r D.S (M' ^ 2) _ {W} (finitePlaceEmbedding E.u (blockScalarDiagonal 1 E.ϖ))⁻¹ 0 ⟨_, D.mem⟩ (by rintro _ rfl; exact F _ hW)
    (Invariant.wq w₀) (on_inv o) (fun i => ⟨by simp, fun v _ => by simp⟩) (by
      rintro _ rfl
      exact converse_gluing_theorem k r D.S M' _ _ D.two ⟨_, D.mem⟩ (fun v hv => (le v).trans_lt (M1 v hv)) (glu_mono_of_norm_le le G) c (T _ (F _ hW)) hk)
  refine ⟨N, hN, ?_⟩
  rintro _ ⟨y, rfl⟩ γ hγ
  simpa only [Proofs₂.TransvectionSumFactor.mirabolicTwistedWeight_zero hb, inv_mul_cancel_right, uw, mul_assoc, inv_mul_cancel, mul_one] using I W rfl γ y hγ

end GeneralLinearForms.OneLevel
