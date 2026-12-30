import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CapelliSpectralMeasure.WordNormBound
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CapelliSmoothing
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

lemma sobolevBound_evalWords (Z : Fix k r) (j m : ℕ) (w : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) (hs : ∀ q ∈ s, q.2.length ≤ m)
    (B : ℝ) (hB : 0 ≤ B) (hw : Z.Sob (j + m) B w) : Z.Sob j (cN s * B) (ev s w) := by
  intro l hl
  have hcr : HasContinuousRightDerivatives (j + m) w := differentiable_order_of_sobolevBound hw le_rfl
  rw [der_ev j m w s hs hcr l hl]
  have hq : ∀ q ∈ prependWord l s, q.2.length ≤ l.length + m := by
    intro q hq
    simp only [prependWord, List.mem_map] at hq
    obtain ⟨q', hq', rfl⟩ := hq
    have := hs q' hq'
    simp; omega
  have hcN : cN (prependWord l s) = cN s := by simp only [cN, prependWord, List.map_map]; rfl
  refine ⟨ev_cont _ w fun q h => (hw q.2 (by have := hq q h; omega)).1, ?_, ?_⟩
  · rw [← hcN]
    exact ev_norm _ _ w B hB fun q h => ⟨(hw q.2 (by have := hq q h; omega)).1, (hw q.2 (by have := hq q h; omega)).2.1⟩
  · intro hl' a g
    exact (ev_lie a _ w g fun q h => (hw q.2 (by have := hq q h; omega)).2.2 (by have := hq q h; omega) a g).1

lemma ad_fst_sub (a b : RamanujanSelberg.Ad k) : (a - b).1 = a.1 - b.1 := rfl
lemma ad_fst_mul (a b : RamanujanSelberg.Ad k) : (a * b).1 = a.1 * b.1 := rfl
lemma ad_snd_mul (a b : RamanujanSelberg.Ad k) : (a * b).2 = a.2 * b.2 := rfl
lemma ad_fst_one : (1 : RamanujanSelberg.Ad k).1 = 1 := rfl
lemma ad_fst_zero : (0 : RamanujanSelberg.Ad k).1 = 0 := rfl
lemma ad_snd_zero : (0 : RamanujanSelberg.Ad k).2 = 0 := rfl
lemma ad_ext {a b : RamanujanSelberg.Ad k} (h1 : a.1 = b.1) (h2 : a.2 = b.2) : a = b := Prod.ext h1 h2

lemma fst_sub_one (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (i j : Fin r) :
    ((u.val - 1) i j).1 = 0 := by
  rw [Matrix.sub_apply, ad_fst_sub, hu, Matrix.one_apply]
  split_ifs <;> simp [ad_fst_one, ad_fst_zero]

lemma snd_archimedeanEmbedding_sub_one (p : InfinitePlace k) (M : GL (Fin r) ℂ) (i j : Fin r) : (((complexPlaceInclusion₂ p M).val - 1) i j).2 = 0 := by
  simp only [complexPlaceInclusion₂, RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, add_sub_cancel_left,
    Matrix.map_apply]
  rfl

lemma comm_lev (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) (p : InfinitePlace k)
    (M : GL (Fin r) ℂ) : u * complexPlaceInclusion₂ p M = complexPlaceInclusion₂ p M * u := by
  apply Units.ext
  have h0 : ∀ (A B : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)), (∀ i j, (A i j).1 = 0) → (∀ i j, (B i j).2 = 0) →
      A * B = 0 ∧ B * A = 0 := by
    intro A B hA hB
    constructor <;> (ext i j; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ => ?_; refine ad_ext ?_ ?_) <;>
      simp [ad_fst_mul, ad_snd_mul, ad_fst_zero, ad_snd_zero, hA, hB]
  obtain ⟨h1, h2⟩ := h0 _ _ (fst_sub_one u hu) (snd_archimedeanEmbedding_sub_one p M)
  have e1 : u.val = 1 + (u.val - 1) := by abel
  have e2 : (complexPlaceInclusion₂ p M).val = 1 + ((complexPlaceInclusion₂ p M).val - 1) := by abel
  rw [Units.val_mul, Units.val_mul, e1, e2]
  simp only [add_mul, mul_add, one_mul, mul_one, h1, h2]
  abel

lemma lev_der (L : ℕ) (w : RamanujanSelberg.G k r → ℂ) (hw : Lev L w) : ∀ l : List (LieAlgebraBasisIndex k r), Lev L (der l w) := by
  intro l
  induction l with
  | nil => exact hw
  | cons a l ih =>
    intro u hu hv g
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l w) (g * u) = RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l w) g
    unfold RamanujanSelberg.lie
    congr 1; funext t
    rw [mul_assoc, comm_lev u hu, ← mul_assoc, ih u hu hv]

lemma lev_ev (L : ℕ) (w : RamanujanSelberg.G k r → ℂ) (hw : Lev L w) (s : List (ℂ × List (LieAlgebraBasisIndex k r))) : Lev L (ev s w) := by
  intro u hu hv g
  unfold ev
  congr 1
  apply List.map_congr_left
  intro q _
  rw [lev_der L w hw q.2 u hu hv g]

end ArtinGaloisProofs.CapelliSmoothing
