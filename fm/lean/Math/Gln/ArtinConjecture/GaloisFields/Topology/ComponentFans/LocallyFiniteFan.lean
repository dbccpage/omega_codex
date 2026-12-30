import Gln.ArtinConjecture.GaloisFields.Statements.Triangulation.OrderedFan
import Gln.ArtinConjecture.GaloisFields.Topology.FundamentalChain.OrbitCombinatorics
import Gln.ArtinConjecture.GaloisFields.Assembly.FundamentalChain.FineChain
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanOfComponentFan
open ArtinGalois.Z ArtinGalois.FundamentalChainSplit ArtinGalois.SmallTriangulationOrientation ArtinGalois.NeighbourhoodTriangulation ArtinGalois.LoewnerFineOrderedFan
variable {K : Type} [Field K] [NumberField K] {N : ℕ}

def IsLocallyFiniteOrderedFan (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) (c' ε : ℝ) (T : Set (Fin (Fintype.card X.ι) → X.Z)) :
    Prop :=
  (∀ g, ∀ σ ∈ T, tr X g σ ∈ T) ∧
  (∀ σ ∈ T, Fine X ε σ) ∧
  (∀ σ ∈ T, X.orient o σ ≠ 0) ∧
  (∀ z : X.Z, z.1 ∈ X.cone → ¬ X.Short c' z → ∃ σ ∈ T, z.1 ∈ closure (X.openSimplexCone σ) ∧ z.2 = X.tag σ) ∧
  (∀ σ ∈ T, ∀ σ' ∈ T, X.tag σ = X.tag σ' → (X.openSimplexCone σ ∩ X.openSimplexCone σ').Nonempty → σ = σ') ∧
  (∀ z : X.Z, z.1 ∈ X.cone → ∃ V ∈ nhds z.1,
    {σ | σ ∈ T ∧ (closure (X.openSimplexCone σ) ∩ V).Nonempty ∧ z.2 = X.tag σ}.Finite) ∧
  (∀ (e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1), ∀ σ ∈ T, ∀ k, MeetsT X c' (face X e σ k) →
    ∃ σ' ∈ T, σ' ≠ σ ∧ face X e σ' k = face X e σ k ∧ X.orient o σ' = - X.orient o σ ∧
      ∀ σ'' ∈ T, ∀ k'', face X e σ'' k'' = face X e σ k → (σ'' = σ ∧ k'' = k) ∨ (σ'' = σ' ∧ k'' = k))

def OFanLEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (X : Setup K N)
    (o : Fin (Fintype.card X.ι) ≃ X.ι), X.Std → ∀ c' : ℝ, 0 < c' → ∀ ε : ℝ, 0 < ε → ∃ T, IsLocallyFiniteOrderedFan X o c' ε T

theorem cone_smul (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) {r : ℝ} (hr : 0 < r) : r • x ∈ X.cone := by
  intro σ
  show (hm (r • x σ)).PosDef
  rw [ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅]
  exact (hx σ).smul (Complex.zero_lt_real.2 hr)

theorem nonneg_mem_cone (X : Setup K N) {d : ℕ} (y : Fin d → X.H) (hy : ∀ j, y j ∈ X.cone) (t : Fin d → ℝ)
    (ht : ∀ j, 0 ≤ t j) (i : Fin d) (hi : 0 < t i) : ∑ j, t j • y j ∈ X.cone := by
  have hS : 0 < ∑ j, t j := lt_of_lt_of_le hi (Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i))
  have h1 : ∑ j, (t j / ∑ j, t j) • y j ∈ X.cone :=
    (ArtinGaloisProofs.CapProductCycle.cone_convex X).sum_mem (fun j _ => div_nonneg (ht j) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne']) (fun j _ => hy j)
  have h2 := cone_smul X h1 hS
  convert h2 using 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  field_simp

theorem mem_closure_openSimplexCone (X : Setup K N) {d : ℕ} (σ : Fin d → X.Z) (t : Fin d → ℝ) (ht : ∀ j, 0 ≤ t j) :
    ∑ j, t j • (σ j).1 ∈ closure (X.openSimplexCone σ) := by
  have hc : Continuous fun s : ℝ => ∑ j, (t j + s) • (σ j).1 := by fun_prop
  have hlim : Filter.Tendsto (fun s : ℝ => ∑ j, (t j + s) • (σ j).1) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ j, t j • (σ j).1)) := by
    have := hc.tendsto 0
    simp only [add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact ⟨fun j => t j + s, fun j => add_pos_of_nonneg_of_pos (ht j) hs, rfl⟩

theorem m_smul (X : Setup K N) (x : X.H) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) (r : ℝ) :
    X.m (r • x, q) = r ^ (N * Fintype.card X.Φ) * X.m (x, q) := by
  have hh : ∀ σ : X.Φ, hm ((r • x) σ) = (r : ℂ) • hm (x σ) := fun σ => ArtinGaloisProofs.z6quo.hermitianMatrix_smul₅ r (x σ)
  rw [ArtinGaloisProofs.FineMeshShortVectors.m_out, ArtinGaloisProofs.FineMeshShortVectors.m_out, ← mul_assoc]
  congr 1
  rw [Setup.detProduct₂, Setup.detProduct₂, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [hh, Matrix.det_smul, Fintype.card_fin, ← Complex.ofReal_pow, Complex.re_ofReal_mul]

theorem exists_pos_smul_normalised_eq_one (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) :
    ∃ r : ℝ, 0 < r ∧ X.m (r • x, q) = 1 := by
  have hne : N * Fintype.card X.Φ ≠ 0 := (Nat.mul_pos X.pos (ArtinGaloisProofs.z4trunc.card_pos X)).ne'
  have hm0 : 0 < X.m (x, q) := mul_pos (ArtinGaloisProofs.FineMeshShortVectors.detProduct_pos_on_cone X hx) (ArtinGaloisProofs.z6quo.adelicDet_pos₃ q.out)
  refine ⟨(X.m (x, q))⁻¹ ^ (((N * Fintype.card X.Φ : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos (inv_pos.2 hm0) _, ?_⟩
  rw [m_smul, Real.rpow_inv_natCast_pow (inv_pos.2 hm0).le hne, inv_mul_cancel₀ hm0.ne']

theorem short_smul_iff (X : Setup K N) {x : X.H} (hx : x ∈ X.cone) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) {r : ℝ} (hr : 0 < r)
    (c : ℝ) : X.Short c (r • x, q) ↔ X.Short c (x, q) := by
  unfold Setup.Short
  simp only [ArtinGaloisProofs.FineMeshShortVectors.scaleFreeLength_smul₂ X hx q hr]

end ArtinGaloisProofs.OrderedFanOfComponentFan
