import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductMatching.UnramifiedExponential
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.ExactBaseChange
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.Uniqueness
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Twists.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Traces
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entMatch
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem roots_eig {M : Matrix (Fin n) (Fin n) ℂ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ)
    (h : ∀ i, M *ᵥ b i = μ i • b i) : M.charpoly.roots = Finset.univ.val.map μ := by
  have hT : LinearMap.toMatrix b b (Matrix.toLin' M) = diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, h j, map_smul, b.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have e1 : M.charpoly = (Matrix.toLin' M).charpoly := by
    rw [← LinearMap.charpoly_toMatrix (Matrix.toLin' M) (Pi.basisFun ℂ (Fin n)), LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin']
  rw [e1, ← LinearMap.charpoly_toMatrix (Matrix.toLin' M) b, hT, charpoly_diagonal]
  rw [show (∏ i, (Polynomial.X - Polynomial.C (μ i))) = ((Finset.univ.val.map μ).map fun a => Polynomial.X - Polynomial.C a).prod by
    rw [Multiset.map_map]; rfl]
  exact Polynomial.roots_multiset_prod_X_sub_C _

theorem ps_add (a b : Multiset ℂ) (k : ℕ) : ArtinGalois.Pair.ps (a + b) k = ArtinGalois.Pair.ps a k + ArtinGalois.Pair.ps b k := by
  simp [ArtinGalois.Pair.ps, Multiset.map_add]

def psH (k : ℕ) : Multiset ℂ →+ ℂ where
  toFun a := ArtinGalois.Pair.ps a k
  map_zero' := by simp [ArtinGalois.Pair.ps]
  map_add' a b := ps_add a b k

theorem ps_sum {ι : Type} (s : Finset ι) (a : ι → Multiset ℂ) (k : ℕ) :
    ArtinGalois.Pair.ps (∑ i ∈ s, a i) k = ∑ i ∈ s, ArtinGalois.Pair.ps (a i) k := map_sum (psH k) a s

theorem ps_map_pow (a : Multiset ℂ) (f k : ℕ) : ArtinGalois.Pair.ps (a.map fun z => z ^ f) k = ArtinGalois.Pair.ps a (f * k) := by
  simp only [ArtinGalois.Pair.ps, Multiset.map_map, Function.comp_def, ← pow_mul]

theorem ps_bound {a : Multiset ℂ} {R : ℝ} (h : ∀ z ∈ a, ‖z‖ ≤ R) (k : ℕ) :
    ‖ArtinGalois.Pair.ps a k‖ ≤ a.card * R ^ k := by
  unfold ArtinGalois.Pair.ps
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  have : ∀ y ∈ a.map (norm ∘ fun z : ℂ => z ^ k), y ≤ R ^ k := fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    simp only [Function.comp, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h z hz) k
  have := Multiset.sum_le_card_nsmul _ _ this
  simpa using this

theorem trace_pow_eq_powerSum_charpoly_roots {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : ArtinGaloisProofs.a12_ht.Gd Φ θ U) (k : ℕ) :
    ((U.ρ Φ) ^ k).trace = ArtinGalois.Pair.ps (U.ρ Φ).charpoly.roots k := by
  obtain ⟨H, E, h1, h2, h3, b, μ, w, hb⟩ := hG
  rw [(det_trace_eig b μ (fun i => (hb i).1) 0 k).2, roots_eig b μ (fun i => (hb i).1), ArtinGalois.Pair.ps, Multiset.map_map]
  rfl

theorem roots_bound {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : ArtinGaloisProofs.a12_ht.Gd Φ θ U) (hN : U.N = 0) :
    ∀ z ∈ (U.ρ Φ).charpoly.roots, ‖z‖ ≤ (x.q : ℝ) ^ θ := fun z hz => by
  have hr : Module.End.HasEigenvalue (Matrix.toLin' (U.ρ Φ)) z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨a, ha⟩ := hr.exists_hasEigenvector
  refine ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le hG ha.2 (by rw [hN, Matrix.zero_mulVec]) ?_
  have := ha.apply_eq_smul
  rwa [Matrix.toLin'_apply] at this

theorem unramified_tensor₃ {m l : ℕ} {V : WD x n} {V' : WD x m} {U : WD x l} (h : V.IsTensorProductWD V' U) (hV : V.Unr) (hV' : V'.Unr) :
    U.Unr := by
  obtain ⟨hl, t, hsp, ht⟩ := h
  have hS : ∀ c ∈ Submodule.span ℂ {c | ∃ a b, c = t a b}, U.N *ᵥ c = 0 ∧ ∀ w, deg w = 0 → U.ρ w *ᵥ c = c := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨a, b, rfl⟩ := hc
      refine ⟨by rw [(ht a b).1, hV.1, hV'.1, Matrix.zero_mulVec, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply,
        map_zero, zero_add], fun w hw => ?_⟩
      have ia : V.ρ w *ᵥ a = a := by
        have : a ∈ V.inv := hV.2 ▸ Submodule.mem_top
        simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, sub_eq_zero] at this
        exact this w hw
      have ib : V'.ρ w *ᵥ b = b := by
        have : b ∈ V'.inv := hV'.2 ▸ Submodule.mem_top
        simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
          Matrix.one_mulVec, sub_eq_zero] at this
        exact this w hw
      rw [(ht a b).2 w, ia, ib]
    | zero => exact ⟨Matrix.mulVec_zero _, fun w _ => Matrix.mulVec_zero _⟩
    | add c d _ _ hc hd => exact ⟨by rw [Matrix.mulVec_add, hc.1, hd.1, add_zero],
        fun w hw => by rw [Matrix.mulVec_add, hc.2 w hw, hd.2 w hw]⟩
    | smul r c _ hc => exact ⟨by rw [Matrix.mulVec_smul, hc.1, smul_zero], fun w hw => by rw [Matrix.mulVec_smul, hc.2 w hw]⟩
  rw [hsp] at hS
  refine ⟨?_, ?_⟩
  · ext i j
    have := (hS (Pi.single j 1) Submodule.mem_top).1
    have e := congrFun this i
    simpa [Matrix.mulVec_single] using e
  · refine eq_top_iff.2 fun c _ => ?_
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero]
    exact fun w hw => (hS c Submodule.mem_top).2 w hw

end ArtinGaloisProofs.entMatch
