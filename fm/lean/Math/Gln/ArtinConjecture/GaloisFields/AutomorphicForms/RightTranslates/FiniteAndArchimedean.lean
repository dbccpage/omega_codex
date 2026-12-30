import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RightTranslates.ArchimedeanPlace
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.DerivativeEigenfunction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def LevTr (k : Type) [Field k] [NumberField k] (r : ℕ) : Prop :=
  ∀ (c : RamanujanSelberg.G k r) (L : ℕ), 0 < L → ∃ L' : ℕ, 0 < L' ∧ ∀ f : RamanujanSelberg.G k r → ℂ, Lev L f → Lev L' (fun x => f (x * c))

variable [IsTotallyComplex k]

theorem good_fin (hV : LevTr k r) (c : RamanujanSelberg.G k r) (hc : ∀ i j, (c.val i j).1 = if i = j then 1 else 0)
    (φ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAutomorphicModerateGrowth φ) : IsSmoothAutomorphicModerateGrowth (fun x => φ (x * c)) := by
  obtain ⟨hs, hq, ⟨L, hL0, hLev⟩, hg⟩ := hφ
  obtain ⟨L', hL', hT⟩ := hV c L hL0
  refine ⟨ArtinGaloisProofs.EigenfunctionModule₂.smooth_rightTranslate_finite c hc φ hs, fun a g => ?_, ⟨L', hL', hT φ hLev⟩, fun Ω hΩ => ?_⟩
  · show φ (a.1 * g * c) = φ (g * c)
    rw [mul_assoc]; exact hq a _
  · have hΩ' : IsCompact (Ω ∪ (fun x => x * c) '' Ω) := hΩ.union (hΩ.image (continuous_mul_const _))
    obtain ⟨A, hA⟩ := hg _ hΩ'
    refine ⟨A, fun l => ?_⟩
    obtain ⟨C, hC⟩ := hA l
    refine ⟨C, fun a ha b hb g hgA => ?_⟩
    rw [ArtinGaloisProofs.EigenfunctionModule₂.der_tr c hc φ l]
    have := hC a (Or.inl ha) (b * c) (Or.inr ⟨b, hb, rfl⟩) g hgA
    simpa only [mul_assoc] using this

theorem good_arch (hL : ∀ w, LieLin k r w) (g : RamanujanSelberg.G k r) (φ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAutomorphicModerateGrowth φ)
    (s : Finset (InfinitePlace k)) : IsSmoothAutomorphicModerateGrowth (fun x => φ (x * RamanujanSelberg.emb (pS k s) g)) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [emb_pS_empty, mul_one]; exact hφ
  | insert w s hw ih =>
    have e : (fun x => φ (x * RamanujanSelberg.emb (pS k (insert w s)) g)) =
        fun x => (fun y => φ (y * RamanujanSelberg.emb (pS k s) g)) (x * complexPlaceInclusion₂ w (Matrix.GeneralLinearGroup.map (ρW w) g)) := by
      funext x
      rw [pS_insert' w s hw, pS_single]
      show φ (x * (complexPlaceInclusion₂ w (Matrix.GeneralLinearGroup.map (ρW w) g) * RamanujanSelberg.emb (pS k s) g)) =
        φ (x * complexPlaceInclusion₂ w (Matrix.GeneralLinearGroup.map (ρW w) g) * RamanujanSelberg.emb (pS k s) g)
      rw [mul_assoc]
    rw [e]
    exact good_rightTranslate_complexPlace w (Matrix.GeneralLinearGroup.map (ρW w) g) (fun y => φ (y * RamanujanSelberg.emb (pS k s) g)) (hL w) ih

theorem pS_univ : pS k Finset.univ = ArtinGaloisProofs.EigenfunctionModule₂.pI k := by
  refine NonUnitalRingHom.ext fun a => Prod.ext (funext fun v => ?_) rfl
  show (if v ∈ (Finset.univ : Finset (InfinitePlace k)) then a.1 v else 0) = a.1 v
  rw [if_pos (Finset.mem_univ _)]

theorem goodTr (hL : ∀ w, LieLin k r w) (hV : LevTr k r) (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) (hφ : IsSmoothAutomorphicModerateGrowth φ) :
    IsSmoothAutomorphicModerateGrowth (fun a => φ (a * g)) := by
  have e : (fun a => φ (a * g)) = fun a => (fun y => φ (y * RamanujanSelberg.emb (pS k Finset.univ) g)) (a * RamanujanSelberg.emb (ArtinGaloisProofs.EigenfunctionModule₂.pF k) g) := by
    funext a
    show φ (a * g) = φ (a * RamanujanSelberg.emb (ArtinGaloisProofs.EigenfunctionModule₂.pF k) g * RamanujanSelberg.emb (pS k Finset.univ) g)
    rw [pS_univ, mul_assoc, ← ArtinGaloisProofs.EigenfunctionModule₂.split g]
  rw [e]
  exact good_fin hV _ (ArtinGaloisProofs.EigenfunctionModule₂.emb_fst (ArtinGaloisProofs.EigenfunctionModule₂.pF k) (fun _ => rfl) g) _ (good_arch hL g φ hφ _)

end ArtinGaloisProofs.RightTranslatePreservesGood
