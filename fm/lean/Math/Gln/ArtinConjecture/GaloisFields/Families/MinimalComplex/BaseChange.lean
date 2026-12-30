import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
import Gln.ArtinConjecture.GaloisFields.Families.SimplePoints.MinimalModel
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.HomotopyDataBaseChange
open ArtinGalois.Fam

variable {R R' : Type} [CommRing R] [CommRing R']

theorem matrix_map_smul_ringHom₂ {m n : ℕ} (φ : R →+* R') (a : R) (M : Matrix (Fin m) (Fin n) R) :
    (a • M).map φ = φ a • M.map φ := by
  ext i j; simp

theorem sum_map {m n : ℕ} (φ : R →+* R') (l : List (Matrix (Fin m) (Fin n) R)) :
    l.sum.map φ = (l.map fun M => M.map φ).sum := by
  induction l with
  | nil => simp [Matrix.map_zero _ (map_zero φ)]
  | cons a l ih => simp [Matrix.map_add _ (map_add φ), ih]

theorem chainHomotopic_map_mul {rk : ℕ → ℕ} {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} (φ : R →+* R')
    {a b a' b' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R} (h : ChainHomotopic d (fun i => a i * b i) (fun i => a' i * b' i)) :
    ChainHomotopic (fun i => (d i).map φ) (fun i => (a i).map φ * (b i).map φ) (fun i => (a' i).map φ * (b' i).map φ) := by
  have := ArtinGaloisProofs.f6_62m.chainHomotopic_map₃ φ h
  simpa only [Matrix.map_mul] using this

end ArtinGaloisProofs.HomotopyDataBaseChange

namespace ArtinGalois.Fam
open ArtinGaloisProofs.HomotopyDataBaseChange

theorem summandDataBaseChange_holds : ArtinGalois.Fam.SummandDataBaseChange := by
  intro B D c H C R R' _ _ φ σ r K _ ρ ρ' hρ y e Ep rD dD f g
  subst hρ
  have hd : C.baseChangedDifferential (φ.comp σ) r = fun i => (C.baseChangedDifferential σ r i).map φ := rfl
  have ht : ∀ t, C.tR (φ.comp σ) r t = fun i => (C.tR σ r t i).map φ := fun t => rfl
  have hh : ∀ h, C.hR (φ.comp σ) r h = fun i => (C.hR σ r h i).map φ := fun h => rfl
  have hg : ∀ γ, C.gR (φ.comp σ) r γ = fun i => (C.gR σ r γ i).map φ := fun γ => rfl
  constructor
  · rintro ⟨hP, hy, he, hc, hid, hE, hT, hH, hG, hX⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show φ _ = 1
      rw [show σ _ = 1 from hP, map_one]
    · exact hy
    · rw [← he, List.map_map]
      rfl
    · intro i
      simp only [hd]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hc i]
    · intro i
      rw [← Matrix.map_mul, hid i]
    · have hop : C.opE (φ.comp σ) r (e.map fun p => (p.1, φ p.2)) = fun i => (C.opE σ r e i).map φ := by
        funext i
        simp only [Cx.opE, sum_map, List.map_map, Function.comp_def, matrix_map_smul_ringHom₂]
        rfl
      rw [hd, hop]
      exact ArtinGaloisProofs.f6_62m.chainHomotopic_map₃ φ hE
    · intro t
      rw [hd, ht]
      exact chainHomotopic_map_mul φ (hT t)
    · intro h
      rw [hd, hh]
      exact chainHomotopic_map_mul φ (hH h)
    · intro hinv γ hγ
      rw [hd, hg]
      exact chainHomotopic_map_mul φ (hG hinv γ hγ)
    · intro i x hx
      have hZ : ∀ i, C.BaseChangeCycles₂ (φ.comp σ) r ρ' i = C.BaseChangeCycles₂ σ r (ρ'.comp φ) i := fun i => rfl
      have hB : ∀ i, C.BaseChangedBoundaries₃ (φ.comp σ) r ρ' i = C.BaseChangedBoundaries₃ σ r (ρ'.comp φ) i := fun i => by cases i <;> rfl
      rw [hZ] at hx
      obtain ⟨h1, h2⟩ := hX i x hx
      refine ⟨?_, fun t => ?_⟩
      · rw [hZ]; exact h1
      · rw [hB]; exact h2 t
  · rintro ⟨hdd, hm, hρ0, hf, hg', h1, h2⟩
    refine ⟨?_, hm, hρ0, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [← Matrix.map_mul, hdd i, Matrix.map_zero _ (map_zero φ)]
    · intro i
      simp only [hd]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hf i]
    · intro i
      simp only [hd]
      rw [← Matrix.map_mul, ← Matrix.map_mul, hg' i]
    · have := ArtinGaloisProofs.f6_62m.chainHomotopic_map₃ φ h1
      simpa [Matrix.map_mul, Pi.one_def] using this
    · rw [hd]
      have := ArtinGaloisProofs.f6_62m.chainHomotopic_map₃ φ h2
      simpa only [Matrix.map_mul] using this

end ArtinGalois.Fam
