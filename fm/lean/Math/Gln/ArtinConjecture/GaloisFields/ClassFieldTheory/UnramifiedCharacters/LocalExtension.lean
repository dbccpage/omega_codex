import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.DegreeExtension
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnramifiedCharacters.ResidueDegree
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.xiExt
open LocalCorrespondence

theorem loc_ext (x y : LF) (e : Ext x y) (f : ℕ) (hf : 0 < f) (hq : y.q = x.q ^ f) (hQ : 2 ≤ x.q)
    {n : ℕ} (hn : n = 1) (V : WD y n) (hV : ∀ g' : y.W, LF.deg g' = 0 → V.ρ g' = 1) :
    ∃ χ : x.W →* ℂˣ, IsOpen {g | χ g = 1} ∧ ∀ g' g, e.Im g' g → V.tr g' = (χ g : ℂ) := by
  subst hn
  let ψ : y.W →* ℂˣ := MonoidHom.toHomUnits (Matrix.detMonoidHom.comp V.ρ)
  let dY : y.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp y.W.subtype
  let dX : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype
  have hψ : ∀ g, dY g = 1 → ψ g = 1 := by
    intro g hg
    have hd : LF.deg g = 0 := by
      show Multiplicative.toAdd (dY g) = 0
      rw [hg]; rfl
    apply Units.ext
    show (V.ρ g).det = 1
    rw [hV g hd, Matrix.det_one]
  obtain ⟨t, ht⟩ := ext_char ψ dY dX f hf e.Im hψ (fun g' g h => deg_im x y e f hq hQ g' g h)
  refine ⟨(zpowersHom ℂˣ t).comp dX, ?_, ?_⟩
  · have hc : Continuous (fun g : x.W => (g : (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ).2) :=
      continuous_snd.comp continuous_subtype_val
    exact (isOpen_discrete {z : Multiplicative ℤ | zpowersHom ℂˣ t z = 1}).preimage hc
  · intro g' g h
    have h1 := ht g' g h
    have h3 : Matrix.trace (V.ρ g' : Matrix (Fin 1) (Fin 1) ℂ) = Matrix.det (V.ρ g' : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Matrix.trace_fin_one, Matrix.det_fin_one]
    rw [WD.tr, h3]
    have h2 : (V.ρ g').det = ((ψ g' : ℂˣ) : ℂ) := rfl
    rw [h2, h1]
    rfl

end ArtinGaloisProofs.xiExt
