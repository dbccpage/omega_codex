import Gln.ArtinConjecture.GaloisFields.Families.GermDescent.TopCoefficientUnit

set_option autoImplicit false

open Polynomial Filter ArtinGalois.Fam

noncomputable section

namespace ArtinGaloisProofs.ReflectedHeckePolynomial

variable {B : Base} {D D' : Datum B} {c : Coef B}

theorem exists_charpoly_pow_at_place [CanP] {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0) (Z : Cmp D' c) {O : Type}
    [CommRing O] [IsDomain O] (e : 𝓕.A →+* Z.A) (G : 𝓕.TT →+* O) (t : Z.A →+* O)
    (he : t.comp e = G.comp (algebraMap 𝓕.A 𝓕.TT)) (w1 : ℕ → RamanujanSelberg.Pl D'.K) (w : RamanujanSelberg.Pl D.K)
    (hoff : Off D fun _ => w) (f : ℕ) (hf : 0 < f)
    (h : PowRoots D.N f (Z.H w1) ((𝓕.H fun _ => w).map e)) :
    ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) O), M.charpoly = (reflect D.N (Z.H w1)).map t ∧
      (M ^ f).charpoly = ((𝓕.FamilyHeckePolynomial fun _ => w).map G).reverse := by
  have hQ : ((𝓕.H fun _ => w).map e).map t = (𝓕.FamilyHeckePolynomial fun _ => w).map G := by
    rw [Polynomial.map_map, he, ← Polynomial.map_map]
    simp only [Cmp.H, FamilyThroughAnchor.FamilyHeckePolynomial, FamilyThroughAnchor.πT, Polynomial.map_map]
  have h' : PowRoots D.N f ((Z.H w1).map t) ((𝓕.FamilyHeckePolynomial fun _ => w).map G) := by
    intro L _ _ y
    obtain ⟨α, h1, h2⟩ := h L (y.comp t)
    refine ⟨α, ?_, ?_⟩
    · rw [Polynomial.map_map]; exact h1
    · rw [← hQ, Polynomial.map_map, Polynomial.map_map]
      rw [Polynomial.map_map] at h2
      exact h2
  have hdeg : ((𝓕.FamilyHeckePolynomial fun _ => w).map G).natDegree = D.N := by
    have hu : IsUnit (G (algebraMap 𝓕.A 𝓕.TT (𝓕.π ((LimitHeckePolynomial₂ D c fun _ => w).coeff D.N)))) :=
      ((top_unit 𝓕.toCmp w hoff).map _).map _
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · exact natDegree_map_le.trans (natDegree_map_le.trans (ArtinGaloisProofs.FamilyInductionBase.natDegree_limitHeckePolynomial_le _))
    · rw [coeff_map]
      simp only [FamilyThroughAnchor.FamilyHeckePolynomial, FamilyThroughAnchor.πT, coeff_map, RingHom.comp_apply]
      exact hu.ne_zero
  obtain ⟨m, M, hM1, hM2⟩ := exists_charpoly_pow_of_powRoots hf h' hdeg
  exact ⟨m, M, by rw [hM1, reflect_map], hM2⟩

end ArtinGaloisProofs.ReflectedHeckePolynomial
