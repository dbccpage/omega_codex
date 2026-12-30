import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.Levels
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)
variable {n r j : ℕ}

section dec
variable (b : BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) → Q.y.K)

theorem baseFieldCoordProdEquiv_fst_fst (a : Fin (j - r) × Fin r) : (baseFieldCoordProdEquiv Q n r j b).1.1 a = b (.inl (.inl a)) := rfl
theorem baseFieldCoordProdEquiv_fst_snd_fst (p : QL.TYd n r j) : (baseFieldCoordProdEquiv Q n r j b).1.2.1 p = b (.inl (.inr (.inl p))) := rfl
theorem baseFieldCoordProdEquiv_fst_snd_snd_fst (p : QL.TYk n r j) : (baseFieldCoordProdEquiv Q n r j b).1.2.2.1 p =
    Q.e.f (b (.inl (.inr (.inr (.inl (.inl p)))))) + Q.δv * Q.e.f (b (.inl (.inr (.inr (.inl (.inr p)))))) :=
  quadraticCoordEquiv_apply Q _ _ p
theorem baseFieldCoordProdEquiv_fst_snd_snd_snd (z : Fin r × Fin (n - j - 1)) : (baseFieldCoordProdEquiv Q n r j b).1.2.2.2 z =
    Q.e.f (b (.inl (.inr (.inr (.inr (.inl z)))))) + Q.δv * Q.e.f (b (.inl (.inr (.inr (.inr (.inr z)))))) :=
  quadraticCoordEquiv_apply Q _ _ z
theorem baseFieldCoordProdEquiv_snd (t : Fin r) : (baseFieldCoordProdEquiv Q n r j b).2 t = Q.e.f (b (.inr (.inl t))) + Q.δv * Q.e.f (b (.inr (.inr t))) :=
  quadraticCoordEquiv_apply Q _ _ t
end dec

section InverseDecomposition
variable (J : ℕ) (P : Q.SectionCoordinates n r J)

theorem baseFieldCoordEquiv_symm_inl (a : Fin (J - r) × Fin r) : (baseFieldCoordEquiv Q n r J).symm P (.inl a) = P.1 a := rfl
theorem baseFieldCoordEquiv_symm_inr_inl (p : QL.TYd n r J) : (baseFieldCoordEquiv Q n r J).symm P (.inr (.inl p)) = P.2.1 p := rfl
theorem baseFieldCoordEquiv_symm_inr_inr_inl (p : QL.TYk n r J) : (baseFieldCoordEquiv Q n r J).symm P (.inr (.inr (.inl (.inl p)))) = re Q (P.2.2.1 p) ∧
    (baseFieldCoordEquiv Q n r J).symm P (.inr (.inr (.inl (.inr p)))) = im Q (P.2.2.1 p) :=
  kE_symm_apply_eq_re_and_im Q _ P.2.2.1 p
theorem baseFieldCoordEquiv_symm_inr_inr_inr (z : Fin r × Fin (n - J - 1)) : (baseFieldCoordEquiv Q n r J).symm P (.inr (.inr (.inr (.inl z)))) = re Q (P.2.2.2 z) ∧
    (baseFieldCoordEquiv Q n r J).symm P (.inr (.inr (.inr (.inr z)))) = im Q (P.2.2.2 z) :=
  kE_symm_apply_eq_re_and_im Q _ P.2.2.2 z
end InverseDecomposition

section epsilon
variable (hrj : r < j) (hjn : j + r ≤ n)

theorem eps_X (a : Fin (j - 1 - r) × Fin r) :
    eps hrj hjn (.inl a) = .inl (.inl (⟨a.1.val, by omega⟩, a.2)) := rfl

theorem eps_inr_inl (p : QL.TYd n r (j - 1)) :
    eps hrj hjn (.inr (.inl p)) = .inl (.inr (.inl ⟨p.1, p.2.1, by have := p.2.2; omega⟩)) := rfl

theorem eps_inr_inr_inl_inl_of_eq (p : QL.TYk n r (j - 1)) (h : p.1.1.val = j - 1 - r) :
    eps hrj hjn (.inr (.inr (.inl (.inl p)))) =
      .inl (.inl (⟨j - 1 - r, by omega⟩, ⟨p.1.2.val - (n - 2 * r), by have := p.2; omega⟩)) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply]
  rw [show (eK hrj hjn) p = .inr ⟨p.1.2.val - (n - 2 * r), by have := p.2; omega⟩ from dif_pos h]
  rfl

theorem eps_inr_inr_inl_inr_of_eq (p : QL.TYk n r (j - 1)) (h : p.1.1.val = j - 1 - r) :
    eps hrj hjn (.inr (.inr (.inl (.inr p)))) =
      .inl (.inr (.inl ⟨(⟨j - 1 - r, by omega⟩, ⟨n - 2 * r + (p.1.2.val - (n - 2 * r)), by have := p.2; omega⟩),
        by simp only [Fin.lt_def]; omega, by dsimp only; have := p.2; omega⟩)) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply]
  rw [show (eK hrj hjn) p = .inr ⟨p.1.2.val - (n - 2 * r), by have := p.2; omega⟩ from dif_pos h]
  rfl

theorem eps_inr_inr_inl_inl_of_ne (p : QL.TYk n r (j - 1)) (h : ¬ p.1.1.val = j - 1 - r) :
    eps hrj hjn (.inr (.inr (.inl (.inl p)))) =
      .inl (.inr (.inr (.inl (.inl ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩)))) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply]
  rw [show (eK hrj hjn) p = .inl ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩ from dif_neg h]
  rfl

theorem eps_inr_inr_inl_inr_of_ne (p : QL.TYk n r (j - 1)) (h : ¬ p.1.1.val = j - 1 - r) :
    eps hrj hjn (.inr (.inr (.inl (.inr p)))) =
      .inl (.inr (.inr (.inl (.inr ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩)))) := by
  simp only [eps, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Sum.map_inl, Equiv.refl_apply]
  rw [show (eK hrj hjn) p = .inl ⟨p.1, p.2.1, by have := p.2; omega, by have := p.2; omega⟩ from dif_neg h]
  rfl

end epsilon

end ArtinGaloisProofs.QuadraticExtensionCoordinates
