import Gln.ArtinConjecture.GaloisFields.TraceFormula.NonsplitSectionChange.CoordinateMatching
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.QuadraticExtensionCoordinates
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

def blockRearrangement (A0 D0 K1 Z1 R : Type) : A0 ⊕ (D0 ⊕ (((K1 ⊕ R) ⊕ (K1 ⊕ R)) ⊕ ((R ⊕ Z1) ⊕ (R ⊕ Z1)))) ≃
    ((A0 ⊕ R) ⊕ ((D0 ⊕ R) ⊕ ((K1 ⊕ K1) ⊕ (Z1 ⊕ Z1)))) ⊕ (R ⊕ R) where
  toFun
    | .inl a => .inl (.inl (.inl a))
    | .inr (.inl d) => .inl (.inr (.inl (.inl d)))
    | .inr (.inr (.inl (.inl (.inl k)))) => .inl (.inr (.inr (.inl (.inl k))))
    | .inr (.inr (.inl (.inl (.inr t)))) => .inl (.inl (.inr t))
    | .inr (.inr (.inl (.inr (.inl k)))) => .inl (.inr (.inr (.inl (.inr k))))
    | .inr (.inr (.inl (.inr (.inr t)))) => .inl (.inr (.inl (.inr t)))
    | .inr (.inr (.inr (.inl (.inl t)))) => .inr (.inl t)
    | .inr (.inr (.inr (.inl (.inr z)))) => .inl (.inr (.inr (.inr (.inl z))))
    | .inr (.inr (.inr (.inr (.inl t)))) => .inr (.inr t)
    | .inr (.inr (.inr (.inr (.inr z)))) => .inl (.inr (.inr (.inr (.inr z))))
  invFun
    | .inl (.inl (.inl a)) => .inl a
    | .inl (.inr (.inl (.inl d))) => .inr (.inl d)
    | .inl (.inr (.inr (.inl (.inl k)))) => .inr (.inr (.inl (.inl (.inl k))))
    | .inl (.inl (.inr t)) => .inr (.inr (.inl (.inl (.inr t))))
    | .inl (.inr (.inr (.inl (.inr k)))) => .inr (.inr (.inl (.inr (.inl k))))
    | .inl (.inr (.inl (.inr t))) => .inr (.inr (.inl (.inr (.inr t))))
    | .inr (.inl t) => .inr (.inr (.inr (.inl (.inl t))))
    | .inl (.inr (.inr (.inr (.inl z)))) => .inr (.inr (.inr (.inl (.inr z))))
    | .inr (.inr t) => .inr (.inr (.inr (.inr (.inl t))))
    | .inl (.inr (.inr (.inr (.inr z)))) => .inr (.inr (.inr (.inr (.inr z))))
  left_inv := by
    rintro (a | (d | (((k | t) | (k | t)) | ((t | z) | (t | z))))) <;> rfl
  right_inv := by
    rintro (((a | t) | ((d | t) | ((k | k) | (z | z)))) | (t | t)) <;> rfl

variable {n r j : ℕ}

def eps (hrj : r < j) (hjn : j + r ≤ n) : BaseFieldSectionIndex n r (j - 1) ≃ BaseFieldSectionIndex n r j ⊕ (Fin r ⊕ Fin r) :=
  ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (((eK hrj hjn).sumCongr (eK hrj hjn)).sumCongr
    ((eZ hrj hjn).sumCongr (eZ hrj hjn))))).trans
  ((blockRearrangement _ _ _ _ _).trans ((((eA hrj).symm.sumCongr ((eD hrj hjn).symm.sumCongr (Equiv.refl _)))).sumCongr (Equiv.refl _)))

def lev (n r j : ℕ) : BaseFieldSectionIndex n r (j - 1) → ℕ
  | .inl _ => 1
  | .inr (.inl p) => if r + p.1.1.val < j ∧ j ≤ r + p.1.2.val then 1 else 0
  | .inr (.inr (.inl (.inl p))) => if r + p.1.1.val < j then 1 + (p.1.2.val - (n - 2 * r)) else 0
  | .inr (.inr (.inl (.inr p))) => if r + p.1.1.val < j then r + 2 else 0
  | .inr (.inr (.inr _)) => 0

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem kE_symm_apply_eq_re_and_im (T : Type) [Fintype T] (f : T → Q.x.K) (t : T) :
    (kE Q T).symm f (Sum.inl t) = re Q (f t) ∧ (kE Q T).symm f (Sum.inr t) = im Q (f t) := by
  have h := quadraticCoordEquiv_apply Q T ((kE Q T).symm f) t
  rw [MeasurableEquiv.apply_symm_apply] at h
  have := re_eq_and_im_eq Q h.symm
  exact ⟨this.1.symm, this.2.symm⟩

end ArtinGaloisProofs.QuadraticExtensionCoordinates
