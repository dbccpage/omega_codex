import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspLineDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly
open ArtinAllFields ArtinAllFields.EF.Sh

theorem charpolyRev_conj {R : Type} [CommRing R] {n : ℕ} (M A B : Matrix (Fin n) (Fin n) R) (h : B * A = 1)
    (hAB : A * B = 1) : (A * M * B).charpolyRev = M.charpolyRev := by
  unfold Matrix.charpolyRev
  have : (1 : Matrix (Fin n) (Fin n) (Polynomial R)) - (Polynomial.X : Polynomial R) • (A * M * B).map Polynomial.C =
      A.map Polynomial.C * ((1 : Matrix (Fin n) (Fin n) (Polynomial R)) - (Polynomial.X : Polynomial R) • M.map Polynomial.C) *
        B.map Polynomial.C := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, ← Matrix.map_mul, hAB, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  rw [this, Matrix.det_mul, Matrix.det_mul, mul_comm, ← mul_assoc, ← Matrix.det_mul, ← Matrix.map_mul, h,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.det_one, one_mul]

variable {p N : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E}

theorem frob_spec (u : F.Prime) : ArtinSoluble.Place.IsFrob F.G u.place (Gal.frob u : ArtinSoluble.𝔾 p) := by
  obtain ⟨φ, hφ⟩ := ArtinSoluble.Place.exists_isFrob F.K u.place
  exact Classical.epsilon_spec (p := fun g : F.G => ArtinSoluble.Place.IsFrob F.G u.place (g : ArtinSoluble.𝔾 p)) ⟨⟨φ, hφ.1⟩, hφ⟩

theorem frob_at {R : Type} [CommRing R] (r : ArtinSoluble.MatRep F.G (Fin N) R) {u : F.Prime} {w : ArtinSoluble.Place p} (hw : F.prime w = u) :
    ∃ φ : F.G, ArtinSoluble.Place.IsFrob F.G w (φ : ArtinSoluble.𝔾 p) ∧ (r φ).charpolyRev = (r (Gal.frob u)).charpolyRev := by
  have hq : (⟦u.place⟧ : F.Prime) = ⟦w⟧ := by
    rw [show (⟦w⟧ : F.Prime) = F.prime w from rfl, hw]
    exact Quotient.out_eq u
  obtain ⟨h, hh⟩ := Quotient.exact hq
  have hh' : (h : ArtinSoluble.𝔾 p) • w = u.place := hh
  have hf := (frob_spec u).smul (g := ((h⁻¹ : F.G) : ArtinSoluble.𝔾 p)) (h⁻¹ : F.G).2
  rw [← hh', smul_smul, ← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, one_smul] at hf
  refine ⟨h⁻¹ * Gal.frob u * h, by simpa [mul_assoc] using hf, ?_⟩
  rw [map_mul, map_mul]
  exact charpolyRev_conj _ _ _ (by rw [← map_mul, mul_inv_cancel, map_one]) (by rw [← map_mul, inv_mul_cancel, map_one])

theorem frob_unique {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (r : ArtinSoluble.MatRep F.G (Fin N) R)
    (hrep : ArtinSoluble.MatRep.IsRep A r (ArtinSoluble.pPlaces p)) {w : ArtinSoluble.Place p} (hw : w ∉ ArtinSoluble.pPlaces p) {φ φ' : F.G}
    (hφ : ArtinSoluble.Place.IsFrob F.G w (φ : ArtinSoluble.𝔾 p)) (hφ' : ArtinSoluble.Place.IsFrob F.G w (φ' : ArtinSoluble.𝔾 p)) : r φ' = r φ := by
  have hi := (hφ.isFrob_iff).1 hφ'
  have h1 : r (φ⁻¹ * φ') = 1 := hrep.unr _ ⟨w, hw, by simpa using hi.1⟩
  have : φ' = φ * (φ⁻¹ * φ') := by group
  rw [this, map_mul, h1, mul_one]

theorem charpolyRev_frob_ofQ {A R : Type} [CommRing A] [CommRing R] [Algebra A R] (r : ArtinSoluble.MatRep F.G (Fin N) R)
    (hrep : ArtinSoluble.MatRep.IsRep A r (ArtinSoluble.pPlaces p)) {P : ArtinSoluble.QPlace} (hP : ArtinSoluble.Place.ofQ p P ∉ ArtinSoluble.pPlaces p) {φ : ArtinSoluble.𝔾 p}
    (hF : ArtinSoluble.Place.IsFrob F.G (ArtinSoluble.Place.ofQ p P) φ) :
    (r ⟨φ, hF.1⟩).charpolyRev = (r (Gal.frob (F.prime (ArtinSoluble.Place.ofQ p P)))).charpolyRev := by
  obtain ⟨ψ, hψ, hc⟩ := frob_at r (u := F.prime (ArtinSoluble.Place.ofQ p P)) rfl
  rw [← hc, frob_unique r hrep hP hψ (φ' := ⟨φ, hF.1⟩) hF]

theorem ofQ_not_pPlaces {P : ArtinSoluble.QPlace} (hp : ((p : ℤ) : ArtinSoluble.AlgebraicIntegers₃) ∉ P.ideal) : ArtinSoluble.Place.ofQ p P ∉ ArtinSoluble.pPlaces p := by
  intro h
  have h1 : (ArtinSoluble.Place.ofQ p P).char = ((p : ℕ) : (↑ArtinSoluble.NatHyperfilter : Filter ℕ).Germ ℕ) := h
  rw [ArtinSoluble.Place.ofQ, ArtinSoluble.Place.char_ofSeq] at h1
  have h2 : P.char = p := Filter.Germ.const_inj.1 h1
  apply hp
  have h3 : ((p : ℕ) : ArtinSoluble.AlgebraicIntegers₃ ⧸ P.ideal) = 0 := by
    rw [← h2]
    exact ringChar.Nat.cast_ringChar
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact_mod_cast h3

end ArtinAllFieldsProofs.UnramifiedFrobeniusCharpoly
