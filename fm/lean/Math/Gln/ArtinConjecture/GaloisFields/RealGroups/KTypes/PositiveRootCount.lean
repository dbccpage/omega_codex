import Gln.ArtinConjecture.GaloisFields.Statements.CochainModel.RootVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PositiveRootIndex
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def jE : B.E →+* ℂ := j.comp (algebraMap B.E DworkFamily.St.Qb)

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ rs D.hEK ι = jE (B := B) j := by
  constructor
  · intro h
    ext x
    exact h _ x.2
  · intro h x hx
    exact congrArg (fun f => f ⟨(x : DworkFamily.St.Qb), hx⟩) h

theorem not_conj (φ : B.E →+* ℂ) : ComplexEmbedding.conjugate φ ≠ φ := by
  intro h
  have h1 : InfinitePlace.IsComplex (InfinitePlace.mk φ) := IsTotallyComplex.isComplex _
  exact InfinitePlace.isComplex_mk_iff.1 h1 h

theorem conjEmbedding_ne_of_phi {ι : D.K →+* ℂ} (_h : Phi D j ι) : cj D ι ≠ ι := fun e =>
  not_conj (rs D.hEK ι) (congrArg (rs D.hEK) e)

theorem not_phi_conjEmbedding_of_phi {ι : D.K →+* ℂ} (h : Phi D j ι) : ¬ Phi D j (cj D ι) := by
  rw [phi_iff] at h ⊢
  intro h'
  exact not_conj (rs D.hEK ι) (h'.trans h.symm)

theorem subsingleton_placeE : Subsingleton (InfinitePlace B.E) := by
  have h := IsTotallyComplex.finrank B.E
  rw [B.dE] at h
  have h2 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces (K := B.E)
  rw [IsTotallyComplex.nrRealPlaces_eq_zero] at h2
  exact Fintype.card_le_one_iff_subsingleton.1 (by omega)

theorem phi_or (ι : D.K →+* ℂ) : Phi D j ι ∨ Phi D j (cj D ι) := by
  haveI := subsingleton_placeE (B := B)
  rcases InfinitePlace.mk_eq_iff.1
    (Subsingleton.elim (InfinitePlace.mk (rs D.hEK ι)) (InfinitePlace.mk (jE (B := B) j))) with h | h
  · exact Or.inl ((phi_iff D j ι).2 h)
  · exact Or.inr ((phi_iff D j _).2 h)

def phiEquiv : {ι : D.K →+* ℂ // Phi D j ι} ≃ InfinitePlace D.K :=
  Equiv.ofBijective (fun ι => InfinitePlace.mk ι.1) ⟨fun a b h => by
      rcases InfinitePlace.mk_eq_iff.1 h with e | e
      · exact Subtype.ext e
      · exfalso
        apply not_phi_conjEmbedding_of_phi D j a.2
        have e' : cj D a.1 = b.1 := e
        rw [e']
        exact b.2,
    fun w => by
      rcases phi_or D j w.embedding with h | h
      · exact ⟨⟨_, h⟩, InfinitePlace.mk_embedding w⟩
      · exact ⟨⟨_, h⟩, (InfinitePlace.mk_conjugate_eq w.embedding).trans (InfinitePlace.mk_embedding w)⟩⟩

theorem card_pairs (n : ℕ) : Fintype.card {p : Fin n × Fin n // p.1 < p.2} = n * (n - 1) / 2 := by
  have e : {p : Fin n × Fin n // p.1 < p.2} ≃ Σ b : Fin n, Fin b.val :=
    { toFun := fun p => ⟨p.1.2, ⟨p.1.1.val, p.2⟩⟩
      invFun := fun q => ⟨(⟨q.2.val, q.2.2.trans q.1.2⟩, q.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]

theorem card_positiveRootIndex : Fintype.card (PositiveRootIndex₂ D j) = D.β := by
  have e : PositiveRootIndex₂ D j ≃ {ι : D.K →+* ℂ // Phi D j ι} × {p : Fin D.N × Fin D.N // p.1 < p.2} :=
    { toFun := fun p => (⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_congr (phiEquiv D j), card_pairs]
  rfl

theorem nonempty_equiv_positiveRootIndex : Nonempty (Fin D.β ≃ PositiveRootIndex₂ D j) :=
  ⟨(Fintype.equivFinOfCardEq (card_positiveRootIndex D j)).symm⟩

end ArtinGaloisProofs.PositiveRootIndex
