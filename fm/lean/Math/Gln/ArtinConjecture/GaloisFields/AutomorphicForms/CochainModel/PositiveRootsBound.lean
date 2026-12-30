import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.Basic
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainLowDegreeBound
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

theorem phi_or {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (ι : D.K →+* ℂ) :
    Phi D j ι ∨ Phi D j (cj D ι) := by
  let a : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
  let b : B.E →+* ℂ := j.comp (algebraMap B.E DworkFamily.St.Qb)
  have hne : (starRingEnd ℂ).comp a ≠ a := fun h =>
    InfinitePlace.isComplex_iff.mp (IsTotallyComplex.isComplex (InfinitePlace.mk a))
      (by
        rcases InfinitePlace.embedding_mk_eq a with he | he <;> rw [he]
        · exact h
        · exact ComplexEmbedding.isReal_conjugate_iff.mpr h)
  have hc : Fintype.card (B.E →+* ℂ) = 2 := by rw [Embeddings.card]; exact B.dE
  have hb : b = a ∨ b = (starRingEnd ℂ).comp a := by
    by_contra hh
    push_neg at hh
    have h3 : ({a, (starRingEnd ℂ).comp a, b} : Finset (B.E →+* ℂ)).card = 3 :=
      Finset.card_eq_three.mpr ⟨_, _, _, hne.symm, hh.1.symm, hh.2.symm, rfl⟩
    have := Finset.card_le_univ ({a, (starRingEnd ℂ).comp a, b} : Finset (B.E →+* ℂ))
    omega
  rcases hb with hb | hb
  · exact Or.inl fun x hx => (RingHom.congr_fun hb ⟨(x : DworkFamily.St.Qb), hx⟩).symm
  · exact Or.inr fun x hx => (RingHom.congr_fun hb ⟨(x : DworkFamily.St.Qb), hx⟩).symm

theorem places_le {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) :
    Fintype.card (InfinitePlace D.K) ≤ Fintype.card {ι : D.K →+* ℂ // Phi D j ι} := by
  refine Fintype.card_le_of_surjective (fun ι => InfinitePlace.mk ι.1) fun w => ?_
  rcases phi_or D j w.embedding with h | h
  · exact ⟨⟨_, h⟩, InfinitePlace.mk_embedding w⟩
  · exact ⟨⟨_, h⟩, (InfinitePlace.mk_conjugate_eq w.embedding).trans (InfinitePlace.mk_embedding w)⟩

theorem card_pairs (n : ℕ) :
    Fintype.card {q : Fin n × Fin n // q.1 < q.2} = n * (n - 1) / 2 := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun a b : Fin n => a < b), Fintype.card_sigma]
  have h : ∀ a : Fin n, Fintype.card {b : Fin n // a < b} = n - 1 - a.val := fun a => by
    rw [Fintype.card_subtype, Finset.filter_lt_eq_Ioi, Fin.card_Ioi]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun a => n - 1 - a), Finset.sum_range_reflect (fun a => a),
    Finset.sum_range_id]

theorem beta_le {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) :
    D.β ≤ Fintype.card {p : WeightBasisIndex₂ D j // p.2.1 < p.2.2} := by
  let e : {p : WeightBasisIndex₂ D j // p.2.1 < p.2.2} ≃
      {ι : D.K →+* ℂ // Phi D j ι} × {q : Fin D.N × Fin D.N // q.1 < q.2} :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, card_pairs]
  exact Nat.mul_le_mul_right _ (places_le D j)

end ArtinGaloisProofs.CochainLowDegreeBound

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem cochLowOf_holds : ArtinGalois.HarmonicFormComparison.CochLowOf := by
  intro hC hW hT hP B D j wt V _ _ σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE i hi
  rw [eq_bot_iff]
  intro ω hω
  rw [Submodule.mem_bot]
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact AlternatingMap.ext fun X => funext fun x => Subsingleton.elim _ _
  obtain ⟨ν, hν⟩ := hT D j wt σ ρi hwt hext hV
  refine hC D j wt σ ρi hwt hext U Uw S f A hn hlev hsph hreg hsat hGE ν hν i ω hω
    fun X ν' ℓ hℓ hX hsum x => ?_
  by_cases h0 : ℓ = 0
  · simp [h0]
  exfalso
  have hr := (hW D j ν ν' i X hX (hν.2 ν' ⟨ℓ, h0, hℓ⟩) hsum).1
  choose g hg using fun p : {p : WeightBasisIndex₂ D j // p.2.1 < p.2.2} => hr p.1 p.2
  have hinj : Function.Injective g := fun p q h => Subtype.ext (by rw [← hg p, ← hg q, h])
  have h1 := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at h1
  exact absurd ((ArtinGaloisProofs.CochainLowDegreeBound.beta_le D j).trans h1) (not_le.mpr hi)

end ArtinGalois.HarmonicFormComparison
