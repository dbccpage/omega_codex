import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HeckeChainMap.InfinitePart
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeDifferential
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def resE (ι : D.K →+* ℂ) : B.E →+* ℂ := ι.comp (IntermediateField.inclusion D.hEK).toRingHom
def jE (B : Base) (j : DworkFamily.St.Qb →+* ℂ) : B.E →+* ℂ := j.comp (algebraMap B.E DworkFamily.St.Qb)

theorem phi_iff (ι : D.K →+* ℂ) : Phi D j ι ↔ resE D ι = jE B j := by
  constructor
  · intro h; ext e
    exact h (IntermediateField.inclusion D.hEK e) e.2
  · intro h x hx
    have := congrArg (fun f : B.E →+* ℂ => f ⟨(x : DworkFamily.St.Qb), hx⟩) h
    exact this

theorem restrictEmbedding_conjEmbedding₂ (ι : D.K →+* ℂ) : resE D (cj D ι) = ComplexEmbedding.conjugate (resE D ι) := by
  ext e; simp [resE, cj, ComplexEmbedding.conjugate_coe_eq]

omit D in
theorem conjugate_jE_ne (B : Base) (j : DworkFamily.St.Qb →+* ℂ) : ComplexEmbedding.conjugate (jE B j) ≠ jE B j := by
  intro h
  have hr : ComplexEmbedding.IsReal (jE B j) := ComplexEmbedding.isReal_iff.2 h
  have hc := IsTotallyComplex.isComplex (InfinitePlace.mk (jE B j))
  rw [InfinitePlace.isComplex_iff] at hc
  exact hc (by
    rcases InfinitePlace.embedding_mk_eq (jE B j) with e | e <;> rw [e]
    · exact hr
    · exact ComplexEmbedding.isReal_conjugate_iff.2 hr)

theorem phi_xor (ι : D.K →+* ℂ) : Phi D j ι ↔ ¬ Phi D j (cj D ι) := by
  rw [phi_iff, phi_iff, restrictEmbedding_conjEmbedding₂]
  constructor
  · intro h h'
    rw [h] at h'
    exact conjugate_jE_ne B j h'
  · intro h
    by_contra h2
    have h3 : resE D ι ≠ ComplexEmbedding.conjugate (jE B j) := by
      intro e; apply h; rw [e]; exact star_star _
    have hcard := Embeddings.card (B.E) ℂ
    rw [B.dE] at hcard
    have hs : ({resE D ι, jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (conjugate_jE_ne B j).symm]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h2, h3⟩
    have := Finset.card_le_univ ({resE D ι, jE B j, ComplexEmbedding.conjugate (jE B j)} : Finset (B.E →+* ℂ))
    omega

theorem conjEmbedding_conjEmbedding₃ (ι : D.K →+* ℂ) : cj D (cj D ι) = ι := by ext x; simp [cj]

theorem conjEmbedding_eq_conjugate (ι : D.K →+* ℂ) : cj D ι = ComplexEmbedding.conjugate ι := by
  ext x; simp [cj, ComplexEmbedding.conjugate_coe_eq]

include j in
theorem isComplex_all (v : InfinitePlace D.K) : v.IsComplex := by
  rw [InfinitePlace.isComplex_iff]
  intro hr
  have e : cj D v.embedding = v.embedding := by rw [conjEmbedding_eq_conjugate]; exact ComplexEmbedding.isReal_iff.1 hr
  have := phi_xor D j v.embedding
  rw [e] at this
  tauto

def eV (v : InfinitePlace D.K) : v.Completion ≃+* ℂ :=
  if Phi D j v.embedding then
    RingEquiv.ofBijective _ (InfinitePlace.Completion.bijective_extensionEmbedding_of_isComplex (isComplex_all D j v))
  else (RingEquiv.ofBijective _
    (InfinitePlace.Completion.bijective_extensionEmbedding_of_isComplex (isComplex_all D j v))).trans starRingAut

def phV (v : InfinitePlace D.K) : D.K →+* ℂ := if Phi D j v.embedding then v.embedding else cj D v.embedding

theorem ext_rel (ι : D.K →+* ℂ) (z : (InfinitePlace.mk ι).Completion) :
    ext D ι z = if Phi D j ι then eV D j _ z else starRingEnd ℂ (eV D j _ z) := by
  have hx := phi_xor D j ι
  unfold ext eV
  by_cases he : (InfinitePlace.mk ι).embedding = ι
  · rw [if_pos he]
    simp only [he]
    split_ifs <;> simp
  · rw [if_neg he]
    have he' : (InfinitePlace.mk ι).embedding = cj D ι := by
      rcases InfinitePlace.embedding_mk_eq ι with e | e
      · exact absurd e he
      · rw [e, conjEmbedding_eq_conjugate]
    simp only [he']
    by_cases hp : Phi D j ι
    · have : ¬ Phi D j (cj D ι) := hx.1 hp
      simp [hp, this]
    · have : Phi D j (cj D ι) := by tauto
      simp [hp, this]

theorem placeEmbedding_mk_eq_ite (ι : D.K →+* ℂ) : phV D j (InfinitePlace.mk ι) = if Phi D j ι then ι else cj D ι := by
  have hx := phi_xor D j ι
  unfold phV
  by_cases he : (InfinitePlace.mk ι).embedding = ι
  · rw [he]
  · have he' : (InfinitePlace.mk ι).embedding = cj D ι := by
      rcases InfinitePlace.embedding_mk_eq ι with e | e
      · exact absurd e he
      · rw [e, conjEmbedding_eq_conjugate]
    rw [he']
    by_cases hp : Phi D j ι
    · have : ¬ Phi D j (cj D ι) := hx.1 hp
      simp [hp, this, conjEmbedding_conjEmbedding₃]
    · have : Phi D j (cj D ι) := by tauto
      simp [hp, this]

end ArtinGaloisProofs.CochainHeckeDifferential
