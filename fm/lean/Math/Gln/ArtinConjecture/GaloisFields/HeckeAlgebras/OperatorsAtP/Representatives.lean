import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.DiagonalCommutation
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugateDecomposition
open ArtinGalois.Fam ArtinGaloisProofs.UOperatorCommutation
variable {B : Base} {D : Datum B}

def InterConjugateSubgroup (U : Subgroup (FiniteAdelicGL₁₁ D)) (t : FiniteAdelicGL₁₁ D) : Subgroup (FiniteAdelicGL₁₁ D) where
  carrier := {g | g ∈ U ∧ t⁻¹ * g * t ∈ U}
  one_mem' := ⟨U.one_mem, by simp [U.one_mem]⟩
  mul_mem' := fun {a b} ha hb => ⟨U.mul_mem ha.1 hb.1, by
    have := U.mul_mem ha.2 hb.2
    convert this using 1; group⟩
  inv_mem' := fun {a} ha => ⟨U.inv_mem ha.1, by
    have := U.inv_mem ha.2
    convert this using 1; group⟩

lemma fin_quot (U : Subgroup (FiniteAdelicGL₁₁ D)) (hUo : IsOpen (U : Set (FiniteAdelicGL₁₁ D))) (hUc : IsCompact (U : Set (FiniteAdelicGL₁₁ D)))
    (t : FiniteAdelicGL₁₁ D) : Finite (U ⧸ (InterConjugateSubgroup U t).subgroupOf U) := by
  haveI : CompactSpace U := isCompact_iff_compactSpace.1 hUc
  apply Subgroup.quotient_finite_of_isOpen
  have ho : IsOpen ((InterConjugateSubgroup U t : Set (FiniteAdelicGL₁₁ D))) := by
    have e : (InterConjugateSubgroup U t : Set (FiniteAdelicGL₁₁ D)) = (U : Set (FiniteAdelicGL₁₁ D)) ∩ (fun g => t⁻¹ * g * t) ⁻¹' (U : Set (FiniteAdelicGL₁₁ D)) := rfl
    rw [e]
    exact hUo.inter (hUo.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  exact ho.preimage continuous_subtype_val

theorem exists_good (U : Subgroup (FiniteAdelicGL₁₁ D)) (hUo : IsOpen (U : Set (FiniteAdelicGL₁₁ D))) (hUc : IsCompact (U : Set (FiniteAdelicGL₁₁ D)))
    (t : FiniteAdelicGL₁₁ D) (hdec : ∀ u ∈ U, ∃ q ∈ U, t * q * t⁻¹ ∈ U ∧ t⁻¹ * (q⁻¹ * u) * t ∈ U) :
    ∃ Rs : Finset (FiniteAdelicGL₁₁ D), Good D U t Rs ∧ ∀ x ∈ Rs, t * (x * t⁻¹) * t⁻¹ ∈ U := by
  haveI := fin_quot U hUo hUc t
  haveI : Fintype (U ⧸ (InterConjugateSubgroup U t).subgroupOf U) := Fintype.ofFinite _
  have hrep : ∀ c : U ⧸ (InterConjugateSubgroup U t).subgroupOf U, ∃ q : U, t * (q : FiniteAdelicGL₁₁ D) * t⁻¹ ∈ U ∧
      (QuotientGroup.mk q : U ⧸ (InterConjugateSubgroup U t).subgroupOf U) = c := by
    intro c
    induction c using QuotientGroup.induction_on with
    | H u =>
      obtain ⟨q, hq, hq1, hq2⟩ := hdec u u.2
      refine ⟨⟨q, hq⟩, hq1, ?_⟩
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      exact ⟨U.mul_mem (U.inv_mem hq) u.2, by simpa using hq2⟩
  choose r hr1 hr2 using hrep
  have key : ∀ c c' : U ⧸ (InterConjugateSubgroup U t).subgroupOf U, t⁻¹ * ((r c : FiniteAdelicGL₁₁ D)⁻¹ * (r c' : FiniteAdelicGL₁₁ D)) * t ∈ U → c = c' := by
    intro c c' h
    rw [← hr2 c, ← hr2 c', QuotientGroup.eq, Subgroup.mem_subgroupOf]
    exact ⟨U.mul_mem (U.inv_mem (r c).2) (r c').2, by simpa using h⟩
  have mem_c : ∀ u : U, t⁻¹ * ((r (QuotientGroup.mk u) : FiniteAdelicGL₁₁ D)⁻¹ * (u : FiniteAdelicGL₁₁ D)) * t ∈ U := by
    intro u
    have h := hr2 (QuotientGroup.mk u)
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at h
    simpa using h.2
  refine ⟨Finset.univ.image (fun c => (r c : FiniteAdelicGL₁₁ D) * t), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨r c, (r c).2, 1, U.one_mem, by simp⟩
  · rintro y ⟨a, ha, b, hb, rfl⟩
    refine ⟨(r (QuotientGroup.mk ⟨a, ha⟩) : FiniteAdelicGL₁₁ D) * t, ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have h := U.mul_mem (mem_c ⟨a, ha⟩) hb
      convert h using 1; simp only [mul_inv_rev]; group
    · rintro z ⟨hz, hzu⟩
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
      have h2 := U.mul_mem (mem_c ⟨a, ha⟩) hb
      have h3 := U.mul_mem h2 (U.inv_mem hzu)
      have e := key (QuotientGroup.mk ⟨a, ha⟩) c (by convert h3 using 1; simp only [mul_inv_rev, inv_inv]; group)
      rw [← e]
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    simpa using (r c).2
  · intro x hx
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx
    simpa [mul_assoc] using hr1 c

end ArtinGaloisProofs.LevelConjugateDecomposition
