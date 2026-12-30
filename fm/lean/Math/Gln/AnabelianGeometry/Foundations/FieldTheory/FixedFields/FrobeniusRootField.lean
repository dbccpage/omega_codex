import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.Specialization

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusSubfieldPowers

open PadicSections.G.ThetaVarieties IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def frobeniusRootField₃ (p : ℕ) [ExpChar Ω p] (m : ℕ) (L : IntermediateField K Ω) : IntermediateField K Ω :=
  Subfield.toIntermediateField (L.toSubfield.comap (iterateFrobenius Ω p m)) (fun c => by
    show (iterateFrobenius Ω p m) (algebraMap K Ω c) ∈ L
    rw [iterateFrobenius_def, ← map_pow]
    exact L.algebraMap_mem _)

theorem mem_frobeniusRootField₂ (p : ℕ) [ExpChar Ω p] (m : ℕ) (L : IntermediateField K Ω) (a : Ω) :
    a ∈ frobeniusRootField₃ p m L ↔ a ^ p ^ m ∈ L := by
  show (iterateFrobenius Ω p m) a ∈ L ↔ _
  rw [iterateFrobenius_def]

theorem unif_pow (p : ℕ) [ExpChar Ω p] (F L : IntermediateField K Ω) (hF : F.FG)
    (h : ∀ a ∈ F, ∃ n : ℕ, a ^ p ^ n ∈ L) : ∃ m : ℕ, ∀ a ∈ F, a ^ p ^ m ∈ L := by
  obtain ⟨S, rfl⟩ := hF
  have h' : ∀ s : S, ∃ n : ℕ, (s : Ω) ^ p ^ n ∈ L := fun s => h s (subset_adjoin K _ s.2)
  choose n hn using h'
  refine ⟨S.attach.sup n, fun a ha => ?_⟩
  have hle : adjoin K (S : Set Ω) ≤ frobeniusRootField₃ p (S.attach.sup n) L := by
    rw [adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, mem_frobeniusRootField₂]
    have hs' : n ⟨s, hs⟩ ≤ S.attach.sup n := Finset.le_sup (Finset.mem_attach _ _)
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs'
    rw [hd, pow_add, pow_mul]
    exact pow_mem (hn ⟨s, hs⟩) _
  exact (mem_frobeniusRootField₂ p _ L a).1 (hle ha)

theorem exists_fieldOfDefinition_pow_smul_le₂ (T : ThetaVarietyData K Ω) (p : ℕ) [ExpChar Ω p]
    (h5g : ∀ X (L : IntermediateField K Ω), (∀ a ∈ T.fl X, a ^ p ∈ L) →
      ∃ e : ℕ, T.fl (p ^ e • X) ≤ L) (L : IntermediateField K Ω) :
    ∀ (m : ℕ) (X : T.M), (∀ a ∈ T.fl X, a ^ p ^ m ∈ L) → ∃ e : ℕ, T.fl (p ^ e • X) ≤ L := by
  intro m
  induction m with
  | zero =>
    intro X hX
    refine ⟨0, fun a ha => ?_⟩
    have := hX a (by simpa using ha)
    simpa using this
  | succ m ih =>
    intro X hX
    obtain ⟨e, he⟩ := h5g X (frobeniusRootField₃ p m L) (fun a ha => by
      rw [mem_frobeniusRootField₂, ← pow_mul, ← pow_succ']
      exact hX a ha)
    obtain ⟨e', he'⟩ := ih (p ^ e • X) (fun a ha => (mem_frobeniusRootField₂ p m L a).1 (he ha))
    refine ⟨e' + e, ?_⟩
    rw [pow_add, mul_smul]
    exact he'

end PadicSections.G.FrobeniusSubfieldPowers
