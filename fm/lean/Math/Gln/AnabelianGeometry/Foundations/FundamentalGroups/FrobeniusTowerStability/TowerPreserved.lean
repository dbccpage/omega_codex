import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTowerStability.LayerImage

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

theorem le_twT_of_isGalois_of_twUnramOff (l : ℕ) (S : Set (HPlace k L)) (E : IntermediateField L A)
    (hfd : FiniteDimensional L E) (hgal : IsGalois L E)
    (hdeg : ∃ a : ℕ, Module.finrank L E = l ^ a) (hun : twUnramOff k L A S E) :
    E ≤ twT k L A l S := by
  unfold twT
  exact le_iSup_of_le (⟨E, hfd, hgal, hdeg, hun⟩ : {E : IntermediateField L A //
    FiniteDimensional L E ∧ IsGalois L E ∧ (∃ a : ℕ, Module.finrank L E = l ^ a) ∧
      twUnramOff k L A S E}) le_rfl

theorem ringEquiv_mem_twT_of_placeSet_stable (l : ℕ) (S : Set (HPlace k L)) (x : HPlace k L)
    (e : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
    (he1 : ∀ a : L, ∃ a' : L, e (algebraMap L _ a) = algebraMap L _ a')
    (he2 : ∀ a : L, ∃ a' : L, e.symm (algebraMap L _ a) = algebraMap L _ a')
    (hk : ∀ c : k, ∃ c' : k,
      e (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c'))
    (hS : ∀ V ∈ S, ∀ U : ValuationSubring L,
      (∀ a a' : L, e (algebraMap L _ a) = algebraMap L _ a' → (a ∈ V.1 ↔ a' ∈ U)) →
      ∃ V' ∈ S, V'.1 = U) :
    ∀ y : twT k L A l (insert x S), (y : A) ∈ twT k L A l S →
      ((e y : twT k L A l (insert x S)) : A) ∈ twT k L A l S := by
  let T' := twT k L A l (insert x S)
  have hmono : twT k L A l S ≤ T' := twT_mono₃ l (Set.subset_insert x S)
  let K : IntermediateField L A :=
    (((twT k L A l S).toSubfield.comap (T'.val.toRingHom.comp e.toRingHom)).map
      T'.val.toRingHom).toIntermediateField (fun c => by
        refine ⟨algebraMap L T' c, ?_, rfl⟩
        show ((e (algebraMap L T' c) : T') : A) ∈ twT k L A l S
        rw [inducedBaseRingAut_spec e he1 he2 c]
        exact (twT k L A l S).algebraMap_mem _)
  have hK : ∀ a : A, a ∈ K ↔ ∃ y : T', ((e y : T') : A) ∈ twT k L A l S ∧ (y : A) = a :=
    fun a => Iff.rfl
  have hle : twT k L A l S ≤ K := by
    show (⨆ E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}, E.1) ≤ K
    refine iSup_le ?_
    rintro ⟨E, hfd, hgal, hdeg, hun⟩ a ha
    have hET : E ≤ T' := (le_twT_of_isGalois_of_twUnramOff l S E hfd hgal hdeg hun).trans hmono
    have := hfd
    have := hgal
    have himg := frobeniusKeepsTower_compImg l S x e he1 he2 hk hS E hdeg hun hET
    exact (hK a).2 ⟨⟨a, hET ha⟩,
      himg ((mem_intermediateFieldImageRingAut_iff T' e E he2 _).2 ⟨⟨a, hET ha⟩, ha, rfl⟩), rfl⟩
  intro y hy
  obtain ⟨y', hy', hyy⟩ := (hK y).1 (hle hy)
  have : y' = y := Subtype.ext hyy
  rw [← this]
  exact hy'

end G
end PadicSections
