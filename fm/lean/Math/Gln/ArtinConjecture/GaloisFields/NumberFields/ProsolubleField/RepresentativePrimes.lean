import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.LocalCharacterTransport

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

def spanIntegralElements (F' : Fld) (G : Finset Qb) : Ideal (𝓞 F') := Ideal.span {z : 𝓞 F' | ((z : F') : Qb) ∈ G}

def maximalIdealOverSpan (F' : Fld) (G : Finset Qb) : Ideal Zb :=
  if h : ∃ R : Ideal Zb, R.IsMaximal ∧ R.under (𝓞 F') = spanIntegralElements F' G then Classical.choose h else ⊥

theorem maximalIdealOverSpan_spec {F' : Fld} {G : Finset Qb} (h : ∃ R : Ideal Zb, R.IsMaximal ∧ R.under (𝓞 F') = spanIntegralElements F' G) :
    (maximalIdealOverSpan F' G).IsMaximal ∧ (maximalIdealOverSpan F' G).under (𝓞 F') = spanIntegralElements F' G := by
  unfold maximalIdealOverSpan; rw [dif_pos h]; exact Classical.choose_spec h

theorem exists_gens (F' : Fld) [FiniteDimensional ℚ F'] (v : Ideal (𝓞 F')) : ∃ G : Finset Qb, spanIntegralElements F' G = v := by
  have : NumberField F' := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian v : v.FG)
  refine ⟨s.image fun z : 𝓞 F' => ((z : F') : Qb), ?_⟩
  have : {z : 𝓞 F' | ((z : F') : Qb) ∈ s.image fun z : 𝓞 F' => ((z : F') : Qb)} = (s : Set (𝓞 F')) := by
    ext z
    simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨w, hw, he⟩
      have : w = z := by
        apply RingOfIntegers.ext
        exact Subtype.ext he
      exact this ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩
  rw [spanIntegralElements, this]
  exact hs

def gensOf (F' : Fld) (v : Ideal (𝓞 F')) : Finset Qb := if h : ∃ G : Finset Qb, spanIntegralElements F' G = v then Classical.choose h else ∅

theorem gensOf_spec (F' : Fld) [FiniteDimensional ℚ F'] (v : Ideal (𝓞 F')) : spanIntegralElements F' (gensOf F' v) = v := by
  unfold gensOf; rw [dif_pos (exists_gens F' v)]; exact Classical.choose_spec (exists_gens F' v)

def localCharacterValueTable (F' : Fld) (R : Ideal Zb) (L : List Qb) {l : ℕ} (χ : AbsGaloisRat → ZMod l) : Set (List Qb × ℕ) :=
  {q | ∃ g ∈ DecompositionGroupAt R ⊓ Gal F', q = (L.map g, (χ g).val)}

theorem localCharacterValueTable_finite (F' : Fld) (R : Ideal Zb) {l : ℕ} [NeZero l] (χ : AbsGaloisRat → ZMod l) (s : Finset Qb) :
    (localCharacterValueTable F' R s.toList χ).Finite := by
  set N := IntermediateField.adjoin ℚ (s : Set Qb)
  have : FiniteDimensional ℚ N := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let f : (N →ₐ[ℚ] Qb) × ZMod l → List Qb × ℕ := fun q =>
    (s.toList.map fun y => if h : y ∈ N then q.1 ⟨y, h⟩ else 0, q.2.val)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨g, -, rfl⟩
  refine ⟨(((g : AbsGaloisRat) : Qb →ₐ[ℚ] Qb).comp N.val, χ g), ?_⟩
  simp only [f, Prod.mk.injEq, and_true]
  apply List.map_congr_left
  intro y hy
  have hyN : y ∈ N := IntermediateField.subset_adjoin ℚ _ (Finset.mem_toList.mp hy)
  rw [dif_pos hyN]
  rfl

end ArtinGaloisProofs.b1_omega
