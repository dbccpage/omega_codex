import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.NormalisedValues.BoundedElementsStatement

noncomputable section

open Classical

namespace PadicSections.G.ValuationTransfer

open PadicSections.G.ThetaVarieties PadicSections.G.BoundedElementsStatement

theorem ext_val {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (w' : ValuationSubring k) :
    ∃ A : ValuationSubring Ω, A.comap (algebraMap k Ω) = w' := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap k Ω).comp w'.subtype)
  refine ⟨A, ?_⟩
  ext x
  constructor
  · intro hx
    have hx' : algebraMap k Ω x ∈ A := hx
    by_contra hxw
    have hinv : x⁻¹ ∈ w' := (w'.mem_or_inv_mem x).resolve_left hxw
    have hx0 : x ≠ 0 := by rintro rfl; exact hxw w'.zero_mem
    have hu : IsUnit (((algebraMap k Ω).comp w'.subtype).codRestrict A.toSubring hA ⟨x⁻¹, hinv⟩) := by
      refine IsUnit.of_mul_eq_one (b := ⟨algebraMap k Ω x, hx'⟩) ?_
      apply Subtype.ext
      simp [hx0]
    have hu' : IsUnit (⟨x⁻¹, hinv⟩ : w') := IsLocalHom.map_nonunit _ hu
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu'
    have hy' : x⁻¹ * (y : k) = 1 := congrArg Subtype.val hy
    have : (y : k) = x := by
      field_simp at hy'
      exact hy'
    exact hxw (this ▸ y.2)
  · intro hx
    exact hA ⟨x, hx⟩

theorem val_transfer {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (A : ValuationSubring Ω)
    (w' : ValuationSubring k) (h : A.comap (algebraMap k Ω) = w') (y γ : k)
    (hle : A.valuation (algebraMap k Ω y) ≤ A.valuation (algebraMap k Ω γ)) :
    w'.valuation y ≤ w'.valuation γ := by
  by_cases hγ : γ = 0
  · subst hγ
    have : y = 0 := by simpa using hle
    simp [this]
  · have hγ' : algebraMap k Ω γ ≠ 0 := by simpa using hγ
    have h1 : A.valuation (algebraMap k Ω (y / γ)) ≤ 1 := by
      rw [map_div₀, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    have h2 : y / γ ∈ w' := by
      rw [← h]
      exact (A.valuation_le_one_iff _).1 h1
    have h3 : w'.valuation (y / γ) ≤ 1 := (w'.valuation_le_one_iff _).2 h2
    have : y = y / γ * γ := by field_simp
    rw [this, map_mul]
    exact mul_le_of_le_one_left' h3

theorem bounded_elements_finite_of (hNc : BoundedElementsStatement₂) : BoundedElementsFinite := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hK δ S hS
  obtain ⟨hch, hac, -, -⟩ := hU
  haveI : Fact p.Prime := ⟨hp⟩
  haveI := hch
  haveI := hac
  have hinj : Function.Injective (IsScalarTower.toAlgHom K k Ω) :=
    (IsScalarTower.toAlgHom K k Ω).toRingHom.injective
  have hι : ∀ x : k, IsScalarTower.toAlgHom K k Ω x = algebraMap k Ω x := fun _ => rfl
  let S' : Finset k := (S.finite_toSet.preimage hinj.injOn).toFinset
  have hS' : ∀ g : k, g ∈ S' ↔ algebraMap k Ω g ∈ S := by
    intro g
    simp [S', hι]
  have hfin := hNc p K k hK S' δ
  refine (hfin.image (IsScalarTower.toAlgHom K k Ω)).subset ?_
  rintro t ⟨ht, hdeg, y₀, hy₀, y₁, hy₁, h0, hmul, hv⟩
  obtain ⟨t', rfl⟩ := (AlgHom.mem_fieldRange).1 ht
  obtain ⟨a, rfl⟩ := (AlgHom.mem_fieldRange).1 hy₀
  obtain ⟨b, rfl⟩ := (AlgHom.mem_fieldRange).1 hy₁
  refine ⟨t', ⟨?_, a, b, ?_, ?_, ?_⟩, rfl⟩
  · rwa [minpoly.algHom_eq (IsScalarTower.toAlgHom K k Ω) hinj] at hdeg
  · rintro rfl
    exact h0 (map_zero _)
  · apply hinj
    simpa [map_mul] using hmul
  · intro w'
    obtain ⟨A, hA⟩ := ext_val (Ω := Ω) w'
    obtain ⟨⟨γ, hγS, hγ⟩, ⟨γ', hγ'S, hγ'⟩⟩ := hv A
    obtain ⟨g, rfl⟩ := (AlgHom.mem_fieldRange).1 (hS hγS)
    obtain ⟨g', rfl⟩ := (AlgHom.mem_fieldRange).1 (hS hγ'S)
    rw [hι] at hγS hγ'S hγ hγ'
    rw [hι] at hγ hγ'
    exact ⟨⟨g, (hS' g).2 hγS, val_transfer A w' hA a g hγ⟩,
      ⟨g', (hS' g').2 hγ'S, val_transfer A w' hA b g' hγ'⟩⟩

end PadicSections.G.ValuationTransfer
