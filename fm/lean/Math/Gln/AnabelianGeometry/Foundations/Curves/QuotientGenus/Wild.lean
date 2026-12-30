import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.TameAndWild
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.FixedFieldDegree
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.TowerDegree
import Gln.AnabelianGeometry.Foundations.Curves.QuotientGenus.DimensionBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.LargeDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree

namespace PadicSections
namespace G

open PadicSections.B

theorem eq_of_isGenus {k F : Type} [Field k] [Field F] [Algebra k F] {a b : ℤ}
    (ha : IsGenus k F a) (hb : IsGenus k F b) : a = b := by
  obtain ⟨D, hD⟩ := ha.2
  obtain ⟨E, hE⟩ := hb.2
  have h1 := (hb.1 D).2
  have h2 := (ha.1 E).2
  omega

theorem hurwitzPrimeOrderWild_holds : HurwitzPrimeOrderWild := by
  intro k F _ _ _ _ g g₀ r hff hg hr hrk s hs hsr hne hff0 hg0
  set E := autFixedField₂ s hs with hEdef
  obtain ⟨x0, hx0t, -⟩ := hff0.2.1
  have hx0F : Transcendental k (x0 : F) := fun h =>
    hx0t ((isAlgebraic_algHom_iff E.val E.val.toRingHom.injective).1 h)
  obtain ⟨⟨D0, hD0⟩, hfin0⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k E hff0 x0 hx0t
  obtain ⟨⟨D, hD⟩, hfin⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hff (x0 : F) hx0F
  obtain ⟨hfd0, hdeg0⟩ := hfin0 D0 hD0
  have hdeg := (hfin D hD).2
  have htow := finrank_adjoin_eq_mul_finrank E x0
  have hart := finrank_autFixedField_eq_prime s hs r hr hsr hne
  rw [hart] at htow
  have hpos : 0 < Module.finrank (IntermediateField.adjoin k ({x0} : Set E)) E :=
    Module.finrank_pos
  set d0 : ℤ := (PadicSections.O.DivisorPolePart₂ D0).deg with hd0
  have hdP : (PadicSections.O.DivisorPolePart₂ D).deg = d0 * r := by
    rw [← hdeg, htow, ← hdeg0]; push_cast; ring
  have hd0pos : 1 ≤ d0 := by rw [← hdeg0]; exact_mod_cast hpos
  obtain ⟨g', hg'⟩ := (PadicSections.V.CBaseT_base k E hff0).1
  have hgg : g₀ = g' := eq_of_isGenus hg0 hg'
  set m : ℕ := 2 * g' + 1 with hm
  have hdm0 : (m • PadicSections.O.DivisorPolePart₂ D0).deg = m * d0 := PadicSections.O.hDiv_deg_nsmul₂ m _
  have hdm : (m • PadicSections.O.DivisorPolePart₂ D).deg = m * (d0 * r) := by
    rw [PadicSections.O.hDiv_deg_nsmul₂, hdP]
  have hRR := PadicSections.K.riemann_roch_large_degree k E hff0 g' hg' (m • PadicSections.O.DivisorPolePart₂ D0) (by
    rw [hdm0, hm]; push_cast; nlinarith)
  obtain ⟨hfdW, hlow⟩ := hg.1 (m • PadicSections.O.DivisorPolePart₂ D)
  have hle := finrank_riemannRoch_le_mul_finrank hff s hs r hr hrk hsr hff0 hD0 hD m
  rw [hdm] at hlow
  rw [hdm0] at hRR
  have hle' : (Module.finrank k (LSp (m • PadicSections.O.DivisorPolePart₂ D)) : ℤ) ≤
      (r : ℤ) * (Module.finrank k (LSp (m • PadicSections.O.DivisorPolePart₂ D0)) : ℤ) := by exact_mod_cast hle
  rw [hRR] at hle'
  rw [hgg]
  nlinarith

end G
end PadicSections
