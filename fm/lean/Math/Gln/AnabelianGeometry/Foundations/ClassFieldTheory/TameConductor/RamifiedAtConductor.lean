import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Lemmas

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

theorem tame_character_ramified_at_conductor (hId : BId) (hRD : GaloisCharacterReciprocity) : EtRamT := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M ch et hch hG hT x hx
  by_contra hno
  push Not at hno
  obtain ⟨et', etp, hsplit, ho', ⟨n, hn, hpn, hn'⟩, hop, hinp⟩ := hT
  have hxM : x ∈ M := (Finset.mem_filter.1 hx).1
  have hin0 : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ y ∈ M.erase x, HE.below w ≠ y.1) →
      ∀ i, HE.InertAt i w → et i = 1 := by
    intro w hw hb i hi
    by_cases hbx : HE.below w = x.1
    · exact hno w hbx i hi
    · refine hG.2.1 w hw (fun y hy => ?_) i hi
      by_cases hyx : y = x
      · subst hyx; exact hbx
      · exact hb y (Finset.mem_erase.2 ⟨hyx, hy⟩)
  have hin0' : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ y ∈ M.erase x, HE.below w ≠ y.1) →
      ∀ i, HE.InertAt i w → et' i = 1 := by
    intro w hw hb i hi
    have h := hin0 w hw hb i hi
    rw [hsplit, MonoidHom.mul_apply, hinp w hw i hi, mul_one] at h
    exact h
  obtain ⟨E, hE, hEp⟩ := exists_pow_eq_one_of_isOpen_ker etp hop
  have hprin : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M.erase x, v.1.valuation (a - 1) < 1) → frobeniusDivisorProd (M.erase x) et D = 1 := by
    intro a D ha hD hM
    rw [frobeniusDivisorProd_eq_prod_of_isDivOf pi hpi (M.erase x) et hD hM, hsplit]
    simp only [MonoidHom.mul_apply, mul_zpow, Finset.prod_mul_distrib]
    rw [hRD l p hp hlp ka K hK (M.erase x) et' ho' hin0' ⟨n, hn, Or.inl hpn, hn'⟩ a D ha hD hM,
      hRD l p hp hlp ka K hK ∅ etp hop (fun w hw _ i hi => hinp w hw i hi) ⟨E, hE, Or.inr rfl, hEp⟩
        a D ha hD (by simp), one_mul]
  obtain ⟨N, hN, hNet⟩ := exists_pow_eq_one_of_isOpen_ker et hG.1
  obtain ⟨c0, hc0, hv0, -⟩ := hId ka K hK l pi hpi (M.erase x) (frobeniusDivisorProd (M.erase x) et)
    (frobeniusDivisorProd_add (M.erase x) et) ⟨N, hN, frobeniusDivisorProd_pow (M.erase x) et N hNet⟩ hprin
  have hprinM : ∀ (a : K) (D : B.HDiv ka K), a ≠ 0 → B.IsDivOf ka K a D →
      (∀ v ∈ M, v.1.valuation (a - 1) < 1) → frobeniusDivisorProd M et D = 1 := by
    intro a D ha hD hM
    have hM0 : ∀ v ∈ M.erase x, v.1.valuation (a - 1) < 1 :=
      fun v hv => hM v (Finset.mem_of_mem_erase hv)
    rw [frobeniusDivisorProd_eq_prod_of_isDivOf pi hpi M et hD hM, ← frobeniusDivisorProd_eq_prod_of_isDivOf pi hpi (M.erase x) et hD hM0]
    exact hprin a D ha hD hM0
  obtain ⟨cs, -, -, hu⟩ := hId ka K hK l pi hpi M (frobeniusDivisorProd M et) (frobeniusDivisorProd_add M et)
    ⟨N, hN, frobeniusDivisorProd_pow M et N hNet⟩ hprinM
  have e1 := hu ch hch (fun D hD => hecke_char_uniformizerIdele_eq hp hK pi M ch et hG hD)
  have e2 := hu c0 (isHecke_mono hc0 (Finset.erase_subset x M)) (fun D hD => by
    have hD0 : ∀ v ∈ M.erase x, D v = 0 := fun v hv => hD v (Finset.mem_of_mem_erase hv)
    rw [hv0 D hD0, frobeniusDivisorProd_eq_prod_of_eq_zero (M.erase x) et hD0, frobeniusDivisorProd_eq_prod_of_eq_zero M et hD])
  have hcc : ch = c0 := e1.trans e2.symm
  obtain ⟨u, hu1, hu2⟩ := (Finset.mem_filter.1 hx).2
  apply hu2
  rw [hcc]
  refine hc0.2.2 u (fun v => ?_) (fun v hv => ?_)
  · by_cases hvx : v = x
    · subst hvx; exact hu1.2
    · rw [hu1.1 v hvx]; simp
  · have hvx : v ≠ x := Finset.ne_of_mem_erase hv
    rw [hu1.1 v hvx]; simp

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
