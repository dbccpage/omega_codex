import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.PlaceAndSpecialization
import Gln.AnabelianGeometry.Foundations.Curves.BihomogeneousRelation.PrimeDividesVanishing

namespace PadicSections
namespace G

open MvPolynomial

theorem bihomPrimeAtPlace_holds : PadicSections.G.BihomPrimeAtPlace := by
  intro k _ _ Red De Si HHb evb La hRed hcl hcut hnet hLb hLi hLd hLh
  obtain ⟨T, -, hT⟩ := hcl
  have hP : Prime La := UniqueFactorizationMonoid.irreducible_iff_prime.mp hLi
  have hev : ∀ s s' : Fin 3 → k, eval (Sum.elim s s')
      (rename Sum.inl De * rename Sum.inr De * rename Sum.inl evb) =
      eval s De * eval s' De * eval s evb := by
    intro s s'
    simp [eval_rename]
  have ht : ∀ t ∈ T, La ∣ t := by
    intro t htT
    have hd : La ∣ t * (rename Sum.inl De * rename Sum.inr De * rename Sum.inl evb) := by
      refine prime_dvd_of_eval_eq_zero_on_zeroLocus hP _ (fun x hx => ?_)
      obtain ⟨s, s', rfl⟩ : ∃ s s' : Fin 3 → k, x = Sum.elim s s' :=
        ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
      rw [eval_mul, hev]
      by_cases h0 : eval s De * eval s' De * eval s evb = 0
      · rw [h0, mul_zero]
      · have h12 : eval s De * eval s' De ≠ 0 := left_ne_zero_of_mul h0
        have h3 : eval s evb ≠ 0 := right_ne_zero_of_mul h0
        have h1 : eval s De ≠ 0 := left_ne_zero_of_mul h12
        have h2 : eval s' De ≠ 0 := right_ne_zero_of_mul h12
        have hs := hRed s h1
        have hs' := hRed s' h2
        have hSi : Si s s' := (hcut s s' hs hs' h3).2 (fun h hh => by
          obtain ⟨q, rfl⟩ := hLh h hh
          rw [eval_mul, hx, zero_mul])
        rw [(hT s s' hs hs').1 hSi t htT, zero_mul]
    exact (hP.dvd_or_dvd hd).resolve_right hLd
  refine hnet La hLb hLi (fun hd => hLd (dvd_mul_of_dvd_left hd _)) ?_
  intro s s' hs hs' hz
  refine (hT s s' hs hs').2 (fun t ht' => ?_)
  obtain ⟨q, hq⟩ := ht t ht'
  rw [hq, eval_mul, hz, zero_mul]

end G
end PadicSections
