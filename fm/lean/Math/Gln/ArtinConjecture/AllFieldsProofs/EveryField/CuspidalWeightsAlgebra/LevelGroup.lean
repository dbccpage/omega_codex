import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Multiplicity
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.WeightsCommutativeAlgebra
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E}

theorem continuousMonoidHom_finsetProd_apply {A M : Type} [Monoid A] [TopologicalSpace A] [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] {ι : Type} (s : Finset ι) (f : ι → A →ₜ* M) (a : A) :
    (∏ i ∈ s, f i) a = ∏ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, ContinuousMonoidHom.mul_apply, ih]

open scoped Classical in
theorem part_apply (S : F.Lev) (V : Set S.primes) (a : S.H) (u : S.primes) :
    S.part V a u = if u ∈ V then a u else 1 := by
  simp only [Fld.Lev.part, Fld.Lev.lift]
  rw [continuousMonoidHom_finsetProd_apply]
  have hpa : ∀ f : S.primes → S.H, (∏ i, f i) u = ∏ i, f i u := fun f =>
    Finset.prod_apply (M := fun v : S.primes => (↑v : F.Prime).H) u Finset.univ f
  rw [hpa, Finset.prod_eq_single u]
  · by_cases h : u ∈ V
    · simp only [h, if_true]
      exact Pi.mulSingle_eq_same (M := fun v : F.Prime => v.H) (↑u : F.Prime) (a u)
    · simp only [h, if_false]; rfl
  · intro b _ hb
    by_cases h : b ∈ V
    · simp only [h, if_true]
      exact Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) (fun e => hb (Subtype.ext e).symm) (a b)
    · simp only [h, if_false]; rfl
  · intro h; exact absurd (Finset.mem_univ u) h

theorem hext (S : F.Lev) {x y : S.H} (h : ∀ u, x u = y u) : x = y := funext h

theorem part_part (S : F.Lev) (V : Set S.primes) (a : S.H) : S.part V (S.part V a) = S.part V a := by
  classical
  apply hext; intro u
  rw [part_apply, part_apply]
  split_ifs <;> rfl

theorem part_incl (S : F.Lev) (V : Set S.primes) (v : F.Prime) (hv : ∀ u : S.primes, (u : F.Prime) = v → u ∈ V)
    (x : v.H) : S.part V (S.incl v x) = S.incl v x := by
  classical
  apply hext; intro u
  rw [part_apply]
  split_ifs with h
  · rfl
  · have hne : (u : F.Prime) ≠ v := fun e => h (hv u e)
    exact (Pi.mulSingle_eq_of_ne (M := fun v : F.Prime => v.H) hne x).symm

theorem part_loc (S : F.Lev) {w : ArtinSoluble.Place p} (hw : Wild (F.prime w)) (g : ArtinSoluble.𝔾 p) :
    S.part {u | Wild (u : F.Prime)} (S.loc w g) = S.loc w g :=
  part_incl S _ _ (fun u hu => by show Wild (u : F.Prime); rw [hu]; exact hw) _

theorem loc_wild (S : F.Lev) {w : ArtinSoluble.Place p} (hw : w ∈ ArtinSoluble.pPlaces p) {g : ArtinSoluble.𝔾 p} (hg : g ∈ w.I) (hG : g ∈ F.G) :
    Wild (F.prime w) ∧ ∃ g' : F.G, g'.1 ∈ (F.prime w).place.I ∧ S.loc w g = S.loc (F.prime w).place g' := by
  have hpr : F.prime (F.prime w).place = F.prime w := Quotient.out_eq (F.prime w)
  have hx : F.mover w * g * (F.mover w)⁻¹ ∈ (F.prime w).place.I := by
    have := (ArtinSoluble.Place.conj_mem_I_smul (w := w) (g := F.mover w) (x := g)).mpr hg
    rwa [Fld.mover_smul] at this
  have hm' : F.mover (F.prime w).place • (F.prime w).place = (F.prime w).place := by
    rw [Fld.mover_smul, hpr]
  refine ⟨?_, ⟨(F.mover (F.prime w).place)⁻¹ * (F.mover w * g * (F.mover w)⁻¹) * F.mover (F.prime w).place, ?_⟩, ?_, ?_⟩
  · show (F.prime w).place ∈ ArtinSoluble.pPlaces p
    have h1 : ((F.prime w).place).char = w.char := by rw [← Fld.mover_smul, ArtinSoluble.Place.Aux.char_smul]
    show ((F.prime w).place).char = _
    rw [h1]; exact hw
  · have h1 := F.mover_mem (F.prime w).place
    have h2 := F.mover_mem w
    exact F.G.mul_mem (F.G.mul_mem (F.G.inv_mem h1) (F.G.mul_mem (F.G.mul_mem h2 hG) (F.G.inv_mem h2))) h1
  · show _ ∈ (F.prime w).place.I
    rw [← ArtinSoluble.Place.conj_mem_I_smul (g := F.mover (F.prime w).place), hm']
    have e1 : F.mover (F.prime w).place * ((F.mover (F.prime w).place)⁻¹ * (F.mover w * g * (F.mover w)⁻¹) *
        F.mover (F.prime w).place) * (F.mover (F.prime w).place)⁻¹ = F.mover w * g * (F.mover w)⁻¹ := by group
    rw [e1]; exact hx
  · show S.loc w g = S.loc (F.prime w).place ((F.mover (F.prime w).place)⁻¹ * (F.mover w * g * (F.mover w)⁻¹) *
        F.mover (F.prime w).place)
    simp only [Fld.Lev.loc]
    have e1 : F.mover (F.prime w).place * ((F.mover (F.prime w).place)⁻¹ * (F.mover w * g * (F.mover w)⁻¹) *
        F.mover (F.prime w).place) * (F.mover (F.prime w).place)⁻¹ = F.mover w * g * (F.mover w)⁻¹ := by group
    rw [e1, hpr]

end ArtinAllFieldsProofs.WeightsCommutativeAlgebra
