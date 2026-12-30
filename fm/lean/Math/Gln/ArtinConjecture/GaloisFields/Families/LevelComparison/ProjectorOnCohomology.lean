import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.Projector
set_option autoImplicit false
open CategoryTheory
open scoped Classical
open HomologicalComplex (homologyMap)
namespace ArtinGaloisProofs.ResCorHomologicalComparison
open ArtinGaloisProofs.CochainHomotopyLifting
variable {R : Type} [CommRing R] {X : CochainComplex (ModuleCat.{0} R) ℕ}
variable {α : Type} [Fintype α] {s : α → Bool} {op : α → (X ⟶ X)} {N : ℕ}

omit [Fintype α] in
theorem hm_fac_eq_ite_pow (u : α) (i : ℕ) :
    hm (fac s op N u) i = if s u then hm (op u) i ^ N else 1 - hm (op u) i ^ N := by
  unfold fac
  by_cases hu : s u = true <;> simp only [hu, if_true, Bool.false_eq_true, if_false]
  · exact hm_pw_eq_pow _ i N
  · rw [cohomologyEnd_sub, cohomologyEnd_id, hm_pw_eq_pow]

section
variable {M : Type} [AddCommGroup M] [Module R M] {T : M →ₗ[R] M}

theorem fac_range (b : Bool) (hN : 0 < N) (h : T ^ N * T ^ N = T ^ N) :
    LinearMap.range (if b then T ^ N else 1 - T ^ N) ≤ fittingPart b T := by
  cases b
  · simp only [Bool.false_eq_true, if_false, fittingPart, fittingNilpotentPart_eq hN h]
    rintro _ ⟨y, rfl⟩
    change (T ^ N) ((1 - T ^ N) y) = 0
    rw [← Module.End.mul_apply, mul_sub, mul_one, h, sub_self, LinearMap.zero_apply]
  · simp only [if_true, fittingPart, fittingInvertiblePart_eq hN h, le_refl]

theorem fac_fix (b : Bool) (hN : 0 < N) (h : T ^ N * T ^ N = T ^ N) {x : M} (hx : x ∈ fittingPart b T) :
    (if b then T ^ N else 1 - T ^ N) x = x := by
  cases b
  · simp only [Bool.false_eq_true, if_false, fittingPart, fittingNilpotentPart_eq hN h] at hx ⊢
    rw [LinearMap.sub_apply, LinearMap.mem_ker.1 hx, sub_zero]; rfl
  · simp only [if_true, fittingPart, fittingInvertiblePart_eq hN h] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    rw [← Module.End.mul_apply, h]

theorem fac_kill (b : Bool) (hN : 0 < N) (h : T ^ N * T ^ N = T ^ N) {x : M} (hx : x ∈ fittingPart (!b) T) :
    (if b then T ^ N else 1 - T ^ N) x = 0 := by
  cases b
  · simp only [Bool.not_false, if_true, fittingPart, fittingInvertiblePart_eq hN h, Bool.false_eq_true, if_false] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    have e := LinearMap.congr_fun h y
    rw [Module.End.mul_apply] at e
    rw [LinearMap.sub_apply, e]; simp
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, fittingPart, fittingNilpotentPart_eq hN h, if_true] at hx ⊢
    exact LinearMap.mem_ker.1 hx
end

theorem homologyMap_proj_fittingPart (hc : ∀ u v, op u ≫ op v = op v ≫ op u) (hN : 0 < N) (i : ℕ)
    (hid : ∀ u, hm (op u) i ^ N * hm (op u) i ^ N = hm (op u) i ^ N) :
    (∀ u, LinearMap.range (hm (proj s op N) i) ≤ fittingPart (s u) (hm (op u) i)) ∧
    (∀ x ∈ (⨅ u, fittingPart (s u) (hm (op u) i)), hm (proj s op N) i x = x) ∧
    (∀ u, ∀ x ∈ fittingPart (!s u) (hm (op u) i), hm (proj s op N) i x = 0) := by
  let S : Set (X ⟶ X) := Set.range (fac s op N)
  have hS : ∀ a ∈ S, ∀ b ∈ S, a ≫ b = b ≫ a := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact fac_comm hc u v
  have hl : ∀ a ∈ (Finset.univ : Finset α).toList.map (fac s op N), a ∈ S := by
    intro a ha; obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha; exact ⟨u, rfl⟩
  have hmem : ∀ u, fac s op N u ∈ (Finset.univ : Finset α).toList.map (fac s op N) := fun u =>
    List.mem_map.2 ⟨u, Finset.mem_toList.2 (Finset.mem_univ u), rfl⟩
  refine ⟨fun u => ?_, fun x hx => ?_, fun u x hx => ?_⟩
  · have e := (listComposition_split S hS _ hl (hmem u)).2
    unfold proj
    rw [e, cohomologyEnd_comp₂, Module.End.mul_eq_comp]
    refine le_trans (LinearMap.range_comp_le_range _ _) ?_
    rw [hm_fac_eq_ite_pow]
    exact fac_range (s u) hN (hid u)
  · unfold proj
    refine homologyMap_listComposition_fix i x _ fun a ha => ?_
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
    rw [hm_fac_eq_ite_pow]
    exact fac_fix (s u) hN (hid u) ((Submodule.mem_iInf _).1 hx u)
  · have e := (listComposition_split S hS _ hl (hmem u)).1
    unfold proj
    rw [e, cohomologyEnd_comp₂, Module.End.mul_apply, hm_fac_eq_ite_pow, fac_kill (s u) hN (hid u) hx, map_zero]

end ArtinGaloisProofs.ResCorHomologicalComparison
