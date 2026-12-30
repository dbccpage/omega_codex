import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.FiniteOrderDuality
open Filter Topology IsLocalRing
namespace ArtinSoluble.L.Edge
open Iwasawa Chars
variable {p : ℕ} [Fact p.Prime] {α G Λ C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G]
  [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] (E : Edge p G) {x y : E.𝔸 Λ}

theorem LocalScalarQuotient.of_cross {ι : Λ →+* C} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver)
    (hp : x.Primitive) (h : ∀ ν : Chars G C, IsOfFinOrder ν → (∀ d ∈ E.D, ν d = 1) →
      ∀ᶠ χ in E.near C, E.val ι y (ν * χ) * E.val ι x χ = E.val ι x (ν * χ) * E.val ι y χ) :
    ∃ b : E.units.𝔸 Λ, b.IsOver ∧ y = E.ofD Λ b * x := E.exists_quotient' hι hi hx hy hp h

theorem exists_quotient_of_pow (z : Roots p C) {A : Type} [NormedField A] [NormedAlgebra C A] [CompleteSpace A]
    [IsUltrametricDist A] [IsAlgClosed A] {ι : Λ →+* A} (hι : IsPoint ι) (hi : Function.Injective ι) (hx : x.IsOver) (hy : y.IsOver)
    (hp : x.Primitive) (δ : Chars G C) {s : ℕ → Chars G C → A}
    (hs : ∀ n (χ ν : Chars G C) (m : ℕ), (∀ d ∈ E.D, ν d = 1) → ν ^ m = 1 → s n (χ * ν) ^ m = s n χ ^ m)
    (h : ∀ ξ, IsOfFinOrder ξ → ∀ᶠ n in atTop, Even n →
      E.val ι y (E.θ z n * (δ * ξ)) = s n (δ * ξ) * E.val ι x (E.θ z n * (δ * ξ))) :
    ∃ (b : E.units.𝔸 Λ) (g : G), b.IsOver ∧ y = E.ofD Λ b * E.univ Λ g * x := by
  let _ : NormedAlgebra ℚ_[p] A := .restrictScalars ℚ_[p] C A
  have iso := norm_algebraMap' (𝕜 := C) A
  have same (x : E.𝔸 Λ) (χ : Chars G C) : E.val ι x (Chars.map _ iso χ) = E.val ι x χ := by
    simp [val, Bdry.val, ev, Algebra.smul_def]
  let N : Subgroup (Chars G A) := CommGroup.torsion _ ⊓ ⨅ d ∈ E.D, (MonoidHom.mk' (fun ν : Chars G A => ν d) fun _ _ => rfl).ker
  have hN {ν} : ν ∈ N ↔ IsOfFinOrder ν ∧ ∀ d ∈ E.D, ν d = 1 := by
    simp only [N, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl
  obtain ⟨g, hg⟩ := LocalScalarQuotient.exists_element_twist_eq_value_mul hι hx hy N.subtype N.subtype_injective fun ⟨ν', hν⟩ => by
    obtain ⟨ν, fin, rfl⟩ := exists_map_eq_of_finOrder _ iso (hN.1 hν).1
    have triv (d) (hd : d ∈ E.D) : ν d = 1 := by simpa using congrArg Units.val ((hN.1 hν).2 d hd)
    obtain ⟨m, m0, m1⟩ := fin.exists_pow_eq_one
    simp only [Subgroup.subtype_apply]
    refine ⟨m, m0, by rw [← map_pow, m1, map_one], E.eventually_eq_zero hι (z.map (algebraMap C A))
      (sub_mem (pow_mem (mul_mem (LocalScalarQuotient.mem hy (Chars.map _ iso ν)) (LocalScalarQuotient.mem₁ hx)) m)
        (pow_mem (mul_mem (LocalScalarQuotient.mem hx (Chars.map _ iso ν)) (LocalScalarQuotient.mem₁ hy)) m)) (Chars.map _ iso δ) fun ξ' hξ => ?_⟩
    obtain ⟨ξ, fin', rfl⟩ := exists_map_eq_of_finOrder _ iso hξ
    refine Nat.frequently_even.mp ?_
    filter_upwards [h ξ fin', h _ (fin'.mul fin)] with n e1 e2 ev
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, ← E.map_θ _ iso, ← map_mul, same]
    rw [mul_comm ν, mul_assoc, mul_assoc δ, e1 ev, e2 ev]
    simp only [mul_pow, ← mul_assoc δ, hs n _ ν m triv m1]; ring
  have ho : (E.univ Λ g).1.IsOver := Bdry.isOver_algebraMap _
  obtain ⟨b, hb, e⟩ := LocalScalarQuotient.of_cross E hι hi (ho.mul hx) hy
    ((E.primitive_mul (x := (E.univ Λ g)⁻¹.1)).1 (by rwa [Units.inv_mul_cancel_left])).2 fun ν fin triv => by
      have v : ∀ᶠ χ : Chars G A in E.near A, E.val ι (E.univ Λ g * x) χ = χ g * E.val ι x χ := by
        filter_upwards [E.val_mul hι ho hx, E.val_algebraMap hι] with χ e1 e2
        rw [e1, coe_univ, e2, ev_of]; rfl
      filter_upwards [v, (E.tendsto_mul ν).eventually v, hg ⟨ν, hN.2 ⟨fin, triv⟩⟩] with χ e1 e2 e3
      simp only [Subgroup.subtype_apply] at e3
      rw [e1, e2, show ((ν * χ) g : A) = ν g * χ g from rfl]; linear_combination (χ g : A) * e3
  exact ⟨b, g, hb, e.trans (mul_assoc ..).symm⟩


end ArtinSoluble.L.Edge
