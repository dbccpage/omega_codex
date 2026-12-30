import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.CodimensionOne

noncomputable section

namespace PadicSections
namespace K
namespace RiemannRochDimensionChain

open RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem deg_sub (A B : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg (A - B) = PadicSections.B.HDiv.deg A - PadicSections.B.HDiv.deg B :=
  (PadicSections.B.degHom K F).map_sub A B

theorem deg_add (A B : PadicSections.B.HDiv K F) :
    PadicSections.B.HDiv.deg (A + B) = PadicSections.B.HDiv.deg A + PadicSections.B.HDiv.deg B :=
  (PadicSections.B.degHom K F).map_add A B

theorem deg_single (V : PadicSections.B.HPlace K F) (hV : V.deg = 1) (k : ℤ) :
    PadicSections.B.HDiv.deg (Finsupp.single V k) = k := by
  unfold PadicSections.B.HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hV]
  simp

theorem deg_pos_of (hdeg : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (D : PadicSections.B.HDiv K F)
    (hD : ∀ W, 0 ≤ D W) (V : PadicSections.B.HPlace K F) (hV : 0 < D V) : D V ≤ PadicSections.B.HDiv.deg D := by
  unfold PadicSections.B.HDiv.deg Finsupp.sum
  have h0 : ∀ W ∈ D.support, 0 ≤ D W * (W.deg : ℤ) := fun W _ => by
    rw [hdeg W]; simpa using hD W
  have h := Finset.single_le_sum h0 (Finsupp.mem_support_iff.2 hV.ne')
  rw [hdeg V] at h
  simpa using h

theorem chain (hdeg : ∀ V : PadicSections.B.HPlace K F, V.deg = 1) (E : PadicSections.B.HDiv K F) :
    ∀ (n : ℕ) (E' : PadicSections.B.HDiv K F) (W : Submodule K F), FiniteDimensional K W →
      (∀ V, E V ≤ E' V) → PadicSections.B.HDiv.deg E' - PadicSections.B.HDiv.deg E = n → W ≤ RiemannRochSpace₃ E' →
      Module.finrank K W ≤ Module.finrank K (W ⊓ RiemannRochSpace₃ E : Submodule K F) + n := by
  intro n
  induction n with
  | zero =>
    intro E' W hW hle hd hWE
    have hEE : E' = E := by
      by_contra hne
      obtain ⟨V, hV⟩ : ∃ V, E V < E' V := by
        by_contra h
        push Not at h
        exact hne (Finsupp.ext fun V => le_antisymm (h V) (hle V))
      have h1 := deg_pos_of hdeg (E' - E) (fun W => by
        rw [Finsupp.sub_apply]; have := hle W; omega) V (by rw [Finsupp.sub_apply]; omega)
      rw [deg_sub, Finsupp.sub_apply] at h1
      push_cast at hd
      omega
    subst hEE
    rw [inf_eq_left.2 hWE]
    omega
  | succ k ih =>
    intro E' W hW hle hd hWE
    obtain ⟨V, hV⟩ : ∃ V, E V < E' V := by
      by_contra h
      push Not at h
      have hEE : E' = E := Finsupp.ext fun V => le_antisymm (h V) (hle V)
      subst hEE
      push_cast at hd
      omega
    have hle'' : ∀ V', E V' ≤ (E' - Finsupp.single V 1 : PadicSections.B.HDiv K F) V' := by
      intro V'
      by_cases h : V' = V
      · subst h
        rw [Finsupp.sub_apply, Finsupp.single_eq_same]
        omega
      · rw [RiemannRochCodimOne.sub_single_ne E' h]
        exact hle V'
    have hd'' : PadicSections.B.HDiv.deg (E' - Finsupp.single V 1 : PadicSections.B.HDiv K F) - PadicSections.B.HDiv.deg E = k := by
      rw [deg_sub, deg_single V (hdeg V)]
      push_cast at hd
      omega
    have h1 := RiemannRochCodimOne.codim1 V (hdeg V) E' W hW hWE
    have hfin2 : FiniteDimensional K (W ⊓ RiemannRochSpace₃ (E' - Finsupp.single V 1) : Submodule K F) :=
      Submodule.finiteDimensional_inf_left _ _
    have h2 := ih (E' - Finsupp.single V 1) (W ⊓ RiemannRochSpace₃ (E' - Finsupp.single V 1)) hfin2 hle'' hd''
      inf_le_right
    have e : (W ⊓ RiemannRochSpace₃ (E' - Finsupp.single V 1) ⊓ RiemannRochSpace₃ E : Submodule K F) = W ⊓ RiemannRochSpace₃ E := by
      rw [inf_assoc, inf_eq_right.2 (riemannRochSubspace_mono (fun V' => hle'' V'))]
    rw [e] at h2
    omega

end RiemannRochDimensionChain
end K
end PadicSections

end
