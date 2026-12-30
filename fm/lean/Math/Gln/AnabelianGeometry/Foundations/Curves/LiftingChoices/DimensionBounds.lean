import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LiftingChoices.SubspaceAvoidance

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem hDiv_deg_single_eq_of_deg_one (hall : ∀ V : HPlace k F, V.deg = 1) (V : HPlace k F) (n : ℤ) :
    HDiv.deg (Finsupp.single V n) = n := by
  unfold HDiv.deg
  rw [Finsupp.sum_single_index (by simp), hall V]
  simp

theorem hDiv_deg_sum_single_one_eq_card (hall : ∀ V : HPlace k F, V.deg = 1) {j : ℕ} (W : Fin j → HPlace k F) :
    HDiv.deg (∑ i, Finsupp.single (W i) (1 : ℤ)) = j := by
  have : HDiv.deg (∑ i, Finsupp.single (W i) (1 : ℤ)) =
      degHom k F (∑ i, Finsupp.single (W i) (1 : ℤ)) := rfl
  rw [this, map_sum]
  have h2 : ∀ i, degHom k F (Finsupp.single (W i) (1 : ℤ)) = 1 := fun i =>
    hDiv_deg_single_eq_of_deg_one hall (W i) 1
  simp [h2]

theorem hDiv_deg_add (X Y : HDiv k F) : HDiv.deg (X + Y) = HDiv.deg X + HDiv.deg Y :=
  map_add (degHom k F) X Y

theorem hDiv_deg_sub (X Y : HDiv k F) : HDiv.deg (X - Y) = HDiv.deg X - HDiv.deg Y :=
  map_sub (degHom k F) X Y

theorem hDiv_deg_nsmul (n : ℕ) (X : HDiv k F) : HDiv.deg (n • X) = n * HDiv.deg X := by
  have h : degHom k F (n • X) = n • degHom k F X := map_nsmul (degHom k F) n X
  rw [nsmul_eq_mul] at h
  exact h

theorem finiteDimensional_lSp_of_isGenus {g : ℕ} (hg : IsGenus k F g) (D : HDiv k F) :
    FiniteDimensional k (LSp D) := (hg.1 D).1

theorem riemannRoch_finrank_LSp_of_isGenus [IsAlgClosed k] (hK : IsFunField k F) {g : ℕ} (hg : IsGenus k F g)
    (D : HDiv k F) (hD : 2 * (g : ℤ) - 1 ≤ HDiv.deg D) :
    (Module.finrank k (LSp D) : ℤ) = HDiv.deg D + 1 - g :=
  riemannRoch_of_two_genus_sub_one_le_deg PadicSections.K.riemannRoch_algClosed hK g hg D hD

theorem submodule_not_le_of_finrank_lt {L U : Submodule k F} [FiniteDimensional k U]
    (h : Module.finrank k U < Module.finrank k L) : ¬ L ≤ U := fun hle =>
  absurd (Submodule.finrank_mono hle) (not_le.2 h)

theorem finrank_sup_span_one_le (U : Submodule k F) [FiniteDimensional k U] :
    Module.finrank k (U ⊔ Submodule.span k {(1 : F)} : Submodule k F) ≤ Module.finrank k U + 1 := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank U (Submodule.span k {(1 : F)})
  have h2 : Module.finrank k (Submodule.span k {(1 : F)}) ≤ 1 := by
    have := finrank_span_le_card (R := k) ({(1 : F)} : Set F)
    simpa using this
  omega

end G
end PadicSections
