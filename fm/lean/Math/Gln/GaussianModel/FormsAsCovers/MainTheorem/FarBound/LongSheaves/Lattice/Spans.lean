import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.SubquotientPieces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lattice

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Diagonal.LatticeTranslates Submodule Boxes
open Bound.Flat (Values)

variable {K F P Q N J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} [Divisors Q] {d k : ℕ} {X : Model Q d} {V : Values} [AddCommGroup N] [Module V.R N]
  {a κ A W : Q → ℝ} {Z : Submodule V.R N} {D₀ : S.Excess} {w : X.self.flat.Fn →+* Module.End V.R N}

theorem spanned_skoda (room : IsConvex (a - (d + 1) • W)) (x : IsConvex (W - A)) (y : IsConvex (W - κ)) (apart : A ⊓ κ = 0) :
    spanned X.self.wide w Z a ≤ spanned X.self.wide w Z (a - A) ⊔ spanned X.self.wide w Z (a - κ) := by
  obtain ⟨a, rfl⟩ : ∃ b, (d + 1) • b = a := ⟨(d + 1 : ℝ)⁻¹ • a, by match_scalars; field_simp⟩
  have more : IsConvex (a - W) := isConvex_congr (isConvex_smul room (d + 1)⁻¹) (by match_scalars <;> field_simp)
  have top : (a - A) ⊔ (a - κ) = a := by rw [← sub_inf, apart, sub_zero]
  refine spanned_le fun s m v k => ?_
  obtain ⟨α, p, β, q, _, -, rfl⟩ := X.self.wide.skoda (U := a - A) (V := a - κ) (s := s) (isConvex_congr (isConvex_add₂ more x)) (isConvex_congr (isConvex_add₂ more y)) (by rwa [top])
  rw [top] at p q
  rw [show X.self.wide.X = 0 from rfl, zero_smul, add_zero, map_add]
  exact add_mem_sup (spanned_mono (le_of_eq (by module)) (mem_spanned p k)) (spanned_mono (le_of_eq (by module)) (mem_spanned q k))

def Twisted.span {π : Link S X} (B : Rows S d D₀ (Boxes.space V (w.comp π.j))) (Z : Submodule V.R N) (cv : IsConvex a) : Twisted B.bundle where
  row D := spanned X.self.wide w Z (a + π.pull D)
  mono _ _ l := spanned_mono (add_le_add le_rfl (π.mono l))
  keeps D m s := map_le_iff_le_comap.2 (spanned_keeps (by rw [map_add, ← add_assoc, add_sub_cancel_left]; exact π.sec m s))
  skoda {D U W} m x y := by
    simp only [map_add, map_nsmul, π.sup]
    exact (spanned_skoda (W := π.pull U ⊔ π.pull W) (A := π.pull U ⊔ π.pull W - π.pull U) (κ := π.pull U ⊔ π.pull W - π.pull W) (isConvex_congr (isConvex_add₂ cv (π.convex m)))
      (isConvex_congr (π.convex x)) (isConvex_congr (π.convex y)) (by rw [← sub_sup, sub_self])).trans (sup_le_sup (spanned_mono (le_of_eq (by module))) (spanned_mono (le_of_eq (by module))))

def Twisted.sup {B : Boxes.Bundle S d D₀} (Y Z : Twisted B) : Twisted B :=
  ⟨Y.row ⊔ Z.row, Y.mono.sup Z.mono, fun D m s => (Submodule.map_sup ..).trans_le (sup_le_sup (Y.keeps D m s) (Z.keeps D m s)),
    fun a b c => (sup_le_sup (Y.skoda a b c) (Z.skoda a b c)).trans (sup_sup_sup_comm ..).le⟩

variable [Fintype J] [Nonempty J] {φ : F →+* Module.End V.R N} {B : J → Rows S d D₀ (Boxes.space V φ)} {ψ : F →+* Module.End V.R (J → N)} (diag : ∀ a, ψ a = (φ a).compLeft J)

def Twisted.pi (Z : ∀ j, Twisted (B j).bundle) : Twisted (Rows.pi B diag).bundle where
  row D := Submodule.pi (R := V.R) (φ := fun _ => N) .univ (Z · |>.row D)
  mono _ _ l := pi_mono fun j _ => (Z j).mono l
  keeps {_ a} D m s := map_le_iff_le_comap.2 fun v i j t => Set.mem_of_eq_of_mem (s := (Z j).row _) congr($(diag a) v j) ((Z j).keeps D m s ⟨_, i j t, rfl⟩)
  skoda a b c := (pi_mono (R := V.R) (φ := fun _ => N) fun j _ => (Z j).skoda a b c).trans (pi_sup (R := V.R) (N := N) ..).le

def TwistedSubquotient.pi {A R : P → ℝ} (β : ∀ j, TwistedSubquotient (B j).bundle A R k) : TwistedSubquotient (Rows.pi B diag).bundle A R k where
  Y := .pi diag (β · |>.Y)
  N := .pi diag (β · |>.N)
  le D := pi_mono fun j _ => (β j).le D
  top m := pi_mono fun j _ => (β j).top m
  kill m := (pi_mono (R := V.R) (φ := fun _ => N) fun j _ => (β j).kill m).trans (pi_iSup (R := V.R) (N := N) ..).le
  free m := pi_mono fun j _ => (β j).free m

theorem Twisted.piece_pi (Z : ∀ j, Twisted (B j).bundle) (R D : P → ℝ) : 
    @Eq (Submodule V.R (J → N)) ((pi diag Z).piece R D) (@Submodule.pi V.R J _ (fun _ => N) _ _ .univ fun j => (Z j).piece R D) :=
  (pi_iSup (R := V.R) (N := N) ..).symm

end FormsAsCovers.Summit.Far.Long
