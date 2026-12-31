import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleGrid
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.Defs

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter FormsAsCovers.Graph
open scoped Pointwise

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) (n : ℕ)

def monomial (φ : X.E n) : (Fn Y)ˣ := ((UltraPower.diag tripleUltrafilter).toRingHom.toMonoidHom.comp (Y.variety n).x.toMonoidHom).toHomUnits (.ofAdd φ)

theorem isMonomial (φ) : IsMonomial Y (X.val n · φ) (monomial Y n φ) := by
  have mem φ : (monomial Y n φ).1 ∈ sec Y (X.val n · φ) := mem_of_sections (Q := (· φ)) ⟨{φ}, by simp⟩ <| by
    simpa using! Powers.tendsto_monomials (X := (Y.variety n).toPads) (N := 1) (S := fun _ => {φ}) (D := (· φ))
      (fun _ m => mem_map.2 (Eventually.of_forall fun _ => (Y.variety n).one_mem_sections m)) (by simp) (by simp) |>.comp tendsto_stage
  refine ⟨X.unit n φ, (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun a => Commute.map (x := fun _ => _) (funext fun q => ?_) (UltraPower.mk tripleUltrafilter), mem φ, by simpa using! mem (-φ)⟩
  exact (Y.variety n).commute_x φ (a q)

end

variable {P : Type} [Meets 1 P] {X : Model P 2} {Y : X.Over} {u v : P → ℝ} {x ξ : (Fn Y)ˣ}

abbrev Pencils.of (vol : X.vol = Tests.volume) (slow : IsMonomial Y u x) (fast : IsMonomial Y v ξ) (pos : 0 < Graph.deg (cl u⁺ * cl v⁺)) : Pencils Y where
  slow
  fast
  pos
  area := _
  A := u⁺ + v⁺
  chart := ⟨(Fibres.Finer.convex_pos slow.1).plus (Fibres.Finer.convex_pos fast.1), add_nonneg (posPart_nonneg u) (posPart_nonneg v)⟩
  poles := ⟨1, (one_nsmul _).ge⟩
  node _ a b := by simp [posPart_def, a.le, b.le]
  vol t s := by
    have z {u : P → ℝ} (m : u ∈ units P) : cl u⁺ * cl u⁺ = 0 := Tests.Stage.cl_poles_mul m (f := u ⊔ 0) ((IsDivisor.of_unit m).max .zero) (by simp)
    rw [vol, Tests.volume, show cl (t • u⁺ + s • v⁺) ^ (1 + 1) = (2 * t * s) • (cl u⁺ * cl v⁺) by
      simp only [map_add, map_nsmul]; linear_combination (t ^ 2 : Graph.Cycle P) * z slow.1 + (s ^ 2 : Graph.Cycle P) * z fast.1, map_nsmul]
    simp; ring

end FormsAsCovers.Summit.Far.Wild.Base
