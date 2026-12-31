import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.MonomialPencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Lengths
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.SiuInequality

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations.Laurent QuaternionForms Grand.Variety Grand.Limit Model.Over Submodule Topology
open FormsAsCovers.Graph (Meets cl deg)
open Tiles (Space)

section
variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D E : P → ℝ}

def rows (D : P → ℝ) : (space Y).Sub := ⨆ U ∈ {U | IsConvex U ∧ U ≤ D}, row Y U

variable {Y}

theorem row_le_rows (c : IsConvex E) (l : E ≤ D) : row Y E ≤ rows Y D := le_biSup (row Y) ⟨c, l⟩

theorem rows_eq (c : IsConvex D) : rows Y D = row Y D := le_antisymm (iSup₂_le fun _ h => row_mono Y c h.2) (row_le_rows c le_rfl)

theorem act_rows {s} (c : IsConvex E) (m : s ∈ Y.wideSec E) (D) : (rows Y D).map (act Y s) ≤ rows Y (D + E) :=
  map_le_iff_le_comap.2 <| iSup₂_le fun _ h _ i => row_le_rows (c.plus h.1) ((add_comm ..).trans_le (add_le_add h.2 le_rfl)) (act_mem Y c h.1 m i)

end

variable {P Q : Type} [Meets 1 P] {X : Model P 2} (Y : X.Over)

variable (P) in
structure Cone extends AddSubmonoid (P → ℝ) where
  sup_mem {D E} : D ∈ toAddSubmonoid → E ∈ toAddSubmonoid → D ⊔ E ∈ toAddSubmonoid
  convex {D} : D ∈ toAddSubmonoid → IsConvex D

instance : Top (Cone P) := ⟨⟨⟨{D | IsConvex D}, Divisors.add_mem⟩, convex_zero⟩, Divisors.sup_mem, id⟩

def dot : (P → ℝ) →ₗ[ℝ] (P → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.mul ℝ _).compl₁₂ cl cl).compr₂ deg

theorem dot_eq (D E : P → ℝ) : dot D E = deg (cl D * cl E) := rfl

theorem dot_comm (D E : P → ℝ) : dot D E = dot E D := congrArg deg (mul_comm ..)

theorem volume_eq (D : P → ℝ) : Tests.volume D = dot D D / 2 := by simp [Tests.volume, dot_eq, sq]

theorem dot_nonneg {D E : P → ℝ} (a : IsConvex D) (b : IsConvex E) : 0 ≤ dot D E := by simpa [dot_eq] using ((Graph.Made.pow a 1).mul (.pow b 1)).deg_nonneg'

variable (C : Cone P)

abbrev surface : Boxes.Surface (ConstantUltraPower Y) (Fn Y) P where
  cone := C.toAddSubmonoid
  sup_mem := C.sup_mem
  sec := sec Y
  mono _ _ := sec_mono
  one := one_mem_sec le_rfl
  mul := sec_mul
  copy g _ _ := sec_copy g
  dot := dot
  comm := dot_comm
  nonneg a b := dot_nonneg (C.convex a) (C.convex b)

abbrev bundle (vol : X.vol = Tests.volume) : Boxes.Bundle (surface Y C) 2 0 where
  toSpace := space Y
  row := rows Y
  u := 1
  pos := one_pos
  mono _ _ l := iSup₂_le fun _ h => row_le_rows h.1 (h.2.trans l)
  keeps D c m := act_rows (C.convex c) m D
  large c := by rw [rows_eq (C.convex c), one_mul, ← volume_eq, ← vol]; exact (Rk_row Y (C.convex c)).ge
  small {D} c := by
    rw [rows_eq (C.convex c)]
    exact (Rk_row Y (C.convex c)).trans_le (ENNReal.ofReal_le_ofReal (by rw [vol, volume_eq]; exact le_of_eq (show _ = 1 * (dot D D + 2 * 0 + 0) / 2 by ring)))
  skoda a b c := by
    replace a := C.convex a; replace b := C.convex b; replace c := C.convex c
    have k := a.plus (IsConvex.nsmul' (Divisors.sup_mem b c) 2)
    rw [rows_eq (k.plus b), rows_eq (k.plus c), rows_eq (k.plus (Divisors.sup_mem b c))]
    exact le_trans row_congr ((row_skoda Y a b c).trans (sup_le_sup row_congr row_congr))
  axes {L} c := by
    obtain ⟨x, m, h⟩ := exists_axes Y (C.convex c)
    refine ⟨(act Y <| x ·), fun i _ => ((x i).2.comm _).map _, fun i _ => ((x i).2.comm _).map (act Y), fun i => act_rows (C.convex c) (m i), fun E k p D _ v i => ?_⟩
    obtain ⟨b, m, e⟩ := h (C.convex k) (Y.wide.one p)
    rw [show v = ∑ j, act Y (x j) (act Y (b j) v) by simp only [← Module.End.mul_apply, ← map_mul, ← LinearMap.sum_apply, ← map_sum, e, map_one, Module.End.one_apply]]
    exact sum_mem_iSup fun j => mem_map_of_mem (act_rows ((C.convex k).plus ((C.convex c).nsmul' 2)) (m j) D (mem_map_of_mem i))

variable {Y C} (vol : X.vol = Tests.volume) {f : P → ℝ} (Z : Boxes.Cross (surface Y C) f) (π : Pencils Y)

structure Pencils.Holds : Prop where
  chart : ∃ t : ℕ, π.A ≤ t • Z.A
  fast : ∃ t : ℕ, f ≤ t • π.A
  den : ∃ L, IsConvex L ∧ ∃ t : ℕ, L + Z.A ≤ t • π.A
  nil : ∃ c : ℕ, ∀ p, min (Z.U p) (Z.z p) + c * min (max (π.u p) (π.v p)) 0 ≤ 0

end FormsAsCovers.Summit.Far.Wild.Base
