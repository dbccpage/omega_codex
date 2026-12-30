import Gln.GaussianModel.AllRanks.Weight.Points.PointsBySubspaces
import Gln.GaussianModel.AllRanks.Weight.Operators
import Gln.GaussianModel.QuaternionForms.ValuedField.Residue.Main

noncomputable section

namespace Grand

open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms

variable {E E' : Type} {ι : Type} [Finite ι]

instance isRich_lin [OpField E] : Maass.IsRich (lin E) := ⟨Products.out.rich⟩

variable [OpField E']

section
variable [OpField E] {x : Point (lin E) (lin E')} {a : E} {b : E'}

theorem ran_le_point (h : x (toOp E a).graph = (toOp E' b).graph) : ran b ≤ x (ran a) := by
  simpa only [range_toOp] using HasValue.range_le (x := x.toSpec) h

theorem point_ran (h : x (toOp E a).graph = (toOp E' b).graph) (i : a * a = a) : x (ran a) = ran b := by
  simpa only [range_toOp] using (HasValue.range_eq (x := x.toSpec) h (by rw [← map_mul, i])).symm

end

theorem point_eq_linEmb [CField E] {x : Point (lin E) (lin E')} {φ : E →ₒ E'} (h : ∀ a, x (toOp E a).graph = (toOp E' (φ a)).graph)
    (X : (lin E).Sub ι) : x X = linEmb φ X := by
  rw [← (Special.ofHom φ).point_eq (x := x) fun a _ => by simp [h], (Special.ofHom φ).point_eq (x := (linEmb φ).toPoint) (by simp)]; rfl

variable [VField E] (f : 𝒪 E →ᵣ E') {a e : 𝒪 E} {X : (lin E).Sub Unit}

theorem rank_intHom_le (a : 𝒪 E) : ‖f a‖ ≤ ‖(a : E)‖ := by
  obtain ⟨e, h, i, l, -, r⟩ := exists_idem_image (a : E)
  lift e to 𝒪 E using h
  obtain ⟨u, c, -, n, k⟩ := 𝒪.exists_conj_const (e := e) (𝒪.ext i)
  rw [← r, ← n, ← (f.comp (𝒪.ofConst E)).rank_map, show a = u * 𝒪.ofConst E c * (↑u⁻¹ * a) by simpa [← k, mul_assoc] using 𝒪.ext l.symm,
    map_mul, map_mul]
  exact (rank_mul_le_left ..).trans (rank_mul_le_right ..)

theorem exists_linPoint : ∃ x : Point (lin E) (lin E'), ∀ a : 𝒪 E, x (toOp E a).graph = (toOp E' (f a)).graph :=
  Pack.exists_point_of_idem ((toOp E).toNHom.comp (𝒪.incl E)) ((toOp E').toNHom.comp f) ((Pack.hasUnits _).map (𝒪.ofConst E).toRingHom)
    (ran_surjective.forall.2 fun a =>
      let ⟨e, h, i, l, d, _⟩ := exists_idem_image a
      ⟨.mk e h, 𝒪.ext i, (range_toOp e).trans ((ran_le_ran.2 d).antisymm ((ran_le_idem i).2 l))⟩)
    fun a => by simpa using rank_intHom_le f a

def linPoint : Point (lin E) (lin E') := (exists_linPoint f).choose

@[simp] theorem linPoint_graph (a : 𝒪 E) : linPoint f (toOp E a).graph = (toOp E' (f a)).graph := (exists_linPoint f).choose_spec a

theorem linPoint_ran (i : e * e = e) : linPoint f (ran (e : E)) = ran (f e) := point_ran (linPoint_graph f e) (congrArg 𝒪.val i)

theorem ran_le_linPoint (l : ran (a : E) ≤ X) : ran (f a) ≤ linPoint f X := (ran_le_point (linPoint_graph f a)).trans ((linPoint f).mono l)

end Grand
