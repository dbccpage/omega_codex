import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.AttractingCells
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.PartialFrobenius

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} {G : Chevalley C n}
open Word RamanujanBound Variety Cut Tower
namespace ConeData
variable {w : List C.Node} {k : Type} [Field k] (F : G.ConeData w k) {f : F.cone.B.G × ℤ →₀ ℂ}

theorem dim_eq : F.cone.B.dim = w.length := F.model.dim_eq F.isolates

def paving : AttractingCellPaving (Fin w.length) (Fin w.length → Bool) (Lex (Fin w.length → ℤ)) Model.Characters F.cone.toScaling := F.model.paving F.isolates

theorem mem_iff_forall_pi_mem_ideal {y} : y ∈ F.cone.probes ↔ ∀ l, F.cone.π l ∈ y.ideal := ⟨F.cone.memIdealOfMemInvariantSubvarieties, fun h S p => h ⟨S, p⟩⟩

theorem dual : F.cone.Dual := F.paving.dual fun _ no => F.mem_iff_forall_pi_mem_ideal.2 (F.paving.π_mem no)

theorem notMem_ideal_iff_path_eq_one (i) : F.cone.θ.val ∉ (F.paving.pt i).ideal ↔ path w (subexpression i) w.length = 1 := by
  have eq : F.cone.point (F.paving.pt i) = _ := (F.model.point_pt F.isolates (subexpression i)).trans (F.model.face_empty _)
  have := F.mem_core (m := chart (subexpression i) (0 : ℕ → k))
  rw [← eq, F.gal_chart, ← G.pos_eq_one _ (G.chamber_mem _ _ _), G.retracts_chart w _ (by simp [F.q_ne_zero]) _ le_rfl] at this
  refine .trans ⟨fun no => Ideal.span_le.2 (Set.range_subset_iff.2 fun l => (F.paving.cube i).le_pt _ (F.paving.π_mem no l)), fun le m => ?_⟩ this
  exact (F.cone.proper (F.cone.point (F.paving.pt i)) m).elim fun l no => no (le (Ideal.subset_span ⟨l, rfl⟩))

theorem sum_eq_zero (h : ∀ e, path w e w.length = 1 → f.mapDomain (F.weight e) = 0) :
    (f.sum fun g a => a • KGroup.twist (X := F.cone.stack) g (KGroup.of _ F.cone.stack.O)) = (0 : F.cone.K) :=
  F.paving.eq_zero fun i no => F.paving.lift_sum (S := {y | F.cone.θ.val ∉ y.ideal}) no (h _ ((F.notMem_ideal_iff_path_eq_one i).1 no))

theorem exists_core (h : ∀ e, path w e w.length ≠ 1 → f.mapDomain (F.weight e) = 0) : ∃ x : F.cone.stack.Point × ℤ →₀ ℂ, (∀ a ∈ x.support, ∀ l, F.cone.π l ∈ a.1.ideal) ∧
    (f.sum fun g a => a • KGroup.twist (X := F.cone.stack) g (KGroup.of .univ F.cone.stack.O)) =
      x.sum fun a n => n • KGroup.twist ((0, a.2) : F.cone.B.G × ℤ) (KGroup.of _ a.1.sheaf) :=
  ((Finsupp.mem_span_image_iff_linearCombination ℂ (s := {a : F.cone.stack.Point × ℤ | ∀ l, F.cone.π l ∈ a.1.ideal})
    (v := fun a => KGroup.twist (X := F.cone.stack) (0, a.2) (KGroup.of .univ a.1.sheaf))).1 <|
    F.paving.mem_of_term (-1) (fun i => F.cone.θ.val ∈ (F.paving.pt i).ideal) (fun _ _ => Set.mem_univ _)
      (fun i _ m le => by_contra fun no => (F.cone.proper (F.cone.point (F.paving.pt i)) m).elim fun l n => n (le (F.paving.π_mem no l)))
      (fun i m => F.paving.lift_sum (Set.mem_univ _) (h _ fun e => (F.notMem_ideal_iff_path_eq_one i).2 e m))
      fun i no => Submodule.span_mono (Set.range_subset_iff.2 fun n => ⟨(F.paving.cell (-1) i, n), F.paving.π_mem no, rfl⟩)).imp fun _ h => ⟨h.1, h.2.symm⟩

end ConeData
end ArthurParameters.Chevalley
