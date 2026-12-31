import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldAutomorphismPowers
open PadicSections.B PadicSections.G.LocalCurveModels

section K
variable {κ F : Type} [Field κ] [Field F] [Algebra κ F]

def compAut₂ (s s' : ConstantPreservingAut₃ κ F) : ConstantPreservingAut₃ κ F :=
  ⟨s'.σ.trans s.σ, fun c => by
      obtain ⟨c1, h1⟩ := s'.keep c; obtain ⟨c2, h2⟩ := s.keep c1
      exact ⟨c2, by simp only [RingEquiv.trans_apply]; rw [h1, h2]⟩,
    fun c => by
      obtain ⟨c1, h1⟩ := s.keep_symm c; obtain ⟨c2, h2⟩ := s'.keep_symm c1
      exact ⟨c2, by rw [RingEquiv.symm_trans_apply, h1, h2]⟩⟩

def reflAut : ConstantPreservingAut₃ κ F := ⟨RingEquiv.refl F, fun c => ⟨c, rfl⟩, fun c => ⟨c, rfl⟩⟩

def powAut (s : ConstantPreservingAut₃ κ F) : ℕ → ConstantPreservingAut₃ κ F
  | 0 => reflAut
  | j + 1 => compAut₂ s (powAut s j)

theorem powAut_apply (s : ConstantPreservingAut₃ κ F) (j : ℕ) (x : F) : (powAut s j).σ x = s.σ^[j] x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    change s.σ ((powAut s j).σ x) = _
    rw [ih, Function.iterate_succ_apply']

theorem place_push_kmul_eq_push_push (s s' : ConstantPreservingAut₃ κ F) (V : HPlace κ F) :
    HPlace.push (compAut₂ s s') V = HPlace.push s (HPlace.push s' V) := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  try rfl

theorem place_push_kone_eq (V : HPlace κ F) : HPlace.push (reflAut (κ := κ)) V = V := by
  apply Subtype.ext
  ext x
  simp only [HPlace.push, ValuationSubring.mem_comap]
  try rfl

theorem pic_push_kmul_eq_push_push (s s' : ConstantPreservingAut₃ κ F) (x : Pic κ F) :
    Pic.push (compAut₂ s s') x = Pic.push s (Pic.push s' x) := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (HDiv.push (compAut₂ s s') D) = QuotientAddGroup.mk (HDiv.push s (HDiv.push s' D))
  congr 1
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
  rw [show (HPlace.push (compAut₂ s s') : HPlace κ F → HPlace κ F) = HPlace.push s ∘ HPlace.push s' from
    funext (place_push_kmul_eq_push_push s s')]

theorem pic_push_kone_eq (x : Pic κ F) : Pic.push (reflAut (κ := κ)) x = x := by
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (HDiv.push (reflAut (κ := κ)) D) = QuotientAddGroup.mk D
  congr 1
  simp only [HDiv.push, Finsupp.mapDomain.addMonoidHom_apply]
  have : (HPlace.push (reflAut (κ := κ)) : HPlace κ F → HPlace κ F) = id := funext place_push_kone_eq
  rw [this, Finsupp.mapDomain_id]

theorem pic_push_kpow_eq_iterate (s : ConstantPreservingAut₃ κ F) (j : ℕ) (x : Pic κ F) : Pic.push (powAut s j) x = (Pic.push s)^[j] x := by
  induction j generalizing x with
  | zero => exact pic_push_kone_eq x
  | succ j ih =>
    change Pic.push (compAut₂ s (powAut s j)) x = _
    rw [pic_push_kmul_eq_push_push, ih, Function.iterate_succ_apply']

end K

end PadicSections.G.FunctionFieldAutomorphismPowers
