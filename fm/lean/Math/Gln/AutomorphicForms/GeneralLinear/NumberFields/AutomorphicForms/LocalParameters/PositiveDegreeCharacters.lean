import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CharacterExtension

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms
open Automorphic (IsChar isChar_iff)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

namespace Pos
theorem back {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] (x : G) {f f' : G → ℂ} (c : Continuous f) (c' : Continuous f')
    (h : ∀ᶠ m : ℕ in atTop, f (x ^ m) = f' (x ^ m)) : f 1 = f' 1 :=
  (isClosed_eq c c').mem_of_mapClusterPt (mapClusterPt_one_atTop_pow x) h

theorem back_sum {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (B : Matrix (Fin d) (Fin d) ℂ) (β : Multiset ℂ) (x c : ℂ → ℂ) (hx : ∀ z ∈ β, ‖x z‖ = 1)
    (h : ∀ m : ℕ+, ((U ^ (m : ℕ)).val * B).trace = (β.map fun z => x z ^ (m : ℕ) * c z).sum) : B.trace = (β.map c).sum := by
  have e : ∀ f : ℂ → ℂ, (β.map f).sum = ∑ z : β, f z := fun f => by rw [← Multiset.map_univ]; rfl
  simp only [e] at h ⊢
  simpa using back (G := unitaryGroup (Fin d) ℂ × (β → Circle)) (U, fun z => ⟨x z, mem_sphere_zero_iff_norm.2 (hx z Multiset.coe_mem)⟩)
    (f := fun y => (y.1.val * B).trace) (f' := fun y => ∑ z : β, y.2 z * c z) (by fun_prop) (by fun_prop)
    ((eventually_gt_atTop 0).mono fun m hm => h ⟨m, hm⟩)
end Pos

theorem s_pos : St_pos := by
  rintro p G F F' d d' hF hF' ⟨g₀, hg, pos⟩ h
  obtain ⟨ρ, -, e⟩ := isChar_iff.1 hF
  obtain ⟨ρ', -, e'⟩ := isChar_iff.1 hF'
  ext g
  simpa [e, e'] using Pos.back (ρ ⟨g₀, hg⟩, ρ' ⟨g₀, hg⟩) (f := fun y => (y.1 * ρ g).val.trace) (f' := fun y => (y.2 * ρ' g).val.trace) (by fun_prop) (by fun_prop)
    ((eventually_gt_atTop (WeilGroup.deg g.1.1).natAbs).mono fun m hm => by
      simp only [Prod.pow_fst, Prod.pow_snd, ← map_pow, ← map_mul, e, e']
      refine h _ ?_
      show 0 < WeilGroup.deg (g₀.1 ^ m) + WeilGroup.deg g.1.1
      rw [Local.Fields.deg_pow]
      nlinarith [Int.natCast_natAbs (WeilGroup.deg g.1.1), neg_abs_le (WeilGroup.deg g.1.1), Int.ofNat_lt.2 hm])

end GeneralLinearForms.Local
