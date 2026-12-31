import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.OrdinaryConstructions.StandardConditionLevels
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Defs

noncomputable section

namespace FormsAsCovers.Hall.Angles.Ordinary

open CategoryTheory RamanujanBound RamanujanBound.Axes Grand

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r}

def Levels.ofAmple (A : _root_.FormsAsCovers.Tests.Ample 𝔸) (good : ∀ a > (0 : ℝ), 𝔸.Good (selfMod 𝒜) (a • 𝔸.h))
    (irrelevant : ∀ a > (0 : ℝ), ∀ x ∈ 𝒜 (a • 𝔸.h), ∃ n : ℕ, x ^ n ∈ Ideal.span (.range 𝔸.x)) : Levels 𝔸 where
  deg := .mk' (fun a => (a : ℝ) • 𝔸.h) (by simp [add_smul])
  one := by simp
  g := 1
  regular n l := by simpa only [Nat.cast_smul_eq_nsmul] using good n (mod_cast l)
  axes a p := by
    replace p : (0 : ℝ) < a := mod_cast p
    obtain ⟨s, d, no⟩ := A.sections (A.nef.smul_mem p.le A.mem)
    have mem (i) : (s i).x ∈ 𝒜 ((a : ℝ) • 𝔸.h) := d i ▸ (s i).mem
    have back (i) := irrelevant a p _ (mem i)
    let 𝔸' : Axes 𝒜 r := ⟨_, _, mem, fun i => (s i).central, fun g i => by
      obtain ⟨c, h⟩ := A.absorbs (-g)
      obtain ⟨m, l⟩ := exists_int_gt (c / a)
      obtain ⟨t, d, no⟩ := A.sections (add_mem h (A.nef.smul_mem (sub_nonneg.2 ((div_lt_iff₀ p).1 l).le) A.mem))
      refine (pow_mem_of_noZero (s i).central (back i) no).imp fun _ k => Ideal.span_mono (Set.range_subset_iff.2 fun j => Set.mem_iUnion.2 ⟨m, ?_⟩) k
      rw [show g + m • (a : ℝ) • 𝔸.h = (t j).g by rw [d]; module]; exact (t j).mem⟩
    refine ⟨𝔸', rfl, no, back, fun n l => ?_⟩
    let f : AxesMap 𝔸' 𝔸 := ⟨.id G, .id B, fun _ _ => id, 𝔸'.central, no⟩
    have e : f.res ℤ ≅ 𝟭 _ := NatIso.ofComponents (fun M => Hom.isoMk' (fun a => .refl (M.obj a)) fun a b _ m => M.restrict_act _ _ f.mem m) fun _ => rfl
    have k : 𝔸.Good (selfMod 𝒜) (n • (a : ℝ) • 𝔸.h) := by simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using good (n * a) (by positivity)
    exact Saturated.of_iso ((AxesMap.Affine.saturated_iff (f := f) (a := n • 𝔸'.h) back).2 k) ((NatIso.mapHomologicalComplex e _).app _)

end FormsAsCovers.Hall.Angles.Ordinary
