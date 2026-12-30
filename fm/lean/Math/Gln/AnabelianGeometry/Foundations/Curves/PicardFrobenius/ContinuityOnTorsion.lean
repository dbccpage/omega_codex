import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ContinuityStatements

noncomputable section

namespace PadicSections
namespace G

open HE

theorem divOf_push {k F : Type} [Field k] [Field F] [Algebra k F] (s : B.ConstantPreservingAut₃ k F)
    {f : F} {E : B.HDiv k F} (h : B.IsDivOf k F f E) :
    B.IsDivOf k F (s.σ f) (B.HDiv.push s E) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, B.HPlace.push s V = W := ⟨_, B.HPlace.push_inv s W⟩
  rw [B.HDiv.push_apply, ← map_zpow₀, B.HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact h V _ (B.IsUnif.of_push s V ht)

theorem picardTorsionActionContinuous_holds : PicardTorsionActionContinuous := by
  intro k F _ _ _ _ hF N hN hfin
  classical
  have hrep : ∀ x : B.Pic0Tors k F N, ∃ D : B.DegreeZeroDivisors k F, ∃ f : F, f ≠ 0 ∧
      (QuotientAddGroup.mk D : B.PicardZero k F) = x ∧ B.IsDivOf k F f (N • (D : B.HDiv k F)) := by
    intro x
    obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (x : B.PicardZero k F)
    have hx : N • (x : B.PicardZero k F) = 0 := x.2
    rw [← hD, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hx
    obtain ⟨f, hf, hfD⟩ := hx
    refine ⟨D, f, hf, hD, ?_⟩
    simpa using hfD
  choose Dr fr hfr hDr hdiv using hrep
  refine ⟨Set.range fr, Set.finite_range _, fun g g' hgg D hD => ?_⟩
  set x : B.Pic0Tors k F N := ⟨D, hD⟩ with hxdef
  have hDx : D = QuotientAddGroup.mk (Dr x) := (hDr x).symm
  rw [hDx]
  simp only [B.PicardZero.push, QuotientAddGroup.map_mk]
  congr 1
  apply Subtype.ext
  show B.HDiv.push g (Dr x : B.HDiv k F) = B.HDiv.push g' (Dr x : B.HDiv k F)
  have h1 := divOf_push g (hdiv x)
  have h2 := divOf_push g' (hdiv x)
  rw [hgg (fr x) ⟨x, rfl⟩] at h1
  have h3 := A1CoreH2_unique hF h1 h2
  rw [map_nsmul, map_nsmul] at h3
  ext V
  have h4 := congrArg (fun E : B.HDiv k F => E V) h3
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at h4
  exact Int.eq_of_mul_eq_mul_left (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hN)) h4

end G
end PadicSections

end
