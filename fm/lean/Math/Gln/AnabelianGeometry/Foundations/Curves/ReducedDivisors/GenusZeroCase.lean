import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.GenusZero
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem thetaProper_genus0₂ {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]
    (p : ℕ) (hF : IsFunField k F) (hg : IsGenus k F ((0 : ℕ) : ℤ)) :
    ¬ WTh (k := k) p (0 : HDiv k F) := by
  rintro ⟨g, hg0, hform⟩
  obtain ⟨hfd, hr⟩ := holomorphicForms_dim_eq_genus_algClosed k F hF 0 hg
  have hbot : BoundedPoleForms k F (0 : HDiv k F) = ⊥ := Submodule.finrank_eq_zero.mp hr
  have hmem : dd (k := k) g ∈ BoundedPoleForms k F (0 : HDiv k F) := by
    apply Submodule.subset_span
    show FormIn 0 (dd (k := k) g)
    simpa using hform
  rw [hbot, Submodule.mem_bot] at hmem
  exact hg0 hmem

theorem thetaLocusProper₂_of (h : ThetaSetProper) : ThetaLocusProper₂ := by
  intro p k F _ _ _ _ _ hp hp2 _ hF
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨g, hg⟩, -⟩ := CBaseT_base k F hF
  rcases Nat.eq_zero_or_pos g with h0 | h1
  · subst h0
    exact ⟨0, by simp [HDiv.deg], thetaProper_genus0₂ p hF hg⟩
  · exact h k F p hp2 g hF hg h1

end G
end PadicSections
end
