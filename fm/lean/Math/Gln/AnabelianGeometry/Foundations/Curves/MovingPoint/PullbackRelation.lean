import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PullbackRelation02
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Degrees
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.IntermediateStatements
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Degrees02

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section
variable {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]

theorem SaVGlueRel_pull_zero (z : F →ₐ[k] K₁) : IsDivisorPullback z 0 0 := by
  intro P T _
  exact ⟨fun V t _ _ => by simp, fun _ => rfl⟩

theorem SaVGlueRel_pull_sum (z : F →ₐ[k] K₁)
    (hadd : ∀ (D E : HDiv k F) (D' E' : HDiv k K₁), IsDivisorPullback z D D' → IsDivisorPullback z E E' →
      IsDivisorPullback z (D + E) (D' + E'))
    (pb : HPlace k F → HDiv k K₁) (hpb : ∀ w, IsDivisorPullback z (Finsupp.single w 1) (pb w))
    (s : Multiset (HPlace k F)) :
    IsDivisorPullback z (s.map fun w => Finsupp.single w (1 : ℤ)).sum (s.map pb).sum := by
  induction s using Multiset.induction_on with
  | empty => simpa using SaVGlueRel_pull_zero z
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact hadd _ _ _ _ (hpb a) ih

end

theorem SaVGlueRel : PullbackRelationOfLemmas := by
  intro _hB hE hU hA hP hV hM k F _ _ _ p l n hs K₁ _ _ hK N m y₀ y z W₁ ph c bad hO de hde Dz Dy hDz hDy
  obtain ⟨μ, S, hS⟩ := hV k F p l n hs K₁ hK N m y₀ y z W₁ ph c bad hO
  obtain ⟨ws, ws', hws, hws', hpr⟩ := hM k F p l n hs S de hde
  obtain ⟨f, hf0, hfD⟩ := hpr
  let pb : (F →ₐ[k] K₁) → HPlace k F → HDiv k K₁ := fun u w =>
    Classical.choose (hE k F p l n hs K₁ hK u (Finsupp.single w (1 : ℤ)))
  have hpb : ∀ u w, IsDivisorPullback u (Finsupp.single w (1 : ℤ)) (pb u w) := fun u w =>
    Classical.choose_spec (hE k F p l n hs K₁ hK u (Finsupp.single w (1 : ℤ)))
  let pe : (F →ₐ[k] K₁) → HDiv k K₁ := fun u =>
    Classical.choose (hE k F p l n hs K₁ hK u (de - ((ws.map fun w => Finsupp.single w (1 : ℤ)).sum -
      (ws'.map fun w => Finsupp.single w (1 : ℤ)).sum)))
  have hpe : ∀ u, IsDivisorPullback u (de - ((ws.map fun w => Finsupp.single w (1 : ℤ)).sum -
      (ws'.map fun w => Finsupp.single w (1 : ℤ)).sum)) (pe u) := fun u =>
    Classical.choose_spec (hE k F p l n hs K₁ hK u _)
  have hpeP : ∀ u : F →ₐ[k] K₁, pe u ∈ Prin k K₁ := fun u =>
    ⟨u f, (map_ne_zero u).2 hf0, hP k F p l n hs K₁ hK u f _ _ hf0 hfD (hpe u)⟩
  have hsum : ∀ (u : F →ₐ[k] K₁) (s : Multiset (HPlace k F)),
      IsDivisorPullback u (s.map fun w => Finsupp.single w (1 : ℤ)).sum (s.map (pb u)).sum := fun u s =>
    SaVGlueRel_pull_sum u (hA k F p l n hs K₁ hK u) (pb u) (hpb u) s
  have hkey : ∀ (u : F →ₐ[k] K₁) (D : HDiv k K₁), IsDivisorPullback u de D →
      D = (ws.map (pb u)).sum - (ws'.map (pb u)).sum + pe u := by
    intro u D hD
    have h1 := hA k F p l n hs K₁ hK u _ _ _ _ hD (hsum u ws')
    have h2 := hA k F p l n hs K₁ hK u _ _ _ _ (hsum u ws) (hpe u)
    have h3 : (ws.map fun w => Finsupp.single w (1 : ℤ)).sum +
        (de - ((ws.map fun w => Finsupp.single w (1 : ℤ)).sum -
          (ws'.map fun w => Finsupp.single w (1 : ℤ)).sum)) =
        de + (ws'.map fun w => Finsupp.single w (1 : ℤ)).sum := by abel
    rw [h3] at h2
    have h4 := hU k F p l n hs K₁ hK u _ _ _ h1 h2
    calc D = (D + (ws'.map (pb u)).sum) - (ws'.map (pb u)).sum := by abel
      _ = _ := by rw [h4]; abel
  have hcard : (Multiset.card ws : ℤ) = Multiset.card ws' := by
    have h1 := deg_eq_zero_of_mem_prin₂ hs _ ⟨f, hf0, hfD⟩
    rw [SaVGlueDeg_sub, SaVGlueDeg_sub, SaVGlueDeg_sum hs, SaVGlueDeg_sum hs, hde] at h1
    linarith
  have hcnt : ∀ s : Multiset (HPlace k F), (∀ w ∈ s, w ∉ S) →
      (n : ℤ) • ∑ j, (s.map (pb (z j))).sum + (s.map (pb y)).sum +
        (Multiset.card s : ℤ) • μ ∈ Prin k K₁ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs'
      have ha := hS a (hs' a (Multiset.mem_cons_self a s)) (fun j => pb (z j) a) (pb y a)
        (fun j => hpb _ _) (hpb _ _)
      have hr := ih (fun w hw => hs' w (Multiset.mem_cons_of_mem hw))
      convert add_mem ha hr using 1
      simp only [Multiset.map_cons, Multiset.sum_cons, Finset.sum_add_distrib, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, smul_add, add_smul, one_smul]
      abel
  have hPe : (n : ℤ) • ∑ j, pe (z j) + pe y ∈ Prin k K₁ :=
    add_mem (zsmul_mem (sum_mem fun j _ => hpeP _) _) (hpeP y)
  rw [Finset.sum_congr rfl (fun j _ => hkey (z j) (Dz j) (hDz j)), hkey y Dy hDy]
  convert add_mem (sub_mem (hcnt ws hws) (hcnt ws' hws')) hPe using 1
  rw [hcard]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add, smul_sub]
  abel

end G
end PadicSections

end
