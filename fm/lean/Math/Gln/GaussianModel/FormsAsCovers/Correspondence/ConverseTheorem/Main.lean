import Gln.GaussianModel.FormsAsCovers.Statement
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.RankOne
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.WeilGroup
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.PureSystems
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.IrreducibleCharacter

namespace FormsAsCovers.Close
open NumberField Filter GaussianFoundations LanglandsGroupTheory AutomorphicGLn.Statement

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} (h : Equipped L)
include h

theorem exists_forms {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k} (K : F.SatisfiesClassicalTheorems) {α : Place k → Multiset ℂ}
    (r : LanglandsGroupTheory.Represents Θ α) : ∃ l : Multiset F.Form, (∀ σ ∈ l, LanglandsGroupTheory.Represents Θ (F.α σ)) ∧ ∀ᶠ v in cofinite, α v = l.bind (F.α · v) := by
  obtain ⟨_, _, _, Θ', same, _, _, fields, motives⟩ := Converse.exists_sameGroup_hasMotives h Θ
  obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨𝒢, c⟩ := of_eventually_covers a motives
  obtain ⟨Λ⟩ := ((r.transfer same.symm).absolute a).1
  obtain ⟨W, iff⟩ := Converse.exists_weil c a fields Λ fun ψ => (RankThree.represents_character (fun _ _ _ _ => h.character Θ)
    (SteinbergRankThree.Full.Cases.isCharacter_iff.2 ⟨ψ, .of_forall fun _ => rfl⟩)).transfer same.symm
  replace iff α : Converse.Carries W α ↔ LanglandsGroupTheory.Represents Θ α := (iff α).trans ⟨(·.transfer same), (·.transfer same.symm)⟩
  obtain ⟨τ, ψ, t, separates, e⟩ := Converse.exists_separates K
  obtain ⟨χ, i, values⟩ := W.hecke ψ
  have i : Automorphic.IsChar 1 _ := i.mul (Automorphic.Conductor.matches_power W t).1
  simpa only [iff] using ((iff α).2 r).exists_forms K (fun p => (iff _).2 (Converse.represents_pure h Θ p)) separates
    ⟨_, _, i, values.mono fun v f j => by
      rw [i.map_pow, e, Multiset.map_singleton, Multiset.sum_singleton, Pi.mul_apply, f, W.pos_Fr]; rfl⟩

variable {Q : RationalCuspForms} {F : AllForms} (K : AllSatisfyClassicalTheorems Q F)
include K

theorem exists_rational {α : Place ℚ → Multiset ℂ} (r : LanglandsGroupTheory.Represents Θ α) :
    ∃ l : Multiset Q.Form, (∀ π ∈ l, LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p)) ∧ ∀ᶠ p in cofinite, α p = Q.params l (ResidueFieldSize p) := by
  obtain ⟨_, _, _, Θ', same, _, _, ⟨M, fields⟩, motives⟩ := Converse.exists_sameGroup_hasMotives h Θ
  obtain ⟨Z, N, a⟩ := CountablyMany.exists_absolute Θ'
  obtain ⟨𝒢, c⟩ := of_eventually_covers a motives
  obtain ⟨W, frob, -⟩ := c.exists_motivic fields (a.le M)
  replace r := r.transfer same.symm
  refine ((Converse.carries_rational c a W frob r).exists_rational K).imp fun l => And.imp_left fun all π m => ?_
  obtain ⟨_, f, i, e⟩ := all π m
  refine (RankThree.belongs r c (γ := Q.α π) i ?_).transfer same
  exact (SteinbergRankThree.Full.Cases.large_place (P := fun p => ∀ j : ℕ, f (𝒢.frob p ^ j) = ((Q.α π p).map (· ^ j)).sum)).2
    (by simpa only [Converse.Matches, W.Fr_eq, frob] using! e)

theorem exists_rational_forms {α : Place ℚ → Multiset ℂ} (r : LanglandsGroupTheory.Represents Θ α) : ∃ l : Multiset Q.Form, ∀ᶠ p in cofinite, α p = Q.params l (ResidueFieldSize p) :=
  (exists_rational h K r).imp fun _ => And.right

theorem represents_of_mem {l : Multiset Q.Form} (r : LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.params l (ResidueFieldSize p)) {π : Q.Form} (m : π ∈ l) :
    LanglandsGroupTheory.Represents Θ fun p : Place ℚ => Q.α π (ResidueFieldSize p) := by
  obtain ⟨l', all, e⟩ := exists_rational h K r
  obtain rfl : l = l' := AutomorphicGLn.Converse.Rational.params_injective K.1 (SteinbergRankThree.Full.Cases.large_iff.1 (SteinbergRankThree.Full.Cases.large_place.2 e))
  exact all π m

end FormsAsCovers.Close
