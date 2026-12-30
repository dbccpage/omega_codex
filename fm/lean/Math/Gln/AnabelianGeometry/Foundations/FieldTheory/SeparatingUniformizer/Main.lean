import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Places.SeparatingUniformiser
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.FrobeniusPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.SeparatingElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.PowerSubfield
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.AdjoinTop
import Gln.AnabelianGeometry.Foundations.FieldTheory.SeparatingUniformizer.Transcendental
noncomputable section
open Classical IntermediateField
namespace PadicSections.G

theorem uniformiserSeparating_holds : PadicSections.G.LocalCurveModels.UniformiserSeparating := by
  intro l κ F _ _ _ hl hκ hac hF w t ht
  haveI : Fact l.Prime := ⟨hl⟩
  haveI : CharP F l := charP_of_injective_algebraMap (algebraMap κ F).injective l
  haveI : PerfectField κ := inferInstance
  obtain ⟨x, hx, hsep⟩ := exists_separating_transcendental₃ hF
  obtain ⟨hfd, hle⟩ := finrank_frobeniusPowerSubfield_le (κ := κ) l (x := x)
  have hPt : (FrobeniusPowerSubfield F l)⟮t⟯ = ⊤ := adjoin_frobeniusPowerSubfield_eq_top_of_not_pow l hle (pow_ne_of_isUnif w ht hl.two_le)
  haveI : Algebra.IsAlgebraic κ⟮t⟯ F := isAlgebraic_adjoin_of_transcendental₆ hF (transcendental_of_isUnif₂ hF w ht)
  haveI : CharP κ⟮t⟯ l := charP_of_injective_algebraMap (algebraMap κ κ⟮t⟯).injective l
  haveI : CharP (separableClosure κ⟮t⟯ F) l :=
    charP_of_injective_algebraMap (algebraMap κ⟮t⟯ (separableClosure κ⟮t⟯ F)).injective l
  haveI : IsPurelyInseparable (separableClosure κ⟮t⟯ F) F := separableClosure.isPurelyInseparable κ⟮t⟯ F
  set S := separableClosure κ⟮t⟯ F with hS
  set Sk : IntermediateField κ F := S.restrictScalars κ with hSk
  have hexp : ∀ y : F, ∃ n : ℕ, y ^ (l ^ n) ∈ Sk := by
    intro y
    obtain ⟨n, s, hs⟩ := IsPurelyInseparable.pow_mem S l y
    exact ⟨n, by rw [mem_restrictScalars, ← hs]; exact s.2⟩
  have hmono : ∀ {y : F} {n m : ℕ}, n ≤ m → y ^ (l ^ n) ∈ Sk → y ^ (l ^ m) ∈ Sk := by
    intro y n m hnm hy
    have e : y ^ (l ^ m) = (y ^ (l ^ n)) ^ (l ^ (m - n)) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hnm]
    rw [e]; exact pow_mem hy _
  obtain ⟨g, hg⟩ := hF.1
  let N : ℕ := g.sup (fun y => Classical.choose (hexp y))
  have hgN : ∀ y ∈ (g : Set F), y ^ (l ^ N) ∈ Sk := fun y hy =>
    hmono (Finset.le_sup (f := fun y => Classical.choose (hexp y)) hy) (Classical.choose_spec (hexp y))
  have hall : ∀ c : F, c ^ (l ^ N) ∈ Sk := fun c =>
    pow_expChar_pow_mem_of_mem_adjoin l N Sk _ hgN c (by rw [hg]; trivial)
  have htS : t ∈ Sk := by
    rw [mem_restrictScalars]
    exact S.algebraMap_mem (⟨t, mem_adjoin_simple_self κ t⟩ : κ⟮t⟯)
  have hA : ∀ a : F, a ∈ IntermediateField.adjoin κ ((Sk : Set F) ∪ (FrobeniusPowerSubfield F l : Set F)) := by
    set A := IntermediateField.adjoin κ ((Sk : Set F) ∪ (FrobeniusPowerSubfield F l : Set F))
    let R : IntermediateField (FrobeniusPowerSubfield F l) F := Subfield.toIntermediateField A.toSubfield
      (fun e => subset_adjoin κ _ (Or.inr e.2))
    have hR : (FrobeniusPowerSubfield F l)⟮t⟯ ≤ R :=
      adjoin_simple_le_iff.mpr (subset_adjoin κ _ (Or.inl htS))
    intro a
    have : a ∈ (FrobeniusPowerSubfield F l)⟮t⟯ := by rw [hPt]; trivial
    exact hR this
  have hstep : ∀ n : ℕ, ∀ a : F,
      a ∈ IntermediateField.adjoin κ ((Sk : Set F) ∪ Set.range (fun c : F => c ^ (l ^ n))) := by
    intro n
    induction n with
    | zero => intro a; exact subset_adjoin κ _ (Or.inr ⟨a, by simp⟩)
    | succ n ih =>
      set B := IntermediateField.adjoin κ ((Sk : Set F) ∪ Set.range (fun c : F => c ^ (l ^ (n + 1))))
      have hX : ∀ s ∈ (Sk : Set F) ∪ (FrobeniusPowerSubfield F l : Set F), s ^ (l ^ n) ∈ B := by
        rintro s (hs | hs)
        · exact subset_adjoin κ _ (Or.inl (hmono (Nat.zero_le n) (by simpa using hs)))
        · obtain ⟨b, rfl⟩ := (mem_frobeniusPowerSubfield l).1 hs
          exact subset_adjoin κ _ (Or.inr ⟨b, by rw [← pow_mul, pow_succ']⟩)
      have hc : ∀ c : F, c ^ (l ^ n) ∈ B := fun c => pow_expChar_pow_mem_of_mem_adjoin l n B _ hX c (hA c)
      have hle' : IntermediateField.adjoin κ ((Sk : Set F) ∪ Set.range (fun c : F => c ^ (l ^ n))) ≤ B := by
        rw [adjoin_le_iff]
        rintro s (hs | ⟨c, rfl⟩)
        · exact subset_adjoin κ _ (Or.inl hs)
        · exact hc c
      intro a; exact hle' (ih a)
  have hfin : IntermediateField.adjoin κ ((Sk : Set F) ∪ Set.range (fun c : F => c ^ (l ^ N))) ≤ Sk := by
    rw [adjoin_le_iff]
    rintro s (hs | ⟨c, rfl⟩)
    · exact hs
    · exact hall c
  have htop : S = ⊤ := by
    rw [eq_top_iff]; intro a _
    have := hfin (hstep N a)
    rwa [mem_restrictScalars] at this
  exact (separableClosure.eq_top_iff κ⟮t⟯ F).mp htop

end PadicSections.G
