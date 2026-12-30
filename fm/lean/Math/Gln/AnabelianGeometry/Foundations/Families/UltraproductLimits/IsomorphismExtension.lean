import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.AddingPoint
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.PlaceCorrespondence

noncomputable section

namespace PadicSections
namespace G
namespace IsomorphismExtension

open B FrattiniFrame FamilyLimitIsomorphism UltralimitFunctionField ExtensionIsSnoc CarriedPlaceExistsUnique

private theorem snoc_cast_castSucc₂ {α : Type} {n m : ℕ} (p : Fin n → α) (y : α) (h : m + 1 = n + 1)
    (h' : m = n) (a : Fin m) :
    Fin.snoc (α := fun _ => α) p y (Fin.cast h a.castSucc) = p (Fin.cast h' a) := by
  subst h'
  simp

private theorem snoc_cast_last {α : Type} {n m : ℕ} (p : Fin n → α) (y : α) (h : m + 1 = n + 1) :
    Fin.snoc (α := fun _ => α) p y (Fin.cast h (Fin.last m)) = y := by
  obtain rfl : m = n := by omega
  simp

theorem core (F : Fam) (U : Ultrafilter ℕ) (newPl : ∀ o : MarkedFamilyMember F, ∃ Y, New o Y)
    (s t : ℕ → MarkedFamilyMember F) (Θ : LimIso F U s t) (X : ∀ i, HPlace F.k (F.L (s i).i))
    (hX : ∀ i, New (s i) (X i)) :
    ∃ (x' : ℕ → MarkedFamilyMember F) (Θ' : LimIso F U (fun i => snocObject (s i) (X i) (hX i)) x'),
      (∀ i, Ext F (t i) (x' i)) ∧ Θ'.thK = Θ.thK := by
  classical
  have hpl := Θ.D.lay.2.2.2.2.2.2.2.2.2.2.2.1
  have hpl' := Θ.D'.lay.2.2.2.2.2.2.2.2.2.2.2.1
  have hsu' := Θ.D'.lay.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨V', hV'⟩ := exists_carriesPlace Θ.thK Θ.th Θ.ovK Θ.preservesFunctionField (Θ.D.pl X)
  obtain ⟨X', hX'⟩ := hsu' V'
  have hne : ∀ Q : ∀ i, HPlace F.k (F.L (s i).i), (∀ i, X i ≠ Q i) → Θ.D.pl X ≠ Θ.D.pl Q := by
    intro Q hQ h
    obtain ⟨i, hi⟩ := ((hpl X Q).1 h).exists
    exact hQ i hi
  have hnew : ∀ᶠ i in (U : Filter ℕ), New (t i) (X' i) := by
    have hP : ∀ a : Fin Θ.n0, ∀ᶠ i in (U : Filter ℕ), X' i ≠ PS F t Θ.ht a i := by
      intro a
      refine Ultrafilter.eventually_not.2 fun h => ?_
      have e := (hpl' X' _).2 h
      rw [hX'] at e
      rw [e] at hV'
      exact hne _ (fun i => (hX i).1 _) (carriesPlace_unique_left Θ.th Θ.preservesFunctionField hV' (Θ.carriesMarkedPoints a))
    have hS : ∀ c : Fin F.n, ∀ᶠ i in (U : Filter ℕ), X' i ≠ GeneralLabelSequence F (fun i => (t i).i) c i := by
      intro c
      refine Ultrafilter.eventually_not.2 fun h => ?_
      have e := (hpl' X' _).2 h
      rw [hX'] at e
      rw [e] at hV'
      exact hne _ (fun i => (hX i).2 _) (carriesPlace_unique_left Θ.th Θ.preservesFunctionField hV' (Θ.carriesPlaceGeneralLabelSequence c))
    filter_upwards [Filter.eventually_all.2 hP, Filter.eventually_all.2 hS] with i h1 h2
    refine ⟨fun a => ?_, fun c => h2 c⟩
    have := h1 (Fin.cast (Θ.ht i) a)
    simpa [PS] using this
  let Y' : ∀ i, {Y // New (t i) Y} := fun i =>
    if h : New (t i) (X' i) then ⟨X' i, h⟩ else ⟨(newPl (t i)).choose, (newPl (t i)).choose_spec⟩
  let x' : ℕ → MarkedFamilyMember F := fun i => snocObject (t i) (Y' i).1 (Y' i).2
  have hY' : ∀ᶠ i in (U : Filter ℕ), (Y' i).1 = X' i := hnew.mono fun i h => by simp [Y', h]
  have hs1 : ∀ i, (snocObject (s i) (X i) (hX i)).s = Θ.n0 + 1 := fun i => by
    show (s i).s + 1 = Θ.n0 + 1
    rw [Θ.hs i]
  have ht1 : ∀ i, (x' i).s = Θ.n0 + 1 := fun i => by
    show (t i).s + 1 = Θ.n0 + 1
    rw [Θ.ht i]
  refine ⟨x', ⟨Θ.n0 + 1, hs1, ht1, Θ.D, Θ.D', Θ.thK, Θ.th, Θ.ovK, Θ.preservesFunctionField, Θ.carriesPlaceGeneralLabelSequence, ?_, Θ.ze,
    Θ.nu⟩, fun i => snocObject_ext _ _ _, rfl⟩
  intro a
  induction a using Fin.lastCases with
  | cast a =>
    have e1 : PS F (fun i => snocObject (s i) (X i) (hX i)) hs1 a.castSucc = PS F s Θ.hs a := by
      funext i
      exact snoc_cast_castSucc₂ (s i).P (X i) _ (Θ.hs i).symm a
    have e2 : PS F x' ht1 a.castSucc = PS F t Θ.ht a := by
      funext i
      exact snoc_cast_castSucc₂ (t i).P (Y' i).1 _ (Θ.ht i).symm a
    rw [e1, e2]
    exact Θ.carriesMarkedPoints a
  | last =>
    have e1 : PS F (fun i => snocObject (s i) (X i) (hX i)) hs1 (Fin.last _) = X := by
      funext i
      exact snoc_cast_last (s i).P (X i) _
    have e2 : Θ.D'.pl (PS F x' ht1 (Fin.last _)) = V' := by
      rw [← hX']
      apply (hpl' _ _).2
      filter_upwards [hY'] with i h
      exact (snoc_cast_last (t i).P (Y' i).1 _).trans h
    rw [e1, e2]
    exact hV'

end IsomorphismExtension
end G
end PadicSections
