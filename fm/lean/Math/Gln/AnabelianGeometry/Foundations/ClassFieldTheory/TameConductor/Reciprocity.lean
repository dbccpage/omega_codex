import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.TameConductor.Lemmas
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.CharacterExtension.TwistLemmas
import Gln.AnabelianGeometry.Foundations.Valuations.FiniteFibres.Statements

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open FunctionFieldLFunctionRoots

def TameConductorDescent : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (xi : HE.GK K →* (PadicAlgCl l)ˣ), IsOpen ((xi.ker : Subgroup (HE.GK K)) : Set (HE.GK K)) →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, xi g ^ n = 1) →
  ∀ (M' : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ), IsHecke M' ch →
    GalOf pi M' ch xi →
  ∀ x ∈ M', (∀ u : Ide ka K, IsLocU x u → ch u = 1) →
  ∀ w : ValuationSubring (HE.Cl K), HE.below w = x.1 → ∀ i, HE.InertAt i w → xi i = 1

theorem primeToPCharacterConductor_of_descent (hId : BId) (hRD : GaloisCharacterReciprocity) (hC : TameConductorDescent) : PrimeToPCharacterConductor := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi xi hopen hord M' hM'
  obtain ⟨n, hn, hpn, hxn⟩ := hord
  have hin : ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ y ∈ M', HE.below w ≠ y.1) →
      ∀ i, HE.InertAt i w → xi i = 1 := by
    intro w hw hb i hi
    by_contra hne
    exact hb (placeBelowValuationSubring₂ w hw) ((hM' _).2 ⟨w, rfl, i, hi, hne⟩) rfl
  obtain ⟨ch, ⟨hch, -⟩, hG⟩ := artinReciprocityCharacters_of_reciprocity hId hRD l p hp hlp ka K hK pi hpi M' n hn (Or.inl hpn)
    xi ⟨hopen, hin, hxn⟩
  refine ⟨ch, hch, hG, Finset.Subset.antisymm (Finset.filter_subset _ _) fun x hx => ?_⟩
  refine Finset.mem_filter.2 ⟨hx, ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨w, hw, i, hi, hxi⟩ := (hM' x).1 hx
  exact hxi (hC l p hp hlp ka K hK pi hpi xi hopen ⟨n, hn, hpn, hxn⟩ M' ch hch hG x hx hne w hw i hi)

theorem primT_of (hL : PrimeToPCharacterConductor) (hId : BId) (hRD : GaloisCharacterReciprocity) : TameCharacterConductor := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi xi hT M' hM'
  obtain ⟨xi', xip, hsplit, ho', hord', hop, hinp⟩ := hT
  have hwtop : ∀ (x : B.HPlace ka K) (w : ValuationSubring (HE.Cl K)), HE.below w = x.1 → w ≠ ⊤ := by
    intro x w hw htop
    apply x.2.2
    rw [← hw, htop, below_top_eq_top]
  have hM'' : ∀ x : B.HPlace ka K, x ∈ M' ↔ ∃ w : ValuationSubring (HE.Cl K), HE.below w = x.1 ∧
      ∃ i, HE.InertAt i w ∧ xi' i ≠ 1 := by
    intro x
    rw [hM' x]
    refine exists_congr fun w => and_congr_right fun hw => exists_congr fun i =>
      and_congr_right fun hi => ?_
    rw [hsplit, MonoidHom.mul_apply, hinp w (hwtop x w hw) i hi, mul_one]
  obtain ⟨ch1, hch1, hG1, hN1⟩ := hL l p hp hlp ka K hK pi hpi xi' ho' hord' M' hM''
  obtain ⟨E, hE, hEp⟩ := exists_pow_eq_one_of_isOpen_ker xip hop
  obtain ⟨ch2, ⟨hch2, -⟩, hG2⟩ := artinReciprocityCharacters_of_reciprocity hId hRD l p hp hlp ka K hK pi hpi ∅ E hE (Or.inr rfl)
    xip ⟨hop, fun w hw _ i hi => hinp w hw i hi, hEp⟩
  have hunit : ∀ (x : B.HPlace ka K) (u : Ide ka K), IsLocU x u → ch2 u = 1 := by
    intro x u hu
    refine hch2.2.2 u (fun v => ?_) (fun v hv => absurd hv (Finset.notMem_empty v))
    by_cases hvx : v = x
    · subst hvx; exact hu.2
    · rw [hu.1 v hvx]; simp
  refine ⟨ch1 * ch2, isHecke_mul hch1 (isHecke_mono hch2 (Finset.empty_subset M')),
    ⟨?_, fun w hw hb i hi => ?_, fun x hx g hg => ?_⟩, ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := xi'.ker ⊓ xip.ker) (fun g hg => ?_) (ho'.inter hop)
    rw [MonoidHom.mem_ker, hsplit, MonoidHom.mul_apply, (MonoidHom.mem_ker).1 hg.1,
      (MonoidHom.mem_ker).1 hg.2, mul_one]
  · rw [hsplit, MonoidHom.mul_apply, hG1.2.1 w hw hb i hi, hinp w hw i hi, mul_one]
  · rw [hsplit, MonoidHom.mul_apply, MonoidHom.mul_apply, hG1.2.2 x hx g hg,
      hG2.2.2 x (Finset.notMem_empty x) g hg]
  · refine Eq.trans ?_ hN1
    ext x
    simp only [HeckeConductorPlaces, Finset.mem_filter, MonoidHom.mul_apply]
    refine and_congr_right fun _ => exists_congr fun u => and_congr_right fun hu => ?_
    rw [hunit x u hu, mul_one]

theorem tameCharacterConductor_of_descent (hId : BId) (hRD : GaloisCharacterReciprocity) (hC : TameConductorDescent) : TameCharacterConductor :=
  primT_of (primeToPCharacterConductor_of_descent hId hRD hC) hId hRD

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
