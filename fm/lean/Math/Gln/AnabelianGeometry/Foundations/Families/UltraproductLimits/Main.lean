import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.Statements

noncomputable section

namespace PadicSections
namespace G
namespace LimitLayers

open B FrattiniFrame LabelledGroupData FamilyLimitIsomorphism GeneralFamilyTypeFiniteness FrameLevelRelation GradedDefinability UltralimitFunctionField LimitIsomorphismProperties

def AllLimitLayers : Prop :=
  ∀ (F : Fam), PrimeCharFamilyHypotheses F → ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite →
    ∀ (ix : ℕ → F.I) (D : GeneralUltralimitData F U ix),
      LimitLayerDataAgreeGeneral (U := U) (g := (F.g : ℤ)) (p := F.p) (m := F.m) (b := F.b)
        (GeneralLabelSequence F ix) (fun i => F.nu (ix i)) (fun i => F.ze (ix i)) D.Sf D.iota D.pl D.As

theorem same_refl {Q : Type} [Group Q] (D : Dat Q) : Same D D :=
  (SameDataEquivalence.same_equiv fun _ : Unit => D).refl ()

theorem same_symm {Q : Type} [Group Q] {D D' : Dat Q} (h : Same D D') : Same D' D :=
  (SameDataEquivalence.same_equiv fun b : Bool => cond b D D').symm (x := true) (y := false) h

theorem same_trans {Q : Type} [Group Q] {D D' D'' : Dat Q} (h : Same D D') (h' : Same D' D'') :
    Same D D'' :=
  (SameDataEquivalence.same_equiv fun o : Option Bool =>
    match o with
    | none => D
    | some true => D'
    | some false => D'').trans (x := none) (y := some true) (z := some false) h h'

theorem same_cast (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (l m b j : ℕ) {n s s' : ℕ} {Q : Type} [Group Q] (S : Fin n → HPlace k L)
    (nuS : towerGaloisGroup₂ k L A l (Set.range S) →* Q) (ze : k) (h : s = s') (P : Fin s → HPlace k L) :
    Same (dat k L A l m b j S nuS ze P) (dat k L A l m b j S nuS ze fun a => P (Fin.cast h.symm a)) := by
  subst h
  have hP : (fun a => P (Fin.cast rfl a)) = P := funext fun a => rfl
  rw [hP]
  exact same_refl _

theorem eventually_same_objectDatum_of_limitIso (hD2 : UnramifiedTowerFamilyProposition) (hLay : AllLimitLayers) (F : Fam) (hF : PrimeCharFamilyHypotheses F) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ Filter.cofinite) (j : ℕ) (s t : ℕ → MarkedFamilyMember F) (Θ : LimIso F U s t) :
    ∀ᶠ i in (U : Filter ℕ), Same (objectDatum F j (s i)) (objectDatum F j (t i)) := by
  have side : ∀ (u : ℕ → MarkedFamilyMember F) (n0 : ℕ) (hu : ∀ i, (u i).s = n0) (D : GeneralUltralimitData F U fun i => (u i).i),
      ∀ᶠ i in (U : Filter ℕ), Same (objectDatum F j (u i))
        (dat (UP U (kS F)) D.Sf D.As F.l F.m F.b j (fun c => D.pl (GeneralLabelSequence F _ c)) D.nuL
          (mk U fun i => F.ze (u i).i) (fun a => D.pl (PS F u hu a))) := by
    intro u n0 hu D
    have h := hLay F hF U hU (fun i => (u i).i) D D.lay D.J D.nuL D.lim n0 (PS F u hu)
      (fun i => ⟨fun a b hab => Fin.cast_injective _ ((u i).inj hab), fun a c => (u i).off _ c⟩) j
    exact h.mono fun i hi => same_trans (same_cast _ _ _ F.l F.m F.b j _ _ _ (hu i) (u i).P) hi
  have h1 := side s Θ.n0 Θ.hs Θ.D
  have h2 := side t Θ.n0 Θ.ht Θ.D'
  filter_upwards [h1, h2] with i hi1 hi2
  exact same_trans hi1 (same_trans (hD2 F hF U hU s t Θ j) (same_symm hi2))

theorem lim_of (hD2 : UnramifiedTowerFamilyProposition) (hSy : LimitIsoSymmetric) (hExt : LimitIsomorphismExtension) (hEx : ExtensionExists) (hLay : AllLimitLayers) :
    PrimeCharFamilyLimitStatement := by
  intro F hF U hU r j
  induction r with
  | zero =>
    intro n s t _ _ hst
    obtain ⟨Θ⟩ := hst
    exact eventually_same_objectDatum_of_limitIso hD2 hLay F hF U hU j s t Θ
  | succ r ih =>
    have forth : ∀ n (s t : ℕ → MarkedFamilyMember F), (∀ i, (s i).s = n) → (∀ i, (t i).s = n) → GeneralUltralimitsIsomorphic F U s t →
        ∀ᶠ i in (U : Filter ℕ), ∀ x, Ext F (s i) x → ∃ x', Ext F (t i) x' ∧ rel (fr F U) r j x x' := by
      intro n s t hs ht hst
      rcases U.em (fun i => ∀ x, Ext F (s i) x → ∃ x', Ext F (t i) x' ∧ rel (fr F U) r j x x')
        with h | h
      · exact h
      · exfalso
        have hc : ∀ i, ∃ x, Ext F (s i) x ∧
            (¬ (∀ x, Ext F (s i) x → ∃ x', Ext F (t i) x' ∧ rel (fr F U) r j x x') →
              ∀ x', Ext F (t i) x' → ¬ rel (fr F U) r j x x') := by
          intro i
          by_cases hi : ∀ x, Ext F (s i) x → ∃ x', Ext F (t i) x' ∧ rel (fr F U) r j x x'
          · obtain ⟨x, hx⟩ := hEx F hF (s i)
            exact ⟨x, hx, fun h' => absurd hi h'⟩
          · push Not at hi
            obtain ⟨x, hx, hn⟩ := hi
            exact ⟨x, hx, fun _ x' hx' hr => hn x' hx' hr⟩
        choose x hx hbad using hc
        obtain ⟨x', hx', hI⟩ := hExt F hF U hU s t hst x hx
        have hsz : ∀ i, (x i).s = n + 1 := fun i => by
          obtain ⟨_, h, _⟩ := hx i; rw [h, hs i]
        have hsz' : ∀ i, (x' i).s = n + 1 := fun i => by
          obtain ⟨_, h, _⟩ := hx' i; rw [h, ht i]
        have hr := ih (n + 1) x x' hsz hsz' hI
        obtain ⟨i, hi1, hi2⟩ := (h.and hr).exists
        exact hbad i hi1 (x' i) (hx' i) hi2
    intro n s t hs ht hst
    have hsame := eventually_same_objectDatum_of_limitIso hD2 hLay F hF U hU j s t hst.some
    have hf := forth n s t hs ht hst
    have hb := forth n t s ht hs (hSy F hF U hU s t hst)
    have heq : Equivalence (rel (fr F U) r j) :=
      lev_equiv (Ext F) (fun o o' => Same (objectDatum F j o) (objectDatum F j o')) (SameDataEquivalence.same_equiv _) r
    filter_upwards [hsame, hf, hb] with i h0 h1 h2
    exact (show Step (Ext F) (fun o o' => Same (objectDatum F j o) (objectDatum F j o')) (rel (fr F U) r j)
        (s i) (t i) from ⟨h0, h1, fun x' hx' => by
          obtain ⟨x, hx, hr⟩ := h2 x' hx'
          exact ⟨x, hx, heq.symm hr⟩⟩)

end LimitLayers
end G
end PadicSections
