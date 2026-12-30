import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.PadicHomsOnQuotient

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
theorem St_self_of_St (p : ℕ) [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] {T T' : BranchedGaloisCover (Qb p) G} (h : T.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p)) :
    T'.SmallAutomorphismsLiftToTowers p T' ℚ_[p] (Tr p) := by
  classical
  intro B B'
  obtain ⟨c, hc⟩ := h ∅ (B ∪ B')
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨-, τ, κ, -, ⟨a, b, d⟩, -⟩ := hc σ hσ
  exact ⟨τ, τ, κ, ⟨a, b, fun z hz => d z (Finset.mem_union_left _ hz)⟩, ⟨a, b, fun z hz => d z (Finset.mem_union_right _ hz)⟩, trivial⟩

theorem ne_zero_of_two_le_finrank_span {k M : Type} [Field k] [Field M] [Algebra k M] {m : ℕ} (g : Fin m → M)
    (h : 2 ≤ Module.finrank k (Submodule.span k (Set.range g))) : g ≠ 0 := by
  rintro rfl
  have : Submodule.span k (Set.range (0 : Fin m → M)) = ⊥ := Submodule.span_eq_bot.2 (by rintro _ ⟨_, rfl⟩; rfl)
  rw [this, finrank_bot] at h
  omega

theorem compactGroupSixthProperty_of_properties : compactGroupFirstProperty → compactGroupSecondProperty → compactGroupThirdProperty → compactGroupFourthProperty → compactGroupFifthProperty → towerGroupProPFinitelyGenerated → allMetabelianClasses → aFE → padicFunctionFieldSecondProperty → aFF → compactGroupSixthProperty := by
  intro hRA hRW hRS hSR hWC hMF hMAT hFE hFN hFF p _ G _ _ _ _ _ _ T T' hM hSt
  obtain ⟨p2, hP, -⟩ := hMF p (Qb p) G T' ⊤ hM
  obtain ⟨X, A, q, hA⟩ := hRA p G T' hM
  obtain ⟨h, m, ab0, c, Ω, _, _, _, _, θ, Y, hab0, hsp, hθ, hY, hmat⟩ := hMAT p X A hA.2.1
  choose l hl hlq using fun i => exists_padicHom_factor_quotient p q hA.2.2.1 hA.2.2.2.1 hA.2.2.2.2.1 _ (hab0 i)
  let ab : G → Fin h → ℤ_[p] := fun v i => l i v
  obtain rfl : ab0 = fun v => ab (q v) := funext fun v => funext fun i => (hlq i v).symm
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨R'⟩ := rep_ex T'
  obtain ⟨w1, w2⟩ := hRW p G T' X A q hA
  obtain ⟨gn, w3⟩ := w2 R'
  have ch' : ∀ j, IsWeightOneUnramifiedHom p ∅ (c j) (ab ∘ R'.π) := fun j => w3 h ab (c j) hl (hsp.1 j)
  have ch : ∀ j, ∃ S, IsWeightOneUnramifiedHom p S (c j) (ab ∘ R.π) := fun j =>
    hWC p G hP T T' R h ab (c j) hSt hl ((w1 fun v => form (c j) (ab v)).1 (hsp.1 j))
  choose S hS using ch
  choose g hg _ using fun j => (hFE p R.M p2 _ h _ _ (hS j)).1
  choose g' hg' hr using fun j => (hFE p R'.M p2 _ h _ _ (ch' j)).1
  have g2 : 2 ≤ X.g := X.hyp.2.1.1
  have r := hRS p G X A q h m ab c R.M R.π g p2 hsp R.surj fun j => ⟨⟨_, hS j⟩, hg j⟩
  have r' := hRS p G X A q h m ab c R'.M R'.π g' p2 hsp R'.surj fun j => ⟨⟨_, ch' j⟩, hg' j⟩
  obtain ⟨Φ, B, s1, s2⟩ := hSR p G T T' X A q R hA hSt
  obtain ⟨Φ', B', s1', s2'⟩ := hSR p G T' T' X A q R' hA (St_self_of_St p hSt)
  obtain ⟨f0, hf0⟩ := (hFF p R.M R'.M (gn ▸ g2) m g' (span_eq_regular_forms_of_full_rank g' (fun j => hr j rfl) (gn ▸ r'))).2 g Ω θ Y hθ (gn ▸ hY) (g2.trans r)
    (hmat R'.M Φ' B' _ g' s1' (fun γ _ => congrArg ab (s2' γ).symm) hg' (ne_zero_of_two_le_finrank_span g' (g2.trans r')))
    (hmat R.M Φ B _ g s1 (fun γ _ => congrArg ab (s2 γ).symm) hg (ne_zero_of_two_le_finrank_span g (g2.trans r)))
  obtain ⟨Θ, t, hΘ, ht⟩ := exists_algebraicClosure_equiv_extending (trdeg_eq_one_of_finite_ratFunc (Qb p) R.M) (trdeg_eq_one_of_finite_ratFunc (Qb p) R'.M) f0
  have key : ∀ j γ, form (c j) (ab (R.π γ)) = form (c j) (ab (R'.π (t γ))) := fun j => by
    obtain ⟨n1, n2⟩ := hFN p R.M R'.M f0 Θ t hΘ ht h (c j) (ab ∘ R'.π)
    obtain ⟨S1, hS1⟩ := n1 _ (ch' j)
    exact ((hFE p R.M p2 _ h _ _ (hS j)).2 S1 h (c j) _ _ _ hS1 (hg j) (n2 _ (hg' j))).1 (hf0 j)
  obtain ⟨f, hf⟩ := exists_algHom_fixedField_extending R R' f0
  refine ⟨f, ⊤, le_rfl, isOpen_univ, fun Ω' _ e e' γ he d _ d' _ hd hd' w hw => ?_⟩
  obtain ⟨δ, u, rfl, hu⟩ := exists_conj_of_common_overfield_aut R R' f0 Θ t hΘ ht e e' γ
    (fun x => (he ⟨R'.j x, R'.rng ▸ ⟨x, rfl⟩⟩).trans (congrArg e (hf x _ rfl))) d d' hd hd'
  obtain ⟨a, ha⟩ := hsp.2 _ ((w1 w).2 (St_self_of_St p hSt) hw)
  have ha' : ∀ v, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (c j) (ab v) := fun v => by
    obtain ⟨v, rfl⟩ := hA.2.2.2.1 v
    exact ha v trivial
  have e0 : w (R.π δ) = w (R'.π (t δ)) := by simp only [ha', key]
  linear_combination e0 - congrArg w hu + hw.2.1 u trivial d' trivial - hw.2.1 (R'.π (t δ)) trivial u trivial
end ProPGrothendieck.MetabelianQuotients
