import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.PointCounts

noncomputable section

namespace PadicSections
namespace G

def ValuationSubringsConjugate : Prop :=
  ∀ (K : Type) [Field K] (E : IntermediateField K (HE.Cl K)) (s s' : ValuationSubring (HE.Cl K)),
    s.comap E.val.toRingHom = s'.comap E.val.toRingHom →
    ∃ g : HE.GK K, (∀ x ∈ E, g x = x) ∧ HE.act g s = s'

def InertiaFixesConstants₂ : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g : HE.GK K)
    (s : ValuationSubring (HE.Cl K)), HE.InertAt g s → ∀ c ∈ HE.kSet (K := K) p, g c = c

def DegreeLeCardPoints : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L₁ : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p)))),
    HE.kz p ≤ L₁ → 0 < (HE.kz p).relfinrank L₁ → (∀ x ∈ L₁, IsSeparable (RatFunc (ZMod p)) x) →
    ∀ w : ValuationSubring (HE.kz (F := ZMod p) p), w ≠ ⊤ →
    (∀ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w →
      ∀ g, HE.InertAt g W → ∀ x ∈ L₁, g x = x) →
    (HE.kz p).relfinrank L₁ ≤ {U : ValuationSubring L₁ | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap L₁.val.toRingHom = U ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w}.ncard

private lemma comap_val_eq_of_comap_val_eq {K : Type} [Field K] {A B : IntermediateField K (HE.Cl K)}
    (h : A ≤ B) {W1 W2 : ValuationSubring (HE.Cl K)}
    (e : W1.comap B.val.toRingHom = W2.comap B.val.toRingHom) :
    W1.comap A.val.toRingHom = W2.comap A.val.toRingHom := by
  ext x
  have := congrArg (fun V => (⟨x.1, h x.2⟩ : B) ∈ V) e
  simpa using this

private lemma act_comap_val_eq_of_fixed {K : Type} [Field K] {B : IntermediateField K (HE.Cl K)}
    (g : HE.GK K) (hg : ∀ x ∈ B, g x = x) (W : ValuationSubring (HE.Cl K)) :
    (HE.act g W).comap B.val.toRingHom = W.comap B.val.toRingHom := by
  ext x
  have hx : g.symm x.1 = x.1 := by
    rw [AlgEquiv.symm_apply_eq]; exact (hg x.1 x.2).symm
  simp [HE.act, hx]

private lemma comap_val_ne_top_of_le {K : Type} [Field K] {A B : IntermediateField K (HE.Cl K)}
    (h : A ≤ B) (W : ValuationSubring (HE.Cl K)) (hw : W.comap A.val.toRingHom ≠ ⊤) :
    W.comap B.val.toRingHom ≠ ⊤ := by
  intro hB
  apply hw
  ext x
  have : (⟨x.1, h x.2⟩ : B) ∈ W.comap B.val.toRingHom := by rw [hB]; trivial
  simpa using this


theorem unramifiedDegreeLeFiberCard_of_degreeLeCardPoints (hC : ValuationSubringsConjugate) (hN : DegreeLeCardPoints) (hK : InertiaFixesConstants₂) :
    UnramifiedDegreeLeFiberCardAddOne := by
  intro hL3 hL4 hL1b hL1c hCh hNP hHH p l _ hl hpl F K' _ _ _ _ _ hK' th a hIn L₁ hFix w hw hun
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap F K').injective p
  have hle : HE.kz (F := ZMod p) p ≤ L₁ := hFix.1
  have hcount := hN p L₁ hle hFix.2.1 hFix.2.2.1 w hw hun
  have hfin : (InertialPairPointsOver p th w).Finite := hL4 hNP hHH p l hl hpl F K' hK' th a hIn w
  have hsub := hL3 hCh p l hl hpl F K' hK' th a hIn L₁ hFix
  set P := {U : ValuationSubring L₁ | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
      W.comap L₁.val.toRingHom = U ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w} with hP
  set Mi := {V : ValuationSubring L₁ | V ≠ ⊤ ∧ ¬ ∃ (s : ValuationSubring (HE.Cl K'))
      (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), IsInertialPair p th l s W ∧
        W.comap L₁.val.toRingHom = V} with hMi
  have hPfin : P.Finite := by
    by_contra hinf
    have h0 : P.ncard = 0 := Set.Infinite.ncard hinf
    have := hFix.2.1
    omega
  have key : ∀ U ∈ P \ Mi, ∃ (s : ValuationSubring (HE.Cl K'))
      (W : ValuationSubring (HE.Cl (RatFunc (ZMod p)))), IsInertialPair p th l s W ∧
        W.comap L₁.val.toRingHom = U := by
    rintro U ⟨⟨W, hWU, hWw⟩, hUM⟩
    by_contra hno
    apply hUM
    refine ⟨?_, hno⟩
    rw [← hWU]
    exact comap_val_ne_top_of_le hle W (by rw [hWw]; exact hw)
  choose! S Wp hS using key
  have hmaps : ∀ U ∈ P \ Mi, (S U).comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom ∈ InertialPairPointsOver p th w := by
    intro U hU
    obtain ⟨hit, hc⟩ := hS U hU
    obtain ⟨W, hWU, hWw⟩ := hU.1
    refine ⟨l, S U, Wp U, hl, fun h => hpl h.symm, hit, rfl, ?_⟩
    rw [← hWw]
    exact comap_val_eq_of_comap_val_eq hle (hc.trans hWU.symm)
  have hinj : Set.InjOn (fun U => (S U).comap (ConstantFieldCompositum₂ p (K' := K')).val.toRingHom) (P \ Mi) := by
    intro U1 h1 U2 h2 heq
    obtain ⟨hit1, hc1⟩ := hS U1 h1
    obtain ⟨hit2, hc2⟩ := hS U2 h2
    obtain ⟨g, hg, hgs⟩ := hC K' (ConstantFieldCompositum₂ p (K' := K')) (S U1) (S U2) heq
    have hit1' := hL1c p K' th l (S U1) (Wp U1) hit1 g
    rw [hgs] at hit1'
    obtain ⟨g', hg', hW2⟩ := hL1b p l hl hpl F K' hK' th a hIn l l (S U2) _ (Wp U2) hl hl
      (fun h => hpl h.symm) (fun h => hpl h.symm) hit1' hit2
    have hgc : ∀ c ∈ HE.kSet (K := K') p, g c = c := fun c hc =>
      hg c (IntermediateField.subset_adjoin _ _ hc)
    have hg'c : ∀ c ∈ HE.kSet (K := K') p, g' c = c := hK p K' g' (S U2) hg'
    rw [← hc1, ← hc2, hW2, act_comap_val_eq_of_fixed (th g') (hFix.2.2.2 g' hg'c),
      act_comap_val_eq_of_fixed (th g) (hFix.2.2.2 g hgc)]
  have h1 : (P ∩ Mi).ncard ≤ 1 :=
    (Set.ncard_le_one_iff (hPfin.inter_of_left _)).2 (fun ha hb => hsub ha.2 hb.2)
  have h2 : (P \ Mi).ncard ≤ (InertialPairPointsOver p th w).ncard :=
    Set.ncard_le_ncard_of_injOn _ hmaps hinj hfin
  have h3 := Set.ncard_inter_add_ncard_sdiff_eq_ncard P Mi hPfin
  omega

end G
end PadicSections
