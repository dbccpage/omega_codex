import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.MovingLemmaInduction
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DegreeZeroClasses.FamilyStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.SimultaneousMoving
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.MovingLemma
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

theorem SaOMove_deg_nonneg {k F : Type} [Field k] [Field F] [Algebra k F]
    (hd1 : ∀ V : HPlace k F, V.deg = 1) (Q : HDiv k F) (hQ : 0 ≤ Q) : 0 ≤ Q.deg := by
  have e : Q.deg = ∑ x ∈ Q.support, Q x := by
    unfold HDiv.deg Finsupp.sum
    simp [hd1]
  rw [e]
  exact Finset.sum_nonneg fun x _ => by simpa using Finsupp.le_def.1 hQ x

theorem SaOMove_step (hOp : GoodDivisorSetOpen) {p l n : ℕ} {k F : Type} [Field k] [IsAlgClosed k] [CharP k p]
    [Field F] [Algebra k F] (hp : p.Prime) (hp2 : p ≠ 2) (hl : l.Prime) (hlp : l ≠ p)
    (hn : ∃ a : ℕ, n = l ^ a) (hpn : p < n) (hFb : PadicSections.G.PicHyp k F) (hFF : IsFunField k F)
    (B : HDiv k F) (hB : IsReducedEffectiveDivisor B) (hg : ∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg)
    (i : ℕ) (hi0 : 0 < i) (hin : i < n) (hil : ¬ l ∣ i) (X : HDiv k F) (hX0 : X.deg = 0)
    (hX : HasInjectiveFrobeniusMember p n B i X) (q : HPlace k F) (hq : B q = 0) :
    {P | ¬ HasInjectiveFrobeniusMember p n B i (X + Finsupp.single P 1 - Finsupp.single q 1)}.Finite := by
  obtain ⟨-, hunif, -, -, -, -, -⟩ := CBaseT_base k F hFF
  obtain ⟨t, ht⟩ := hunif q
  obtain ⟨h, E, h0, hE, hS⟩ := PadicSections.K.moving_lemma_curve k F hFF (X - Finsupp.single q 1) {q}
  have hEP : E ∈ Prin k F := ⟨h, h0, hE⟩
  have hD₀q : (X - Finsupp.single q 1 + E : HDiv k F) q = 0 := hS q (Finset.mem_singleton_self q)
  have hJ : ∀ P : HPlace k F, MovingPointsDivisor (N := 1) (fun _ (P : HPlace k F) => P) (fun _ => 1) P =
      Finsupp.single P 1 := by
    intro P; simp [MovingPointsDivisor]
  have hadm : IsAdmissibleMovingPlace (N := 1) (fun _ (P : HPlace k F) => P) B t q :=
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => hq, fun _ => ⟨0, by simpa using ht⟩⟩
  have hdeg : (X - Finsupp.single q 1 + E + MovingPointsDivisor (N := 1) (fun _ (P : HPlace k F) => P)
      (fun _ => 1) q).deg = 0 := by
    rw [hJ]
    have e : X - Finsupp.single q 1 + E + Finsupp.single q 1 = X + E := by abel
    rw [e, OMoveA_deg_add, hX0, PadicSections.K.deg_principal_eq_zero k F hFF E hEP]; simp
  have hGG : HasInjectiveFrobeniusMember p n B i (X - Finsupp.single q 1 + E + MovingPointsDivisor (N := 1)
      (fun _ (P : HPlace k F) => P) (fun _ => 1) q) := by
    rw [hJ]
    refine hasInjectiveFrobeniusMember_of_sub_mem_prin B X _ i hX ?_
    have e : X - Finsupp.single q 1 + E + Finsupp.single q 1 - X = E := by abel
    rw [e]; exact hEP
  have hOp' := hOp p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg F hFF 1
    (fun _ => AlgHom.id k F) (fun _ P => P) (fun _ P => by ext; simp) t
    (X - Finsupp.single q 1 + E) q i hi0 hin hil (dd_ne_of_isUnif hFF ht) hadm
    (fun _ => hD₀q) hdeg hGG
  refine hOp'.subset ?_
  intro P hP
  simp only [Set.mem_ofPred_eq] at hP ⊢
  intro hc
  apply hP
  rw [hJ] at hc
  refine hasInjectiveFrobeniusMember_of_sub_mem_prin B _ _ i hc ?_
  have e : X + Finsupp.single P 1 - Finsupp.single q 1 -
      (X - Finsupp.single q 1 + E + Finsupp.single P 1) = -E := by abel
  rw [e]; exact neg_mem hEP

theorem goodDivisorSetsMeet_of (hOp : GoodDivisorSetOpen) : GoodDivisorSetsMeet := by
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF B hB hg hi
  classical
  obtain ⟨-, -, -, -, hinf, hd1, -⟩ := CBaseT_base k F hFF
  have hI : ∀ i, i ∈ (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i) ↔
      0 < i ∧ i < n ∧ ¬ l ∣ i := by
    intro i; simp only [Finset.mem_filter, Finset.mem_range]; tauto
  have hD : ∀ i, ∃ D : HDiv k F, i ∈ (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i) →
      D.deg = 0 ∧ HasInjectiveFrobeniusMember p n B i D := by
    intro i
    by_cases h : i ∈ (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i)
    · obtain ⟨h1, h2, h3⟩ := (hI i).1 h
      obtain ⟨D, hD1, hD2⟩ := hi i h1 h2 h3
      exact ⟨D, fun _ => ⟨hD1, hD2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Dd hDd using hD
  have hM : ∀ i, ∃ E : HDiv k F, E ∈ Prin k F ∧ ∀ V ∈ B.support, (Dd i + E) V = 0 := by
    intro i
    obtain ⟨h, E, h0, hE, hS⟩ := PadicSections.K.moving_lemma_curve k F hFF (Dd i) B.support
    exact ⟨E, ⟨h, h0, hE⟩, hS⟩
  choose Ee hEe using hM
  have hdE : ∀ i, (Ee i).deg = 0 := fun i => PadicSections.K.deg_principal_eq_zero k F hFF _ (hEe i).1
  set I := (Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i) with hIdef
  set T : HDiv k F := ∑ j ∈ I, ((-(Dd j + Ee j)) ⊔ 0) with hT
  have hTV : ∀ V, T V = ∑ j ∈ I, max (-((Dd j + Ee j) V)) 0 := by
    intro V; rw [hT, Finsupp.finsetSum_apply]; rfl
  have hT0 : 0 ≤ T := by
    rw [Finsupp.le_def]; intro V
    rw [hTV]; simpa using Finset.sum_nonneg fun j _ => le_max_right (-((Dd j + Ee j) V)) 0
  have hTd := SaOMove_deg_nonneg hd1 T hT0
  have hadmI : ∀ i ∈ I, ∀ X : HDiv k F, X.deg = 0 → HasInjectiveFrobeniusMember p n B i X → ∀ q : HPlace k F,
      B q = 0 → {P | ¬ HasInjectiveFrobeniusMember p n B i (X + Finsupp.single P 1 - Finsupp.single q 1)}.Finite := by
    intro i hi' X hX0 hX q hq
    obtain ⟨h1, h2, h3⟩ := (hI i).1 hi'
    exact SaOMove_step hOp hp hp2 hl hlp hn hpn hFb hFF B hB hg i h1 h2 h3 X hX0 hX q hq
  have := hinf
  obtain ⟨Ps, hPs, hall⟩ := OMoveB_ind I (fun i X => HasInjectiveFrobeniusMember p n B i X) (fun V => B V = 0) hd1
    hadmI T.deg.toNat Dd (fun i => Dd i + Ee i + T) (by
      intro i hi'
      obtain ⟨hd0, hgg⟩ := hDd i hi'
      refine ⟨?_, ?_, ?_, hd0, hgg⟩
      · rw [Finsupp.le_def]; intro V
        have hle : max (-((Dd i + Ee i) V)) 0 ≤ T V := by
          rw [hTV]
          exact Finset.single_le_sum (f := fun j => max (-((Dd j + Ee j) V)) 0)
            (fun j _ => le_max_right _ _) hi'
        have := le_max_left (-((Dd i + Ee i) V)) 0
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hle this ⊢
        linarith
      · rw [OMoveA_deg_add, OMoveA_deg_add, hd0, hdE, Int.toNat_of_nonneg hTd]; ring
      · intro V hV
        by_contra hBV
        apply hV
        have hs : V ∈ B.support := Finsupp.mem_support_iff.2 hBV
        have h0 : ∀ j, (Dd j + Ee j) V = 0 := fun j => (hEe j).2 V hs
        have hTz : T V = 0 := by rw [hTV]; simp [h0]
        simp only [Finsupp.coe_add, Pi.add_apply] at h0 hTz ⊢
        rw [h0 i, hTz]; simp)
  refine ⟨Ps - T, ?_, fun i h1 h2 h3 => ?_⟩
  · rw [OMoveA_deg_sub, hPs, Int.toNat_of_nonneg hTd]; ring
  · have hi' : i ∈ I := (hI i).2 ⟨h1, h2, h3⟩
    refine hasInjectiveFrobeniusMember_of_sub_mem_prin B _ _ i (hall i hi') ?_
    have e : Ps - T - (Dd i + Ps - (Dd i + Ee i + T)) = Ee i := by abel
    rw [e]; exact (hEe i).1

end G
end PadicSections
end
