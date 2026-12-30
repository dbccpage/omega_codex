import Gln.ArtinConjecture.GaloisFields.LFunctions.HorizontalSegments.Configuration
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.HorizontalEndsEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims
open ArtinGaloisProofs.ContourWeightMass (Gd IsZeroInRegion ee qq)

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}
variable {M : Set B.Form} {Φ : List (Ptc B) → ℂ} {b : ℝ} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)}
  {mt : Fin m → Option (Fin m)} {q : Fr mt}

lemma norm_horizontal_integrand_le {Q : ℝ} (g : Gd W c i Q) {β' : B.Form} {z : ℂ} (P : MovedFormPartner W c i Q (π q.1) β' z) (hβ' : β' ∉ M)
    (hD : Dat W c i M Φ b π S q) (t : OtherUnmatchedIndex q → ℝ) (ht : t ∈ Box' W c i π q) (s : ℂ)
    (hs1 : W.ι i ≤ s.re) (hs2 : s.re ≤ W.ι i + dl W i) (hs3 : |s.im| ≤ 3 * W.H c i)
    {Co Cw : ℝ} (hCo : 1 ≤ Co) (hCw : 1 ≤ Cw)
    (hO : ∀ a b : Fr mt, a < b → a ≠ q → b ≠ q →
      ‖pfG W 0 (kindOf W c i π mt a, xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)
        (kindOf W c i π mt b, xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) b)‖ ≤ Co)
    (hW : ∀ a : Fr mt, a ≠ q → ‖wt W c i (kindOf W c i π mt a, xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)‖ ≤ Cw) :
    ‖gs W c i (fun l => Φ (l.flatMap kindPointMembers)) π S q t s‖ ≤
      b * ‖wt W c i (.inl (π q.1), s)‖ * Cw ^ Fintype.card (Fr mt) *
        (Co ^ (Fintype.card (Fr mt) * Fintype.card (Fr mt)) *
          ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)) := by
  have hD' := hD
  obtain ⟨hM, hΦ, hpool, hR, hP, hqS, hq⟩ := hD'
  set y := Function.update (xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t)) q s with hy
  have yo : ∀ a, a ≠ q → y a = xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a := fun a h => Function.update_of_ne h _ _
  have yq : y q = s := by simp [y]
  have kq := kind_q hM hP q hq
  have Q0 := g.Q0
  have hFa : ∀ a, 0 ≤ MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) := by
    intro a; unfold MovedPairFactorBound; split_ifs <;> positivity
  have hpq : ∀ a, a ≠ q →
      ‖pfG W 0 (kindOf W c i π mt a, y a) (.inl (π q.1), s)‖ ≤
          MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) ∧
      ‖pfG W 0 (.inl (π q.1), s) (kindOf W c i π mt a, y a)‖ ≤
          MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) := by
    intro a h
    have hk : (∃ ρ, kindOf W c i π mt a = .inl ρ) ∨
        ∃ p p' w, kindOf W c i π mt a = .inr (p, p', w) ∧ p' ∈ M := by
      rcases kind_cases hM hP a with e | ⟨p', w, e, -, hp', -⟩
      · exact Or.inl ⟨_, e⟩
      · exact Or.inr ⟨_, _, _, e, hp'⟩
    have hm := other_members_mem_pool_and_strip g hD t ht s a h
    have hm' : ∀ u ∈ kindPointMembers (kindOf W c i π mt a, y a), W.Pool c i u.1 ∧ W.ι i ≤ u.2.re ∧
        u.2.re ≤ W.ι i + dl W i + ee W i ∧ |u.2.im| ≤ 3 * W.H c i := by
      intro u hu
      obtain ⟨a1, a2, a3, a4⟩ := hm u hu
      exact ⟨a1, a2, by linarith [g.e0], a4⟩
    have := pair_q g P hβ' hk hm' hs1 hs2 hs3
    simpa only [yo a h] using this
  have X : ‖∏ a, ∏ b, (if a < b then pfG W 0 (kindOf W c i π mt a, y a) (kindOf W c i π mt b, y b) else 1)‖ ≤
      Co ^ (Fintype.card (Fr mt) * Fintype.card (Fr mt)) *
        ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) := by
    refine prod_pairs q _ _ Co hCo hFa ?_ ?_ ?_
    · intro a b hab ha hb
      rw [yo a ha, yo b hb]; exact hO a b hab ha hb
    · intro b hb
      have := (hpq b (ne_of_gt hb)).2
      rwa [kq, yq]
    · intro a ha
      have := (hpq a (ne_of_lt ha)).1
      rwa [kq, yq]
  have Y : ‖∏ a, wt W c i (kindOf W c i π mt a, y a)‖ ≤
      ‖wt W c i (.inl (π q.1), s)‖ * Cw ^ Fintype.card (Fr mt) := by
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), kq, yq]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ a ∈ Finset.univ.erase q, ‖wt W c i (kindOf W c i π mt a, y a)‖ ≤ ∏ _a ∈ Finset.univ.erase q, Cw :=
          Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a ha => by
            rw [yo a (Finset.ne_of_mem_erase ha)]; exact hW a (Finset.ne_of_mem_erase ha)
      _ = Cw ^ (Finset.univ.erase q).card := Finset.prod_const _
      _ ≤ Cw ^ Fintype.card (Fr mt) := by
          exact pow_le_pow_right₀ hCw (by rw [Finset.card_erase_of_mem (Finset.mem_univ q)]; simp)
  have Z : ‖Φ (((Finset.univ.sort).map fun a => (kindOf W c i π mt a, y a)).flatMap kindPointMembers)‖ ≤ b := by
    obtain ⟨st, rk⟩ := configuration_mem_strip_and_rank_le g hD t ht s hs1 hs2
    exact hΦ.2.1 _ st rk
  have hb : 0 ≤ b := (norm_nonneg _).trans Z
  have hX0 : 0 ≤ Co ^ (Fintype.card (Fr mt) * Fintype.card (Fr mt)) *
      ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a) :=
    mul_nonneg (by positivity) (Finset.prod_nonneg fun a _ => hFa a)
  have hY0 : 0 ≤ ‖wt W c i (.inl (π q.1), s)‖ * Cw ^ Fintype.card (Fr mt) := by positivity
  unfold gs MatchingStateIntegrand
  rw [norm_mul, norm_mul]
  calc _ ≤ (Co ^ (Fintype.card (Fr mt) * Fintype.card (Fr mt)) *
        ∏ a ∈ Finset.univ.erase q, MovedPairFactorBound Q β' z (kindOf W c i π mt a) (s - xs W i S mt (ArtinGalois.ContourResidueClaims.ext q t) a)) *
        (‖wt W c i (.inl (π q.1), s)‖ * Cw ^ Fintype.card (Fr mt)) * b :=
        mul_le_mul (mul_le_mul X Y (norm_nonneg _) hX0) Z (norm_nonneg _) (mul_nonneg hX0 hY0)
    _ = _ := by ring

end ArtinGaloisProofs.HorizontalEndsEstimate
