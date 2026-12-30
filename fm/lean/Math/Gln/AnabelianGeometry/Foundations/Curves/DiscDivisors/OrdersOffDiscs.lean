import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.ChineseRemainder
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Coefficients
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (IsPrincipalDivisorOf)

theorem offDiscDivisorExists_isAwayFromConstantTerms (hPA : ModelPatchingStatement) : OffDiscDivisorExists := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b S S' F' _ _ M' τ' X' d k' t u ν hL
  obtain ⟨ht0, v, y, -, -, -, hyu, hyt, hc⟩ := hL
  have : IsAlgClosed Ω := b.ok.1.1
  obtain ⟨-, hu, hdiv, -, -, -, -⟩ := PadicSections.V.CBaseT_base Ω F' M'.ff.1
  choose π hπ using hu
  have hJA : ∀ s, (∀ i, X'.ex s * t i ∈ S'.C.A) → X'.ex s ∈ S'.C.A := fun s hs => by
    have := hs 0; rwa [ht0, mul_one] at this
  have hJoff : ∀ s, (∀ i, X'.ex s * t i ∈ S'.C.A) → ∀ Q, ¬ IsPlaceInDisc X' Q → s ∈ Q.1 := fun s hs => (DeL.expansion_mem_A_iff_regular_off_discs X' s).1 (hJA s hs)
  have hJadd : ∀ s s', (∀ i, X'.ex s * t i ∈ S'.C.A) → (∀ i, X'.ex s' * t i ∈ S'.C.A) → ∀ i, X'.ex (s + s') * t i ∈ S'.C.A :=
    fun s s' h h' i => by rw [map_add, add_mul]; exact S'.C.A.add_mem (h i) (h' i)
  have hJmul : ∀ a s, X'.ex a ∈ S'.C.A → (∀ i, X'.ex s * t i ∈ S'.C.A) → ∀ i, X'.ex (a * s) * t i ∈ S'.C.A :=
    fun a s ha hs i => by rw [map_mul, mul_assoc]; exact S'.C.A.mul_mem ha (hs i)
  have hJsum : ∀ (T : Finset (HPlace Ω F')) (g : HPlace Ω F' → F'), (∀ Q ∈ T, ∀ i, X'.ex (g Q) * t i ∈ S'.C.A) →
      ∀ i, X'.ex (∑ Q ∈ T, g Q) * t i ∈ S'.C.A := by
    intro T g hg
    induction T using Finset.induction_on with
    | empty => intro i; rw [Finset.sum_empty, map_zero, zero_mul]; exact S'.C.A.zero_mem
    | insert a T ha ih =>
      rw [Finset.sum_insert ha]
      exact hJadd _ _ (hg a (Finset.mem_insert_self a T)) (ih fun Q hQ => hg Q (Finset.mem_insert_of_mem hQ))
  have hnt : Nontrivial S'.K := ⟨⟨0, 1, fun h => by
    have := congrFun (congrFun (congrArg S'.C.co h) 0) 0
    rw [map_zero, DeL.laurent_coeff_one₂] at this
    simp at this⟩⟩
  have hy0 : y ≠ 0 := fun h => by rw [h] at hyu; exact not_isUnit_zero hyu
  have hyA : y ∈ S'.C.A := by have := hyt 0; rwa [ht0, mul_one] at this
  obtain ⟨-, ⟨y', hy'A, a₀, ha₀, hya⟩, -⟩ :=
    hPA l Ω κ F' b M' k r' S'.D S'.K τ' S'.C X' k' (fun _ => y) (fun _ j n => (hc j n).2.2.1) hyA hy0
  have hJa₀ : ∀ i, X'.ex a₀ * t i ∈ S'.C.A := fun i => by
    rw [← hya, show y * y' * t i = y' * (y * t i) by ring]; exact S'.C.A.mul_mem hy'A (hyt i)
  obtain ⟨E₀, hE₀⟩ := hdiv a₀ ha₀
  have hbd : ∀ Q, ¬ IsPlaceInDisc X' Q → ∀ s E, IsPrincipalDivisorOf s E → (∀ i, X'.ex s * t i ∈ S'.C.A) → 0 ≤ E Q :=
    fun Q hQ s E hsE hs => (DeL.mem_place_iff_divisor_nonneg Q (hπ Q) hsE.2).1 (hJoff s hs Q hQ)
  have hex : ∀ Q, ¬ IsPlaceInDisc X' Q → ∃ m : ℤ, (∃ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E ∧ (∀ i, X'.ex s * t i ∈ S'.C.A) ∧ E Q = m) ∧
      ∀ o, (∃ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E ∧ (∀ i, X'.ex s * t i ∈ S'.C.A) ∧ E Q = o) → m ≤ o := fun Q hQ =>
    Int.exists_least_of_bdd ⟨0, fun o ⟨s, E, hsE, hs, he⟩ => he ▸ hbd Q hQ s E hsE hs⟩ ⟨E₀ Q, a₀, E₀, ⟨ha₀, hE₀⟩, hJa₀, rfl⟩
  set mQ : HPlace Ω F' → ℤ := fun Q => if h : IsPlaceInDisc X' Q then 0 else Classical.choose (hex Q h) with hmQ
  have hmspec : ∀ Q (hQ : ¬ IsPlaceInDisc X' Q), (∃ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E ∧ (∀ i, X'.ex s * t i ∈ S'.C.A) ∧ E Q = mQ Q) ∧
      ∀ o, (∃ (s : F') (E : HDiv Ω F'), IsPrincipalDivisorOf s E ∧ (∀ i, X'.ex s * t i ∈ S'.C.A) ∧ E Q = o) → mQ Q ≤ o := fun Q hQ => by
    simp only [hmQ, dif_neg hQ]; exact Classical.choose_spec (hex Q hQ)
  have hm0 : ∀ Q, ¬ IsPlaceInDisc X' Q → 0 ≤ mQ Q := fun Q hQ => by
    obtain ⟨s, E, hsE, hs, he⟩ := (hmspec Q hQ).1; rw [← he]; exact hbd Q hQ s E hsE hs
  have hmE₀ : ∀ Q, ¬ IsPlaceInDisc X' Q → mQ Q ≤ E₀ Q := fun Q hQ => (hmspec Q hQ).2 _ ⟨a₀, E₀, ⟨ha₀, hE₀⟩, hJa₀, rfl⟩
  set Δ : HDiv Ω F' := Finsupp.onFinset E₀.support (fun Q => -mQ Q) (fun Q hne => by
    rw [Finsupp.mem_support_iff]
    by_cases hQ : IsPlaceInDisc X' Q
    · simp [hmQ, hQ] at hne
    · have := hm0 Q hQ; have := hmE₀ Q hQ; omega) with hΔdef
  have hΔ : ∀ Q, Δ Q = -mQ Q := fun Q => Finsupp.onFinset_apply
  refine ⟨Δ, ⟨fun Q hQ => ?_, fun Q hQ => ?_⟩, fun s E hsE => ⟨fun hs Q hQ => ?_, fun h => ?_⟩⟩
  · rw [hΔ]; simp [hmQ, hQ]
  · rw [hΔ, neg_neg]; exact ⟨(hmspec Q hQ).1, fun o ho => (hmspec Q hQ).2 o ho⟩
  · rw [hΔ]; have := (hmspec Q hQ).2 (E Q) ⟨s, E, hsE, hs, rfl⟩; linarith
  have hmle : ∀ Q, ¬ IsPlaceInDisc X' Q → mQ Q ≤ E Q := fun Q hQ => by have := h Q hQ; rw [hΔ] at this; linarith
  set T := E₀.support.filter (fun Q => ¬ IsPlaceInDisc X' Q) with hTdef
  have hT : ∀ Q ∈ T, ¬ IsPlaceInDisc X' Q := fun Q hQ => (Finset.mem_filter.1 hQ).2
  have hsQ' : ∀ Q, ¬ IsPlaceInDisc X' Q → ∃ (s' : F') (E' : HDiv Ω F'), IsPrincipalDivisorOf s' E' ∧ (∀ i, X'.ex s' * t i ∈ S'.C.A) ∧ E' Q = mQ Q :=
    fun Q hQ => (hmspec Q hQ).1
  choose! sQ EQ hsQE hsQJ hsQm using hsQ'
  set N : ℕ := (T.sup fun Q => (E₀ Q).toNat) + 1 with hNdef
  have hN : ∀ Q ∈ T, E₀ Q < N := fun Q hQ => by
    have h1 : (E₀ Q).toNat ≤ T.sup fun Q => (E₀ Q).toNat := Finset.le_sup (f := fun Q => (E₀ Q).toNat) hQ
    have h2 := Int.self_le_toNat (E₀ Q)
    rw [hNdef]; push_cast; omega
  have hcrt : ∀ Q ∈ T, ∃ e, X'.ex e ∈ S'.C.A ∧ DeL.MemPlaceIdealPow Q (π Q) N (e - 1) ∧ ∀ Q' ∈ T, Q' ≠ Q → DeL.MemPlaceIdealPow Q' (π Q') N e :=
    fun Q hQ => DeL.chinese_remainder_regular_off_discs X' T hT hQ N π hπ
  choose! eQ heA he1 heo using hcrt
  have hne : ∀ Q : HPlace Ω F', Q.1.valuation (π Q) ≠ 0 := fun Q => ne_of_gt (DeL.isUnif_valuation_pos Q (hπ Q))
  have hsQ0 : ∀ Q, ¬ IsPlaceInDisc X' Q → sQ Q ≠ 0 := fun Q hQ => (hsQE Q hQ).1
  have hq : ∀ Q ∈ T, s / sQ Q ∈ Q.1 := fun Q hQ => by
    rw [← Q.1.valuation_le_one_iff, map_div₀, hsE.2 Q (π Q) (hπ Q), (hsQE Q (hT Q hQ)).2 Q (π Q) (hπ Q), hsQm Q (hT Q hQ),
      ← zpow_sub₀ (hne Q)]
    exact (zpow_le_one_iff_right_of_lt_one₀ (DeL.isUnif_valuation_pos Q (hπ Q)) (hπ Q).1).2 (by linarith [hmle Q (hT Q hQ)])
  have htay : ∀ Q ∈ T, ∃ h', X'.ex h' ∈ S'.C.A ∧ DeL.MemPlaceIdealPow Q (π Q) N (s / sQ Q - h') :=
    fun Q hQ => DeL.exists_taylor_approx_regular_off_discs X' Q (hT Q hQ) (hπ Q) N _ (hq Q hQ)
  choose! hQf hQA hQD using htay
  set σ := ∑ Q ∈ T, eQ Q * hQf Q * sQ Q with hσdef
  have hσJ : ∀ i, X'.ex σ * t i ∈ S'.C.A := hJsum T _ fun Q hQ =>
    hJmul _ _ (by rw [map_mul]; exact S'.C.A.mul_mem (heA Q hQ) (hQA Q hQ)) (hsQJ Q (hT Q hQ))
  have hoffA : ∀ a, X'.ex a ∈ S'.C.A → ∀ Q, ¬ IsPlaceInDisc X' Q → a ∈ Q.1 := fun a ha => (DeL.expansion_mem_A_iff_regular_off_discs X' a).1 ha
  have hsoff : ∀ Q, ¬ IsPlaceInDisc X' Q → s ∈ Q.1 := fun Q hQ =>
    (DeL.mem_place_iff_divisor_nonneg Q (hπ Q) hsE.2).2 (by linarith [hm0 Q hQ, hmle Q hQ])
  have hD : ∀ Q ∈ T, DeL.MemPlaceIdealPow Q (π Q) N (s - σ) := by
    intro Q hQ
    have hQoff := hT Q hQ
    have e1 : s - σ = sQ Q * (s / sQ Q - hQf Q) + (-(eQ Q - 1)) * (hQf Q * sQ Q) -
        ∑ Q' ∈ T.erase Q, eQ Q' * hQf Q' * sQ Q' := by
      have := Finset.add_sum_erase T (fun Q' => eQ Q' * hQf Q' * sQ Q') hQ
      rw [hσdef, ← this, mul_sub, mul_div_cancel₀ _ (hsQ0 Q hQoff)]; ring
    rw [e1]
    refine DeL.memPlaceIdealPow_sub (DeL.memPlaceIdealPow_add ?_ ?_) (DeL.memPlaceIdealPow_sum _ _ fun Q' hQ' => ?_)
    · have h1 : DeL.MemPlaceIdealPow Q (π Q) (mQ Q) (sQ Q) :=
        (DeL.memPlaceIdealPow_iff_le_divisor (hπ Q) (hsQE Q hQoff).2 _).2 (le_of_eq (hsQm Q hQoff).symm)
      exact DeL.memPlaceIdealPow_mono (hπ Q) (by linarith [hm0 Q hQoff]) (DeL.memPlaceIdealPow_mul (hπ Q) h1 (hQD Q hQ))
    · have h2 : DeL.MemPlaceIdealPow Q (π Q) 0 (hQf Q * sQ Q) := (DeL.memPlaceIdealPow_zero_iff _ _ _).2
        (Q.1.mul_mem _ _ (hoffA _ (hQA Q hQ) Q hQoff) (hJoff _ (hsQJ Q hQoff) Q hQoff))
      have := DeL.memPlaceIdealPow_mul (hπ Q) (DeL.memPlaceIdealPow_neg (he1 Q hQ)) h2
      rwa [add_zero] at this
    · obtain ⟨hne', hQ'T⟩ := Finset.mem_erase.1 hQ'
      have h3 := heo Q' hQ'T Q hQ (Ne.symm hne')
      have h4 : DeL.MemPlaceIdealPow Q (π Q) 0 (hQf Q' * sQ Q') := (DeL.memPlaceIdealPow_zero_iff _ _ _).2
        (Q.1.mul_mem _ _ (hoffA _ (hQA Q' hQ'T) Q hQoff) (hJoff _ (hsQJ Q' (hT Q' hQ'T)) Q hQoff))
      have := DeL.memPlaceIdealPow_mul (hπ Q) h3 h4
      rwa [add_zero, ← mul_assoc] at this
  set β := (s - σ) / a₀ with hβdef
  have hab : a₀ * β = s - σ := mul_div_cancel₀ _ ha₀
  have hβ : X'.ex β ∈ S'.C.A := by
    rw [DeL.expansion_mem_A_iff_regular_off_discs]
    intro Q hQ
    rw [← DeL.memPlaceIdealPow_zero_iff Q (π Q)]
    by_cases hQT : Q ∈ T
    · have := DeL.memPlaceIdealPow_sub_of_mul (hπ Q) (hE₀ Q (π Q) (hπ Q)) (by rw [hab]; exact hD Q hQT)
      exact DeL.memPlaceIdealPow_mono (hπ Q) (by linarith [hN Q hQT]) this
    · have hE0 : E₀ Q = 0 := by
        by_contra hne0
        exact hQT (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne0, hQ⟩)
      have h0 : DeL.MemPlaceIdealPow Q (π Q) 0 (a₀ * β) := by
        rw [hab, DeL.memPlaceIdealPow_zero_iff]; exact Q.1.sub_mem (hsoff Q hQ) (hJoff σ hσJ Q hQ)
      have := DeL.memPlaceIdealPow_sub_of_mul (hπ Q) (e := 0) (by rw [hE₀ Q (π Q) (hπ Q), hE0]) h0
      rwa [sub_zero] at this
  have hs : s = σ + β * a₀ := by rw [mul_comm, hab]; ring
  rw [hs]
  exact hJadd _ _ hσJ (hJmul _ _ hβ hJa₀)
end PadicSections.G.LocalCurveModels.Q
