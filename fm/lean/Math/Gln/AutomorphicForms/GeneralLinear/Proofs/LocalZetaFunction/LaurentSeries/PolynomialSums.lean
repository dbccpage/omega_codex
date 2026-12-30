import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.SphericalHeckeOperators

open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaDoubleCosetSums
open GeneralLinearForms.LocalZetaFunction

theorem sum_single_sum_ite {H ι : Type} (P : H → Prop) (s : Finset ι) (g : ι → H) (c : ℂ) :
    (∑ i ∈ s, Finsupp.single (g i) c).sum (fun x c => if P x then c else 0) = ∑ i ∈ s, if P (g i) then c else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' (by intro x; simp) (by intro x c c'; split_ifs <;> simp), ih, Finsupp.sum_single_index (by simp)]

theorem main : DoubleCosetWeightSums := by
  intro H _ K t τ hmul hbij hK ht hfin
  have τ1 : τ 1 = 1 := by
    have := hmul 1 1
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have τinv : ∀ x, τ x⁻¹ = (τ x)⁻¹ := fun x => by
    have := hmul x x⁻¹
    rw [mul_inv_cancel, τ1] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  have hex : ∀ o : H ⧸ K, ∃ κ : H, o ∈ MulAction.orbit K (t : H ⧸ K) → κ ∈ K ∧ ((κ * t : H) : H ⧸ K) = o := fun o => by
    by_cases h : o ∈ MulAction.orbit K (t : H ⧸ K)
    · obtain ⟨κ, hκ⟩ := h
      exact ⟨κ.1, fun _ => ⟨κ.2, hκ⟩⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose kk hkk using hex
  set O := hfin.toFinset with hO
  have memO : ∀ o, o ∈ O ↔ o ∈ MulAction.orbit K (t : H ⧸ K) := fun o => hfin.mem_toFinset
  have orb : ∀ κ ∈ K, ((κ * t : H) : H ⧸ K) ∈ O := fun κ hκ => (memO _).2 ⟨⟨κ, hκ⟩, rfl⟩
  have hN' : (O.card : ℂ) ≠ 0 := by
    have : 0 < O.card := Finset.card_pos.2 ⟨_, by have := orb 1 K.one_mem; rwa [one_mul] at this⟩
    exact_mod_cast this.ne'
  refine ⟨∑ p ∈ O ×ˢ O, Finsupp.single (kk p.1 * t * τ (kk p.2)) ((O.card : ℂ)⁻¹), fun x hx => ?_, fun κ hκ κ' hκ' => ⟨?_, ?_⟩⟩
  · have h1 := Finsupp.support_finset_sum hx
    obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.1 h1
    have h2 := Finsupp.support_single_subset hxp
    rw [Finset.mem_singleton] at h2
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 hp
    exact ⟨kk p.1, (hkk p.1 ((memO _).1 p1)).1, τ (kk p.2), (hK _).1 (hkk p.2 ((memO _).1 p2)).1, h2⟩
  · rw [sum_single_sum_ite]
    have cond : ∀ p ∈ O ×ˢ O, ((κ * t * κ')⁻¹ * (kk p.1 * t * τ (kk p.2)) ∈ K ↔ ((κ * t : H) : H ⧸ K) = p.1) := fun p hp => by
      obtain ⟨p1, p2⟩ := Finset.mem_product.1 hp
      rw [← QuotientGroup.eq, QuotientGroup.mk_mul_of_mem _ hκ', QuotientGroup.mk_mul_of_mem _ ((hK _).1 (hkk p.2 ((memO _).1 p2)).1), (hkk p.1 ((memO _).1 p1)).2]
    rw [Finset.sum_congr rfl fun p hp => by rw [if_congr (cond p hp) rfl rfl], Finset.sum_product]
    rw [Finset.sum_eq_single ((κ * t : H) : H ⧸ K) (fun o _ ho => by simp [Ne.symm ho]) (fun h => absurd (orb κ hκ) h)]
    simp only [if_true, Finset.sum_const, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hN']
  · rw [sum_single_sum_ite]
    obtain ⟨a, rfl⟩ := hbij.2 κ
    obtain ⟨b, rfl⟩ := hbij.2 κ'
    have ha : a ∈ K := (hK a).2 hκ
    have hb : b ∈ K := (hK b).2 hκ'
    have ey : τ a * t * τ b = τ (b * t * a) := by rw [hmul, hmul, ht, mul_assoc]
    have cond : ∀ p ∈ O ×ˢ O, (kk p.1 * t * τ (kk p.2) * (τ a * t * τ b)⁻¹ ∈ K ↔ ((b * t : H) : H ⧸ K) = p.2) := fun p hp => by
      obtain ⟨p1, p2⟩ := Finset.mem_product.1 hp
      have e1 : kk p.1 * t * τ (kk p.2) * (τ a * t * τ b)⁻¹ = kk p.1 * τ ((b * t * a)⁻¹ * (kk p.2 * t)) := by
        have e2 : τ ((b * t * a)⁻¹ * (kk p.2 * t)) = t * τ (kk p.2) * (τ a * t * τ b)⁻¹ := by
          rw [hmul ((b * t * a)⁻¹), hmul (kk p.2) t, ht, τinv, ← ey]
        rw [e2]; group
      rw [e1, K.mul_mem_cancel_left (hkk p.1 ((memO _).1 p1)).1, ← hK, ← QuotientGroup.eq, QuotientGroup.mk_mul_of_mem _ ha, (hkk p.2 ((memO _).1 p2)).2]
    rw [Finset.sum_congr rfl fun p hp => by rw [if_congr (cond p hp) rfl rfl], Finset.sum_product]
    simp only [Finset.sum_ite_eq, orb b hb, if_true, Finset.sum_const, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hN']

end GeneralLinearForms.Proofs₂.LocalZetaDoubleCosetSums
