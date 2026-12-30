import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Additivity

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.G.ThetaVarieties PadicSections.G.RigidityPeriodicFunction PadicSections.G.RigidityConclusion

theorem equivariantPointedMapAdditive_of (hPs : ThetaFunctionFourthStatement) (hSp0 : RingHomExtendsToSpecialization) : EquivariantPointedMapAdditive := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' u hu hu0 x y
  have hur : ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X') :=
    fun X X' hX s hs => (hu X X' hX).2 s hs
  have hΛ : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T'.Λ, T'.red s y ∈ T'.Λ :=
    fun s hs => (hT'.o8 s hs).1
  obtain ⟨m, hm, hpm, hn⟩ : ∃ m : ℕ, m ∈ ({2, 3} : Finset ℕ) ∧ ¬ p ∣ m ∧ 2 ≤ m ^ 2 := by
    by_cases h2 : p = 2
    · subst h2; exact ⟨3, by simp, by norm_num, by norm_num⟩
    · refine ⟨2, by simp, fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd), by norm_num⟩
  obtain ⟨N, ψ, hψ, hnz, hsep⟩ := hPs p K k Ω hp hU h' T' hT' m hm hpm
  obtain ⟨j₀, hj0⟩ := hnz 0
  obtain ⟨X₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨Y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨L₀, hL₀, hXL₀⟩ := hT.o5h X₀
  obtain ⟨Y, hY⟩ := hT.o6c L₀ hL₀
  have h4 := step4 hSp0 hp hU hT hT' hn ψ hψ hsep j₀ hj0 u hur hu0 L₀ hL₀ Y hY X₀
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (u (cl T (X₀ + Y)) - u (cl T X₀) - u (cl T Y))
  have hDΛ : D ∈ T'.Λ := (QuotientAddGroup.eq_zero_iff _).1 (hD.trans h4)
  obtain ⟨s, hsL, hsY, -⟩ := (hT.o6d L₀ hL₀ Y hY).2 Y₀
  have hk : k0 K k Ω ≤ L₀ := PadicSections.G.ThetaMultiplierRationality.k0_le hU L₀ hL₀
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hr := del_red u hur hΛ X₀ Y D hD.symm s hs
  rw [(hT.o6a L₀ hL₀ X₀ hXL₀).2 s hsL] at hr
  have e1 : cl T (X₀ + T.red s Y) = cl T (X₀ + Y₀) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hsY
  have e2 : cl T (T.red s Y) = cl T Y₀ := QuotientAddGroup.eq_iff_sub_mem.2 hsY
  have hz : cl T' (T'.red s D) = 0 := (QuotientAddGroup.eq_zero_iff _).2 (hΛ s hs _ hDΛ)
  rw [e1, e2, hz, sub_sub, sub_eq_zero] at hr
  exact hr

end PadicSections.G.ZarhinThetaJacobians
