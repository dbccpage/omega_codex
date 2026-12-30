import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Rigidity.Nonvanishing

noncomputable section

open Classical

namespace PadicSections.G.RigidityConclusion

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.RigidityPeriodicFunction

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem core (hSp0 : RingHomExtendsToSpecialization) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {n N : ℕ} (hn : 2 ≤ n) (ψ : Fin N → T'.M → Ω)
    (hψ : ∀ j, ψ j ∈ T'.Sec (k0 K k Ω) n 0)
    (hsep : ∀ (X Y : T'.M) (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T'.Λ)
    (j₀ : Fin N) (hj0 : ψ j₀ 0 ≠ 0) (u : ThetaQuotientGroup T → ThetaQuotientGroup T')
    (hu : ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X'))
    (hu0 : u 0 = 0)
    (L₀ L : IntermediateField K Ω) (hL₀ : IsAlgClosedFiniteTrdeg L₀) (hL : IsAlgClosedFiniteTrdeg L) (Y : T.M) (hY : T.Gen h L₀ Y)
    (hYL : T.IsFixedOverSubfield L Y) (X : T.M) (hX : T.Gen h L X) (D : T'.M)
    (hD : u (cl T (X + Y)) - u (cl T X) - u (cl T Y) = cl T' D) : D ∈ T'.Λ := by
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  have hΛ : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T'.Λ, T'.red s y ∈ T'.Λ :=
    fun s hs => (hT'.o8 s hs).1
  have hj0D : ψ j₀ D ≠ 0 := section_ne_zero_at_additivity_defect hp hU hT hT' hn ψ hψ j₀ hj0 u hu hu0 L₀ hL₀ Y hY X D hD
  have hredY : ∀ s : Sp Ω, s.IsSpecializationOver L → T.red s Y = Y := fun s hs => (hT.o6a L hL Y hYL).2 s hs
  have hrat : ∀ i, ψ i D / ψ j₀ D ∈ L := by
    intro i
    by_contra hni
    have hi0 : ψ i D ≠ 0 := by
      intro h0; apply hni; rw [h0, zero_div]; exact L.zero_mem
    have ht : ψ j₀ D / ψ i D ∉ L := by
      intro ht; apply hni
      have := L.inv_mem ht
      rwa [inv_div] at this
    obtain ⟨s, hsL, hst⟩ := PadicSections.G.RigiditySpecializations.pole hSp0 L hL _ ht
    have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
    obtain ⟨d, d', hd, hd', hTo⟩ := gTo hp hU T' hT' hn ψ hψ D s hs
    have h1 := PadicSections.G.RigiditySpecializations.To_mul hst (hTo i)
    have e : ψ j₀ D / ψ i D * (ψ i D / d) = ψ j₀ D / d := by field_simp
    rw [e, zero_mul] at h1
    have h2 := PadicSections.G.RigiditySpecializations.To_unique (hTo j₀) h1
    have h3 : ψ j₀ (T'.red s D) = 0 := by
      rcases div_eq_zero_iff.1 h2 with h | h
      · exact h
      · exact absurd h hd'
    have hr := del_red u hu hΛ X Y D hD s hs
    rw [hredY s hsL] at hr
    exact section_ne_zero_at_additivity_defect hp hU hT hT' hn ψ hψ j₀ hj0 u hu hu0 L₀ hL₀ Y hY (T.red s X) _ hr h3
  obtain ⟨s, hsL, hsX, -⟩ := (hT.o6d L hL X hX).2 0
  rw [sub_zero] at hsX
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hr := del_red u hu hΛ X Y D hD s hs
  rw [hredY s hsL] at hr
  have e1 : cl T (T.red s X + Y) = cl T Y := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hsX
  have e2 : cl T (T.red s X) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hsX
  rw [e1, e2, hu0, sub_zero, sub_self] at hr
  have hRD : T'.red s D ∈ T'.Λ := (QuotientAddGroup.eq_zero_iff _).1 hr.symm
  obtain ⟨c, hc, hcj⟩ := gPer hp hU T' hT' hn ψ hψ _ hRD
  obtain ⟨d, d', hd, hd', hTo⟩ := gTo hp hU T' hT' hn ψ hψ D s hs
  have key : ∀ i, ψ i 0 = ψ i D / ψ j₀ D * ψ j₀ 0 := by
    intro i
    have hci : s.SpecializesTo₂ (ψ i D / ψ j₀ D) (ψ i D / ψ j₀ D) := hsL _ (hrat i)
    have h1 := PadicSections.G.RigiditySpecializations.To_mul hci (hTo j₀)
    have e : ψ i D / ψ j₀ D * (ψ j₀ D / d) = ψ i D / d := by field_simp
    rw [e] at h1
    have h2 := PadicSections.G.RigiditySpecializations.To_unique (hTo i) h1
    rw [hcj i, hcj j₀] at h2
    apply mul_left_cancel₀ (div_ne_zero hc hd')
    rw [show c / d' * ψ i 0 = c * ψ i 0 / d' by ring, h2]
    ring
  have hall : ∀ j, ψ j D = ψ j₀ D / ψ j₀ 0 * ψ j 0 := by
    intro j
    rw [key j]
    field_simp
  simpa using hsep 0 D _ hall

theorem step4 (hSp0 : RingHomExtendsToSpecialization) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h h' : ℕ} {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h)
    (hT' : T'.IsThetaVariety p k h') {n N : ℕ} (hn : 2 ≤ n) (ψ : Fin N → T'.M → Ω)
    (hψ : ∀ j, ψ j ∈ T'.Sec (k0 K k Ω) n 0)
    (hsep : ∀ (X Y : T'.M) (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T'.Λ)
    (j₀ : Fin N) (hj0 : ψ j₀ 0 ≠ 0) (u : ThetaQuotientGroup T → ThetaQuotientGroup T')
    (hu : ∀ (X : T.M) (X' : T'.M), u (cl T X) = cl T' X' →
      ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T' (T'.red s X'))
    (hu0 : u 0 = 0)
    (L₀ : IntermediateField K Ω) (hL₀ : IsAlgClosedFiniteTrdeg L₀) (Y : T.M) (hY : T.Gen h L₀ Y) (X₀ : T.M) :
    u (cl T (X₀ + Y)) - u (cl T X₀) - u (cl T Y) = 0 := by
  have hΛ : ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → ∀ y ∈ T'.Λ, T'.red s y ∈ T'.Λ :=
    fun s hs => (hT'.o8 s hs).1
  obtain ⟨L₂, hL₂, hYL₂⟩ := hT.o5h Y
  obtain ⟨-, -, hjoin, -⟩ := c0_of p K k Ω hp hU
  obtain ⟨L, hL, hle, -⟩ := hjoin L₀ L₂ hL₀.2 hL₂.2
  have hYL : T.IsFixedOverSubfield L Y := PadicSections.G.ThetaMultiplierRationality.isRationalPoint_mono (le_trans le_sup_right hle) hYL₂
  have hL₀L : L₀ ≤ L := le_trans le_sup_left hle
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  obtain ⟨X, hX⟩ := hT.o6c L hL
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (u (cl T (X + Y)) - u (cl T X) - u (cl T Y))
  have hDΛ := core hSp0 hp hU hT hT' hn ψ hψ hsep j₀ hj0 u hu hu0 L₀ L hL₀ hL Y hY hYL X hX D hD.symm
  obtain ⟨s, hsL, hsX, -⟩ := (hT.o6d L hL X hX).2 X₀
  have hs : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hsL c (hk hc)
  have hr := del_red u hu hΛ X Y D hD.symm s hs
  rw [(hT.o6a L hL Y hYL).2 s hsL] at hr
  have e1 : cl T (T.red s X + Y) = cl T (X₀ + Y) := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hsX
  have e2 : cl T (T.red s X) = cl T X₀ := QuotientAddGroup.eq_iff_sub_mem.2 hsX
  rw [e1, e2] at hr
  rw [hr]
  exact (QuotientAddGroup.eq_zero_iff _).2 (hΛ s hs _ hDΛ)

end PadicSections.G.RigidityConclusion
