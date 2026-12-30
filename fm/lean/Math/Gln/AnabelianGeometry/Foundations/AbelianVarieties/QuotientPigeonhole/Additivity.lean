import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem quotientBijectionAdditive_of_rigidity (hEquivariantPointedMapAdditive : EquivariantPointedMapAdditive) (hS2 : S2) (hDv : Dv) : QuotientBijectionAdditive := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m₀ m W₀ W hl hlp hm₀ hm hW₀ hW e he0 hcomp
  have hΛ₀ : T.Λ ≤ W₀ := lattice_le_of_isStableMaximalIsotropic hS2 hp hU hT hl hlp hW₀
  have hΛ : T.Λ ≤ W := lattice_le_of_isStableMaximalIsotropic hS2 hp hU hT hl hlp hW
  have hWT : W ≤ T.TorsionPreimageSubgroup (l ^ (2 * m)) := fun A hA => ((hW.1 A).1 hA).1
  have hpν : ¬ p ∣ l ^ (2 * m) := fun hd =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow hd)).symm
  let sm : T.M →+ T.M :=
    { toFun := fun x => l ^ (2 * m) • x, map_zero' := smul_zero _, map_add' := fun x y => smul_add _ x y }
  let π₀ : ThetaQuotientGroup T →+ T.M ⧸ W₀ := QuotientAddGroup.map T.Λ W₀ (AddMonoidHom.id _) (fun x hx => hΛ₀ hx)
  let μ : T.M ⧸ W →+ ThetaQuotientGroup T := QuotientAddGroup.map W T.Λ sm (fun x hx => hWT hx)
  let u : ThetaQuotientGroup T → ThetaQuotientGroup T := fun z => μ (e (π₀ z))
  have hue : ∀ X Y : T.M, e (QuotientAddGroup.mk X) = QuotientAddGroup.mk Y →
      u (cl T X) = cl T (l ^ (2 * m) • Y) := by
    intro X Y hXY
    show μ (e (QuotientAddGroup.mk X)) = _
    rw [hXY]
    rfl
  have hu : ∀ (X X' : T.M), u (cl T X) = cl T X' →
      (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → u (cl T (σ • X)) = cl T (σ • X')) ∧
        ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → u (cl T (T.red s X)) = cl T (T.red s X') := by
    intro X X' hX
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (e (QuotientAddGroup.mk X))
    rw [hue X Y hY.symm] at hX
    have hXY : l ^ (2 * m) • Y - X' ∈ T.Λ := QuotientAddGroup.eq_iff_sub_mem.1 hX
    refine ⟨fun σ hσ => ?_, fun s hs => ?_⟩
    · rw [hue _ _ ((hcomp X Y hY.symm).1 σ hσ), QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o4 σ).1 _ hXY
      rwa [smul_sub, smul_comm] at this
    · rw [hue _ _ ((hcomp X Y hY.symm).2 s hs), QuotientAddGroup.eq_iff_sub_mem]
      have := (hT.o8 s hs).1 _ hXY
      rwa [map_sub, map_nsmul] at this
  have hu0 : u 0 = 0 := by
    show μ (e (π₀ 0)) = 0
    rw [map_zero, he0, map_zero]
  have hadd := hEquivariantPointedMapAdditive p K k Ω hp hU h h T T hT hT u hu hu0
  have hkey : ∀ (X Y A B C : T.M), e (QuotientAddGroup.mk X) = QuotientAddGroup.mk A →
      e (QuotientAddGroup.mk Y) = QuotientAddGroup.mk B →
      e (QuotientAddGroup.mk (X + Y)) = QuotientAddGroup.mk C → C - A - B ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := by
    intro X Y A B C hA hB hC
    have h1 := hadd (cl T X) (cl T Y)
    have e1 : cl T X + cl T Y = cl T (X + Y) := rfl
    rw [e1, hue _ _ hC, hue _ _ hA, hue _ _ hB, ← QuotientAddGroup.mk_add,
      QuotientAddGroup.eq_iff_sub_mem] at h1
    show l ^ (2 * m) • (C - A - B) ∈ T.Λ
    rw [smul_sub, smul_sub, sub_sub]
    exact h1
  have hCk := (c0_of p K k Ω hp hU).1
  have hinv : ∀ D ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)), ∀ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) → T.red s D - D ∈ T.Λ := by
    intro D hD s hs
    have hfl := (hDv p K k Ω hp hU h T hT _ hpν).2.2 D hD
    obtain ⟨y, hy, hFy⟩ := hT.o6b _ hCk D hfl
    have hr := (hT.o6a _ hCk _ hFy).2 s hs
    rw [map_add] at hr
    have hry := (hT.o8 s hs).1 y hy
    have : T.red s D - D = y - T.red s y := by
      rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, hr]; abel
    rw [this]
    exact T.Λ.sub_mem hy hry
  let dd : T.M ⧸ W₀ → T.M ⧸ W₀ → T.M ⧸ W := fun x y => e (x + y) - e x - e y
  have hdc : ∀ (X Y : T.M) (s : Sp Ω), s.IsSpecializationOver (k0 K k Ω) →
      dd (QuotientAddGroup.mk (T.red s X)) (QuotientAddGroup.mk (T.red s Y)) =
        dd (QuotientAddGroup.mk X) (QuotientAddGroup.mk Y) := by
    intro X Y s hs
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (e (QuotientAddGroup.mk X))
    obtain ⟨B, hB⟩ := QuotientAddGroup.mk_surjective (e (QuotientAddGroup.mk Y))
    obtain ⟨C, hC⟩ := QuotientAddGroup.mk_surjective (e (QuotientAddGroup.mk (X + Y)))
    have hD := hkey X Y A B C hA.symm hB.symm hC.symm
    have rA := (hcomp X A hA.symm).2 s hs
    have rB := (hcomp Y B hB.symm).2 s hs
    have rC := (hcomp (X + Y) C hC.symm).2 s hs
    rw [map_add] at rC
    show e (QuotientAddGroup.mk (T.red s X) + QuotientAddGroup.mk (T.red s Y)) - _ - _ =
      e (QuotientAddGroup.mk X + QuotientAddGroup.mk Y) - _ - _
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add, rA, rB, rC, ← hA, ← hB, ← hC,
      ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_sub,
      ← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_iff_sub_mem, ← map_sub, ← map_sub]
    exact hΛ (hinv _ hD s hs)
  intro x y
  obtain ⟨X₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨Y₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨L, hL, hYL⟩ := hT.o5h Y₀
  have hk : k0 K k Ω ≤ L := PadicSections.G.ThetaMultiplierRationality.k0_le hU L hL
  obtain ⟨X, hX⟩ := hT.o6c L hL
  obtain ⟨s₁, hs₁L, hs₁X, -⟩ := (hT.o6d L hL X hX).2 0
  obtain ⟨s₂, hs₂L, hs₂X, -⟩ := (hT.o6d L hL X hX).2 X₀
  have hs₁ : s₁.IsSpecializationOver (k0 K k Ω) := fun c hc => hs₁L c (hk hc)
  have hs₂ : s₂.IsSpecializationOver (k0 K k Ω) := fun c hc => hs₂L c (hk hc)
  have h1 := hdc X Y₀ s₁ hs₁
  have h2 := hdc X Y₀ s₂ hs₂
  rw [(hT.o6a L hL Y₀ hYL).2 s₁ hs₁L] at h1
  rw [(hT.o6a L hL Y₀ hYL).2 s₂ hs₂L] at h2
  rw [sub_zero] at hs₁X
  have m1 : (QuotientAddGroup.mk (T.red s₁ X) : T.M ⧸ W₀) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (hΛ₀ hs₁X)
  have m2 : (QuotientAddGroup.mk (T.red s₂ X) : T.M ⧸ W₀) = QuotientAddGroup.mk X₀ :=
    QuotientAddGroup.eq_iff_sub_mem.2 (hΛ₀ hs₂X)
  rw [m1] at h1
  rw [m2] at h2
  have h0 : dd 0 (QuotientAddGroup.mk Y₀) = 0 := by
    show e (0 + _) - e 0 - _ = 0
    rw [zero_add, he0, sub_zero, sub_self]
  have hfin : dd (QuotientAddGroup.mk X₀) (QuotientAddGroup.mk Y₀) = 0 := by
    rw [h2, ← h1, h0]
  have hfin' : e (QuotientAddGroup.mk X₀ + QuotientAddGroup.mk Y₀) - e (QuotientAddGroup.mk X₀) -
      e (QuotientAddGroup.mk Y₀) = 0 := hfin
  rw [sub_sub, sub_eq_zero] at hfin'
  exact hfin'

end PadicSections.G.ZarhinThetaJacobians
