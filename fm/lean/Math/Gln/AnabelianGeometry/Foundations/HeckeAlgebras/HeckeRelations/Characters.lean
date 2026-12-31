import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.LowDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem mem_riemannRochSpace_iff_of_isDivOf (hU : ∀ V : B.HPlace ka K, ∃ t, B.IsUnif V t) {a : K} {Da : B.HDiv ka K} (hDa : B.IsDivOf ka K a Da)
    (X : B.HDiv ka K) : a ∈ B.LSp X ↔ 0 ≤ Da + X := by
  rw [mem_riemannRochSpace_iff_inL₄]
  constructor
  · intro h
    refine Finsupp.le_def.2 fun V => ?_
    obtain ⟨t, ht⟩ := hU V
    have h1 := h V t ht
    rw [hDa V t ht, valuation_unif_zpow_le_iff₅ ht] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  · intro h V t ht
    rw [hDa V t ht, valuation_unif_zpow_le_iff₅ ht]
    have := Finsupp.le_def.1 h V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at this
    omega

theorem smul_mem_repartitions_sub_of_isDivOf {a : K} {Da : B.HDiv ka K} (hDa : B.IsDivOf ka K a Da) {D' : B.HDiv ka K}
    {η : B.HPlace ka K → K} (hη : η ∈ PadicSections.K.RrA D') : a • η ∈ PadicSections.K.RrA (D' - Da) := by
  intro V t ht
  have h0 := valuation_unif_pos₂ ht
  show V.1.valuation (a * η V) ≤ _
  rw [map_mul, hDa V t ht, Finsupp.sub_apply, neg_sub, sub_eq_add_neg, zpow_add₀ h0.ne']
  gcongr
  exact hη V t ht

theorem repartitionCharacterSum_holds : RepartitionCharacterSum := by
  intro ka K _ _ _ _ l _ g K0 om ψ hW hψ D E R hE hR1 hR2 a ha
  have hU : ∀ V : B.HPlace ka K, ∃ t, B.IsUnif V t := hW.2.2.1
  have h6 := hW.2.2.2.2.2.1
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_pos (Submodule.zero_mem _)]
    simp
  obtain ⟨Da, hDa⟩ := hW.2.2.2.1 a ha0
  have hzE : ∀ η ∈ PadicSections.K.RrA (D - E), om (a • η) = 0 := by
    have hle : D - E - Da ≤ K0 := by
      have := (mem_riemannRochSpace_iff_of_isDivOf hU hDa _).1 ha
      refine Finsupp.le_def.2 fun v => ?_
      have a1 := Finsupp.le_def.1 this v
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 ⊢
      omega
    exact fun η hη => (h6 _).2 hle _ (smul_mem_repartitions_sub_of_isDivOf hDa hη)
  by_cases hL : a ∈ B.LSp (K0 - D)
  · rw [if_pos hL]
    have hle : D - Da ≤ K0 := by
      have := (mem_riemannRochSpace_iff_of_isDivOf hU hDa _).1 hL
      refine Finsupp.le_def.2 fun v => ?_
      have a1 := Finsupp.le_def.1 this v
      simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 ⊢
      omega
    rw [Finset.sum_congr rfl fun r hr => by rw [(h6 _).2 hle _ (smul_mem_repartitions_sub_of_isDivOf hDa (hR1 r hr)), AddChar.map_zero_eq_one]]
    simp
  rw [if_neg hL]
  have hnle : ¬ D - Da ≤ K0 := fun hle => hL ((mem_riemannRochSpace_iff_of_isDivOf hU hDa _).2 (Finsupp.le_def.2 fun v => by
    have a1 := Finsupp.le_def.1 hle v
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 ⊢
    omega))
  rw [← h6] at hnle
  push Not at hnle
  obtain ⟨b, hb, hbne⟩ := hnle
  have hDai : B.IsDivOf ka K a⁻¹ (-Da) := fun V t ht => by
    rw [map_inv₀, hDa V t ht, Finsupp.neg_apply, zpow_neg]
  have hη0 : a⁻¹ • b ∈ PadicSections.K.RrA D := by
    have := smul_mem_repartitions_sub_of_isDivOf hDai hb
    rwa [sub_neg_eq_add, sub_add_cancel] at this
  have hab : a • (a⁻¹ • b) = b := by rw [smul_smul, mul_inv_cancel₀ ha0, one_smul]
  obtain ⟨s, hs⟩ : ∃ s, ψ s ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (DFunLike.ext _ _ fun x => (h x).trans (AddChar.one_apply x).symm)
  set η := (s / om b) • (a⁻¹ • b) with hηd
  have hη : η ∈ PadicSections.K.RrA D := (PadicSections.K.RrA D).smul_mem _ hη0
  have hχη : om (a • η) = s := by
    rw [hηd, smul_comm, map_smul, hab, smul_eq_mul, div_mul_cancel₀ _ hbne]
  have hex : ∀ x ∈ PadicSections.K.RrA D, ∃ r, r ∈ R ∧ x - r ∈ PadicSections.K.RrA (D - E) := fun x hx => (hR2 x hx).exists
  let f : (B.HPlace ka K → K) → (B.HPlace ka K → K) := fun r =>
    if h : r + η ∈ PadicSections.K.RrA D then (hex _ h).choose else r
  let g : (B.HPlace ka K → K) → (B.HPlace ka K → K) := fun r =>
    if h : r - η ∈ PadicSections.K.RrA D then (hex _ h).choose else r
  have hf : ∀ r ∈ R, f r ∈ R ∧ r + η - f r ∈ PadicSections.K.RrA (D - E) := fun r hr => by
    have h : r + η ∈ PadicSections.K.RrA D := add_mem (hR1 r hr) hη
    simp only [f, dif_pos h]; exact (hex _ h).choose_spec
  have hg : ∀ r ∈ R, g r ∈ R ∧ r - η - g r ∈ PadicSections.K.RrA (D - E) := fun r hr => by
    have h : r - η ∈ PadicSections.K.RrA D := sub_mem (hR1 r hr) hη
    simp only [g, dif_pos h]; exact (hex _ h).choose_spec
  have huniq : ∀ x ∈ PadicSections.K.RrA D, ∀ r1 ∈ R, ∀ r2 ∈ R, x - r1 ∈ PadicSections.K.RrA (D - E) → x - r2 ∈ PadicSections.K.RrA (D - E) → r1 = r2 :=
    fun x hx r1 h1 r2 h2 e1 e2 => (hR2 x hx).unique ⟨h1, e1⟩ ⟨h2, e2⟩
  have hsum : ∑ r ∈ R, ψ (om (a • r)) = ψ (om (a • η)) * ∑ r ∈ R, ψ (om (a • r)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' g f (fun r hr => (hg r hr).1) (fun r hr => (hf r hr).1) (fun r hr => ?_) (fun r hr => ?_) (fun r hr => ?_)
    · obtain ⟨hgr, hge⟩ := hg r hr
      obtain ⟨hfr, hfe⟩ := hf (g r) hgr
      refine (huniq (r - η + η) (by rw [sub_add_cancel]; exact hR1 r hr) (f (g r)) hfr r hr ?_ ?_)
      · have : r - η + η - f (g r) = (g r + η - f (g r)) + (r - η - g r) := by abel
        rw [this]; exact add_mem hfe hge
      · rw [sub_add_cancel, sub_self]; exact zero_mem _
    · obtain ⟨hfr, hfe⟩ := hf r hr
      obtain ⟨hgr, hge⟩ := hg (f r) hfr
      refine (huniq (r + η - η) (by rw [add_sub_cancel_right]; exact hR1 r hr) (g (f r)) hgr r hr ?_ ?_)
      · have : r + η - η - g (f r) = (f r - η - g (f r)) + (r + η - f r) := by abel
        rw [this]; exact add_mem hge hfe
      · rw [add_sub_cancel_right, sub_self]; exact zero_mem _
    · obtain ⟨-, hge⟩ := hg r hr
      have h0 := hzE _ hge
      have e1 : a • g r = a • (r - η) - a • (r - η - g r) := by rw [← smul_sub]; congr 1; abel
      have e2 : a • r = a • η + a • (r - η) := by rw [← smul_add]; congr 1; abel
      rw [e1, map_sub, h0, sub_zero, e2, map_add, AddChar.map_add_eq_mul]
  have hne : ψ (om (a • η)) ≠ 1 := by rw [hχη]; exact hs
  have : (1 - ψ (om (a • η))) * ∑ r ∈ R, ψ (om (a • r)) = 0 := by
    rw [sub_mul, one_mul, ← hsum, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
