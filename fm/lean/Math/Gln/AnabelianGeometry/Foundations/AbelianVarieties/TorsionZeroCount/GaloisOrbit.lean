import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical IntermediateField

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem galoisOrbit_of (hZm : FixedAdjoinField.AbelJacobiIsMorphism) (hKm : CurvePairFourthProperty) (hKtj : Ktj) (hS2 : S2) (hDv : Dv) :
    ZeroLocusGaloisAction.TorsionSingleGaloisOrbit := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC T hT Φ d η i P τ z E₁ hSt j hj x hx h hh
  obtain ⟨hJd, hP, hiz, hE₁, -, -, -, hzE₁, -⟩ := id hSt
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hpm : ¬ p ∣ j ^ 2 := fun e => hj (hp.dvd_of_dvd_pow e)
  have hj0 : j ≠ 0 := by rintro rfl; exact hj (dvd_zero p)
  obtain ⟨π, hπ, hAJ⟩ := hZm p K k Ω hp hU C hC T hT Φ d η i hJd
  have hπP : π P = ZarhinThetaJacobians.cl T (j ^ 2 • x) := by
    obtain ⟨y, hy, hiy⟩ := hAJ P
    have : y = z := i.injective (Subtype.ext (hiy.trans hiz.symm))
    rw [hy, this]
    apply (QuotientAddGroup.eq).2
    simpa [sub_eq_neg_add] using hx
  have hk0P : ∀ c ∈ k0 K k Ω, c ∈ C.ptF (k0 K k Ω) P := fun c hc =>
    IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hkfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) →
      ∀ c : k, σ (algebraMap k Ω c) = algebraMap k Ω c := fun σ hσ c => hσ _ (hk0P _ ⟨c, rfl⟩)
  have hzfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) → σ • z - z ∈ T.Λ := by
    intro σ hσ
    apply hT.o5e z σ
    intro a ha
    have := hzE₁ a ha
    rw [hE₁] at this
    exact FixedAdjoinField.fix_adjoin σ (hkfix σ hσ) _ (fun b hb => hσ b hb) a this
  have hDv' := hDv p K k Ω hp hU C.g T hT (j ^ 2) hpm
  have htor : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) → ∀ A ∈ T.TorsionPreimageSubgroup (j ^ 2),
      σ • A - A ∈ T.Λ := by
    intro σ hσ A hA
    apply hT.o5e A σ
    intro a ha
    exact hσ a (hk0P a (hDv'.2.2 A hA ha))
  have hΛσ : ∀ σ : Ω ≃ₐ[K] Ω, ∀ y ∈ T.Λ, σ • y ∈ T.Λ := fun σ => (hT.o4 σ).1
  have hmT : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) → ∀ h' : T.M,
      σ • x - x - h' ∈ T.Λ → h' ∈ T.TorsionPreimageSubgroup (j ^ 2) := by
    intro σ hσ h' hh'
    show j ^ 2 • h' ∈ T.Λ
    have e : j ^ 2 • h' = (σ • z - z) + (σ • (j ^ 2 • x - z) - (j ^ 2 • x - z)) -
        j ^ 2 • (σ • x - x - h') := by
      rw [smul_sub, smul_sub, smul_sub, smul_comm]; abel
    rw [e]
    exact T.Λ.sub_mem (T.Λ.add_mem (hzfix σ hσ) (T.Λ.sub_mem (hΛσ σ _ hx) hx))
      (T.Λ.nsmul_mem hh' _)
  let S : AddSubgroup T.M :=
    { carrier := {h' | ∃ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ C.ptF (k0 K k Ω) P, σ c = c) ∧ σ • x - x - h' ∈ T.Λ}
      add_mem' := by
        rintro a b ⟨σ, hσ, ha⟩ ⟨τ', hτ, hb⟩
        refine ⟨σ * τ', fun c hc => ?_, ?_⟩
        · show σ (τ' c) = c; rw [hτ c hc, hσ c hc]
        · have e : (σ * τ') • x - x - (a + b) = σ • (τ' • x - x - b) + (σ • b - b) + (σ • x - x - a) := by
            rw [mul_smul, smul_sub, smul_sub]; abel
          rw [e]
          exact T.Λ.add_mem (T.Λ.add_mem (hΛσ σ _ hb) (htor σ hσ b (hmT τ' hτ b hb))) ha
      zero_mem' := ⟨1, fun c _ => rfl, by simp⟩
      neg_mem' := by
        rintro a ⟨σ, hσ, ha⟩
        have hσ' : ∀ c ∈ C.ptF (k0 K k Ω) P, σ⁻¹ c = c := fun c hc => by
          have := congrArg σ.symm (hσ c hc)
          rw [AlgEquiv.symm_apply_apply] at this
          exact this.symm
        refine ⟨σ⁻¹, hσ', ?_⟩
        have e : σ⁻¹ • x - x - -a = -(σ⁻¹ • (σ • x - x - a)) + (a - σ⁻¹ • a) := by
          rw [smul_sub, smul_sub, inv_smul_smul]; abel
        rw [e]
        have ht := htor σ⁻¹ hσ' a (hmT σ hσ a ha)
        exact T.Λ.add_mem (T.Λ.neg_mem (hΛσ _ _ ha)) (by
          have := T.Λ.neg_mem ht; simpa [neg_sub] using this) }
  have hΛS : T.Λ ≤ S := fun y hy => ⟨1, fun c _ => rfl, by simpa using T.Λ.neg_mem hy⟩
  have hST : S ≤ T.TorsionPreimageSubgroup (j ^ 2) := by
    rintro a ⟨σ, hσ, ha⟩; exact hmT σ hσ a ha
  obtain ⟨s1, s2, s3, -, -, -, -, -⟩ := hS2 p K k Ω hp hU C.g T hT (j ^ 2) hpm
  have hperp : ∀ a ∈ T.TorsionPreimageSubgroup (j ^ 2), (∀ h' ∈ S, T.ee (j ^ 2) h' a = 1) → a ∈ T.Λ := by
    intro a ha H
    have hKc := hKtj p K k Ω hp hU C hC.1 C.g T hT π hπ Φ d η i hJd hAJ a
    have hD := (hKm p K k Ω hp hU C hC.1 C.g T hT π hπ (j ^ 2) P x a _ hpm hP hπP ha hKc).2
      (fun σ hσ => H _ ⟨σ, hσ, by simp⟩)
    have hD' : (i a : C.Dv) ∈ B.Prin Ω C.F := by simpa using (B.Prin Ω C.F).neg_mem hD
    exact (hJd.2.2.2.2.1 a).2 hD'
  haveI : Finite (↥(T.TorsionPreimageSubgroup (j ^ 2)) ⧸ T.Λ.addSubgroupOf (T.TorsionPreimageSubgroup (j ^ 2))) := hDv'.2.1
  have hall := NondegeneratePairingCardBound.cnt T.Λ (T.TorsionPreimageSubgroup (j ^ 2)) S hΛS hST (T.ee (j ^ 2))
    (fun a ha a' ha' b hb => (s1 a a' b ha ha' hb).1)
    (fun a ha b hb b' hb' => (s1 b b' a hb hb' ha).2)
    (fun y hy b hb => (s2 b y hb hy).2)
    (fun a ha b hb e0 => by
      have := s3 a b ha hb
      rw [e0, zero_pow (pow_ne_zero 2 hj0)] at this
      exact zero_ne_one this)
    hperp
  exact hall hh

end PadicSections.G.Mv
