import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.PullbackDivisorExistence

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.KummerTwistStatements

theorem pullbackDivisorExists_of (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hB3 : B3') : PullbackDivisorExists := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw
    v A D' hA hKc'
  have hp : p.Prime := Fact.out
  have hlp : l.Prime := Fact.out
  obtain ⟨⟨-, -, -, hT, -, -, -, -, -, hTl, -, -, -, -, hZm, hMor, -⟩, -, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have htor : ∃ j : ℕ, l ^ j • ZarhinThetaJacobians.cl 𝓕.T A = 0 := by
    rw [hA]
    show ∃ j : ℕ, l ^ j • (∑ i, 𝓕.ι i (𝓕.ι₀ ((𝓕.c i : ℚ_[l]) • v))) = 0
    refine Finset.sum_induction _ (fun y => ∃ j : ℕ, l ^ j • y = 0) ?_ ?_ ?_
    · rintro a b ⟨j₁, h₁⟩ ⟨j₂, h₂⟩
      refine ⟨j₁ + j₂, ?_⟩
      rw [smul_add]
      have ha : l ^ (j₁ + j₂) • a = 0 := by rw [pow_add, mul_comm, mul_smul, h₁, smul_zero]
      have hb : l ^ (j₁ + j₂) • b = 0 := by rw [pow_add, mul_smul, h₂, smul_zero]
      rw [ha, hb, add_zero]
    · exact ⟨0, by simp⟩
    · intro i _
      obtain ⟨j, hj⟩ := (hTl.2.1 (𝓕.ι₀ ((𝓕.c i : ℚ_[l]) • v))).1 ⟨_, rfl⟩
      exact ⟨j, by rw [← map_nsmul, hj, map_zero]⟩
  obtain ⟨j, hj⟩ := htor
  have hΛ : l ^ j • A ∈ 𝓕.T.Λ := by
    have h0 : (QuotientAddGroup.mk (l ^ j • A) : ZarhinThetaJacobians.ThetaQuotientGroup 𝓕.T) = 0 := by
      rw [QuotientAddGroup.mk_nsmul]; exact hj
    exact (QuotientAddGroup.eq_zero_iff _).1 h0
  obtain ⟨D₁, -, e, he, -⟩ := hKta p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor A
  have hK1 : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A D₁ := ⟨e, he⟩
  have hns : ∀ n : ℕ, HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' (n • A) (n • D₁) := by
    intro n
    induction n with
    | zero =>
      simpa using hKtf p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor 0 (Or.inl 𝓕.T.Λ.zero_mem)
    | succ n ih =>
      obtain ⟨e₁, c₁, h₁⟩ := ih
      obtain ⟨e₂, c₂, h₂⟩ := hK1
      obtain ⟨e₃, h₃⟩ := hKtc p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor _ _ _ _ _ _ _ _ h₁ h₂
      rw [succ_nsmul, succ_nsmul]
      exact ⟨e₃, _, h₃⟩
  have h0 := hKtf p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor (l ^ j • A) (Or.inl hΛ)
  have hprin : l ^ j • D₁ ∈ B.Prin Ω 𝓕.Zm.C.F := by
    have h2 := ((hKtb p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor _ _ (hns (l ^ j))).2 0).1 h0
    simpa using h2
  obtain ⟨hdeg, hKb⟩ := hKtb p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor A D₁ hK1
  have hpl : ¬ p ∣ l ^ j := fun h =>
    hl ((Nat.prime_dvd_prime_iff_eq hp hlp).1 (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨D, hD⟩ := hB3 p k Ω hp hU2 𝓕.Z 𝓕.Zm hZm D₁ (l ^ j) ((AddMonoidHom.mem_ker).2 hdeg) hprin hpl
  exact ⟨D, (hKb _).2 hD⟩

end PadicSections.G.PullbackDivisorExistence
