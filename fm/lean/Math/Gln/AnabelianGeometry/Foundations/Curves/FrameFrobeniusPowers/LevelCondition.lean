import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.FrameDefs
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.ThetaDivisorMultiples
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.PullbackClassExistence

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame PadicSections.G.FrobeniusExponentFrame PadicSections.G.PullbackClassMultiple

theorem thetaPullback_nsmul_point (hKtc : Ktc) (hKtf : Ktf) (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C : Cv k Ω) (hC : C.IsCurveModel) (h : ℕ) (T : ThetaVarietyData k Ω) (hT : T.IsThetaVariety p k h)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hπ : Mor k C T π) (A : T.M) (D : C.Dv) (hK : HasThetaPullbackDatum C T π A D) :
    ∀ n : ℕ, HasThetaPullbackDatum C T π (n • A) (n • D) := by
  intro n
  induction n with
  | zero => simpa using hKtf p k k Ω hp hU C hC h T hT π hπ 0 (Or.inl T.Λ.zero_mem)
  | succ n ih =>
    obtain ⟨e₁, c₁, h₁⟩ := ih
    obtain ⟨e₂, c₂, h₂⟩ := hK
    obtain ⟨e₃, h₃⟩ := hKtc p k k Ω hp hU C hC h T hT π hπ _ _ _ _ _ _ _ _ h₁ h₂
    rw [succ_nsmul, succ_nsmul]
    exact ⟨e₃, _, h₃⟩

theorem exists_kc_md_of_cl_eq_cv (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hB3 : B3') {K k : Type} [Field K]
    [Field k] [Algebra K k] {𝒯 : T2 K k} {Ω : Type} [Field Ω] [Algebra k Ω] (p : ℕ) {l : ℕ}
    [Fact l.Prime] {N : Subgroup 𝒯.Pg} (hp : p.Prime) (hl : l ≠ p) (hU2 : IsUniversalDomain p k k Ω)
    (𝓕 : Fr 𝒯 Ω l N) (h𝓕 : 𝓕.IsValidLevelFrame p) (v : Fin (2 * 𝓕.M.C.g) → ℚ_[l]) (A : 𝓕.T.M)
    (hA : ZarhinThetaJacobians.cl 𝓕.T A = cv 𝓕.ι 𝓕.ι₀ 𝓕.c v) : ∃ D : B.HDiv k 𝓕.Z, HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T 𝓕.π' A (𝓕.Zm.md D) := by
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
  have h0 := hKtf p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor (l ^ j • A) (Or.inl hΛ)
  have hprin : l ^ j • D₁ ∈ B.Prin Ω 𝓕.Zm.C.F := by
    have h2 := ((hKtb p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor _ _
      (thetaPullback_nsmul_point hKtc hKtf p k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor A D₁ hK1 (l ^ j))).2 0).1 h0
    simpa using h2
  obtain ⟨hdeg, hKb⟩ := hKtb p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor A D₁ hK1
  have hpl : ¬ p ∣ l ^ j := fun h =>
    hl ((Nat.prime_dvd_prime_iff_eq hp hlp).1 (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨D, hD⟩ := hB3 p k Ω hp hU2 𝓕.Z 𝓕.Zm hZm D₁ (l ^ j) ((AddMonoidHom.mem_ker).2 hdeg) hprin hpl
  exact ⟨D, (hKb _).2 hD⟩

theorem frobeniusPowerFrameLevelClause_of_hypotheses (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hKth : Kth) (hB2 : B2)
    (hB3 : B3') (hKcN : KcN) (hMp0 : FunctionFieldMapProperties) (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP) (hLv0 : TowerLevelProperty) : FrobeniusPowerFrameLevelClause := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 i Zm' hZm' J hJ hMp hTw hPu
    e π₂ hMor2 hrel
  have hp : p.Prime := Fact.out
  have hac : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, hZle, hZm, hMor, -⟩, -, hLC⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  obtain ⟨⟨J0, hJ0⟩, -⟩ := hLv0 p l K k hl hK 𝒯 h𝒯 N hN
  have hFo : B.IsFunField k (fx k 𝒯.ρ N) := by rw [hJ0]; exact (h𝒯.1.2 J0).1
  obtain ⟨hfin, hund, -⟩ := hMp0 p k k Ω hp hU2 Zm'.C 𝓕.Zm.C hMd0' hMd0 J hMp
  intro hle' v A D' X D₀ x hA hKc' hX hiX hKR
  obtain ⟨D₁, hKc1⟩ := exists_kc_md_of_cl_eq_cv hKta hKtb hKtc hKtf hB3 p hp hl hU2 𝓕 h𝓕 v A hA
  obtain ⟨D'', hD''⟩ := hPuE k (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Z hZm'.1 hZm.1
    (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)) D'
  have hPJ := hPu D' D'' hD''
  have hKc2 : HasThetaPullbackDatum 𝓕.Zm.C 𝓕.T (π₂ ∘ und J) A (𝓕.Zm.md D'') :=
    hKth p k k Ω hp hU2 Zm'.C hMd0' _ 𝓕.T hT π₂ hMor2 𝓕.Zm.C J hMd0 hfin A _ _ _ hKc' hPJ
      (fun W V hWV => by
        show π₂ (und J W) = π₂ V
        congr 1; apply Subtype.ext; rw [hund]; exact hWV)
  have hfun : (π₂ ∘ und J) = fun V => p ^ e • 𝓕.π' V := funext hrel
  rw [hfun] at hKc2
  have hKc3 := hKcN p k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor (p ^ e) A _
    (Nat.one_le_pow _ _ hp.pos) hKc2
  have hKc4 := thetaPullback_nsmul_point hKtc hKtf p k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor A _ hKc1 (p ^ e)
  have hpr := ((hKtb p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor _ _ hKc3).2 _).1 hKc4
  have hpr2 : 𝓕.Zm.md (D'' - p ^ e • D₁) ∈ B.Prin Ω 𝓕.Zm.C.F := by
    unfold CurveModelData.md; rw [Finsupp.mapDomain_sub, Finsupp.mapDomain_smul]; exact hpr
  have hP := hB2 p k Ω hp hU2 𝓕.Z 𝓕.Zm hZm _ hpr2
  have hmk : (QuotientAddGroup.mk D'' : B.Pic k 𝓕.Z) = p ^ e • QuotientAddGroup.mk D₁ := by
    rw [← QuotientAddGroup.mk_nsmul]; exact (QuotientAddGroup.eq_iff_sub_mem).2 hP
  have hpuZ := (hPuP k (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Z 𝓕.Z hac hZm'.1 hZm.1 hZm.1
    (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)) (AlgHom.id k _)).1 D' D'' hD''
  have hcomp := (hPuP k (FrobeniusPowerField 𝒯 p i 𝓕.Z) 𝓕.Z (fx k 𝒯.ρ N) hac hZm'.1 hZm.1 hFo
    (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)) (IntermediateField.inclusion hZle)).2.2.1
  have hold := hLC hZle v A D₁ X D₀ x hA hKc1 hX hiX hKR
  have hle2 : FrobeniusPowerField 𝒯 p i 𝓕.Z ≤ fx k 𝒯.ρ N := hle'
  have hinc : IntermediateField.inclusion hle2 =
      (IntermediateField.inclusion hZle).comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z)) := by
    ext; rfl
  show pu (IntermediateField.inclusion hle2) (QuotientAddGroup.mk D') = (p ^ e * 𝓕.n) • x
  rw [hinc, hcomp, AddMonoidHom.comp_apply, hpuZ, hmk, map_nsmul, hold, mul_smul]

end PadicSections.G.PullbackClassExistence
