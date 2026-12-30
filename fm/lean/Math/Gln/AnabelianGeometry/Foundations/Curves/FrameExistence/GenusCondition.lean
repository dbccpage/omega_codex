import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.KummerCondition
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Curves.HyperellipticInvolution.DiagonalPair
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Models.GenusStatements

noncomputable section

open Classical

namespace PadicSections.G.GenusCondition

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.HomomorphismIdentity

theorem kcD (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hB3 : B3') {p l : ℕ} {k Ω : Type}
    [Field k] [Field Ω] [Algebra k Ω] (hp : p.Prime) (hl : l.Prime) (hlp : l ≠ p) (hU : IsUniversalDomain p k k Ω)
    {Z : Type} [Field Z] [Algebra k Z] (Zm : CurveModelData k Ω Z) (hZm : Zm.ok) {h : ℕ} {T : ThetaVarietyData k Ω}
    (hT : T.IsThetaVariety p k h) (π' : Zm.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hMor : Mor k Zm.C T π') (A : T.M) (j : ℕ)
    (hΛ : l ^ j • A ∈ T.Λ) :
    ∃ D : B.HDiv k Z, HasThetaPullbackDatum Zm.C T π' A (Zm.md D) ∧ l ^ j • D ∈ B.Prin k Z := by
  have hMd0 : Zm.C.IsCurveModel := hZm.2.1.1
  obtain ⟨D₁, -, e, he, -⟩ := hKta p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor A
  have hK1 : HasThetaPullbackDatum Zm.C T π' A D₁ := ⟨e, he⟩
  have hns : ∀ n : ℕ, HasThetaPullbackDatum Zm.C T π' (n • A) (n • D₁) := by
    intro n
    induction n with
    | zero =>
      simpa using hKtf p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor 0 (Or.inl T.Λ.zero_mem)
    | succ n ih =>
      obtain ⟨e₁, c₁, h₁⟩ := ih
      obtain ⟨e₂, c₂, h₂⟩ := hK1
      obtain ⟨e₃, h₃⟩ := hKtc p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor _ _ _ _ _ _ _ _ h₁ h₂
      rw [succ_nsmul, succ_nsmul]
      exact ⟨e₃, _, h₃⟩
  have h0 := hKtf p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor (l ^ j • A) (Or.inl hΛ)
  have hprin : l ^ j • D₁ ∈ B.Prin Ω Zm.C.F := by
    have h2 := ((hKtb p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor _ _ (hns (l ^ j))).2 0).1 h0
    simpa using h2
  obtain ⟨hdeg, hKb⟩ := hKtb p k k Ω hp hU Zm.C hMd0 _ T hT π' hMor A D₁ hK1
  have hpl : ¬ p ∣ l ^ j := fun h =>
    hlp ((Nat.prime_dvd_prime_iff_eq hp hl).1 (hp.dvd_of_dvd_pow h)).symm
  obtain ⟨D, hD⟩ := hB3 p k Ω hp hU Z Zm hZm D₁ (l ^ j) ((AddMonoidHom.mem_ker).2 hdeg) hprin hpl
  refine ⟨D, (hKb _).2 hD, ?_⟩
  apply PrincipalDivisorModelDescent.principal_of_model_principal hU Zm hZm
  have e1 : Zm.md (l ^ j • D) = l ^ j • D₁ - l ^ j • (D₁ - Zm.md D) := by
    change (Finsupp.mapDomain.addMonoidHom Zm.e) (l ^ j • D) = _
    rw [map_nsmul]; change l ^ j • Zm.md D = _; rw [smul_sub, sub_sub_cancel]
  rw [e1]
  exact sub_mem hprin (nsmul_mem hD _)

theorem gnP (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hB3 : B3') (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP)
    (hEx2 : CurveMapExistence) (hKth : Kth) (hMp0 : FunctionFieldMapProperties) (hKtd : Ktd) (hneg : ThetaPullbackAlongNeg) (hGnB : GnB) (hLv0 : TowerLevelProperty)
    (hGE : NonHyperellipticDiagonalPair.GenEx) (hGU : NonHyperellipticDiagonalPair.HGenUp) (hGC : GenusBoundOfPicardInjection) (hBI : TateMapOnPicard)
    (hZm : PadicSections.G.ModelStatements.ZmE) : PadicSections.G.ModelStatements.GnP := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN hNn M T₀ Φ dd η i ζ ι₀ Ψ a1 a2 a3 a4 a5
    MX T₁ Φ₁ dd₁ η₁ i₁ m1 m2 m3 φ hφi hφ n₁ r c u e1 e2 e3 e4 e5 e6 T ι pr hT n₂ π hπ C₂ j π₂ m hC₂ hMp
    hMor₂ hm hrel
  have hp : p.Prime := Fact.out
  have hlP : l.Prime := Fact.out
  haveI : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  haveI : CharP k p := charP_of_injective_algebraMap (algebraMap K k).injective p
  obtain ⟨b1, b2, b3, b4, b5⟩ := hT
  obtain ⟨h1, h2, h3, h4, h5⟩ := hπ
  obtain ⟨Z, hZ, jZ, eZ, hok, hcomp, -⟩ := hZm p K k 𝒯 Ω hp hU2 N MX m1 C₂ j hC₂ hMp
  have hgZ : B.IsGenus k Z C₂.g := hGnB p k Ω hp hU2 Z ⟨C₂, jZ, eZ⟩ hok
  obtain ⟨J', hJ'⟩ := hN
  have hFE' : B.IsFunField k (fx k 𝒯.ρ' N) := by rw [hJ']; exact (h𝒯.2.1.2 J').1
  obtain ⟨g₀, hg₀2, hg₀⟩ := h𝒯.2.2.2.1
  have hFB : B.IsFunField k (fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅)) := by
    have h0 := (h𝒯.2.1.2 ∅).1
    rwa [Finset.coe_empty] at h0
  have hle : fx k 𝒯.ρ' (Sab 𝒯.d 𝒯.ρ' ∅) ≤ fx k 𝒯.ρ' N := by
    apply IntermediateField.adjoin.mono
    intro x hx g hg
    apply hx
    rw [hJ'] at hg
    simp only [Sab, Subgroup.mem_inf, Subgroup.mem_iInf] at hg ⊢
    exact ⟨hg.1, fun y hy => absurd hy (by simp)⟩
  obtain ⟨g', hg'⟩ := hGE k (fx k 𝒯.ρ' N) inferInstance hFE'
  have hg'2 : (2 : ℤ) ≤ (g' : ℤ) := hGU k _ _ inferInstance hFB hFE' (IntermediateField.inclusion hle)
    (g₀ : ℤ) (g' : ℤ) hg₀ hg' (by exact_mod_cast hg₀2)
  obtain ⟨κ, hκr, hκ0, hκex, -⟩ := hBI p l k Ω hp hU2 _ M a1 T₀ Φ dd η i a2 a3 ζ ι₀ Ψ a5 hl
  set Nn : ℤ := 1 * m * n₂ * n₁ with hNndef
  have hNn0 : Nn ≠ 0 := by simp only [Nn, one_mul]; exact mul_ne_zero (mul_ne_zero hm h1) e1
  have key : ∀ y : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l,
        pu (IntermediateField.inclusion hZ) z = Nn • φ y := by
    intro y
    have hyr : y.1 ∈ κ.range := by rw [hκr]; exact y.2
    obtain ⟨w, hw⟩ := hyr
    obtain ⟨X, D₀, hX, hiX, hκD⟩ := hκex w
    obtain ⟨A, hA⟩ := QuotientAddGroup.mk_surjective (cv ι ι₀ c w)
    have htor : ∃ jj : ℕ, l ^ jj • ZarhinThetaJacobians.cl T A = 0 := by
      show ∃ jj : ℕ, l ^ jj • ((A : ZarhinThetaJacobians.ThetaQuotientGroup T)) = 0
      rw [hA]
      show ∃ jj : ℕ, l ^ jj • (∑ t, ι t (ι₀ ((c t : ℚ_[l]) • w))) = 0
      refine Finset.sum_induction _ (fun y => ∃ jj : ℕ, l ^ jj • y = 0) ?_ ?_ ?_
      · rintro a b ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
        refine ⟨j₁ + j₂, ?_⟩
        rw [smul_add]
        have ha : l ^ (j₁ + j₂) • a = 0 := by rw [pow_add, mul_comm, mul_smul, hj₁, smul_zero]
        have hb : l ^ (j₁ + j₂) • b = 0 := by rw [pow_add, mul_smul, hj₂, smul_zero]
        rw [ha, hb, add_zero]
      · exact ⟨0, by simp⟩
      · intro t _
        obtain ⟨jj, hjj⟩ := (a5.2.1 (ι₀ ((c t : ℚ_[l]) • w))).1 ⟨_, rfl⟩
        exact ⟨jj, by rw [← map_nsmul, hjj, map_zero]⟩
    obtain ⟨jj, hjj⟩ := htor
    have hΛ : l ^ jj • A ∈ T.Λ := by
      have h0 : (QuotientAddGroup.mk (l ^ jj • A) : ZarhinThetaJacobians.ThetaQuotientGroup T) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact hjj
      exact (QuotientAddGroup.eq_zero_iff _).1 h0
    obtain ⟨D, hKc, hDp⟩ := kcD hKta hKtb hKtc hKtf hB3 hp hlP hl hU2 ⟨C₂, jZ, eZ⟩ hok b1 π₂ hMor₂ A jj hΛ
    have hyD : y.1 = QuotientAddGroup.mk D₀ := hw.symm.trans hκD
    have hKR : 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) (φ y) := by rw [← hyD]; exact (hφ y (φ y)).2 rfl
    have hkum := PadicSections.G.KummerClassLemma.kummer_condition hPuE hPuP hEx2 hKth hKtb hMp0 hKtd hneg hp hU2 M MX m1 m2 φ hφ n₁ c u
      e5 b1 ι pr b4 n₂ π h2 h4 m C₂ j hC₂ hMp π₂ hMor₂ hm hrel Z hZ jZ eZ hok hcomp 1 one_ne_zero w A D X
      D₀ (φ y) hA (by rw [one_smul]; exact hKc) hX hiX hKR
    refine ⟨QuotientAddGroup.mk D, ⟨jj, ?_⟩, hkum⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact hDp
  have hsurj : ∀ x : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l,
      ∃ z ∈ AddCommGroup.primaryComponent (B.Pic k Z) l, pu (IntermediateField.inclusion hZ) z = φ x := by
    intro x
    have hxr : x.1 ∈ κ.range := by rw [hκr]; exact x.2
    obtain ⟨w₀, hw₀⟩ := hxr
    have hNq : ((Nn : ℚ_[l])) ≠ 0 := by exact_mod_cast hNn0
    set y : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l :=
      ⟨κ ((Nn : ℚ_[l])⁻¹ • w₀), by rw [← hκr]; exact ⟨_, rfl⟩⟩
    have hy : Nn • y = x := by
      apply Subtype.ext
      show Nn • κ ((Nn : ℚ_[l])⁻¹ • w₀) = x.1
      rw [← map_zsmul, ← Int.cast_smul_eq_zsmul ℚ_[l], smul_smul, mul_inv_cancel₀ hNq, one_smul, hw₀]
    obtain ⟨z, hz, hzu⟩ := key y
    exact ⟨z, hz, by rw [hzu, ← map_zsmul, hy]⟩
  have hgg : g' ≤ C₂.g := hGC p l k inferInstance hl (fx k 𝒯.ρ' N) Z hFE' hok.1 (B.Pic k (fx k 𝒯.ρ N)) φ
    (pu (IntermediateField.inclusion hZ)) hφi hsurj g' C₂.g hg' hgZ
  omega

end PadicSections.G.GenusCondition
