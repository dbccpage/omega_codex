import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.KummerClassPrimary

noncomputable section

open Classical

namespace PadicSections.G.KummerClassLemma

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.B PadicSections.G.HomomorphismIdentity

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem kummer_condition (hPuE : ZarhinThetaJacobians.PuE) (hPuP : PuP) (hEx2 : CurveMapExistence) (hKth : Kth) (hKtb : Ktb) (hMp0 : FunctionFieldMapProperties)
    (hKtd : Ktd) (hneg : ThetaPullbackAlongNeg) {p l : ℕ} [Fact l.Prime] (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {K : Type} [Field K] [Algebra K k] {𝒯 : T2 K k} {N : Subgroup 𝒯.Pg}
    (M : CurveModelData k Ω (fx k 𝒯.ρ' N)) {T₀ : ThetaVarietyData k Ω} {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω M.C.F)}
    {ι₀ : (Fin (2 * M.C.g) → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀}
    (MX : CurveModelData k Ω (fx k 𝒯.ρ N)) (m1 : MX.ok) {T₁ : ThetaVarietyData k Ω} {Φ₁ : MX.C.Frm} {dd₁ : MX.C.Dv → Ω}
    {η₁ : ↥(B.DegreeZeroDivisors Ω MX.C.F) →+ Additive Ωˣ} {i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω MX.C.F)}
    (m2 : MX.C.IsJacobianData (k0 k k Ω) T₁ Φ₁ dd₁ η₁ i₁)
    (φ : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l →+ B.Pic k (fx k 𝒯.ρ N))
    (hφ : ∀ x' x, 𝒯.IsKummerRelated l N x'.1 x ↔ φ x' = x) (n₁ : ℤ) {r : ℕ} (c : Fin (r + 1) → ℤ_[l])
    (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁) (e5 : HomomorphismIdentity₂ M T₀ i ι₀ MX T₁ i₁ φ n₁ u c)
    {h : ℕ} {T : ThetaVarietyData k Ω} (b1 : T.IsThetaVariety p k h) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (b4 : Pw k T₀ T ι pr) (n₂ : ℤ) (π : MX.C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (h2 : Mor k MX.C T π)
    (h4 : ∀ (A : T.M) (X' : T₁.M), n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) = ZarhinThetaJacobians.cl T₁ X' →
      HasThetaPullbackDatum MX.C T π A (i₁ X' : MX.C.Dv))
    (n₀ : ℤ) (C₂ : Cv k Ω) (j : C₂.F →ₐ[Ω] MX.C.F) (hC₂ : C₂.IsCurveModelWithThetaCharacteristic) (hMp : CommutesWithGaloisLifts k C₂ MX.C j)
    (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hMor₂ : Mor k C₂ T π₂) (hn₀ : n₀ ≠ 0) (hrel : ∀ V, n₀ • π V = π₂ (und j V))
    (Z : IntermediateField k 𝒯.T) (hZ : Z ≤ fx k 𝒯.ρ N) (jZ : Z →+* C₂.F) (eZ : B.HPlace k Z → C₂.CurvePlace₂)
    (hok : (⟨C₂, jZ, eZ⟩ : CurveModelData k Ω Z).ok)
    (hcomp : ∀ z : Z, j (jZ z) = MX.j (IntermediateField.inclusion hZ z)) (ε : ℤ) (hε : ε ≠ 0)
    (v : Fin (2 * M.C.g) → ℚ_[l]) (A : T.M) (D : B.HDiv k Z) (X : T₀.M)
    (D₀ : B.HDiv k (fx k 𝒯.ρ' N)) (x : B.Pic k (fx k 𝒯.ρ N))
    (hA : ZarhinThetaJacobians.cl T A = cv ι ι₀ c v) (hKc : HasThetaPullbackDatum C₂ T (ε • π₂) A (Finsupp.mapDomain eZ D))
    (hX : ZarhinThetaJacobians.cl T₀ X = ι₀ v) (hiX : (i X : M.C.Dv) = M.md D₀)
    (hKR : 𝒯.IsKummerRelated l N (QuotientAddGroup.mk D₀) x) :
    pu (IntermediateField.inclusion hZ) (QuotientAddGroup.mk D) = (ε * n₀ * n₂ * n₁) • x := by
  haveI : IsAlgClosed k := hU.2.1.isAlgClosed
  obtain ⟨χ, hKu, hKu2⟩ := hKR
  set x' : AddCommGroup.primaryComponent (B.Pic k (fx k 𝒯.ρ' N)) l :=
    ⟨_, PadicSections.G.KummerPrimaryClasses.kummerClass_mem_primaryComponent (K := K) hKu⟩ with hx'def
  have hx : φ x' = x := (hφ x' x).1 ⟨χ, hKu, hKu2⟩
  obtain ⟨a, ha⟩ := x'.2
  obtain ⟨D', hD'⟩ := QuotientAddGroup.mk_surjective (n₁ • φ x')
  have hD'a : l ^ a • D' ∈ Prin k (fx k 𝒯.ρ N) := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change l ^ a • (QuotientAddGroup.mk D' : B.Pic k (fx k 𝒯.ρ N)) = 0
    have hxa : l ^ a • x' = 0 := Subtype.ext ha
    rw [hD', smul_comm, ← map_nsmul, hxa, map_zero, smul_zero]
  have hdiv := PadicSections.G.ModelDegreeZeroDivisor.md_mem_div0_of_nsmul_mem_prin hU MX m1 D' (l ^ a) (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) hD'a
  set X' : T₁.M := i₁.symm ⟨_, hdiv⟩ with hX'def
  have hiX' : (i₁ X' : MX.C.Dv) = MX.md D' := by simp [X']
  have hId := e5 v x' D₀ D' X X' rfl hiX hX hD'.symm hiX'
  have hpr : ∀ t, pr t (ZarhinThetaJacobians.cl T A) = ι₀ ((c t : ℚ_[l]) • v) := by
    intro t
    show pr t ((A : ZarhinThetaJacobians.ThetaQuotientGroup T)) = _
    rw [show ((A : ZarhinThetaJacobians.ThetaQuotientGroup T)) = cv ι ι₀ c v from hA, cv, map_sum]
    simp only [b4.2.1, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hK1 : HasThetaPullbackDatum MX.C T π A (i₁ (n₂ • X') : MX.C.Dv) := by
    apply h4
    have e : ZarhinThetaJacobians.cl T₁ (n₂ • X') = n₂ • ZarhinThetaJacobians.cl T₁ X' := QuotientAddGroup.mk_zsmul _ X' n₂
    rw [e, hId]
    simp only [hpr]
  have hmd2 : (i₁ (n₂ • X') : MX.C.Dv) = MX.md (n₂ • D') := by
    rw [map_zsmul, AddSubgroup.coe_zsmul, hiX']
    exact (map_zsmul (Finsupp.mapDomain.addMonoidHom MX.e) n₂ D').symm
  rw [hmd2] at hK1
  have hMor₁ : Mor k MX.C T ((ε * n₀) • π) := PadicSections.G.MorphismMultiples.mor_zsmul b1 h2 _
  have hK2 : HasThetaPullbackDatum MX.C T ((ε * n₀) • π) A ((ε * n₀) • MX.md (n₂ • D')) :=
    PadicSections.G.MorphismMultiples.kc_zsmul_of_ne_zero hKtd hneg hp hU m1.2.1.1 b1 h2 hK1 _ (mul_ne_zero hε hn₀)
  have hmd3 : (ε * n₀) • MX.md (n₂ • D') = MX.md ((ε * n₀ * n₂) • D') := by
    change (ε * n₀) • (Finsupp.mapDomain.addMonoidHom MX.e) (n₂ • D') =
      (Finsupp.mapDomain.addMonoidHom MX.e) ((ε * n₀ * n₂) • D')
    rw [← map_zsmul, smul_smul]
  rw [hmd3] at hK2
  have hFZ : B.IsFunField k Z := hok.1
  have hFX : B.IsFunField k (fx k 𝒯.ρ N) := m1.1
  obtain ⟨D₁, hPu⟩ := hPuE k Z (fx k 𝒯.ρ N) hFZ hFX (IntermediateField.inclusion hZ) D
  obtain ⟨J, hJu, -, hJPu, -, -⟩ := hEx2 p k Ω hp hU C₂ MX.C hC₂.1 m1.2.1.1 C₂.g MX.C.g Z (fx k 𝒯.ρ N)
    hFZ hFX jZ eZ MX.j MX.e hok.2.2 m1.2.2 (IntermediateField.inclusion hZ)
  have hJj : j = J := (hJu j).1 (RingHom.ext fun z => hcomp z)
  have hPuJ := hJPu D D₁ hPu
  rw [← hJj] at hPuJ
  obtain ⟨hfin, hund, -⟩ := hMp0 p k k Ω hp hU C₂ MX.C hC₂.1 m1.2.1.1 j hMp
  have hK3 : HasThetaPullbackDatum MX.C T ((ε * n₀) • π) A (Finsupp.mapDomain MX.e D₁) :=
    hKth p k k Ω hp hU C₂ hC₂.1 h T b1 (ε • π₂) (PadicSections.G.MorphismMultiples.mor_zsmul b1 hMor₂ ε) MX.C j
      m1.2.1.1 hfin A _ _ _ hKc hPuJ (fun W V hWV => by
        have hV : und j W = V := Subtype.ext ((hund W).trans hWV)
        rw [Pi.smul_apply, mul_smul, hrel W, hV]
        rfl)
  have hb := ((hKtb p k k Ω hp hU MX.C m1.2.1.1 h T b1 _ hMor₁ A _ hK3).2 _).1 hK2
  have hb2 : MX.md (D₁ - (ε * n₀ * n₂) • D') ∈ Prin Ω MX.C.F := by
    have e : MX.md (D₁ - (ε * n₀ * n₂) • D') =
        Finsupp.mapDomain MX.e D₁ - MX.md ((ε * n₀ * n₂) • D') :=
      map_sub (Finsupp.mapDomain.addMonoidHom MX.e) _ _
    rw [e]; exact hb
  have hb3 := PrincipalDivisorModelDescent.principal_of_model_principal hU MX m1 _ hb2
  have hpu := (hPuP k Z (fx k 𝒯.ρ N) (fx k 𝒯.ρ N) inferInstance hFZ hFX hFX
    (IntermediateField.inclusion hZ) (AlgHom.id k _)).1 D D₁ hPu
  rw [hpu]
  have e2 : (QuotientAddGroup.mk D₁ : B.Pic k (fx k 𝒯.ρ N)) =
      (ε * n₀ * n₂) • (QuotientAddGroup.mk D' : B.Pic k (fx k 𝒯.ρ N)) := by
    rw [← QuotientAddGroup.mk_zsmul]; exact (QuotientAddGroup.eq_iff_sub_mem).2 hb3
  rw [e2, hD', smul_smul, hx]

end PadicSections.G.KummerClassLemma
