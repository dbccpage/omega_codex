import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameExistence.ThetaDivisorScalarMultiples
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part03

noncomputable section

open Classical

namespace PadicSections.G.NonconstantMorphism

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem core (hSw : JacobianGaloisAuxiliaryE) (hAu0 : CurveAutomorphismProperties) (hDe : DerivationStatement) (hKth : Kth) (hInducedJacobianMapProperty : InducedJacobianMapProperty) (hSw0 : JacobianGaloisAuxiliaryD) (hKtd : Ktd)
    (hKtb : Ktb) (hKtf : Ktf) (hneg : ThetaPullbackAlongNeg) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω)
    {C C' : Cv k Ω} (hC : C.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModelWithThetaCharacteristic)
    {T₀ : ThetaVarietyData k Ω} {Φ : C.Frm} {d : C.Dv → Ω} {η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ}
    {i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)} (hJ : C.IsJacobianData (k0 k k Ω) T₀ Φ d η i) (hT0 : T₀.IsThetaVariety p k C.g)
    {T₁ : ThetaVarietyData k Ω} {Φ₁ : C'.Frm} {d₁ : C'.Dv → Ω} {η₁ : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ}
    {i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)} (hJ₁ : C'.IsJacobianData (k0 k k Ω) T₁ Φ₁ d₁ η₁ i₁) (hT1 : T₁.IsThetaVariety p k C'.g)
    {r : ℕ} (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₁) (hu : ∀ t, u t ∈ ZarhinThetaJacobians.Hom k T₀ T₁)
    {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (hPw : Pw k T₀ T ι pr) (hPwK : PwK k T₀ T ι pr)
    (hNd : ∀ n : ℤ, n ≠ 0 → ∃ A : T.M, n • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) ≠ 0) :
    ∃ (n₂ : ℤ) (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), n₂ ≠ 0 ∧ Mor k C' T π ∧ (∃ V V' : C'.CurvePlace₂, π V ≠ π V') ∧
      (∀ (A : T.M) (X' : T₁.M), n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) = ZarhinThetaJacobians.cl T₁ X' →
        HasThetaPullbackDatum C' T π A (i₁ X' : C'.Dv)) ∧
      ∀ γ ∈ RationalAutomorphisms k C, ∀ γ₁ ∈ RationalAutomorphisms k C',
        (∀ (t : Fin (r + 1)) (X X₁ : T₀.M) (Y Y₁ : T₁.M),
          (i X₁ : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv) →
          (i₁ Y₁ : C'.Dv) = B.HDiv.push (ka γ₁) (i₁ Y : C'.Dv) →
          u t (ZarhinThetaJacobians.cl T₀ X) = ZarhinThetaJacobians.cl T₁ Y → u t (ZarhinThetaJacobians.cl T₀ X₁) = ZarhinThetaJacobians.cl T₁ Y₁) →
        ∀ (t : Fin (r + 1)) (V V' : C'.CurvePlace₂) (X X₁ : T₀.M), pr t (π V - π V') = ZarhinThetaJacobians.cl T₀ X →
          (i X₁ : C.Dv) = B.HDiv.push (ka γ) (i X : C.Dv) →
          pr t (π (B.HPlace.push (ka γ₁) V) - π (B.HPlace.push (ka γ₁) V')) = ZarhinThetaJacobians.cl T₀ X₁ := by
  have hsw := fun t => hSw p k k Ω hp hU C hC.1 C' hC hC' T₀ Φ d η i hJ T₁ Φ₁ d₁ η₁ i₁ hJ₁ hT0 hT1 (u t) (hu t)
  choose nn hnn ππ hMor hinf hiff using hsw
  set m : Fin (r + 1) → ℤ := fun t => ∏ s ∈ Finset.univ.erase t, nn s with hmdef
  set n₂ : ℤ := ∏ s, nn s with hn₂
  have hm : ∀ t, nn t * m t = n₂ := fun t => Finset.mul_prod_erase _ _ (Finset.mem_univ t)
  have hn₂0 : n₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hnn t)
  have hm0 : ∀ t, m t ≠ 0 := fun t => Finset.prod_ne_zero_iff.mpr (fun s _ => hnn s)
  set π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => ∑ t, ι t ((m t • ππ t) V) with hπdef
  have hMorπ : Mor k C' T π :=
    hPwK.2 C' (fun t => m t • ππ t) hC'.1 (fun t => PadicSections.G.MorphismMultiples.mor_zsmul hT0 (hMor t) (m t))
  have hprπ : ∀ t V, pr t (π V) = m t • ππ t V := by
    intro t V
    simp only [hπdef, map_sum, hPw.2.1, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply]
  have hK1 : ∀ (A : T.M) (X' : T₁.M), n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)) = ZarhinThetaJacobians.cl T₁ X' →
      HasThetaPullbackDatum C' T π A (i₁ X' : C'.Dv) := by
    intro A X' hA
    choose a ha using fun t => QuotientAddGroup.mk_surjective (pr t (ZarhinThetaJacobians.cl T A))
    choose X'' hX'' using fun t => QuotientAddGroup.mk_surjective (nn t • u t (ZarhinThetaJacobians.cl T₀ (a t)))
    have hk : ∀ t, HasThetaPullbackDatum C' T₀ (m t • ππ t) (a t) (m t • (i₁ (X'' t) : C'.Dv)) := fun t =>
      PadicSections.G.MorphismMultiples.kc_zsmul_of_ne_zero hKtd hneg hp hU hC'.1 hT0 (hMor t) ((hiff t (a t) (X'' t)).mp (hX'' t).symm)
        (m t) (hm0 t)
    have hclA : ZarhinThetaJacobians.cl T A = ∑ t, ι t (ZarhinThetaJacobians.cl T₀ (a t)) := by
      rw [← hPw.2.2 (ZarhinThetaJacobians.cl T A)]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ha t]
    have hcomp : ∀ t, pr t ∘ π = m t • ππ t := fun t => funext fun V => hprπ t V
    have hKs := (hPwK.1 C' π a A (fun t => m t • (i₁ (X'' t) : C'.Dv)) hC'.1 hMorπ hclA).2
      (fun t => by rw [hcomp t]; exact hk t)
    set Z : T₁.M := ∑ t, m t • X'' t with hZ
    have hiZ : (i₁ Z : C'.Dv) = ∑ t, m t • (i₁ (X'' t) : C'.Dv) := by
      simp [hZ, map_sum, map_zsmul]
    rw [← hiZ] at hKs
    have hclZ : ZarhinThetaJacobians.cl T₁ Z = ZarhinThetaJacobians.cl T₁ X' := by
      rw [← hA]
      show ((Z : T₁.M) : ZarhinThetaJacobians.ThetaQuotientGroup T₁) = _
      rw [hZ]
      simp only [QuotientAddGroup.mk_sum, QuotientAddGroup.mk_zsmul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hX'' t, smul_smul, mul_comm, hm t]
      rw [← ha t]
    have hΛ : Z - X' ∈ T₁.Λ := by
      have := (QuotientAddGroup.eq).1 hclZ
      have h2 : X' - Z ∈ T₁.Λ := by rw [sub_eq_neg_add]; exact this
      simpa using neg_mem h2
    have hP : (i₁ (Z - X') : C'.Dv) ∈ B.Prin Ω C'.F := (hJ₁.2.2.2.2.1 _).mp hΛ
    have hb := (hKtb p k k Ω hp hU C' hC'.1 h T hT π hMorπ A _ hKs).2 (i₁ X' : C'.Dv)
    refine hb.mpr ?_
    simpa [map_sub] using hP
  refine ⟨n₂, π, hn₂0, hMorπ, ?_, hK1, ?_⟩
  · by_contra hc
    push Not at hc
    obtain ⟨A, hA⟩ := hNd n₂ hn₂0
    obtain ⟨X', hX'⟩ := QuotientAddGroup.mk_surjective (n₂ • ∑ t, u t (pr t (ZarhinThetaJacobians.cl T A)))
    have hK := hK1 A X' hX'.symm
    have h0 : HasThetaPullbackDatum C' T π A 0 :=
      hKtf p k k Ω hp hU C' hC'.1 h T hT π hMorπ A (Or.inr ⟨π C'.inf, fun V => hc V C'.inf⟩)
    have hP : (0 : C'.Dv) - (i₁ X' : C'.Dv) ∈ B.Prin Ω C'.F :=
      ((hKtb p k k Ω hp hU C' hC'.1 h T hT π hMorπ A 0 h0).2 (i₁ X' : C'.Dv)).mp hK
    have hP' : (i₁ X' : C'.Dv) ∈ B.Prin Ω C'.F := by
      have := neg_mem hP
      simpa using this
    have hΛ : X' ∈ T₁.Λ := (hJ₁.2.2.2.2.1 X').mpr hP'
    apply hA
    rw [← hX']
    exact (QuotientAddGroup.eq_zero_iff X').mpr hΛ
  · intro γ hγ γ₁ hγ₁ hv t V V' X X₁ hX hX₁
    obtain ⟨Y, hY⟩ := QuotientAddGroup.mk_surjective (ππ t V - ππ t V')
    have he := equivariantJacobianMap_push_auxiliary hAu0 hDe hKth hInducedJacobianMapProperty hSw0 hKtd hKtb hneg hp hU hC hC' hJ hT0 γ γ₁ hγ hγ₁ hJ₁
      (u t) (hv t) (ππ t) (nn t) ⟨hMor t, hinf t, hnn t, hiff t⟩ V V' Y (DegreeZeroDivisorPushHom i (ka γ) Y) hY.symm
      (degreeZeroDivisorPushHom_spec i _ Y)
    rw [map_sub, hprπ, hprπ, ← smul_sub, he]
    rw [map_sub, hprπ, hprπ, ← smul_sub, ← hY] at hX
    rw [degreeZeroDivisorPushHom_eq i (ka γ) X X₁ hX₁, ← jacobianPushHom_cl hJ, ← jacobianPushHom_cl hJ, ← hX, map_zsmul]

end PadicSections.G.NonconstantMorphism
