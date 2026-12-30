import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.NonTorsionMap
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.GaloisActionOnJacobian

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsTransposeCurveMap {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (C C' : Cv k Ω) (T T' : ThetaVarietyData k Ω)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)) (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ) : Prop :=
  Mor k C' T π ∧ π C'.inf = 0 ∧ n ≠ 0 ∧
    ∀ (a : T.M) (X' : T'.M), n • v (ZarhinThetaJacobians.cl T a) = ZarhinThetaJacobians.cl T' X' ↔ HasThetaPullbackDatum C' T π a (i' X' : C'.Dv)

theorem exists_nonconstant_transpose_curveMap (hSw : JacobianGaloisAuxiliaryE) (hKtf : Ktf) (hKtb : Ktb) (p : ℕ) (k Ω : Type) [Field k] [Field Ω]
    [Algebra k Ω] (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C C' : Cv k Ω) (hC : C.IsCurveModelWithThetaCharacteristic) (hC' : C'.IsCurveModelWithThetaCharacteristic)
    (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)) (hJ : C.IsJacobianData (k0 k k Ω) T Φ d η i) (hT : T.IsThetaVariety p k C.g)
    (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)) (hJ' : C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i') (hT' : T'.IsThetaVariety p k C'.g)
    (v : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (hv : v ∈ ZarhinThetaJacobians.Hom k T T') (hNd : IsNonTorsionHom T T' v) :
    ∃ (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ), IsTransposeCurveMap C C' T T' i' v π n ∧ ∃ V V' : C'.CurvePlace₂, π V ≠ π V' := by
  obtain ⟨n, hn, π, hMor, hinf, hiff⟩ :=
    hSw p k k Ω hp hU C hC.1 C' hC hC' T Φ d η i hJ T' Φ' d' η' i' hJ' hT hT' v hv
  refine ⟨π, n, ⟨hMor, hinf, hn, hiff⟩, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨a, ha⟩ := hNd n hn
  obtain ⟨X', hX'⟩ := QuotientAddGroup.mk_surjective (n • v (ZarhinThetaJacobians.cl T a))
  have hK : HasThetaPullbackDatum C' T π a (i' X' : C'.Dv) := (hiff a X').mp hX'.symm
  have h0 : HasThetaPullbackDatum C' T π a 0 :=
    hKtf p k k Ω hp hU C' hC'.1 C.g T hT π hMor a (Or.inr ⟨π C'.inf, fun V => hc V C'.inf⟩)
  have hP : (0 : C'.Dv) - (i' X' : C'.Dv) ∈ B.Prin Ω C'.F :=
    ((hKtb p k k Ω hp hU C' hC'.1 C.g T hT π hMor a 0 h0).2 (i' X' : C'.Dv)).mp hK
  have hP' : (i' X' : C'.Dv) ∈ B.Prin Ω C'.F := by
    have := neg_mem hP
    simpa using this
  have hΛ : X' ∈ T'.Λ := (hJ'.2.2.2.2.1 X').mpr hP'
  apply ha
  rw [← hX']
  exact (QuotientAddGroup.eq_zero_iff X').mpr hΛ

theorem rm_inv_eq {Ω : Type} [Field Ω] (l s : ℕ) {G : Type} [Group G] (χ : G →* Ωˣ) (g : G) :
    rm l s χ g⁻¹ = rm l s χ g := by
  unfold rm
  simp [map_inv, inv_pow]

def TransposeCurveMapEquivariant : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
  ∀ (G G' : Type) [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G'), (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ ε : G → ℤ,
  (∀ g, ε g⁻¹ = ε g) →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' → T'.IsThetaVariety p k C'.g →
  ∀ v, IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v → IsNonTorsionHom T T' v →
  ∀ (π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (n : ℤ), IsTransposeCurveMap C C' T T' i' v π n →
    (∀ (g : G) (V V' : C'.CurvePlace₂) (X X₁ : T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
      (i X₁ : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv) →
      π (B.HPlace.push (ka (ρ' (φ g))) V) - π (B.HPlace.push (ka (ρ' (φ g))) V') = ZarhinThetaJacobians.cl T X₁) ∧
    ∀ (V V' : C'.CurvePlace₂) (X : T.M) (Xs : G → T.M), π V - π V' = ZarhinThetaJacobians.cl T X →
      (∀ g, (i (Xs g) : C.Dv) = B.HDiv.push (ka (ρ g)) (i X : C.Dv)) →
      ZarhinThetaJacobians.cl T (∑ g, ε g • Xs g) = Fintype.card G • ZarhinThetaJacobians.cl T X

def CurveMapOfSymmetricWeight : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i → T.IsThetaVariety p k C.g →
  ∀ (G G' : Type) [Group G] [Fintype G] [Group G'] (ρ : G →* (C.F ≃ₐ[Ω] C.F))
    (ρ' : G' →* (C'.F ≃ₐ[Ω] C'.F)) (φ : G →* G'), (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
  ∀ ε : G → ℤ,
  (∀ g, ε g⁻¹ = ε g) →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' → T'.IsThetaVariety p k C'.g →
  ∀ v, IsEquivariantJacobianMap C C' T T' i i' ρ ρ' φ ε v → IsNonTorsionHom T T' v → ∃ π, IsEquivariantCurveToJacobianMap C C' T i ρ ρ' φ ε π

theorem curveMapOfSymmetricWeight_of (hSw : JacobianGaloisAuxiliaryE) (hKtf : Ktf) (hKtb : Ktb) (he : TransposeCurveMapEquivariant) : CurveMapOfSymmetricWeight := by
  intro p k Ω _ _ _ hp hU C C' hC hC' T Φ d η i hJ hT G G' _ _ _ ρ ρ' φ hAu hAu' ε hε T' Φ' d' η' i' hJ' hT' v hv hNd
  obtain ⟨π, n, hSq, hnc⟩ := exists_nonconstant_transpose_curveMap hSw hKtf hKtb p k Ω hp hU C C' hC hC' T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT'
    v hv.1 hNd
  obtain ⟨h4, h5⟩ := he p k Ω hp hU C C' hC hC' T Φ d η i hJ hT G G' ρ ρ' φ hAu hAu' ε hε T' Φ' d' η' i' hJ' hT'
    v hv hNd π n hSq
  exact ⟨π, hSq.1, hSq.2.1, hnc, h4, h5⟩

theorem levelMorphismExists_of_curveMapOfSymmetricWeight (hJac : Jac) (h1 : NonTorsionJacobianMapExists) (h2 : CurveMapOfSymmetricWeight) (h3 : CurveMapPoints) :
    LevelMorphismExists := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 N hN 𝓕 h𝓕 μ θ hA hB m v s χ hs1 hsm hvm hχ hord
    𝓜 𝓩 h𝓜 h𝓩 j j' ρ ρ' φ hLk φm hφm act hact hZE _ _ x hx hNz
  have hp : p.Prime := Fact.out
  obtain ⟨T, ⟨Φ, d, η, i, hJ⟩, hT⟩ := hJac p k k Ω hp hU2 𝓜.C h𝓜.2.1
  obtain ⟨T', ⟨Φ', d', η', i', hJ'⟩, hT'⟩ := hJac p k k Ω hp hU2 𝓩.C h𝓩.2.1
  obtain ⟨w, hw, hwn⟩ := h1 p l K k hlp hK 𝒯 h𝒯 Ω hU1 hU2 N hN 𝓕 h𝓕 μ θ hA hB m v s χ hs1 hsm hvm hχ hord
    𝓜 𝓩 h𝓜 h𝓩 j j' ρ ρ' φ hLk φm hφm act hact hZE x hx hNz T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT'
  obtain ⟨-, -, hcov, hcov', -⟩ := hLk
  have hAu : ∀ g, ρ g ∈ RationalAutomorphisms k 𝓜.C := hcov.2.2.2.1
  have hAu' : ∀ g, ρ' g ∈ RationalAutomorphisms k 𝓩.C := hcov'.2.2.2.1
  obtain ⟨π, hπ⟩ := h2 p k Ω hp hU2 𝓜.C 𝓩.C h𝓜.2.1 h𝓩.2.1 T Φ d η i hJ hT _ _ ρ ρ' φ hAu hAu'
    (rm l s χ) (rm_inv_eq l s χ) T' Φ' d' η' i' hJ' hT' w hw hwn
  exact h3 p k Ω hp hU2 𝓜.C 𝓩.C h𝓜.2.1 h𝓩.2.1 T Φ d η i hJ hT _ _ ρ ρ' φ hAu hAu' (rm l s χ) π hπ


end PadicSections.G.Mv
