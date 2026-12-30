import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.Statement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.JacobianStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.OrbitData
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.ProductMorphism
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.WeilPairingAdjunction.LatticeInvariance
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.GaloisOrbitStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionZeroCount.AbelJacobiStatement
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part11

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem adE_of (hMdJ : MdJ) (hGv : GenericValuesStatement) (hJG : ZarhinThetaJacobians.JacobianPointsPassToProducts) (hZo : ZeroLocusGaloisAction.TorsionSingleGaloisOrbit) (hZm : FixedAdjoinField.AbelJacobiIsMorphism)
    (hKm : CurvePairFourthProperty) (hKtb : Ktb) (hKtc : Ktc) (hKtf : Ktf) (hKti : Kti) (hKtj : Ktj) (hS2 : S2)
    (hDv : Dv) (productStatement₂ : ThetaProductStatement) : AdE := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd hT₁ h T hT u hu AJ₁ hAJ hπ m B B₁
    hpm hB hKc A₁ A hA₁ huA
  have hMd : C₁.IsCurveModelWithThetaCharacteristic := hMdJ p K k Ω hp hU C₁ hC₁ T₁ Φ₁ d₁ η₁ i₁ hJd hT₁
  obtain ⟨π₀, hπ₀, hAJ₀⟩ := hZm p K k Ω hp hU C₁ hMd T₁ hT₁ Φ₁ d₁ η₁ i₁ hJd
  have hAJe : AJ₁ = π₀ := funext fun V => by
    obtain ⟨y, hy, hiy⟩ := hAJ V
    obtain ⟨y', hy', hiy'⟩ := hAJ₀ V
    have : y = y' := i₁.injective (Subtype.ext (hiy.trans hiy'.symm))
    rw [hy, hy', this]
  have hMAJ : Mor k C₁ T₁ AJ₁ := hAJe ▸ hπ₀
  have hB₁ : B₁ ∈ T₁.TorsionPreimageSubgroup m := by
    have hkn := divisorRelation_nsmul hKtc hKtf hp hU C₁ hC₁ T hT _ hπ B _ hKc m
    have hmB : m • B ∈ T.Λ := hB
    have h0 := hKtf p K k Ω hp hU C₁ hC₁ h T hT _ hπ (m • B) (Or.inl hmB)
    have hb := ((hKtb p K k Ω hp hU C₁ hC₁ h T hT _ hπ (m • B) 0 h0).2 _).1 hkn
    have hb' : m • (i₁ B₁ : C₁.Dv) ∈ PadicSections.B.Prin Ω C₁.F := by
      have := (PadicSections.B.Prin Ω C₁.F).neg_mem hb
      rwa [zero_sub, neg_neg] at this
    show m • B₁ ∈ T₁.Λ
    rw [hJd.2.2.2.2.1 (m • B₁), map_nsmul]
    exact hb'
  set M := m ^ 2 with hMd'
  have hMm : M = m * m := sq m
  have hpM : ¬ p ∣ M := fun e => hpm (hp.dvd_of_dvd_pow e)
  have hsub : ∀ (T' : ThetaVarietyData K Ω) (X : T'.M), X ∈ T'.TorsionPreimageSubgroup m → X ∈ T'.TorsionPreimageSubgroup M := fun T' X hX => by
    show M • X ∈ T'.Λ
    rw [hMm, ← smul_smul]
    exact T'.Λ.nsmul_mem hX m
  obtain ⟨P, τ, z, E₁, hSt⟩ := exists_orbitData hGv hJG hp hU C₁ hMd T₁ hT₁ Φ₁ d₁ η₁ i₁ hJd
  obtain ⟨-, hP, hiz, -⟩ := id hSt
  obtain ⟨x₁, hx₁⟩ := (hDv p K k Ω hp hU C₁.g T₁ hT₁ M hpM).1 z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u (ZarhinThetaJacobians.cl T₁ x₁))
  have hAJP : AJ₁ P = ZarhinThetaJacobians.cl T₁ (M • x₁) := by
    obtain ⟨y, hy, hiy⟩ := hAJ P
    have : y = z := i₁.injective (Subtype.ext (hiy.trans hiz.symm))
    rw [hy, this]
    apply (QuotientAddGroup.eq).2
    simpa [sub_eq_neg_add] using hx₁
  have hTT : (T.prod T₁).IsThetaVariety p k (h + C₁.g) := productStatement₂ p K k Ω hp hU h C₁.g T T₁ hT hT₁
  have hπt := morphism_prod C₁ T T₁ _ _ hπ hMAJ
  have hKj := hKtj p K k Ω hp hU C₁ hC₁ C₁.g T₁ hT₁ AJ₁ hMAJ Φ₁ d₁ η₁ i₁ hJd hAJ B₁
  have hKt := hKti p K k Ω hp hU C₁ hC₁ h T hT _ hπ C₁.g T₁ hT₁ AJ₁ hMAJ B B₁ _ _ hKc hKj
  rw [add_neg_cancel] at hKt
  have hux0 : u (ZarhinThetaJacobians.cl T₁ (M • x₁)) = ZarhinThetaJacobians.cl T (M • x) := by
    show u (QuotientAddGroup.mk (M • x₁)) = QuotientAddGroup.mk (M • x)
    rw [QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, hx]
  have hπtP : (fun V => ZarhinThetaJacobians.jInl T T₁ ((u ∘ AJ₁) V) + ZarhinThetaJacobians.jInr T T₁ (AJ₁ V)) P =
      ZarhinThetaJacobians.cl (T.prod T₁) (M • (show (T.prod T₁).M from (x, x₁))) := by
    show ZarhinThetaJacobians.jInl T T₁ (u (AJ₁ P)) + ZarhinThetaJacobians.jInr T T₁ (AJ₁ P) = _
    rw [hAJP, hux0, jInl_add_jInr_class_eq_class_prod]
    rfl
  have key : ∀ A₁' ∈ T₁.TorsionPreimageSubgroup M, ∀ A' : T.M, u (ZarhinThetaJacobians.cl T₁ A₁') = ZarhinThetaJacobians.cl T A' →
      T.ee M A' B * T₁.ee M A₁' B₁ = 1 := by
    intro A₁' hA₁' A' huA'
    obtain ⟨σ, hσ, hσx⟩ := hZo p K k Ω hp hU C₁ hMd T₁ hT₁ Φ₁ d₁ η₁ i₁ P τ z E₁ hSt m hpm x₁ hx₁ A₁' hA₁'
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc =>
      hσ c (IntermediateField.subset_adjoin K _ (Or.inl hc))
    have hBB := (prod_mem_tn_iff T T₁ M B B₁).2 ⟨hsub T B hB, hsub T₁ B₁ hB₁⟩
    have hKm' := (hKm p K k Ω hp hU C₁ hC₁ (h + C₁.g) (T.prod T₁) hTT _ hπt M P
      (show (T.prod T₁).M from (x, x₁)) (show (T.prod T₁).M from (B, B₁)) 0 hpM hP hπtP hBB hKt).1
      (PadicSections.B.Prin Ω C₁.F).zero_mem σ hσ
    have hd1 : σ • x₁ - x₁ ∈ T₁.TorsionPreimageSubgroup M := by
      have e : σ • x₁ - x₁ = A₁' + (σ • x₁ - x₁ - A₁') := by abel
      rw [e]
      exact (T₁.TorsionPreimageSubgroup M).add_mem hA₁' (mem_torsion_of_mem_lattice T₁ M _ hσx)
    have hux : u (ZarhinThetaJacobians.cl T₁ (σ • x₁)) = ZarhinThetaJacobians.cl T (σ • x) := (hu x₁ x hx.symm).1 σ hσk
    have hA'M : A' ∈ T.TorsionPreimageSubgroup M := by
      show M • A' ∈ T.Λ
      apply (QuotientAddGroup.eq_zero_iff _).1
      show (M • QuotientAddGroup.mk A' : ZarhinThetaJacobians.ThetaQuotientGroup T) = 0
      rw [show (QuotientAddGroup.mk A' : ZarhinThetaJacobians.ThetaQuotientGroup T) = u (ZarhinThetaJacobians.cl T₁ A₁') from huA'.symm, ← map_nsmul]
      show u (QuotientAddGroup.mk (M • A₁')) = 0
      rw [(QuotientAddGroup.eq_zero_iff (N := T₁.Λ) (M • A₁')).2 hA₁', map_zero]
    have hd0 : σ • x - x - A' ∈ T.Λ := by
      apply (QuotientAddGroup.eq_iff_sub_mem).1
      show (QuotientAddGroup.mk (σ • x - x) : ZarhinThetaJacobians.ThetaQuotientGroup T) = QuotientAddGroup.mk A'
      rw [QuotientAddGroup.mk_sub]
      show ZarhinThetaJacobians.cl T (σ • x) - ZarhinThetaJacobians.cl T x = ZarhinThetaJacobians.cl T A'
      rw [← hux, ← huA', show ZarhinThetaJacobians.cl T x = u (ZarhinThetaJacobians.cl T₁ x₁) from hx, ← map_sub]
      congr 1
      apply (QuotientAddGroup.eq_iff_sub_mem).2
      exact hσx
    have hd : σ • x - x ∈ T.TorsionPreimageSubgroup M := by
      have e : σ • x - x = A' + (σ • x - x - A') := by abel
      rw [e]
      exact (T.TorsionPreimageSubgroup M).add_mem hA'M (mem_torsion_of_mem_lattice T M _ hd0)
    change (T.prod T₁).ee M (show (T.prod T₁).M from (σ • x - x, σ • x₁ - x₁))
      (show (T.prod T₁).M from (B, B₁)) = 1 at hKm'
    rw [weilPairing_prod T T₁ M _ _ _ _ hd (hsub T B hB) hd1 (hsub T₁ B₁ hB₁)] at hKm'
    rw [← weilPairing_eq_of_sub_mem_lattice hS2 hp hU T hT M hpM _ _ _ hA'M (hsub T B hB) hd0,
      ← weilPairing_eq_of_sub_mem_lattice hS2 hp hU T₁ hT₁ M hpM _ _ _ hA₁' (hsub T₁ B₁ hB₁) hσx]
    exact hKm'
  obtain ⟨A₁', hA₁'⟩ := (hDv p K k Ω hp hU C₁.g T₁ hT₁ m hpm).1 A₁
  obtain ⟨A', hA'⟩ := QuotientAddGroup.mk_surjective (u (ZarhinThetaJacobians.cl T₁ A₁'))
  have hA₁'M : A₁' ∈ T₁.TorsionPreimageSubgroup (m * m) := by
    show (m * m) • A₁' ∈ T₁.Λ
    rw [← smul_smul]
    have e : m • A₁' = A₁ + (m • A₁' - A₁) := by abel
    rw [e, smul_add]
    exact T₁.Λ.add_mem hA₁ (T₁.Λ.nsmul_mem hA₁' m)
  have k1 := key A₁' (hMm ▸ hA₁'M) A' hA'.symm
  have hAm : A ∈ T.TorsionPreimageSubgroup m := by
    show m • A ∈ T.Λ
    apply (QuotientAddGroup.eq_zero_iff _).1
    show (m • QuotientAddGroup.mk A : ZarhinThetaJacobians.ThetaQuotientGroup T) = 0
    rw [show (QuotientAddGroup.mk A : ZarhinThetaJacobians.ThetaQuotientGroup T) = u (ZarhinThetaJacobians.cl T₁ A₁) from huA.symm, ← map_nsmul]
    show u (QuotientAddGroup.mk (m • A₁)) = 0
    rw [(QuotientAddGroup.eq_zero_iff (N := T₁.Λ) (m • A₁)).2 hA₁, map_zero]
  have hmA' : m • A' - A ∈ T.Λ := by
    apply (QuotientAddGroup.eq_iff_sub_mem).1
    show (QuotientAddGroup.mk (m • A') : ZarhinThetaJacobians.ThetaQuotientGroup T) = QuotientAddGroup.mk A
    rw [QuotientAddGroup.mk_nsmul]
    show m • ZarhinThetaJacobians.cl T A' = ZarhinThetaJacobians.cl T A
    rw [← huA, show ZarhinThetaJacobians.cl T A' = u (ZarhinThetaJacobians.cl T₁ A₁') from hA', ← map_nsmul]
    congr 1
    show (QuotientAddGroup.mk (m • A₁') : ZarhinThetaJacobians.ThetaQuotientGroup T₁) = QuotientAddGroup.mk A₁
    exact (QuotientAddGroup.eq_iff_sub_mem).2 hA₁'
  have hA'mm : A' ∈ T.TorsionPreimageSubgroup (m * m) := by
    show (m * m) • A' ∈ T.Λ
    rw [← smul_smul]
    have e : m • A' = A + (m • A' - A) := by abel
    rw [e, smul_add]
    exact T.Λ.add_mem hAm (T.Λ.nsmul_mem hmA' m)
  obtain ⟨-, -, -, -, -, h6, -⟩ := hS2 p K k Ω hp hU h T hT m hpm
  obtain ⟨-, -, -, -, -, h6', -⟩ := hS2 p K k Ω hp hU C₁.g T₁ hT₁ m hpm
  rw [hMm, h6 m A' B hA'mm hB, h6' m A₁' B₁ hA₁'M hB₁] at k1
  rw [weilPairing_eq_of_sub_mem_lattice hS2 hp hU T hT m hpm _ _ _ hAm hB hmA',
    weilPairing_eq_of_sub_mem_lattice hS2 hp hU T₁ hT₁ m hpm _ _ _ hA₁ hB₁ hA₁'] at k1
  exact k1

end PadicSections.G.Mv
