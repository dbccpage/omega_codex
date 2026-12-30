import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilyModel.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.DeformationModelRings
open ArtinSoluble.Main IsLocalRing Polynomial

def castRankHom {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m = n) :
    Multiplicative (Fin m → ℤ_[p]) →ₜ* Multiplicative (Fin n → ℤ_[p]) := h ▸ ContinuousMonoidHom.id _

theorem toAdd_wmap_cast {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m = n) (x : Multiplicative (Fin m → ℤ_[p])) (i : Fin m) :
    (castRankHom h x).toAdd (Fin.cast h i) = x.toAdd i := by
  subst h; rfl

theorem castRankHom_weightMap_comp {p : ℕ} [Fact p.Prime] {m n : ℕ} (h : m = n) :
    (castRankHom (p := p) h).comp (castRankHom h.symm) = ContinuousMonoidHom.id _ := by
  subst h; rfl

theorem map_refl {R : Type} [CommRing R] (P : R[X]) : P.map (RingEquiv.refl R).toRingHom = P := by
  rw [RingEquiv.toRingHom_refl, Polynomial.map_id]

theorem K_le {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Ground Δ c} {S : ArtinSoluble.R.Setting B.p}
    (hS : G.Fits S) : (S.K : Subgroup (ArtinSoluble.𝔾 B.p)) ≤ ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D := fun g hg => (hS.K g).1 hg

theorem blocks_ex (hM : MarksEx) (hL : LocalCorrespondence.LLC) {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c)
    (hF : FamilyTheorems) {S : ArtinSoluble.R.Setting B.p} (hS : G.Fits S) (q : ArtinSoluble.Marked B.p) :
    ∃ t : G.fam.TT[X] × G.fam.TT[X] × ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c, q.w ∈ S.R → q.IsOver S.K → ∃ i w τ Φ,
      ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ ∧ G.fam.IsBlk w Φ t.1 t.2.1 ∧
      ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r ∧ ArtinGalois.Fam.IsDiamondElement c ar i w τ t.2.2 := by
  by_cases h : q.w ∈ S.R ∧ q.IsOver S.K
  · obtain ⟨i, w, τ, Φ, hov, hmk⟩ := hM G hF hS q h.1 h.2
    obtain ⟨⟨Hp, Hm, hb⟩, hd⟩ := hF.f8_2a _ _ _ _ _ G.fam i w hov Φ (fun n => (hmk.1 n).2)
    obtain ⟨ar, ε, r, hl⟩ := hL.2.2.1
    obtain ⟨δ, hδ⟩ := hd ar ε r hl τ (fun n => (hmk.1 n).1)
    exact ⟨(Hp, Hm, δ), fun _ _ => ⟨i, w, τ, Φ, hov, hmk, hb, ar, ε, r, hl, hδ⟩⟩
  · exact ⟨(0, 0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

set_option maxHeartbeats 800000 in
theorem build {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} (G : Ground Δ c) {S : ArtinSoluble.R.Setting B.p}
    (hS : G.Fits S)
    (hTn : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal G.fam.TT) (hT0 : CharZero G.fam.TT) (zp : ℤ_[B.p] →+* G.fam.TT)
    (hTr : haveI := hTn; CharP (ResidueField G.fam.TT) B.p ∧ Finite (ResidueField G.fam.TT))
    (hWc : ArtinSoluble.CA.IsCNL G.fam.HeckeRingScalarExtension) (hWl : IsLocalHom G.fam.toW) (hWi : Function.Injective G.fam.toW)
    (hOn : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal c.O) (hO0 : CharZero c.O) (hOc : haveI := hOn; CharP (ResidueField c.O) B.p)
    (H : ArtinSoluble.Place B.p → G.fam.TT[X])
    (hH1 : ∀ v w, ArtinSoluble.Place.ofSeq B.p v ∉ S.pR → (∀ n, ArtinGalois.Fam.Lies (v n).ideal (w n)) →
      H (ArtinSoluble.Place.ofSeq B.p v) = G.fam.FamilyHeckePolynomial w)
    (hH2 : ∀ w, ∀ g ∈ S.K, H (g • w) = H w)
    (ψ : ZMod B.p → ArtinSoluble.𝔾 B.p → c.Oˣ)
    (hψ1 : ∀ j, ∀ g ∈ S.kF, ∀ h ∈ S.kF, ψ j (g * h) = ψ (S.act h j) g * ψ j h)
    (hψ2 : ∀ g ∈ S.kF, S.rot g = 0 → (ψ 0 g : c.O) = G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g))
    (ζ : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D →* G.fam.TTˣ) (hζ : G.fam.IsCen ζ)
    (t : ArtinSoluble.Marked B.p → G.fam.TT[X] × G.fam.TT[X] × ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c)
    (ht : ∀ q : ArtinSoluble.Marked B.p, q.w ∈ S.R → q.IsOver S.K → ∃ i w τ Φ,
      ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ ∧ G.fam.IsBlk w Φ (t q).1 (t q).2.1 ∧
      ∃ ar ε r, LocalCorrespondence.IsLocalLanglandsData ar ε r ∧ ArtinGalois.Fam.IsDiamondElement c ar i w τ (t q).2.2) :
  ∃ (Y : ArtinSoluble.R.Family S) (e : Y.𝕋 ≃+* G.fam.TT) (eW : Y.𝕋W ≃+* G.fam.HeckeRingScalarExtension) (eO : Y.O ≃+* c.O),
    (∀ t, eW (algebraMap Y.𝕋 Y.𝕋W t) = G.fam.toW (e t)) ∧
    (∀ v w, ArtinSoluble.Place.ofSeq B.p v ∉ S.pR → (∀ n, ArtinGalois.Fam.Lies (v n).ideal (w n)) →
      (Y.H (ArtinSoluble.Place.ofSeq B.p v)).map e.toRingHom = G.fam.FamilyHeckePolynomial w) ∧
    (∀ w, ∀ g ∈ S.K, Y.H (g • w) = Y.H w) ∧
    (∀ q : ArtinSoluble.Marked B.p, q.w ∈ S.R → q.IsOver S.K → ∃ i w τ Φ, ArtinGalois.Fam.OvR G.D i w ∧ G.Marks q w τ Φ ∧
      G.fam.IsBlk w Φ ((Y.Hplus q).map e.toRingHom) ((Y.Hminus q).map e.toRingHom) ∧
      ∃ ar ε r δ, LocalCorrespondence.IsLocalLanglandsData ar ε r ∧ ArtinGalois.Fam.IsDiamondElement c ar i w τ δ ∧ e (Y.δ q) = algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) _ δ) ∧
    (∃ ζ, G.fam.IsCen ζ ∧ ∀ (g : S.GK) (g' : ArtinGalois.Fam.FamilyThroughAnchor.GaloisSubgroupOfK G.D), g.1 = g'.1 → e (Y.central g) = ζ g') ∧
    ∃ toAxisHom : S.W →ₜ* G.A.Wax, (∀ x i, (toAxisHom x).toAdd (Fin.cast hS.d i) = x.toAdd i) ∧
      (∀ t, ArtinSoluble.Iwasawa.push c.O toAxisHom (ArtinSoluble.Iwasawa.mapCoeff _ eO.toRingHom (Y.axis t)) = G.axis.α (e t)) ∧
      (∀ g ∈ S.kF, S.rot g = 0 → eO (Y.ψ 0 g) = G.A.psiIntegral c (ArtinSoluble.toAbsoluteGalois B.p g)) := by
  have hfa : FaithfulSMul G.fam.TT G.fam.HeckeRingScalarExtension := (faithfulSMul_iff_algebraMap_injective _ _).mpr hWi
  have hlh : IsLocalHom (algebraMap G.fam.TT G.fam.HeckeRingScalarExtension) := hWl
  let Y : ArtinSoluble.R.Family S :=
    { 𝕋 := G.fam.TT
      isNormalCompleteNoetherianLocal₂ := hTn
      charZero := hT0
      algebra := zp.toAlgebra
      charP := hTr.1
      finite := hTr.2
      𝕋W := G.fam.HeckeRingScalarExtension
      isCompleteNoetherianLocalW := hWc
      isLocalHomW := hlh
      faithfulW := hfa
      H := H
      Hplus := fun q => (t q).1
      Hminus := fun q => (t q).2.1
      δ := fun q => algebraMap (ArtinGalois.Fam.WeightDiamondIwasawaAlgebra G.D c) G.fam.TT (t q).2.2
      central := ζ.comp (Subgroup.inclusion (K_le hS))
      Θ := fun _ _ => 0
      O := c.O
      isNormalCompleteNoetherianLocalO := hOn
      charZeroO := hO0
      charPResidueField := hOc
      axis := (ArtinSoluble.Iwasawa.push c.O (castRankHom hS.d.symm)).toRingHom.comp G.axis.α
      ψ := ψ
      ψ_mul := hψ1 }
  refine ⟨Y, RingEquiv.refl _, RingEquiv.refl _, RingEquiv.refl _, fun _ => rfl, ?_, hH2, ?_, ?_,
    castRankHom hS.d, toAdd_wmap_cast hS.d, ?_, ?_⟩
  · intro v w hv hw
    exact (map_refl _).trans (hH1 v w hv hw)
  · intro q h1 h2
    obtain ⟨i, w, τ, Φ, hov, hmk, hb, ar, ε, r, hl, hδ⟩ := ht q h1 h2
    refine ⟨i, w, τ, Φ, hov, hmk, ?_, ar, ε, r, (t q).2.2, hl, hδ, rfl⟩
    rw [map_refl, map_refl]
    exact hb
  · refine ⟨ζ, hζ, fun g g' h => ?_⟩
    change ((ζ (Subgroup.inclusion (K_le hS) g) : G.fam.TT)) = ζ g'
    congr 2
    exact Subtype.ext h
  · intro x
    change ArtinSoluble.Iwasawa.push c.O (castRankHom hS.d) (ArtinSoluble.Iwasawa.mapCoeff _ (RingEquiv.refl c.O).toRingHom
      (ArtinSoluble.Iwasawa.push c.O (castRankHom hS.d.symm) (G.axis.α x))) = G.axis.α x
    rw [RingEquiv.toRingHom_refl, ArtinSoluble.Iwasawa.mapCoeff_id, ArtinSoluble.Iwasawa.push_push, castRankHom_weightMap_comp, ArtinSoluble.Iwasawa.push_id]
  · intro g hg hr
    exact hψ2 g hg hr

theorem assemble (hT : RingsT) (hW : RingsW) (hO : RingsO) (hH : HeckePolynomialOnPlaces) (hM : MarksEx) (hL : LocalCorrespondence.LLC) (hP : PsiEx) :
    ArtinGalois.J3.F_R_model_Y := by
  unfold ArtinGalois.J3.F_R_model_Y
  intro B Δ c G Bz hF _ S hS
  have hT' := hT G hF
  have hO' := hO c hF
  have hH' := hH G hF hS
  have hP' := hP G hF hS
  have hW' := hW G hF
  have hC := (hF.f8_2b _ _ _ _ _ G.fam).1.exists
  have hB := blocks_ex hM hL G hF hS
  exact build G hS hT'.choose hT'.choose_spec.1 (Classical.choice hT'.choose_spec.2.1) hT'.choose_spec.2.2
    hW'.1 hW'.2.1 hW'.2.2 hO'.choose hO'.choose_spec.1 hO'.choose_spec.2 hH'.choose hH'.choose_spec.1
    hH'.choose_spec.2 hP'.choose hP'.choose_spec.1 hP'.choose_spec.2 hC.choose hC.choose_spec
    (fun q => (hB q).choose) (fun q => (hB q).choose_spec)

end ArtinGaloisProofs.DeformationModelRings
