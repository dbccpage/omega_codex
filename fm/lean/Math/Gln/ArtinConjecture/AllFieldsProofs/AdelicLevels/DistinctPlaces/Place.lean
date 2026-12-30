import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.ArtinMapLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.GaloisCentralCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DistinctPlacesSign
open ArtinSoluble ArtinSoluble.L NumberField IsDedekindDomain ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble.C.Zeta (pl)
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k]

theorem sgn_dec₀ (s : PadicAbsoluteGaloisGroup₂ p) : C.sgn (C.B.dec₀ s) = 1 := by
  simpa using C.sgn_dec 1 s

theorem sgn_eq_of_same (hk : ∀ g ∈ LimitField.ofField p k, C.sgn g = 1) (A B : 𝔾 p)
    (h : ∀ x : 𝓞 k, ‖C.B.j (toAbsoluteGalois p A ((x : k) : Qb))‖ < 1 ↔ ‖C.B.j (toAbsoluteGalois p B ((x : k) : Qb))‖ < 1) :
    C.sgn A = C.sgn B := by
  set Z := C.B.toZ with hZ
  have e : pl k (Z.inducedPlace (toAbsoluteGalois p A)) = pl k (Z.inducedPlace (toAbsoluteGalois p B)) := by
    refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
    refine (Z.ind_inducedPlace _ _).trans (Iff.trans ?_ (Z.ind_inducedPlace _ _).symm)
    rw [Op.CentralCharacterReciprocity.emb_eq, Op.CentralCharacterReciprocity.emb_eq]
    exact h x
  obtain ⟨σ, hσ, hs⟩ := L.Op.CentralCharacterReciprocity.exists_smul (Op.CentralCharacterReciprocity.under_iff.2 e) (Op.CentralCharacterReciprocity.under_iff.2 rfl)
  have e' : Z.inducedPlace (toAbsoluteGalois p B) = Z.inducedPlace (toAbsoluteGalois p A * σ⁻¹) := by rw [Z.inducedPlace_mul, inv_inv, hs]
  obtain ⟨s, hB⟩ := Z.inducedPlace_eq_iff _ _ |>.1 e'
  rw [Op.CentralCharacterReciprocity.loc_eq] at hB
  have hm : (C.B.dec₀ s * A)⁻¹ * B ∈ LimitField.ofField p k := by
    show toAbsoluteGalois p ((C.B.dec₀ s * A)⁻¹ * B) ∈ k.fixingSubgroup
    have : toAbsoluteGalois p ((C.B.dec₀ s * A)⁻¹ * B) = σ⁻¹ := by
      rw [map_mul, map_inv, map_mul, hB]; group
    rw [this]; exact inv_mem hσ
  have := hk _ hm
  rw [map_mul, map_inv, map_mul, sgn_dec₀, one_mul, inv_mul_eq_one] at this
  exact this

variable [IsCMField k]

theorem coe_complexConj (x : k) : ((IsCMField.complexConj k x : k) : Qb) = Qb.conj (x : Qb) := by
  apply Qb.toC.injective
  rw [Qb.toComplex_conj]
  exact IsCMField.complexEmbedding_complexConj k ((Qb.toC : Qb →+* ℂ).comp (algebraMap k Qb)) x

theorem not_mem_Sd {w : ℕ} {ι : PadicAlgCl p ≃+* ℂ} {Tw : ArtinGalois.FieldTowers.Tower2 k} {g₁ g : 𝔾 p} (hG : IsGround C k)
    (hT : IsWeightedTowerOfRank C k w ι Tw g₁) (hg : C.sgn g ≠ 1) {v : RamanujanSelberg.Pl k} (hv : IsPlaceInducedBy C k g v) : v ∉ Tw.Sd := by
  intro hvd
  have hk : ∀ g ∈ LimitField.ofField p k, C.sgn g = 1 := fun g h => (hG.le g h).2.2
  rcases (hT.sd v).1 hvd with h1 | ⟨v', h1, hc⟩
  · exact hg ((sgn_eq_of_same hk g g₁ fun x => (hv x).symm.trans (h1 x)).trans hT.v1.2.1)
  · refine hg ((sgn_eq_of_same hk g (g₁ * complexConjugation p) fun x => (hv x).symm.trans ?_).trans ?_)
    · let y : 𝓞 k := ⟨IsCMField.complexConj k (x : k), RingOfIntegers.isIntegral_coe x |>.map (IsCMField.complexConj k).toRingHom.toIntAlgHom⟩
      have hy : (x : k) = IsCMField.complexConj k (y : k) := (IsCMField.complexConj_apply_apply k (x : k)).symm
      rw [← hc y x hy, h1 y, map_mul, complexConjugation, toAbsGaloisRat_ofAbsGaloisRat]
      show ‖C.B.j (toAbsoluteGalois p g₁ ((IsCMField.complexConj k (x : k) : k) : Qb))‖ < 1 ↔ _
      rw [coe_complexConj]; rfl
    · rw [map_mul, hT.v1.2.1, hG.real, one_mul]

theorem norm_gal (γ : PadicAbsoluteGaloisGroup₂ p) (x : PadicAlgCl p) : ‖γ x‖ = ‖x‖ :=
  spectralNorm_eq_of_equiv γ x |>.symm

theorem stepWeights_map_neg (b κ : ℕ) : (ArtinGalois.Data.stepWeights b κ).map Neg.neg = ArtinGalois.Data.stepWeights b κ := by
  have h : (Finset.Icc (-(b : ℤ)) b).map (Equiv.neg ℤ).toEmbedding = Finset.Icc (-(b : ℤ)) b := by
    ext x; simp [Finset.mem_map_equiv]; omega
  unfold ArtinGalois.Data.stepWeights
  rw [Multiset.map_map]
  conv_rhs => rw [← h, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp

end ArtinAllFieldsProofs.DistinctPlacesSign
