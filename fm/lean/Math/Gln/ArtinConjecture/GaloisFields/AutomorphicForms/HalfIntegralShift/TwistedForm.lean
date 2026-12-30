import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.InfinitesimalCharacter
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RankOneReciprocity.HeckeComplexConjugations
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.HeckeCharacterForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Matrix InfinitePlace.Completion
open ArtinGalois.Fam.F8B_hk2 (uF uC IsUnitaryHeckeCharacter₆ toG)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def twr (ρ : (RamanujanSelberg.Ad K)ˣ →* Circle) (φ : RamanujanSelberg.G K n → ℂ) : RamanujanSelberg.G K n → ℂ :=
  fun g => φ g * (ρ (GeneralLinearGroup.det g) : ℂ)

theorem character_toCuspForm_apply {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : IsUnitaryHeckeCharacter₆ ρ) (d : (RamanujanSelberg.Ad K)ˣ) :
    ArtinGaloisProofs.e_tw.chr (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm hρ) d = ρ d := by
  conv_lhs => rw [← ArtinGaloisProofs.e_tw.det_diagonal_embedding d]
  rw [ArtinGaloisProofs.e_tw.chr_det]
  simp [toG, ArtinGaloisProofs.e_tw.det_diagonal_embedding]

theorem characterTwist_eq_twist {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : IsUnitaryHeckeCharacter₆ ρ) (φ : RamanujanSelberg.G K n → ℂ) :
    twr ρ φ = ArtinGaloisProofs.e_tw.twist (ArtinGaloisProofs.F8B_hk2.isCuspForm_characterForm hρ) φ :=
  funext fun g => by rw [ArtinGaloisProofs.e_tw.twist, character_toCuspForm_apply hρ]; rfl

theorem isCuspForm_characterTwist {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} (hρ : IsUnitaryHeckeCharacter₆ ρ) {φ : RamanujanSelberg.G K n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) :
    RamanujanSelberg.IsCuspForm (twr ρ φ) := by
  rw [characterTwist_eq_twist hρ]; exact ArtinGaloisProofs.e_tw.cusp_twist _ h

variable [IsTotallyComplex K]

theorem eu_uC_eq_ite (w w' : InfinitePlace K) (z : ℂˣ) : eu w' (uC w (cx w) z) = if w' = w then z else 1 := by
  apply Units.ext
  show ringEquivComplexOfIsComplex (cx w') (((uC w (cx w) z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).1 w') = _
  rw [(archimedeanIdele_val w z).2 w']
  by_cases h : w' = w
  · subst h
    simp
  · simp [h]

theorem character_archimedeanIdele_eq_phase_zpow {ℓ : ℕ} {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} {k : InfinitePlace K → ℤ} (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a)
    (w : InfinitePlace K) (z : ℂˣ) : ρ (uC w (cx w) z) = ph z ^ k w := by
  rw [hρ _ (mem_G0.2 fun v => ?_), infinityTypeCharacter_val, Finset.prod_eq_single w]
  · rw [eu_uC_eq_ite, if_pos rfl]
  · intro w' _ h
    rw [eu_uC_eq_ite, if_neg h, map_one, _root_.one_zpow]
  · exact fun h => absurd (Finset.mem_univ w) h
  · have e : fv v (uC w (cx w) z) = 1 := Units.ext (by
      show (((uC w (cx w) z : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K).2) v = 1
      rw [(archimedeanIdele_val w z).1]; rfl)
    rw [e]; exact one_mem _

theorem e_cases (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (hE : Continuous E) :
    (∀ x, E x = ringEquivComplexOfIsComplex (cx w) x) ∨ (∀ x, E x = starRingEnd ℂ (ringEquivComplexOfIsComplex (cx w) x)) := by
  rcases Complex.ringHom_eq_id_or_conj_of_continuous (f := (((ringEquivComplexOfIsComplex (cx w)).symm.trans E) : ℂ →+* ℂ))
    (hE.comp (isometryEquivComplexOfIsComplex (cx w)).symm.continuous) with e | e
  · refine Or.inl fun x => ?_
    have := RingHom.congr_fun e (ringEquivComplexOfIsComplex (cx w) x)
    simp only [RingHom.coe_coe, RingEquiv.trans_apply, RingEquiv.symm_apply_apply, RingHom.id_apply] at this
    exact this
  · refine Or.inr fun x => ?_
    have := RingHom.congr_fun e (ringEquivComplexOfIsComplex (cx w) x)
    simp only [RingHom.coe_coe, RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at this
    exact this

theorem det_jInf (w : InfinitePlace K) (E : w.Completion ≃+* ℂ) (h : GL (Fin n) ℂ) (z : ℂˣ)
    (hz : (z : ℂ) - 1 = ringEquivComplexOfIsComplex (cx w) (E.symm ((GeneralLinearGroup.det h : ℂ) - 1))) :
    GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding w E h) = uC w (cx w) z := by
  apply Units.ext
  show _ = ((GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding (n := 1) w (ringEquivComplexOfIsComplex (cx w)) (RamanujanSelberg.blockScalarDiagonal 1 z)) : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)
  rw [RamanujanSelberg.infinitePlaceEmbedding, RamanujanSelberg.infinitePlaceEmbedding, ArtinGaloisProofs.e_tw.det_emb, ArtinGaloisProofs.e_tw.det_emb, ArtinGaloisProofs.e_tw.det_diagonal_embedding, hz]
  refine congrArg (1 + ·) (Prod.ext ?_ rfl)
  show Pi.single (M := fun w : InfinitePlace K => w.Completion) w (E.symm _) =
    Pi.single (M := fun w : InfinitePlace K => w.Completion) w ((ringEquivComplexOfIsComplex (cx w)).symm (ringEquivComplexOfIsComplex (cx w) _))
  rw [RingEquiv.symm_apply_apply]

theorem infinitesimalCharacter_characterTwist {ℓ : ℕ} {ρ : (RamanujanSelberg.Ad K)ˣ →* Circle} {k : InfinitePlace K → ℤ} (hρ : ∀ a ∈ G0 ℓ, ρ a = infinityTypeCharacter k a)
    {φ : RamanujanSelberg.G K n → ℂ} {τ : K →+* ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) :
    RamanujanSelberg.HasInfinitesimalCharacter τ (twr ρ φ) (l.map (· + ((if τ = (InfinitePlace.mk τ).embedding then k (InfinitePlace.mk τ)
      else -k (InfinitePlace.mk τ) : ℤ) : ℂ) / 2)) := by
  refine ⟨fun e => (ArtinGaloisProofs.FamilyCount.no_real _ (cx _) e).elim, fun E hE hEτ => ?_⟩
  refine infAt_char (j := RamanujanSelberg.infinitePlaceEmbedding _ E)
    (ψ := ((Circle.coeHom.comp ρ).comp GeneralLinearGroup.det)) (fun x => ?_) (h.2 E hE hEτ)
  show (ρ (GeneralLinearGroup.det (RamanujanSelberg.infinitePlaceEmbedding _ E x)) : ℂ) = _
  rcases e_cases (InfinitePlace.mk τ) E hE with e | e
  · have hτ : τ = (InfinitePlace.mk τ).embedding := RingHom.ext fun y => by rw [← hEτ y, e]; simp
    rw [if_pos hτ, det_jInf (InfinitePlace.mk τ) E x (GeneralLinearGroup.det x) (by rw [← e]; simp), character_archimedeanIdele_eq_phase_zpow hρ]
  · have hτ : τ ≠ (InfinitePlace.mk τ).embedding := fun h => by
      refine (InfinitePlace.isComplex_iff.1 (cx (InfinitePlace.mk τ))) ?_
      refine RingHom.ext fun y => ?_
      have := hEτ y
      rw [e, h] at this
      simpa using this
    rw [if_neg hτ, det_jInf (InfinitePlace.mk τ) E x (Units.map (starRingEnd ℂ).toMonoidHom (GeneralLinearGroup.det x)) (by
      show starRingEnd ℂ _ - 1 = _
      have := e (E.symm ((GeneralLinearGroup.det x : ℂ) - 1))
      rw [RingEquiv.apply_symm_apply] at this
      conv_rhs => rw [← Complex.conj_conj (ringEquivComplexOfIsComplex (cx (InfinitePlace.mk τ)) _), ← this]
      simp), character_archimedeanIdele_eq_phase_zpow hρ, phase_conj_eq_inv, _root_.inv_zpow, ← _root_.zpow_neg]

end ArtinGaloisProofs.HalfIntegralShiftReduction
