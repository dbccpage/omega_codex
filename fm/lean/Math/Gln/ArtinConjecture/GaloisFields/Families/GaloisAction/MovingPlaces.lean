import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.UniformiserChange
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.CochainIdentities
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AuxiliaryOperators.Compatibility
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.AdelicEquivalence
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.BlockDeterminantTransport
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.WeightPart
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.AdelicAutomorphismLocal
import Gln.ArtinConjecture.GaloisFields.Families.GaloisNebentypus.Invariance
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.LocalElements
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisPOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

structure Move (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) (hγ : GalK D γ)
    (w w' : RamanujanSelberg.Pl D.K) (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) : Prop where
  val : ∀ g : FiniteAdeleRing (𝓞 D.K) D.K, a g w' = φ (g w)
  ext : ∀ x : D.K, φ (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)

theorem move_ex {γ : AbsGaloisRat} {hγ : GalK D γ} {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K}
    (ha : AdExt D γ hγ a) (w : RamanujanSelberg.Pl D.K) : ∃ w' φ, Move a γ hγ w w' φ := by
  obtain ⟨w', e, _, he, hv⟩ := adLoc_holds B D γ hγ a ha w
  exact ⟨w', e, hv, he⟩

variable {γ : AbsGaloisRat} {hγ : GalK D γ} {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K}
  {w w' : RamanujanSelberg.Pl D.K} {φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K} (hm : Move a γ hγ w w' φ)
include hm

theorem Move.rel : ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w' := ArtinGaloisProofs.LevelGaloisStability.rel_of φ hm.ext

theorem Move.tgt {w'' : RamanujanSelberg.Pl D.K} {φ' : w.adicCompletion D.K ≃+* w''.adicCompletion D.K}
    (h' : ∀ g : FiniteAdeleRing (𝓞 D.K) D.K, a g w'' = φ' (g w)) : w' = w'' :=
  ArtinGaloisProofs.GaloisNebentypusLocal.src_inj a φ φ' hm.val h'

theorem Move.src {v : RamanujanSelberg.Pl D.K} {φ' : v.adicCompletion D.K ≃+* w'.adicCompletion D.K}
    (h' : Move a γ hγ v w' φ') : w = v := by
  refine ArtinGaloisProofs.GaloisNebentypusLocal.src_inj a.symm φ.symm φ'.symm (fun g => ?_) fun g => ?_
  · rw [RingEquiv.eq_symm_apply, ← hm.val, RingEquiv.apply_symm_apply]
  · rw [RingEquiv.eq_symm_apply, ← h'.val, RingEquiv.apply_symm_apply]

def dd (w : RamanujanSelberg.Pl D.K) (S : Fin D.N → Prop) (π : w.adicCompletion D.K) : Fin D.N → w.adicCompletion D.K :=
  fun j => if S j then (if Str D w then π else π⁻¹) else 1

theorem isLocAt_gA_diagonal {n : ℕ} (hw : D.LiesAbovePlaceSet₂ D.P w ∨ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (S : Fin D.N → Prop) {π : w.adicCompletion D.K}
    (hπ : π ≠ 0) {t : FiniteAdelicGL₁₁ D} (ht : IsLocAt D w (Matrix.diagonal (dd w S π)) t) :
    IsLocAt D w' (Matrix.diagonal (dd w' S (φ π))) (gA D a γ t) := by
  have hd : ∀ j, dd w S π j ≠ 0 := fun j => by unfold dd; split_ifs <;> simp [hπ]
  have hinv : (atW D w t)⁻¹.val = Matrix.diagonal (fun j => (dd w S π j)⁻¹) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [ht.1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun j => mul_inv_cancel₀ (hd j))
  have hs := ArtinGaloisProofs.LevelGaloisStability.str_cases hm.rel hw
  refine ⟨Matrix.ext fun i j => ?_, fun v hv => Units.ext (Matrix.ext fun i j => ?_)⟩
  · rw [(ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply a φ hm.val t i j).1]
    by_cases htr : FixesBaseFieldPointwise (B := B) γ
    · rw [if_pos htr, ht.1] at *
      rw [Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp only [hij, if_true, if_false, map_zero]
      unfold dd; split_ifs <;> simp_all
    · rw [if_neg htr] at hs
      rw [if_neg htr, hinv, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        simp only [if_true]
        unfold dd; split_ifs <;> simp_all
      · rw [if_neg hij, if_neg (Ne.symm hij), map_zero]
  · obtain ⟨v0, ψ, hψ⟩ := ArtinGaloisProofs.LevelGaloisStability.places a v
    have hne : v0 ≠ w := by
      rintro rfl
      exact hv (hm.tgt hψ).symm
    rw [(ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply a ψ hψ t i j).1, ht.2 v0 hne]
    split <;> simp [Matrix.one_apply, apply_ite ψ, eq_comm]

omit hm

theorem u0_mem {n cc : ℕ} {w' : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w') {ε : Fin D.N → w'.adicCompletion D.K}
    (hε : ∀ j, Valued.v (ε j) = 1) {u : FiniteAdelicGL₁₁ D} (hu : IsLocAt D w' (Matrix.diagonal ε) u) :
    u ∈ LevelSubgroup D n cc := by
  have h1 : (1 : FiniteAdelicGL₁₁ D) ∈ LevelSubgroupConditions D n cc := by rw [← (ArtinGaloisProofs.LevelSubgroupCompactOpen.main D n cc).1]; exact one_mem _
  refine Subgroup.subset_closure fun v => ?_
  by_cases hv : v = w'
  · subst hv
    have hinv : (atW D v u)⁻¹.val = Matrix.diagonal (fun j => (ε j)⁻¹) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hu.1, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun j => mul_inv_cancel₀ fun h => by simpa [h] using hε j)
    have hGO : atW D v u ∈ IntegralGeneralLinear₃ D v := by
      refine ⟨fun i j => ?_, fun i j => ?_⟩
      · rw [hu.1, Matrix.diagonal_apply]; split
        · exact (hε i).le
        · simp
      · rw [hinv, Matrix.diagonal_apply]; split
        · rw [map_inv₀, hε i, inv_one]
        · simp
    refine ⟨fun h => ?_, fun _ => ⟨hGO, fun i j hij => ?_⟩, fun h => ?_, fun _ => hGO⟩
    · obtain ⟨q, hq, hqv⟩ := h
      obtain ⟨q', hq', hqv'⟩ := hw
      exact absurd (ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D hqv hqv' ▸ hq') hq.2
    · rw [hu.1, Matrix.diagonal_apply, if_neg]
      · simp
      · rintro rfl; split at hij <;> omega
    · obtain ⟨i, hi⟩ := ArtinGaloisProofs.AuxiliaryPlaceOperator.rn_above h
      exact absurd hw (ArtinGaloisProofs.AuxiliaryPlaceOperator.not_P hi)
  · have := h1 v
    rw [map_one] at this
    rwa [hu.2 v hv]

theorem rn_good {k : ℕ} {hγ : GalK D γ} {φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K}
    (hm : Move a γ hγ w w' φ) {n : ℕ} (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) {t : FiniteAdelicGL₁₁ D} (ht : ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w k t) :
    ArtinGaloisProofs.AuxiliaryPlaceOperator.Good D w' k (gA D a γ t) := by
  obtain ⟨n', j, hj, e, he, hl⟩ := ht
  refine ⟨n', j, (ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK _ _).2 (by
    rw [ArtinGaloisProofs.LevelGaloisStability.dnF hm.rel]; exact (ArtinGaloisProofs.LevelGaloisStability.ov_iff_asIdeal_eq_dn D.hFK _ _).1 hj), φ.toRingHom.comp e, fun x => ?_, ?_⟩
  · show φ (e (algebraMap D.F _ x)) = _
    rw [he]
    show φ (algebraMap D.K _ _) = _
    rw [hm.ext]
    exact congrArg _ (Subtype.ext (ArtinGaloisProofs.LevelGaloisStability.mem_gal.1 hγ.1 _ x.2))
  · convert isLocAt_gA_diagonal hm (Or.inr hw) (fun j' => j'.val < k) (ArtinGaloisProofs.AuxiliaryPlaceOperator.unif_ne e) (t := t) (by
      convert hl using 4; unfold dd; split_ifs <;> rfl) using 4
    unfold dd; split_ifs <;> rfl

end ArtinGaloisProofs.GaloisPOperator
