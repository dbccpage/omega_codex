import Mathlib
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LevelStability02
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.RationalPoints
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.GaloisHeckeCommutation
open ArtinGalois.Fam ArtinGaloisProofs.DoubleCosetLeftReps
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
variable {B : Base} {D : Datum B}

section place
variable (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) {γ : AbsGaloisRat}

theorem place_to (w : RamanujanSelberg.Pl D.K) :
    ∃ (w' : RamanujanSelberg.Pl D.K) (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K), ∀ g, a g w' = φ (g w) := by
  obtain ⟨w', ψ, h⟩ := ArtinGaloisProofs.LevelGaloisStability.places a.symm w
  refine ⟨w', ψ.symm, fun g => ?_⟩
  have e := h (a g)
  rw [RingEquiv.symm_apply_apply] at e
  rw [e, RingEquiv.symm_apply_apply]

theorem rel_place {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (hφ : ∀ g, a g w' = φ (g w))
    (hγ : GalK D γ) (ha : ∀ x : D.K, a (algebraMap D.K _ x) = algebraMap D.K _ (gRes D γ hγ x)) :
    ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w' := by
  refine ArtinGaloisProofs.LevelGaloisStability.rel_of φ fun x => ?_
  have h := hφ (algebraMap D.K _ x)
  rw [ha] at h
  exact h.symm

theorem mvF_eq {w w' : RamanujanSelberg.Pl D.K} {hγ : GalK D γ} (hr : ArtinGaloisProofs.LevelGaloisStability.Rel hγ w w') : mvF (D := D) γ w = w' := by
  obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over w
  have h0 : ∃ v, MapsPlaceTo₅ D γ w v := ⟨w', P, hP, hPw, ArtinGaloisProofs.LevelGaloisStability.rel_smul hr hPw⟩
  obtain ⟨Q, hQ, hQw, hQv⟩ := Classical.epsilon_spec h0
  exact HeightOneSpectrum.ext (hQv.symm.trans (ArtinGaloisProofs.LevelGaloisStability.rel_smul hr hQw))

def sig {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K) (γ : AbsGaloisRat) :
    GL (Fin D.N) (w.adicCompletion D.K) →* GL (Fin D.N) (w'.adicCompletion D.K) :=
  if FixesBaseFieldPointwise (B := B) γ then Matrix.GeneralLinearGroup.map φ.toRingHom
  else inverseTransposeHom₄.comp (Matrix.GeneralLinearGroup.map φ.toRingHom)

variable {w w' : RamanujanSelberg.Pl D.K} (φ : w.adicCompletion D.K ≃+* w'.adicCompletion D.K)

theorem sig_symm (x : GL (Fin D.N) (w'.adicCompletion D.K)) : sig φ γ (sig φ.symm γ x) = x := by
  unfold sig
  split_ifs with h
  · exact Units.ext (Matrix.ext fun i j => φ.apply_symm_apply _)
  · simp only [MonoidHom.comp_apply]
    rw [ArtinGaloisProofs.GaloisOperatorOnForms.map_thetaGL_comm₂, ArtinGaloisProofs.GaloisOperatorOnForms.thetaGL_involutive₂]
    exact Units.ext (Matrix.ext fun i j => φ.apply_symm_apply _)

theorem sig_inj : Function.Injective (sig φ γ) := fun x y h => by
  have := congrArg (sig φ.symm γ) h
  have e : ∀ x, sig φ.symm γ (sig φ γ x) = x := fun x => sig_symm (w := w') (w' := w) φ.symm x
  rwa [e, e] at this

theorem sig_mem_KO {x : GL (Fin D.N) (w.adicCompletion D.K)} (hx : x ∈ IntegralGeneralLinear₄ w D.N) : sig φ γ x ∈ IntegralGeneralLinear₄ w' D.N := by
  have h : ∀ y, y ∈ w.adicCompletionIntegers D.K → φ y ∈ w'.adicCompletionIntegers D.K := fun y hy =>
    ArtinGaloisProofs.LevelGaloisStability.map_le_one φ hy
  unfold sig
  split_ifs with ht
  · refine ⟨fun i j => h _ (hx.1 i j), fun i j => ?_⟩
    rw [← map_inv]; exact h _ (hx.2 i j)
  · simp only [MonoidHom.comp_apply]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · show ((Matrix.GeneralLinearGroup.map φ.toRingHom x)⁻¹).val j i ∈ _
      rw [← map_inv]; exact h _ (hx.2 j i)
    · rw [← map_inv, ← map_inv]
      show ((Matrix.GeneralLinearGroup.map φ.toRingHom x⁻¹)⁻¹).val j i ∈ _
      rw [← map_inv, inv_inv]; exact h _ (hx.1 j i)

theorem sig_reps {t0 : GL (Fin D.N) (w.adicCompletion D.K)} {Rb} (hR : IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 Rb) :
    IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w' D.N) (sig φ γ t0) (Rb.image (sig φ γ)) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨k, hk, k', hk', rfl⟩ := hR.1 x hx
    exact ⟨_, sig_mem_KO φ hk, _, sig_mem_KO φ hk', by rw [map_mul, map_mul]⟩
  · obtain ⟨k, hk, k', hk', rfl⟩ := hy
    have hd : InDoubleCoset₂ (IntegralGeneralLinear₄ w D.N) t0 (sig φ.symm γ k * t0 * sig φ.symm γ k') :=
      ⟨_, sig_mem_KO φ.symm hk, _, sig_mem_KO φ.symm hk', rfl⟩
    obtain ⟨x, ⟨hx, hxy⟩, huq⟩ := hR.2 _ hd
    have e : k * sig φ γ t0 * k' = sig φ γ (sig φ.symm γ k * t0 * sig φ.symm γ k') := by
      rw [map_mul, map_mul, sig_symm, sig_symm]
    refine ⟨sig φ γ x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
    · rw [e, ← map_inv, ← map_mul]; exact sig_mem_KO φ hxy
    · rintro z ⟨hz, hzy⟩
      obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hz
      refine congrArg _ (huq x' ⟨hx', ?_⟩)
      have h2 := sig_mem_KO (γ := γ) φ.symm hzy
      rw [e, ← map_inv, ← map_mul] at h2
      have e2 : ∀ x, sig φ.symm γ (sig φ γ x) = x := fun x => sig_symm (w := w') (w' := w) φ.symm x
      rwa [e2] at h2

theorem gA_loc_eq_loc_sig (hφ : ∀ g, a g w' = φ (g w)) (x : GL (Fin D.N) (w.adicCompletion D.K)) :
    gA D a γ (loc w D.N x) = loc w' D.N (sig φ γ x) := by
  refine adelicGroup_ext_localComponent fun u => ?_
  apply Units.ext
  ext i j
  by_cases hu : u = w'
  · subst hu
    rw [localComponent_loc_self, (ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply a φ hφ _ i j).1, localComponent_loc_self]
    unfold sig
    split_ifs with h
    · rfl
    · simp only [MonoidHom.comp_apply]
      refine congrArg _ ?_
      show φ ((x⁻¹).val j i) = ((Matrix.GeneralLinearGroup.map φ.toRingHom x)⁻¹).val j i
      rw [← map_inv]; rfl
  · obtain ⟨u0, ψ, hψ⟩ := ArtinGaloisProofs.LevelGaloisStability.places a u
    have hne : u0 ≠ w := by
      rintro rfl
      have h1 := hψ (a.symm (ArtinGaloisProofs.LevelGaloisStability.es w' 1))
      have h2 := hφ (a.symm (ArtinGaloisProofs.LevelGaloisStability.es w' 1))
      rw [RingEquiv.apply_symm_apply] at h1 h2
      rw [ArtinGaloisProofs.LevelGaloisStability.es_apply_of_ne _ _ hu] at h1
      rw [ArtinGaloisProofs.LevelGaloisStability.es_apply_self] at h2
      have h3 := ψ.injective (a₂ := 0) (by rw [← h1, map_zero])
      rw [h3, map_zero] at h2
      exact one_ne_zero h2
    rw [localComponent_loc_of_ne hu, (ArtinGaloisProofs.LevelGaloisStability.atW_gA_val_apply a ψ hψ _ i j).1, localComponent_loc_of_ne hne]
    simp [Matrix.one_apply, eq_comm, apply_ite ψ]
end place

section ev
variable {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)}

def IsLocalDoubleCosetOperator (w : RamanujanSelberg.Pl D.K) (t0 : GL (Fin D.N) (w.adicCompletion D.K))
    (ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) : Prop :=
  ∀ Rb, IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 Rb → ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ Rb, f.1 (g * loc w D.N x)

variable {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w)
include hw

theorem ev_of_one {t0 : GL (Fin D.N) (w.adicCompletion D.K)} {R0 : Finset (GL (Fin D.N) (w.adicCompletion D.K))}
    (hR0 : IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) t0 R0)
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : ∀ f g, (Rep.fn D ψ f).1 g = ∑ x ∈ R0, f.1 (g * loc w D.N x)) : IsLocalDoubleCosetOperator w t0 ψ := by
  intro Rb hRb f g
  rw [h]
  refine Finset.sum_bij (fun x hx => (hRb.2 x (hR0.1 x hx)).exists.choose) ?_ ?_ ?_ ?_
  · exact fun x hx => (hRb.2 x (hR0.1 x hx)).exists.choose_spec.1
  · intro x hx y hy he
    have s1 := (hRb.2 x (hR0.1 x hx)).exists.choose_spec.2
    have s2 := (hRb.2 y (hR0.1 y hy)).exists.choose_spec.2
    rw [he] at s1
    refine hR0.uniq hy hx ?_
    convert mul_mem (inv_mem s1) s2 using 1
    group
  · intro y hy
    obtain ⟨x, ⟨hx, hxy⟩, -⟩ := hR0.2 y (hRb.1 y hy)
    refine ⟨x, hx, hRb.uniq hy (hRb.2 x (hR0.1 x hx)).exists.choose_spec.1 ?_⟩
    convert mul_mem (hRb.2 x (hR0.1 x hx)).exists.choose_spec.2 hxy using 1
    group
  · intro x hx
    have hs := (hRb.2 x (hR0.1 x hx)).exists.choose_spec.2
    generalize (hRb.2 x (hR0.1 x hx)).exists.choose = y at hs ⊢
    conv_lhs => rw [← mul_inv_cancel_left y x, map_mul, ← mul_assoc]
    exact f_inv hw c W0 𝔞 f _ hs

theorem ev_of_isDoubleCosetOperatorOnReps (t0 : GL (Fin D.N) (w.adicCompletion D.K))
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (hψ : ∀ t, IsLocAt D w t0.val t → IsDoubleCosetOperatorOnReps D _ _ t LinearMap.id ψ) : IsLocalDoubleCosetOperator w t0 ψ := by
  obtain ⟨R0, h0, h1⟩ := exists_reps t0
  exact ev_of_one hw h0 (op_eval hw c W0 𝔞 t0 h0 h1 hψ)

omit hw in
theorem ev_conj_eq {t0 t1 : GL (Fin D.N) (w.adicCompletion D.K)}
    {ψ : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsLocalDoubleCosetOperator w t0 ψ) (hd : InDoubleCoset₂ (IntegralGeneralLinear₄ w D.N) t0 t1) : IsLocalDoubleCosetOperator w t1 ψ := by
  intro Rb hR
  refine h Rb ⟨fun x hx => ?_, fun y hy => hR.2 y ?_⟩
  · obtain ⟨k, hk, k', hk', rfl⟩ := hR.1 x hx
    exact inDoubleCoset_mul_right hk' (inDoubleCoset_mul_left hk hd)
  · obtain ⟨k, hk, k', hk', rfl⟩ := hy
    obtain ⟨l, hl, l', hl', rfl⟩ := hd
    exact ⟨k * l⁻¹, mul_mem hk (inv_mem hl), l'⁻¹ * k', mul_mem (inv_mem hl') hk', by group⟩

theorem ev_central {z t0 : GL (Fin D.N) (w.adicCompletion D.K)} (hz : ∀ g, z * g = g * z)
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsLocalDoubleCosetOperator w t0 ψ) (h' : IsLocalDoubleCosetOperator w z ψ') : IsLocalDoubleCosetOperator w (z * t0) (ψ ≫ ψ') := by
  obtain ⟨R0, h0, -⟩ := exists_reps t0
  have hR : IsDoubleCosetLeftReps (IntegralGeneralLinear₄ w D.N) (z * t0) (R0.image (z * ·)) := by
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨k, hk, k', hk', rfl⟩ := h0.1 x hx
      exact ⟨k, hk, k', hk', by rw [← mul_assoc k, ← hz k]; group⟩
    · obtain ⟨k, hk, k', hk', rfl⟩ := hy
      obtain ⟨x, ⟨hx, hxy⟩, huq⟩ := h0.2 (k * t0 * k') ⟨k, hk, k', hk', rfl⟩
      have e : k * (z * t0) * k' = z * (k * t0 * k') := by rw [← mul_assoc k, ← hz k]; group
      refine ⟨z * x, ⟨Finset.mem_image_of_mem _ hx, ?_⟩, ?_⟩
      · rw [e]; convert hxy using 1; group
      · rintro y ⟨hy, hyy⟩
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hy
        refine congrArg (z * ·) (huq x' ⟨hx', ?_⟩)
        rw [e] at hyy; convert hyy using 1; group
  refine ev_of_one hw hR fun f g => ?_
  rw [fn_comp, h' {z} (single_reps z hz).1, Finset.sum_singleton, h R0 h0,
    Finset.sum_image fun x _ y _ e => mul_left_cancel e]
  simp only [map_mul, mul_assoc]
end ev

end ArtinGaloisProofs.GaloisHeckeCommutation
