import Gln.ArtinConjecture.GaloisFields.PadicGroups.ConjugateTransport.WhittakerModels
import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.ContinuityPieces
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalEquationTransport

abbrev mG {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (n : ℕ) : GL (Fin n) A →* GL (Fin n) B :=
  Matrix.GeneralLinearGroup.map e.toRingHom

section ring
variable {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) {n : ℕ}

theorem mG_val_eq_map (g : GL (Fin n) A) : (mG e n g).val = g.val.map e := rfl

theorem mG_apply_symm_apply (g : GL (Fin n) B) : mG e n (mG e.symm n g) = g :=
  Units.ext (Matrix.ext fun i j => e.apply_symm_apply _)

theorem mG_symm_apply_apply (g : GL (Fin n) A) : mG e.symm n (mG e n g) = g :=
  Units.ext (Matrix.ext fun i j => e.symm_apply_apply _)

theorem mG_surjective : Function.Surjective (mG e n) := fun g => ⟨mG e.symm n g, mG_apply_symm_apply e g⟩

theorem map_mul' (L M : Matrix (Fin n) (Fin n) A) : (L * M).map e = L.map e * M.map e := by
  ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
end ring

section fld
variable {x y : LocalCorrespondence.LF} (e : y.K ≃+* x.K)

theorem det_map {n : ℕ} (M : Matrix (Fin n) (Fin n) y.K) : (M.map e).det = e M.det :=
  (RingHom.map_det e.toRingHom M).symm

theorem ev_comp {n : ℕ} (A : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) y.K) :
    LocalCorrespondence.ev (fun g => A (mG e n g)) M = LocalCorrespondence.ev A (M.map e) := by
  by_cases h : M.det = 0
  · have h' : (M.map e).det = 0 := by rw [det_map, h, map_zero]
    simp [LocalCorrespondence.ev, h, h']
  · have h' : (M.map e).det ≠ 0 := by rw [det_map]; exact (map_ne_zero e).2 h
    rw [LocalCorrespondence.ev, LocalCorrespondence.ev, dif_pos h, dif_pos h']
    congr 1
    exact Units.ext rfl

theorem tilde_comp {n : ℕ} (A : x.G n → ℂ) :
    LocalCorrespondence.tilde (fun g => A (mG e n g)) = fun g => LocalCorrespondence.tilde A (mG e n g) := by
  funext g
  unfold LocalCorrespondence.tilde
  rw [ev_comp, ← map_inv]
  rfl

theorem wnm_comp_mG {n : ℕ} (m : ℕ) (A : x.G n → ℂ) :
    LocalCorrespondence.partialLongWeylTranslate m (fun g => A (mG e n g)) = fun g => LocalCorrespondence.partialLongWeylTranslate m A (mG e n g) := by
  funext g
  unfold LocalCorrespondence.partialLongWeylTranslate
  rw [ev_comp, map_mul']
  congr 2
  ext a b
  simp only [Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem blk_map {n m j : ℕ} (h : y.G m) (u : Fin j × Fin m → y.K) :
    (LocalCorrespondence.blk n h u).map e = LocalCorrespondence.blk n (mG e m h) (fun p => e (u p)) := by
  ext a b
  simp only [Matrix.map_apply, LocalCorrespondence.blk, Matrix.of_apply]
  split_ifs <;> simp [mG_val_eq_map]

theorem continuous_mapGL₂ {n : ℕ} (hc : Continuous e) : Continuous (mG e n) := by
  apply Continuous.units_map
  exact continuous_id.matrix_map hc

def pI (hc : Continuous e) {n : ℕ} (σ : LocalCorrespondence.Irr x n) : LocalCorrespondence.Irr y n where
  V := σ.V
  π := σ.π.comp (mG e n)
  smooth a := (σ.smooth a).preimage (continuous_mapGL₂ e hc)
  irr := ArtinGaloisProofs.ConjugateCompletionIso.irr_comp σ.π (mG e n) (mG_surjective e) σ.irr

theorem pullbackIrr_action (hc : Continuous e) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (g : y.G n) (a : σ.V) :
    (pI e hc σ).π g a = σ.π (mG e n g) a := rfl

theorem psi_sum {n : ℕ} (ψ : AddChar x.K Circle) (u : y.G n) :
    ψ.compAddMonoidHom e.toAddMonoidHom (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0) =
      ψ (∑ i, ∑ j, if i.val + 1 = j.val then (mG e n u).val i j else 0) := by
  change ψ (e (∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0)) = _
  congr 1
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [mG_val_eq_map]

theorem comp_mapGL_mem_whittakerModel_pullback (hc : Continuous e) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (W : x.G n → ℂ)
    (hW : W ∈ σ.Wh ψ) : (fun g => W (mG e n g)) ∈ (pI e hc σ).Wh (ψ.compAddMonoidHom e.toAddMonoidHom) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ, a, fun u hu hd b => ?_, rfl⟩
  change Λ (σ.π (mG e n u) b) = _
  have hu' : (mG e n u).val.BlockTriangular id := fun i j hij => by
    change e (u.val i j) = 0; rw [hu hij, map_zero]
  have hd' : ∀ i, (mG e n u).val i i = 1 := fun i => by change e (u.val i i) = 1; rw [hd i, map_one]
  rw [hΛ _ hu' hd' b, psi_sum]
  rfl

theorem pI_inv (hc : Continuous e) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) (W : y.G n → ℂ)
    (hW : W ∈ (pI e hc σ).Wh (ψ.compAddMonoidHom e.toAddMonoidHom)) :
    ∃ W₀ ∈ σ.Wh ψ, W = fun g => W₀ (mG e n g) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨fun h => Λ (σ.π h a), ⟨Λ, a, fun u hu hd b => ?_, rfl⟩, rfl⟩
  have hu' : (mG e.symm n u).val.BlockTriangular id := fun i j hij => by
    change e.symm (u.val i j) = 0; rw [hu hij, map_zero]
  have hd' : ∀ i, (mG e.symm n u).val i i = 1 := fun i => by
    change e.symm (u.val i i) = 1; rw [hd i, map_one]
  have := hΛ _ hu' hd' b
  rw [pullbackIrr_action, mG_apply_symm_apply, psi_sum, mG_apply_symm_apply] at this
  exact this
end fld
end ArtinGaloisProofs.LocalEquationTransport
