import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ArtinReciprocityRankOne.HeckeCharacterStatements
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.FormOfCharacter
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)

section gen
variable {K : Type} [Field K] [NumberField K]

theorem converse_heckeCharacter_of_heckeCharacter {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (h : IsUnitaryHeckeCharacter₆ c) : ArtinGalois.LocalGlobalCompatibilityInputs.IsUnitaryHeckeCharacter₇ c := h

theorem isCuspForm_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (h : IsUnitaryHeckeCharacter₆ c) : RamanujanSelberg.IsCuspForm (toG c) :=
  ArtinGaloisProofs.HeckeCharacterOfForm.isCuspForm_formOfCharacter (converse_heckeCharacter_of_heckeCharacter h)

theorem spherical_characterForm {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (h : IsUnitaryHeckeCharacter₆ c) : Sph (toG c) :=
  ArtinGaloisProofs.HeckeCharacterOfForm.spherical_formOfCharacter (converse_heckeCharacter_of_heckeCharacter h)

theorem characterForm_mul (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (g h : RamanujanSelberg.G K 1) : toG c (g * h) = toG c g * toG c h := by
  simp [toG]

theorem toG_dia_one_eq (c : (RamanujanSelberg.Ad K)ˣ →* Circle) (z : (RamanujanSelberg.Ad K)ˣ) : toG c (RamanujanSelberg.blockScalarDiagonal 1 z) = c z := by
  simp [toG, ArtinGaloisProofs.HeckeCharacterOfForm.det_diagonalUnit_fin_one]

theorem self_mem_formSpace {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (h1 : Sph φ) (h2 : RamanujanSelberg.IsCuspForm φ) : φ ∈ SatakeSpan φ :=
  Submodule.subset_span ⟨h1, h2, Eventually.of_forall fun _ _ h => h⟩

theorem cen_exists {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) : ∃ c, IsUnitaryHeckeCharacter₆ c ∧ Cen φ c := by
  obtain ⟨g0, hg0⟩ : ∃ g0, φ g0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hφ.ne (funext hc)
  obtain ⟨C, hC⟩ := hφ.bdd
  have descentField1 : ∀ z, ∃ a : ℂ, ∀ g, φ (RamanujanSelberg.blockScalarDiagonal n z * g) = a * φ g := hφ.cen
  choose a ha using descentField1
  have hav : ∀ z, a z = φ (RamanujanSelberg.blockScalarDiagonal n z * g0) / φ g0 := fun z => by rw [ha z g0, mul_div_cancel_right₀ _ hg0]
  have amul : ∀ x y, a (x * y) = a x * a y := fun x y => by
    have h := ha (x * y) g0
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄, mul_assoc, ha x, ha y] at h
    exact mul_right_cancel₀ hg0 (h.symm.trans (mul_assoc _ _ _).symm)
  have aone : a 1 = 1 := by
    have h := ha 1 g0
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_one₃, one_mul] at h
    exact (mul_right_cancel₀ hg0 ((one_mul _).trans h)).symm
  have apow : ∀ z (k : ℕ), a (z ^ k) = a z ^ k := fun z k => by
    induction k with
    | zero => simp [aone]
    | succ k ih => rw [pow_succ, amul, ih, pow_succ]
  have up : ∀ z, ‖a z‖ ≤ 1 := fun z => ArtinGaloisProofs.HeckeCharacterOfForm.bound_one (C := C / ‖φ g0‖) fun k => by
    have h := hC (RamanujanSelberg.blockScalarDiagonal n (z ^ k) * g0)
    have e := apow z k
    rw [ha, e, norm_mul, norm_pow] at h
    rwa [le_div_iff₀ (norm_pos_iff.2 hg0)]
  have nrm : ∀ z, ‖a z‖ = 1 := fun z => by
    have h3 : ‖a z⁻¹‖ * ‖a z‖ = 1 := by rw [← norm_mul, ← amul, inv_mul_cancel, aone, norm_one]
    exact le_antisymm (up z) (by nlinarith [norm_nonneg (a z), norm_nonneg (a z⁻¹), up z⁻¹])
  let c : (RamanujanSelberg.Ad K)ˣ →* Circle :=
    { toFun := fun z => ⟨a z, mem_sphere_zero_iff_norm.2 (nrm z)⟩
      map_one' := Circle.ext aone
      map_mul' := fun x y => Circle.ext (amul x y) }
  have hcv : ∀ z, (c z : ℂ) = a z := fun z => rfl
  refine ⟨c, ⟨?_, fun y => Circle.ext ?_⟩, fun z g => by rw [hcv]; exact ha z g⟩
  · have hc : Continuous fun z : (RamanujanSelberg.Ad K)ˣ => a z := by
      simp only [hav]
      exact (hφ.cont.comp (ArtinGaloisProofs.HeckeCharacterOfForm.continuous_diagonalUnit.mul continuous_const)).div_const _
    exact hc.subtype_mk _
  · rw [hcv, Circle.coe_one]
    have h := hφ.inv (RamanujanSelberg.blockScalarDiagonal n y) g0
    rw [ArtinGaloisProofs.HeckeCharacterOfForm.map_diagonalUnit, ha] at h
    exact mul_right_cancel₀ hg0 (h.trans (one_mul _).symm)

end gen

section place
variable {K : Type} [Field K] [NumberField K]

theorem emb_dia {A B : Type} [CommRing A] [CommRing B] (ι : A →ₙ+* B) (x : Aˣ) {n : ℕ} :
    RamanujanSelberg.emb ι (RamanujanSelberg.blockScalarDiagonal n x : GL (Fin n) A) = (RamanujanSelberg.blockScalarDiagonal n (ArtinGaloisProofs.HeckeCharacterOfForm.uu ι x) : GL (Fin n) B) := by
  refine Units.ext ?_
  ext a b
  by_cases h : a = b
  · subst h; simp [RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, ArtinGaloisProofs.HeckeCharacterOfForm.nonUnitalUnitsMap_val]
  · simp [RamanujanSelberg.emb, RamanujanSelberg.blockScalarDiagonal, h]

theorem dia_uF_eq_jFin_dia {n : ℕ} (v : RamanujanSelberg.Pl K) (x : (v.adicCompletion K)ˣ) :
    (RamanujanSelberg.blockScalarDiagonal n (uF v x) : RamanujanSelberg.G K n) = RamanujanSelberg.finitePlaceEmbedding v (RamanujanSelberg.blockScalarDiagonal n x) :=
  (emb_dia _ x).symm

theorem uF_map_mul (v : RamanujanSelberg.Pl K) (x y : (v.adicCompletion K)ˣ) : uF v (x * y) = uF v x * uF v y := by
  simp [uF, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_mul₄]

def localIdeleHom (v : RamanujanSelberg.Pl K) : (v.adicCompletion K)ˣ →* (RamanujanSelberg.Ad K)ˣ where
  toFun := uF v
  map_one' := by simp [uF, ArtinGaloisProofs.HeckeCharacterOfForm.diagonalUnit_one₃]
  map_mul' := uF_map_mul v

theorem det_jFin (v : RamanujanSelberg.Pl K) (g : GL (Fin 1) (v.adicCompletion K)) :
    GeneralLinearGroup.det (RamanujanSelberg.finitePlaceEmbedding v g) = uF v (GeneralLinearGroup.det g) := by
  conv_lhs => rw [ArtinGaloisProofs.HeckeCharacterOfForm.gl1 g]
  rfl

theorem ne_at {n : ℕ} {ψ : RamanujanSelberg.G K n → ℂ} (hne : ψ ≠ 0) : ∃ g, ψ g ≠ 0 := by
  by_contra hc; push Not at hc; exact hne (funext hc)

theorem cen_unit {n : ℕ} {ψ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hc : Cen ψ c) (hne : ψ ≠ 0) (v : RamanujanSelberg.Pl K)
    (hinv : ∀ k ∈ RamanujanSelberg.KO v n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g) (u : (v.adicCompletionIntegers K)ˣ) :
    c (uF v (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom u)) = 1 := by
  obtain ⟨g, hg⟩ := ne_at hne
  have hk : (RamanujanSelberg.blockScalarDiagonal n (Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom u) :
      GL (Fin n) (v.adicCompletion K)) ∈ RamanujanSelberg.KO v n := ⟨RamanujanSelberg.blockScalarDiagonal n u, ArtinGaloisProofs.HeckeCharacterOfForm.map_diagonalUnit _ _⟩
  have h := hinv _ hk g
  rw [← dia_uF_eq_jFin_dia, ← ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆, hc] at h
  exact Circle.ext (mul_right_cancel₀ hg (h.trans (one_mul _).symm))

theorem esymm_card (a : Multiset ℂ) : a.esymm a.card = a.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem cen_unif {n : ℕ} {ψ : RamanujanSelberg.G K n → ℂ} {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hc : Cen ψ c) (hne : ψ ≠ 0) {v : RamanujanSelberg.Pl K}
    {a : Multiset ℂ} (hs : RamanujanSelberg.Sat v ψ a) (ϖ : (v.adicCompletion K)ˣ) (hϖ : RamanujanSelberg.Unif v ϖ) :
    (c (uF v ϖ) : ℂ) = a.prod := by
  obtain ⟨g, hg⟩ := ne_at hne
  have h := hs.2.2 ϖ hϖ n le_rfl g
  rw [ArtinGaloisProofs.HeckeCharacterOfForm.hecke_cen v _ (fun k => ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆ _ _) ψ hs.2.1 g, ← dia_uF_eq_jFin_dia,
    ← ArtinGaloisProofs.HeckeCharacterOfForm.scalarMatrix_mul_comm₆, hc, Nat.sub_self, mul_zero, pow_zero, one_mul, ← hs.1, esymm_card] at h
  exact mul_right_cancel₀ hg h

end place
end ArtinGaloisProofs.F8B_hk2
