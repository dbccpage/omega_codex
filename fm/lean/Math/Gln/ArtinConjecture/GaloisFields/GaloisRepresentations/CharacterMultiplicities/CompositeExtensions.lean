import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.RestrictedCharacters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.NearSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ClosedSpan.InducedBound
set_option autoImplicit false
open NumberField
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalParameterComposite
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section iso
variable {x : LocalCorrespondence.LF}
theorem isSum_iso {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ} {U U' : WD x n}
    (h : WD.IsSum V s U) (hi : U.Iso U') : WD.IsSum V s U' := by
  obtain ⟨hn, j, hj, hjj⟩ := h
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨hn, fun i => X.val * j i, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · have : ∀ i, LinearMap.range (X.val * j i).mulVecLin =
        (LinearMap.range (j i).mulVecLin).map X.val.mulVecLin := by
      intro i
      rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
    simp_rw [this, ← Submodule.map_iSup, hj, Submodule.map_top]
    rw [LinearMap.range_eq_top]
    intro y
    refine ⟨(X⁻¹ : GL (Fin n) ℂ).val *ᵥ y, ?_⟩
    simp [Matrix.mulVec_mulVec]
  · rw [← Matrix.mul_assoc, hXN, Matrix.mul_assoc, (hjj i).1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hXρ w, Matrix.mul_assoc, (hjj i).2 w, Matrix.mul_smul, Matrix.mul_assoc]

theorem iso_symm {n : ℕ} {U U' : WD x n} (hi : U.Iso U') : U'.Iso U := by
  obtain ⟨X, hXN, hXρ⟩ := hi
  refine ⟨X⁻¹, ?_, fun w => ?_⟩
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) hXN
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm
  · have := congrArg (fun M => (X⁻¹ : GL (Fin n) ℂ).val * M * (X⁻¹ : GL (Fin n) ℂ).val) (hXρ w)
    simp only [Matrix.mul_assoc] at this
    simpa [← Matrix.mul_assoc, Units.inv_mul, Units.mul_inv] using this.symm

theorem conj_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    B = X.val * A * (X⁻¹ : GL (Fin n) ℂ).val := by
  rw [← h, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

theorem conj_eq' {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ} (X : GL (Fin n) ℂ) (h : B * X.val = X.val * A) :
    A * (X⁻¹ : GL (Fin n) ℂ).val = (X⁻¹ : GL (Fin n) ℂ).val * B := by
  rw [conj_eq X h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mul]

theorem isRes_iso_left {y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V V₁ : WD x n} {U : WD y n}
    (hi : V.Iso V₁) (h : WD.IsRes e V U) : WD.IsRes e V₁ U := by
  obtain ⟨Y, hYN, hYρ⟩ := hi
  obtain ⟨X, hXN, hXρ⟩ := h
  refine ⟨X * Y⁻¹, ?_, fun w' w hw => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hXN, Matrix.mul_assoc, conj_eq' Y hYN, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hXρ w' w hw, Matrix.mul_assoc, conj_eq' Y (hYρ w), Matrix.mul_assoc]

theorem isRes_iso_right {y : LocalCorrespondence.LF} {n : ℕ} {e : LocalCorrespondence.Ext x y} {V : WD x n} {U U₂ : WD y n}
    (h : WD.IsRes e V U) (hi : U.Iso U₂) : WD.IsRes e V U₂ := by
  obtain ⟨Z, hZN, hZρ⟩ := hi
  obtain ⟨X, hXN, hXρ⟩ := h
  refine ⟨Z * X, ?_, fun w' w hw => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hZN, Matrix.mul_assoc, hXN, Matrix.mul_assoc]
  · rw [Units.val_mul, ← Matrix.mul_assoc, hZρ w', Matrix.mul_assoc, hXρ w' w hw, Matrix.mul_assoc]
end iso

def extComp {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) : LocalCorrespondence.Ext x z where
  f := e.f.comp j.f
  cont := e.cont.comp j.cont
  b := j.b.trans e.b
  comm a := by
    show e.b (j.b (algebraMap _ _ a)) = algebraMap _ _ (e.f (j.f a))
    rw [j.comm, e.comm]

theorem extComp_im {x y z : LocalCorrespondence.LF} (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) {g'' : z.W} {g' : y.W} {g : x.W}
    (h1 : e.Im g'' g') (h2 : j.Im g' g) : (extComp j e).Im g'' g := fun c => by
  show e.b (j.b (g.1.1 c)) = g''.1.1 (e.b (j.b c))
  rw [h2 c, h1 (j.b c)]

theorem extComp_over {k K M : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField M] (h1 : k ≤ K) (h2 : K ≤ M)
    {v : RamanujanSelberg.Pl k} {u : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl M} (j : LocalCorrespondence.Ext (lf v) (lf u)) (e : LocalCorrespondence.Ext (lf u) (lf w))
    (hj : letI := ArtinGalois.alg h1; j.Over) (he : letI := ArtinGalois.alg h2; e.Over) :
    letI := ArtinGalois.alg (h1.trans h2); (extComp j e).Over := by
  intro a
  show e.f (j.f _) = _
  rw [hj a, he]
  rfl

theorem ae_trans' {F : Type} [Field F] [NumberField F] {a b c : Dat F} (h1 : EqAtAlmostAllPlaces a b) (h2 : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c :=
  (h1.and h2).mono fun _ h m hm => (h.1 m hm).trans (h.2 m hm)

theorem ae_symm' {F : Type} [Field F] [NumberField F] {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a :=
  h.mono fun _ h m hm => (h m hm).symm

theorem layers_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K)
    {τ : RamanujanSelberg.RealIsobaricSum k} {SK : RamanujanSelberg.RealIsobaricSum K} (hlay : ArtinGalois.BrauerParameterFamilies.Layers k L τ)
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ))) : ArtinGalois.BrauerParameterFamilies.Layers K L SK := by
  intro M _ hM hl
  obtain ⟨SM, hSM, hae⟩ := hlay M (h1.trans hM) ⟨h1.trans hM, hl.2.1, hl.2.2⟩
  refine ⟨SM, hSM, ?_⟩
  have h3 : (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (res M (isobaricSumDatum SK)) (res M (letI := ArtinGalois.alg h1; res K (isobaricSumDatum τ)))) := by
    letI := ArtinGalois.alg hM; letI := ArtinGalois.alg h1
    exact ArtinGaloisProofs.e_s3.ae_res hAE
  rw [ArtinGaloisProofs.e_s3.res_res h1 hM] at h3
  letI := ArtinGalois.alg hM
  exact ae_trans' hae (ae_symm' h3)

theorem unrIn_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    {u : RamanujanSelberg.Pl k} {u' : RamanujanSelberg.Pl K} (hu' : letI := ArtinGalois.alg h1; u'.asIdeal.under (𝓞 k) = u.asIdeal)
    (h : ArtinGalois.BrauerParameterFamilies.UnrIn k L (h1.trans h2) u) : ArtinGalois.BrauerParameterFamilies.UnrIn K L h2 u' := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower (𝓞 k) (𝓞 K) (𝓞 L) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro P hP
  have hP' : P.asIdeal.under (𝓞 k) = u.asIdeal := by
    rw [← hu', ← hP]; rfl
  have he := h P hP'
  haveI : P.asIdeal.LiesOver u'.asIdeal := ⟨hP.symm⟩
  have ht := Ideal.ramificationIdx_tower (R := 𝓞 k) (S := 𝓞 K) (T := 𝓞 L) u'.asIdeal P.asIdeal
  rw [he] at ht
  exact (mul_eq_one.1 ht.symm).2

theorem galois_top {k K L : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField L] (h1 : k ≤ K) (h2 : K ≤ L)
    (hg : letI := ArtinGalois.alg (h1.trans h2); IsGalois k L) : letI := ArtinGalois.alg h2; IsGalois K L := by
  letI := ArtinGalois.alg h1; letI := ArtinGalois.alg h2; letI := ArtinGalois.alg (h1.trans h2)
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsGalois.tower_top_of_isGalois k K L

theorem ae_down {k K M : DworkFamily.St.Fld} [NumberField k] [NumberField K] [NumberField M] (h1 : k ≤ K) (hM : K ≤ M)
    {τ : RamanujanSelberg.RealIsobaricSum k} {SK : RamanujanSelberg.RealIsobaricSum K} {SM : RamanujanSelberg.RealIsobaricSum M}
    (hAE : letI := ArtinGalois.alg h1; EqAtAlmostAllPlaces (isobaricSumDatum SK) (res K (isobaricSumDatum τ))) (hae : letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum SK))) :
    letI := ArtinGalois.alg (h1.trans hM); EqAtAlmostAllPlaces (isobaricSumDatum SM) (res M (isobaricSumDatum τ)) := by
  have h3 : (letI := ArtinGalois.alg hM; EqAtAlmostAllPlaces (res M (isobaricSumDatum SK)) (res M (letI := ArtinGalois.alg h1; res K (isobaricSumDatum τ)))) := by
    letI := ArtinGalois.alg hM; letI := ArtinGalois.alg h1
    exact ArtinGaloisProofs.e_s3.ae_res hAE
  rw [ArtinGaloisProofs.e_s3.res_res h1 hM] at h3
  letI := ArtinGalois.alg hM
  exact ae_trans' hae h3

theorem isRes_comp (hIS : ArtinGalois.BrauerLocalParameter.ImSurj) {x y z : LocalCorrespondence.LF} {n : ℕ} (j : LocalCorrespondence.Ext x y) (e : LocalCorrespondence.Ext y z) {V : WD x n}
    {V' : WD y n} {U : WD z n} (h1 : WD.IsRes j V V') (h2 : WD.IsRes e V' U) : WD.IsRes (extComp j e) V U := by
  obtain ⟨X, hXN, hXρ⟩ := h1
  obtain ⟨Y, hYN, hYρ⟩ := h2
  refine ⟨Y * X, ?_, fun g'' g hg => ?_⟩
  · rw [Units.val_mul, ← Matrix.mul_assoc, hYN, Matrix.mul_assoc, hXN, Matrix.mul_assoc]
  · obtain ⟨g', hg'⟩ := hIS _ _ e g''
    have hj : j.Im g' g := fun c => by
      apply e.b.injective
      rw [hg' (j.b c)]
      exact hg c
    rw [Units.val_mul, ← Matrix.mul_assoc, hYρ g'' g' hg', Matrix.mul_assoc, hXρ g' g hj, Matrix.mul_assoc]

end ArtinGaloisProofs.LocalParameterComposite
