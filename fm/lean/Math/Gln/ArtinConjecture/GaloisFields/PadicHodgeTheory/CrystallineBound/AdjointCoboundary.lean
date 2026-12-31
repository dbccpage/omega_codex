import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.CrystallineCoboundaries
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

theorem rF_tw_val_eq_smul {E : PadicHodge.PadicCoeffField p} {n : ℕ} (a : ℤ) (σ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E)) (g : PadicHodge.Γ p) :
    (PerfectRingCohomology.CrystallineLiftingDimension.rF (BreuilKisin.tw a σ) g).val =
      PadicHodge.G.toE E (algebraMap ℤ_[p] (PadicHodge.OE E) (BreuilKisin.PointClosedness.cz a g)) • (PerfectRingCohomology.CrystallineLiftingDimension.rF σ g).val := by
  refine Matrix.ext fun i k => ?_
  change PadicHodge.G.toE E ((BreuilKisin.tw a σ g).val i k) = _
  rw [BreuilKisin.PointClosedness.tw_val_apply, map_mul]
  rfl

theorem aO_apply_eq_conj (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (h : G) (hh : h δ = δ)
    (x : Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.aO E δ r₀ h x = (r₀ h).val * x * (r₀ h)⁻¹.val := by
  refine Matrix.ext fun i j => ?_
  change adM δ r₀ h x i j = _
  simp only [adM, hh, if_true, smul_eq_mul, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem cob_eq (E : Cf p) (δ : Qb) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (b κ : ℕ) (g : PadicHodge.Γ p)
    (hg : PadicHodge.res j g δ = δ) (x : Matrix (Fin p) (Fin p) (OE E)) :
    (ArtinGalois.Sel.aO E δ r₀ (PadicHodge.res j g) x - x).map (toE E) =
      (PerfectRingCohomology.CrystallineLiftingDimension.rF (rT E j r₀ b κ) g).val * x.map (toE E) * (PerfectRingCohomology.CrystallineLiftingDimension.rF (rT E j r₀ b κ) g)⁻¹.val - x.map (toE E) := by
  have hc : IsUnit (BreuilKisin.PointClosedness.cz (-((b * κ : ℕ) : ℤ)) g) := Units.isUnit _
  have hE : PadicHodge.G.toE E (algebraMap ℤ_[p] (PadicHodge.OE E) (BreuilKisin.PointClosedness.cz (-((b * κ : ℕ) : ℤ)) g)) ≠ 0 :=
    ((hc.map (algebraMap ℤ_[p] (PadicHodge.OE E))).map (PadicHodge.G.toE E)).ne_zero
  have e2 := rF_tw_val_eq_smul (-((b * κ : ℕ) : ℤ)) (rL E j r₀) g
  have einv := inv_smul_units _ _ _ hE e2
  rw [rT, e2, einv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hE, one_smul,
    aO_apply_eq_conj E δ r₀ _ hg, Matrix.map_sub _ (fun a b => map_sub _ a b), Matrix.map_mul, Matrix.map_mul]
  rfl

end ArtinGaloisProofs.CrystallineCocycleBound
