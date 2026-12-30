import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.LocalConjugation
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.CayleyCoordinates
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.PW DworkFamily.St
variable {k : Fld} [NumberField k] [IsCMField k]

theorem val_unitOfMatrix_of_isUnit_det {N : ℕ} (M : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad k)) (h : IsUnit M.det) : (GlobalChoices.un M).val = M := by
  unfold GlobalChoices.un
  rw [dif_pos ((Matrix.isUnit_iff_isUnit_det M).mpr h)]; rfl

def ux {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) : RamanujanSelberg.G k N := GlobalChoices.un (UnitriangularOfEntries₂ fun i j h => x ⟨(i, j), h⟩)

theorem val_unipotentOfEntries {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) : (ux x).val = UnitriangularOfEntries₂ fun i j h => x ⟨(i, j), h⟩ :=
  val_unitOfMatrix_of_isUnit_det _ (by rw [det_unitriangularOfEntries]; exact isUnit_one)

theorem map_unitriangularOfEntries {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (E : ∀ i j : Fin N, i < j → R) :
    (UnitriangularOfEntries₂ E).map f = UnitriangularOfEntries₂ fun i j h => f (E i j h) := by
  ext i j
  simp only [UnitriangularOfEntries₂, map_apply, of_apply]
  split_ifs <;> simp

theorem localComponent_unipotentOfEntries {N : ℕ} (w : RamanujanSelberg.Pl k) (x : QL.Tri N → RamanujanSelberg.Ad k) :
    (cpt w (ux x)).val = UnitriangularOfEntries₂ fun i j h => (x ⟨(i, j), h⟩).2 w := by
  show (ux x).val.map _ = _
  rw [val_unipotentOfEntries, map_unitriangularOfEntries]; rfl

theorem conj_unipotentOfEntries (g : GlobalChoices k) {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) :
    (g.bar (ux x)).val = UnitriangularOfEntries₂ fun i j h => g.c (x ⟨(i, j), h⟩) := by
  show (ux x).val.map _ = _
  rw [val_unipotentOfEntries, map_unitriangularOfEntries]; rfl

theorem localComponent_conj_unipotentOfEntries (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (x : QL.Tri N → RamanujanSelberg.Ad k) :
    (cpt w (g.bar (ux x))).val = UnitriangularOfEntries₂ fun i j h => (g.c (x ⟨(i, j), h⟩)).2 w := by
  show (g.bar (ux x)).val.map _ = _
  rw [conj_unipotentOfEntries, map_unitriangularOfEntries]; rfl

theorem cpt_act (g : GlobalChoices k) {N : ℕ} (w : RamanujanSelberg.Pl k) (x : QL.Tri N → RamanujanSelberg.Ad k) :
    (cpt w (g.act 1 (ux x))).val =
      (UnitriangularOfEntries₂ fun i j h => (x ⟨(i, j), h⟩).2 w)⁻¹ * UnitriangularOfEntries₂ fun i j h => (g.c (x ⟨(i, j), h⟩)).2 w := by
  unfold GlobalChoices.act
  rw [map_mul, map_mul, map_one, mul_one, Units.val_mul, map_inv, Matrix.coe_units_inv, localComponent_unipotentOfEntries, localComponent_conj_unipotentOfEntries]

def superdiagonalEntrySum {N : ℕ} {A : Type*} [AddCommMonoid A] (x : QL.Tri N → A) : A :=
  ∑ i : Fin N, ∑ j : Fin N, if h : i.val + 1 = j.val then x ⟨(i, j), show i < j by rw [Fin.lt_def]; omega⟩ else 0

theorem character_unipotentOfEntries (g : GlobalChoices k) {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) : ((g.Z N).χ (ux x) : ℂ) = g.ψ (superdiagonalEntrySum x) := by
  unfold Fix.χ
  rw [(g.hψ.1 N), val_unipotentOfEntries]
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i.val + 1 = j.val
  · rw [if_pos h, dif_pos h]
    simp only [UnitriangularOfEntries₂, of_apply]
    rw [if_neg (fun e => by subst e; omega), dif_pos (by rw [Fin.lt_def]; omega)]
  · rw [if_neg h, dif_neg h]

theorem bar_bar (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} (s : RamanujanSelberg.G k N) : g.bar (g.bar s) = s := by
  ext i j
  show g.c (g.c (s.val i j)) = _
  rw [cc hC g]

theorem act_one_mem_symmetricSpace_of_standardConj (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {N : ℕ} (u : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act 1 u) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act GlobalChoices.bar
  rw [map_mul, map_mul, map_one, mul_one, mul_one, map_inv]
  have : (GeneralLinearGroup.map g.c.toRingHom) ((GeneralLinearGroup.map g.c.toRingHom) u) = u := bar_bar hC g u
  rw [this]; group

end ArtinGaloisProofs.LocalOrbitalIntegrals
