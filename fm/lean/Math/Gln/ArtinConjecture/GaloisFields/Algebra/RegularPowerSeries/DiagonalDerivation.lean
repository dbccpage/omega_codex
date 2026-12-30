import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.DerivationOnQuotient
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing ArtinGalois.FA
namespace ArtinGaloisProofs.F8A_setup

section Delta
variable (O : Type) [CommRing O] (m f : ℕ) [NeZero f]

lemma Psi_span_le :
    (Ideal.span ((fun v => (X v : B0 O m f)) '' {v | v.2 ≠ 0})).map (Psi O m f) ≤
      RingHom.ker (diag O m f) := by
  rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
  rintro _ ⟨v, hv, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, RingHom.mem_ker, Psi_X]
  exact diag_changedVariable_eq_zero O m f v hv

lemma diag_Psi (y : B0 O m f) : diag O m f (Psi O m f y) = killCompl (R := O) (e0 m f) y := by
  have h1 := sub_rename_killCompl_mem (e0 m f) y
  rw [range_e0] at h1
  have h2 := Psi_span_le O m f (Ideal.mem_map_of_mem (Psi O m f) h1)
  rw [RingHom.mem_ker] at h2
  have e : y = (y - rename (e0 m f) (killCompl (R := O) (e0 m f) y)) +
      rename (e0 m f) (killCompl (R := O) (e0 m f) y) := by ring
  conv_lhs => rw [e]
  rw [map_add, map_add, Psi_rename_e0, diag_rename_e0]
  rw [h2, zero_add]

lemma kill_pderiv (i : Fin m) (y : B0 O m f) :
    killCompl (R := O) (e0 m f) (CompatibilityTheory.MvPowerSeries.pderiv O (i, 0) y) = CompatibilityTheory.MvPowerSeries.pderiv O i (killCompl (R := O) (e0 m f) y) := by
  ext d
  rw [coeff_killCompl, coeff_pderiv, coeff_pderiv, coeff_killCompl, Finsupp.embDomain_add,
    Finsupp.embDomain_single]
  congr 2
  have : ((i, 0) : Fin m × ZMod f) = e0 m f i := rfl
  rw [this, Finsupp.embDomain_apply_self]

def deltaFun (i : Fin m) (x : B0 O m f) : B0 O m f :=
  Psi O m f (CompatibilityTheory.MvPowerSeries.pderiv O (i, 0) ((Psi O m f).symm x))

def delta (i : Fin m) : Derivation ℤ (B0 O m f) (B0 O m f) :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := deltaFun O m f i
      map_zero' := by simp [deltaFun]
      map_add' := fun x y => by simp [deltaFun] })
    (fun a b => by
      change deltaFun O m f i (a * b) = a • deltaFun O m f i b + b • deltaFun O m f i a
      simp only [deltaFun, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
        RingEquiv.apply_symm_apply])

lemma delta_apply (i : Fin m) (x : B0 O m f) : delta O m f i x = deltaFun O m f i x := rfl

lemma diag_delta (i : Fin m) (x : B0 O m f) :
    diag O m f (delta O m f i x) = CompatibilityTheory.MvPowerSeries.pderiv O i (diag O m f x) := by
  rw [delta_apply, deltaFun, diag_Psi, kill_pderiv, ← diag_Psi, RingEquiv.apply_symm_apply]
end Delta
end ArtinGaloisProofs.F8A_setup
