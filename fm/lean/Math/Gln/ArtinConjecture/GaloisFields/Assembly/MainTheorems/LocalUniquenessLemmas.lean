import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.SmoothInfinitesimalParameter
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.LocalComponentUniqueness
open AutomorphicComparison (Rp GLv)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F}

def rp (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) : Rp (GLv (Fin n) v) := ⟨σ.V, σ.π⟩

theorem open_fix {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (T : σ.V →ₗ[ℂ] (RamanujanSelberg.G F n → ℂ))
    (hTe : ∀ g y x, T (σ.π g y) x = T y (x * RamanujanSelberg.finitePlaceEmbedding v g)) (y0 : σ.V) :
    IsOpen {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g} := by
  let S : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        have h1 := ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h1
        exact h1.symm }
  let St : Subgroup (GL (Fin n) (v.adicCompletion F)) :=
    { carrier := {k | σ.π k y0 = y0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq] at ha ⊢
        calc σ.π a⁻¹ y0 = σ.π a⁻¹ (σ.π a y0) := by rw [ha]
          _ = y0 := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hle : St ≤ S := fun k hk g => by
    show T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g
    rw [← hTe]
    exact congrArg (fun z => T z g) hk
  exact Subgroup.isOpen_mono hle (σ.smooth y0)

theorem loc_iso (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) :
    ∃ (ψ : RamanujanSelberg.G F n → ℂ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)), RamanujanSelberg.Link ψ π ∧
      (∀ᶠ u in Filter.cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (rp σ) (π.loc v) := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c
    push Not at c
    exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down F ⟨n, hn, T y0, hc⟩
  obtain ⟨y, hy, hA⟩ := hL.1 v (open_fix T hTe y0)
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).1.2 y0 y hy
    fun ι _ c g hz => hA ι c g fun x => by
      have := congrArg (fun z => T z x) hz
      simpa [map_sum, Finset.sum_apply, hTe] using this
  exact ⟨T y0, π, hL, hs, e, he⟩

theorem localComponent_unique (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ)
    (h' : ArtinGalois.Aut.Loc v φ σ') : σ.Iso σ' := by
  have hf := h.1
  obtain ⟨ψ, π, hL, hs, e⟩ := loc_iso hn h
  obtain ⟨ψ', π', hL', hs', e'⟩ := loc_iso hn h'
  have hsat : ∀ᶠ u in Filter.cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [hf, hs, hs'] with u ha h1 h2
    obtain ⟨a, ha⟩ := ha
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π u hL).1 a (h1 a ha)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ' π' u hL').1 a (h2 a ha)).2]
  obtain ⟨E, hE⟩ := RegularReciprocity.WeilDeligneComparison₂.repIso_trans (RegularReciprocity.WeilDeligneComparison₂.repIso_trans e (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π' hn hsat v).1)
    (RegularReciprocity.WeilDeligneComparison₂.repIso_symm e')
  refine ⟨E, fun g a => ?_⟩
  have h1 : E (σ.π g a) = σ'.π g (E a) := hE g a
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact h1.symm

theorem iso_zero {x : LocalCorrespondence.LF} (σ σ' : LocalCorrespondence.Irr x 0) : σ.Iso σ' := by
  have h1 : ∀ g : x.G 0, g = 1 := fun g => Units.ext (Subsingleton.elim _ _)
  have hnt : Nontrivial σ.V := (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).1
  have hnt' : Nontrivial σ'.V := (RegularReciprocity.WeilDeligneComparison₂.irred_of σ').1
  obtain ⟨y0, hy0⟩ := exists_ne (0 : σ.V)
  obtain ⟨y, hy⟩ := exists_ne (0 : σ'.V)
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π σ'.π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RegularReciprocity.WeilDeligneComparison₂.irred_of σ') y0 y hy
    fun ι _ c g hz => by
      simp only [h1, map_one, Module.End.one_apply] at hz ⊢
      rw [← Finset.sum_smul] at hz ⊢
      rw [(smul_eq_zero.1 hz).resolve_right hy0, zero_smul]
  refine ⟨e, fun g a => ?_⟩
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact (he g a).symm

end ArtinGaloisProofs.LocalComponentUniqueness
