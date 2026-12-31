import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.RepresentationOfForm
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.FormLocalComponentsFinite
open AutomorphicComparison (Rp GLv)

variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F} {n : ℕ}

def rp (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) : Rp (GLv (Fin n) v) := ⟨σ.V, σ.π⟩

def stab (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n) (y : σ.V) : Subgroup (GL (Fin n) (v.adicCompletion F)) where
  carrier := {k | σ.π k y = y}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, Module.End.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    conv_lhs => rw [← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

def rightStabiliser₂ (ψ : RamanujanSelberg.G F n → ℂ) : Subgroup (GL (Fin n) (v.adicCompletion F)) where
  carrier := {k | ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding v k) = ψ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [← ha (g * RamanujanSelberg.finitePlaceEmbedding v a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

theorem loc_iso {φ : RamanujanSelberg.G F n → ℂ} (hn : 0 < n) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ) :
    ∃ (ψ : RamanujanSelberg.G F n → ℂ) (π : AutomorphicRepresentationsGL.Cusp F (Fin n)), RamanujanSelberg.Link ψ π ∧
      (∀ᶠ u in cofinite, ∀ a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u ψ a) ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (rp σ) (π.loc v) := by
  obtain ⟨-, T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c
    push Not at c
    exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π, -, hL⟩ := RamanujanSelberg.down F ⟨n, hn, T y0, hc⟩
  have hle : stab σ y0 ≤ rightStabiliser₂ (v := v) (T y0) := fun k hk g => by
    have e1 : σ.π k y0 = y0 := hk
    rw [← hTe, e1]
  have hop : IsOpen {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding v k) = T y0 g} :=
    Subgroup.isOpen_mono hle (σ.smooth y0)
  obtain ⟨y, hy, hA⟩ := hL.1 v hop
  obtain ⟨e, he⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π.loc v).π (RegularReciprocity.WeilDeligneComparison₂.irred_of σ) (RamanujanSelberg.satakeLocalComponentProperties_holds F n π v).1.2 y0 y hy
    fun ι _ c g hz => hA ι c g fun x => by
      have := congrArg (fun z => T z x) hz
      simpa [map_sum, Finset.sum_apply, hTe] using this
  exact ⟨T y0, π, hL, hs, e, he⟩

theorem loc_uniq {φ : RamanujanSelberg.G F n → ℂ} (hn : 0 < n) {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf v) n} (h : ArtinGalois.Aut.Loc v φ σ)
    (h' : ArtinGalois.Aut.Loc v φ σ') : σ.Iso σ' := by
  obtain ⟨ψ, π, hL, hs, e⟩ := loc_iso hn h
  obtain ⟨ψ', π', hL', hs', e'⟩ := loc_iso hn h'
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π' u := by
    filter_upwards [h.1, hs, hs'] with u ha h1 h2
    obtain ⟨a, ha⟩ := ha
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ π u hL).1 a (h1 a ha)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ' π' u hL').1 a (h2 a ha)).2]
  obtain ⟨E, hE⟩ := RegularReciprocity.WeilDeligneComparison₂.repIso_trans (RegularReciprocity.WeilDeligneComparison₂.repIso_trans e (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π' hn hsat v).1)
    (RegularReciprocity.WeilDeligneComparison₂.repIso_symm e')
  refine ⟨E, fun g a => ?_⟩
  have h1 : E (σ.π g a) = σ'.π g (E a) := hE g a
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  exact h1.symm

theorem localComponentUnique_holds : LocalComponentUnique := fun _ _ _ f _ _ _ h h' => loc_uniq f.pos h h'

end ArtinGaloisProofs.FormLocalComponentsFinite
