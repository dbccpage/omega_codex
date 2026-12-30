import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.TowerConditions
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.BreakUnit.Frobenius
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EligibleFormCount.Count
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

def CrystallineBreakAtPlaces : Prop := ∀ (C : Const p) (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] (w : ℕ) (ι : PadicAlgCl p ≃+* ℂ)
    (Tw : ArtinGalois.FieldTowers.Tower2 k) (g₁ : 𝔾 p) (e : ℕ) (t : Tw.Dat) (f : RamanujanSelberg.Form k)
    (g : 𝔾 p) (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) (V : PadicHodge.LRep p C.N) (rW : PadicHodge.Γ p → Matrix (Fin C.N) (Fin C.N) (PadicHodge.Qp p)),
  IsGround C k → Good C k w ι Tw g₁ e t f → g ∈ C.B.LimitFieldOfE → C.sgn g ≠ 1 → IsPlaceInducedBy C k g v → v ∉ Tw.S → RamanujanSelberg.Sat v f.φ a →
    DworkFamily.St.IsCrystallineRep (localGaloisGroupAt C k g) V → (∀ τ, DworkFamily.St.HasHodgeTateWeightMultiset (localGaloisGroupAt C k g) V τ (ArtinGalois.Data.stepWeights C.b C.κ)) → PadicHodge.IsWeilDeligneRepOf (localGaloisGroupAt C k g) V rW 0 →
    (∀ γ ∈ localGaloisGroupAt C k g, ∀ m : ℕ, PadicHodge.Deg γ 0 m → RamanujanSelberg.q v = (p : ℝ) ^ m →
      (rW γ).charpoly = ((a.map fun z => Polynomial.X - Polynomial.C z).prod).map ι.symm.toRingHom) →
    ∀ i, 0 < i → i < C.N → ArtinGalois.Data.Break (localGaloisGroupAt C k g) V C.κ i

theorem seven_break : CrystallineBreakAtPlaces (p := p) := by
  intro C k _ _ w ι Tw g₁ e t f g v a V rW _ hgood hg hsgn hpl hvS hsat hcrys hht hwd hchar i hi0 hiN
  obtain ⟨m, m0, hq, γ, hγ, hd⟩ := ArtinAllFieldsProofs.BreakFrobeniusDegree.exists_frobenius_mem_localGaloisGroup C k g v hpl
  have hroots : (rW γ).charpoly.roots = a.map ι.symm.toRingHom := by
    rw [hchar γ hγ m hd hq, Polynomial.map_multiset_prod, Multiset.map_map]
    have : (Polynomial.map ι.symm.toRingHom ∘ fun z : ℂ => Polynomial.X - Polynomial.C z)
        = fun z => Polynomial.X - Polynomial.C (ι.symm.toRingHom z) := by
      funext z; simp
    rw [this, ← Polynomial.roots_multiset_prod_X_sub_C (a.map ι.symm.toRingHom), Multiset.map_map]
    rfl
  have hesymm : ι.symm ((a.map (·⁻¹)).esymm i) = ((rW γ).charpoly.roots.map (·⁻¹)).esymm i := by
    rw [hroots]
    refine (ArtinAllFieldsProofs.BreakFrobeniusDegree.esymm_map ι.symm.toRingHom _ i).trans ?_
    rw [Multiset.map_map, Multiset.map_map]
    refine congrArg (Multiset.esymm · i) (Multiset.map_congr rfl fun z _ => ?_)
    simp
  have hord := hgood.cong.ord v hvS ⟨g, hg, hsgn, hpl⟩ a hsat m hq i hi0 hiN
  rw [hesymm] at hord
  exact (ArtinAllFieldsProofs.BreakFrobeniusDegree.breakUnit p C.b C.κ i m (localGaloisGroupAt C k g) V rW γ C.κ_pos hcrys hht hwd hγ m0 hd hi0 hiN).2.1 hord

end ArtinAllFieldsProofs.EligibleFormCount.Count
