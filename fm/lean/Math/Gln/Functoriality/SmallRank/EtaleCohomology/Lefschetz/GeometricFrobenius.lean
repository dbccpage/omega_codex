import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.WeightsAndTraces
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.WeilCohomology
open CategoryTheory Limits AlgebraicGeometry
noncomputable section
namespace EtaleCohomologyTheory
namespace Frob
variable {R κ : Type} [CommRing R] [CommRing κ] {X Y : SmallScheme₂} (f : X ⟶ Sp R) (ρ : R →+* κ) {σ : κ →+* κ}
theorem gal_fst (h : σ.comp ρ = ρ) : UnitarySimilitudeShimura.galMap f ρ σ ≫ pullback.fst _ _ = pullback.fst _ _ := by
  rw [UnitarySimilitudeShimura.galMap, dif_pos h]; exact (pullback.lift_fst _ _ _).trans (Category.comp_id _)
theorem gal_snd (h : σ.comp ρ = ρ) : UnitarySimilitudeShimura.galMap f ρ σ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ specMapOfRingHom₂ σ := by
  rw [UnitarySimilitudeShimura.galMap, dif_pos h]; exact pullback.lift_snd _ _ _
theorem bcMap_snd {g : Y ⟶ Sp R} (c : Y ⟶ X) (h : c ≫ f = g) :
    UnitarySimilitudeShimura.bcMap ρ c h ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)
theorem natCast_baseChange_eq_zero {p : ℕ} (hp : (p : κ) = 0) : (p : Γ(UnitarySimilitudeShimura.bc f ρ, ⊤)) = 0 := by
  have := congrArg (pullback.snd f (specMapOfRingHom₂ ρ)).appTop.hom (Scheme.natCast_eq_zero_ΓSpec hp)
  rwa [map_natCast, map_zero] at this
variable (σ) (p : ℕ) [hP : Fact p.Prime] (hp : (p : κ) = 0) (e : ℕ)
abbrev geometricFrobenius : UnitarySimilitudeShimura.bc f ρ ⟶ UnitarySimilitudeShimura.bc f ρ := absoluteFrobenius p (natCast_baseChange_eq_zero f ρ hp) e ≫ UnitarySimilitudeShimura.galMap f ρ σ
variable {σ}
theorem gFr_snd (h : σ.comp ρ = ρ) (h' : ∀ a, σ a ^ p ^ e = a) :
    geometricFrobenius f ρ σ p hp e ≫ pullback.snd _ _ = pullback.snd _ _ := by
  have e1 : (powCharRingHom κ p e hP.out hp).comp σ = RingHom.id κ := RingHom.ext h'
  rw [Category.assoc, gal_snd f ρ h, ← Category.assoc, aFr_nat p _ e _ (Scheme.natCast_eq_zero_ΓSpec hp), aFr_spec p hp,
    Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e1]
  simp
theorem gFr_fst (h : σ.comp ρ = ρ) (y : Sp κ ⟶ UnitarySimilitudeShimura.bc f ρ) :
    y ≫ geometricFrobenius f ρ σ p hp e ≫ pullback.fst _ _ = specMapOfRingHom₂ (powCharRingHom κ p e hP.out hp) ≫ y ≫ pullback.fst _ _ := by
  rw [Category.assoc, gal_fst f ρ h, ← Category.assoc, ← aFr_nat p (Scheme.natCast_eq_zero_ΓSpec hp) e y, aFr_spec p hp,
    Category.assoc]
theorem puL_geometricFrobenius {Λ : Type} [CommRing Λ] (i : ℤ) (x : EtaleHypercohomology (done Λ (UnitarySimilitudeShimura.bc f ρ)) i) :
    puL Λ (geometricFrobenius f ρ σ p hp e) i x = puL Λ (UnitarySimilitudeShimura.galMap f ρ σ) i x := by
  rw [puL_comp, puL_absoluteFrobenius]
end Frob
end EtaleCohomologyTheory
