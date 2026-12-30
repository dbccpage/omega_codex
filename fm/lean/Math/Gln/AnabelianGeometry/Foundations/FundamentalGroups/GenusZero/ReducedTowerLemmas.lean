import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.ReducedTowers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.ResidueFieldAlgClosed

noncomputable section

namespace PadicSections
namespace G
namespace TowerPlaceInertiaTransport

open B GenusZeroSpecialisation HR

section Ker

variable {K : Type} [Field K] {l n : ℕ} {a a' : Fin n → Option (HE.Cl K)}

def psK (Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a') (hc : Continuous Ps) (hc' : Continuous Ps.symm)
    (hpi : ∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) :
    (towerPairProj l a).ker ≃ₜ* (towerPairProj l a').ker where
  toFun x := ⟨Ps x, MonoidHom.mem_ker.2 (by rw [hpi]; exact MonoidHom.mem_ker.1 x.2)⟩
  invFun y := ⟨Ps.symm y, MonoidHom.mem_ker.2 (by
    rw [← hpi, MulEquiv.apply_symm_apply]; exact MonoidHom.mem_ker.1 y.2)⟩
  left_inv x := Subtype.ext (Ps.symm_apply_apply x)
  right_inv y := Subtype.ext (Ps.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul Ps (x : TowerAutPairGroup l a) (y : TowerAutPairGroup l a))
  continuous_toFun := (hc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (hc'.comp continuous_subtype_val).subtype_mk _

theorem psK_coe (Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a') (hc : Continuous Ps) (hc' : Continuous Ps.symm)
    (hpi : ∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) (x : (towerPairProj l a).ker) :
    ((psK Ps hc hc' hpi x : (towerPairProj l a').ker) : TowerAutPairGroup l a') = Ps x := rfl

theorem psK_symm_coe (Ps : TowerAutPairGroup l a ≃* TowerAutPairGroup l a') (hc : Continuous Ps) (hc' : Continuous Ps.symm)
    (hpi : ∀ e, towerPairProj l a' (Ps e) = towerPairProj l a e) (y : (towerPairProj l a').ker) :
    (((psK Ps hc hc' hpi).symm y : (towerPairProj l a).ker) : TowerAutPairGroup l a) = Ps.symm y := rfl

theorem mem_IE_iff_mem_twStab (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (σ : MarkedLineGaloisGroup l a) : ((deckEquivTowerPairKer l a σ : (towerPairProj l a).ker) : TowerAutPairGroup l a) ∈ ExtensionInertiaGroup l a W ↔ σ ∈ twStab W :=
  ⟨fun h => h.2, fun h => ⟨(deckEquivTowerPairKer l a σ).2, h⟩⟩

theorem mem_ker_towerPairProj_of_mem_IE (W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (ptS a))
    (e : TowerAutPairGroup l a) (he : e ∈ ExtensionInertiaGroup l a W) : e ∈ (towerPairProj l a).ker := he.1

end Ker

end TowerPlaceInertiaTransport
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerPlaceInertiaTransport

open B GenusZeroSpecialisation HR

section Move

variable {k' : Type} [Field k'] {l n : ℕ} {b : Fin n → Option k'}

def towerPlaceMap (ρ : MarkedLineGaloisGroup l b) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b)) :
    towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b) :=
  ⟨W.1.comap ρ.symm.toAlgHom.toRingHom, fun h => W.2.1 (by
      ext x
      simp only [ValuationSubring.mem_top, iff_true]
      have : ρ x ∈ W.1.comap ρ.symm.toAlgHom.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      simpa [ValuationSubring.mem_comap] using this),
    fun c => by
      show ρ.symm (algebraMap (RatFunc k') _ (algebraMap k' (RatFunc k') c)) ∈ W.1
      rw [AlgEquiv.commutes]; exact W.2.2 c⟩

theorem mem_towerPlaceMap (ρ : MarkedLineGaloisGroup l b) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b))
    (x : MarkedLineTower l b) : x ∈ (towerPlaceMap ρ W).1 ↔ ρ.symm x ∈ W.1 := Iff.rfl

theorem over_towerPlaceMap (ρ : MarkedLineGaloisGroup l b) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b))
    (x : Option k') (h : Over l b x W) : Over l b x (towerPlaceMap ρ W) := by
  obtain ⟨V, hV, hW⟩ := h
  refine ⟨V, hV, ?_⟩
  rw [← hW]
  ext y
  show ρ.symm (algebraMap (RatFunc k') _ y) ∈ W.1 ↔ algebraMap (RatFunc k') _ y ∈ W.1
  rw [AlgEquiv.commutes]

theorem mem_stab_towerPlaceMap (ρ : MarkedLineGaloisGroup l b) (W : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS b))
    (τ : MarkedLineGaloisGroup l b) : τ ∈ twStab (towerPlaceMap ρ W) ↔ ρ⁻¹ * τ * ρ ∈ twStab W := by
  constructor
  · intro h y
    have := h (ρ y)
    simp only [mem_towerPlaceMap] at this
    simpa [AlgEquiv.mul_apply] using this
  · intro h y
    have := h (ρ.symm y)
    simp only [mem_towerPlaceMap]
    simpa [AlgEquiv.mul_apply] using this

end Move

section Res

variable {K : Type} [Field K]

theorem rk_ci {p l n : ℕ} {u : ValuationSubring (HE.Cl K)} {a : Fin n → Option (HE.Cl K)} (hg : Good p l u a) :
    PadicSections.V.IsAlgebraicOverFiniteField (ClosureResidueField u) := by
  intro x
  obtain ⟨m, hm1, hm⟩ := hg.2.2.2.2.1 x
  have hp := hg.2.1
  have h1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  refine ⟨Polynomial.X ^ (p ^ m) - Polynomial.X, ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X]; exact_mod_cast h1
  · simp [hm]

theorem rk_l {p l n : ℕ} {u : ValuationSubring (HE.Cl K)} {a : Fin n → Option (HE.Cl K)} (hl : l.Prime)
    (hg : Good p l u a) : (l : ClosureResidueField u) ≠ 0 := by
  have := hg.2.2.2.1
  intro h
  rw [CharP.cast_eq_zero_iff (ClosureResidueField u) p] at h
  exact hg.2.2.1 ((Nat.prime_dvd_prime_iff_eq hg.2.1 hl).1 h)

end Res

end TowerPlaceInertiaTransport
end G
end PadicSections
