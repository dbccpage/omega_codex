import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Trace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
open AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (T : Set (Fin (n + 1))) (κ : X.KroneckerData R)

theorem AmalgamFibre.mem_grp (lev : IsLev p S) (g : Aff n K) : g ∈ grp X S a ↔ IsInt X S a g.t ∧ Fixes X S a.1 g.m.1 ∧ IsSUnit S (princ g.m.2.det) := by
  rw [ParabolicAmalgam.grp_iff, ParabolicAmalgam.fixes_one lev.wild]

theorem AmalgamFibre.valid_uni (lev : IsLev p S) : (uni X S χ a T).Valid := ParabolicAmalgam.uni_valid

theorem Hyp.mir_valid_of_isLev (H : Hyp n R X S) (lev : IsLev p S) : (H.mir χ a T).Valid := ParabolicAmalgam.mir_system_valid

def AmalgamFibre.SubLat (S : Set (Pl K)) (x y : GA K n) : Prop := ∀ i j, idem Sᶜ * (y⁻¹ * x).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K

theorem AmalgamFibre.val_cocycle (lev : IsLev p S) {a₁} (le : SubLat S a₁ a.1) : (cover (R := R) X S 1 a T).IsCo (val S (a₁, a.2) κ) ∧
    ∀ s, ∀ φ ∈ (uni (R := R) X S 1 a T).sub s, cob (val S (a₁, a.2) κ · φ) s = 0 := by
  rw [ParabolicAmalgam.val_eq]
  exact ⟨(ParabolicAmalgam.isDistributionCocycle_kc κ).isCo _ (ParabolicAmalgam.fibGrp_mv_mem_latt_iff lev.wild le) fun _ => rfl, fun _ _ => (ParabolicAmalgam.isDistributionCocycle_kc κ).uni_closed⟩

theorem Hyp.isCocycle_valCap {H : Hyp n R X S} (h : H.Ok χ) :
    (H.mir χ a T).IsCocycle (X.leviSys S H.π χ H.𝓘) (·.1.m) AmalgamVertex.levi (deg K * n) (H.valCap χ a κ) := by
  rw [ParabolicAmalgam.valCap_eq]; exact (ParabolicAmalgam.isDistributionCocycle_kc κ).isCocycle h

theorem AmalgamFibre.isTrace_val (lev : IsLev p S) (nil : IsNilpotent (p : R)) (pos : n ≠ 0) (b : Bool) :
    ((uni X S χ a {endPos n b}).res (Aff.levi.comp (grp X S a).subtype).ker.subtype).IsTrace (deg K * n) (val S a κ) ⊤ := by
  rw [ParabolicAmalgam.val_eq]; exact (ParabolicAmalgam.isDistributionCocycle_kc κ).isTrace (ParabolicAmalgam.monic_kronecker_of_isNilpotent κ nil pos) lev.wild nil

theorem Hyp.isHom_sweep (H : Hyp n R X S) (lev : IsLev p S) {Γ e ζ} (h : IsCycles X S χ a Γ e ζ) :
    (H.base a Γ).Valid ∧ IsHom e (H.sweep χ a .univ Γ ζ) :=
  ⟨ParabolicAmalgam.base_valid h.levi, ParabolicAmalgam.sweep_hom h.levi (ParabolicAmalgam.isCo_sweep h.nil h.mem h.eqv) h.deg h.closed⟩

end ArtinAllFields.Zeta
