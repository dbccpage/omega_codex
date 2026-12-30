import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.FunctionalEquation.ToralPlaces
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.TameLocalExistence
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fam.FamilyFunctionalEquation
open Filter Topology
open Z (Form IsFieldSeq IsSetSeq IsPadicAvatar₂ los los_eventually_forall)
open ArtinGalois.Z (epsF)
open C.Zeta (pl grp)
variable {p : ℕ} [hp : Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {t : Bool} {k l : GQ → ℤ}
  {L : LimitField p} [B.Over L.toSubgroup] {A R : Type} [CommRing A] [IsLocalRing A] {X : Z.Family B.toZ L A}
open Ultra IsUltrametricDist IsLocalRing

theorem sumAt_of_unr {π v} (b : IsBasic B W π) (u : π.Unr v) (ne : v.char ≠ p) (le : ∀ i, ‖(π.H B.ι v).coeff i‖ ≤ 1) {N} (e : π.N = N) :
    ∃ γ : Fin N → GQ → ℂ_[p], π.IsSumAt B.ι v γ ∧ ∀ j, ∀ i ∈ π.G, i ∈ v.I → γ j i = 1 := by
  subst e
  obtain ⟨a, -, a0, e, -, cc, -, h⟩ := (Partner.locEx p B.toZ IsIso.out π v b.le_E ne).2 u
  have le (z) (m : z ∈ a) : ‖B.ι z‖ ≤ 1 := by
    refine not_lt.1 fun h => ?_
    have lt : ‖B.ι z⁻¹‖ < 1 := by simpa using inv_lt_one_of_one_lt₀ h
    have z0 := ne_of_mem_of_not_mem m a0
    obtain ⟨a, rfl⟩ := Multiset.exists_cons_of_mem m
    have := tail_le le lt.le 1
    rw [Finset.sum_range_one, b.coeff_zero, Z.Form.H, Polynomial.eval_map_apply, e, pow_one] at this
    simpa [Z.ofRoots, z0] using this.trans_lt lt
  obtain ⟨ω, c, -⟩ := b.exists_cc
  obtain ⟨φ, f⟩ := Z.PartialLFunctionIdentity.exists_frob π v
  refine h fun z m => (le z m).antisymm ?_
  obtain ⟨a, rfl⟩ := Multiset.exists_cons_of_mem m
  rw [← norm_char π.K.fixingSubgroup_isClosed c.1 f.1, (cc ω c).2 φ f, Multiset.prod_cons, map_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (Multiset.prod_induction (‖B.ι ·‖ ≤ 1) _ (fun _ _ x y => by simpa using norm_mul_le_of_le x y) (by simp)
    fun z h => le z (by simp [h]))

theorem toral (hX : AllLims W X) {w : Place p} (d : w.IsDeep L) (n : w ∉ X.S₀) : X.Toral w := by
  obtain ⟨v, hv⟩ := Z.exists_ofSeq_mem_prime L w
  have n : Place.ofSeq p v ∉ X.S₀ := let ⟨_, a, e⟩ := hv; e ▸ mt (X.level.stable.smul_mem_iff a).1 n
  have np := mt (@X.level.2 _) n
  obtain ⟨τ, I, hτ⟩ := exists_tau L np
  refine ⟨d, v, τ, 1, hv, .of_forall I, hτ, by simp, fun x hx => ?_⟩
  obtain ⟨y, -, h⟩ := hX x hx
  obtain ⟨γ, k⟩ := ((h.basic.and ((h.unr v n).and ((char_ne np).and ((h.rat v n).and (X.rank x hx))))).mono fun m h =>
    sumAt_of_unr h.1 h.2.1 h.2.2.1 (fun i => (y.C.unramifiedCompositumRing_dvd_iff.1 (one_dvd ⟨_, Coef.Oc_le_Br (h.2.2.2.1 i)⟩)).trans (norm_one (α := ℂ_[p])).le) h.2.2.2.2).choice
  refine ⟨γ, k.mono fun m h => ⟨h.1, 0, fun i g m => by rw [h.2 i g m.2 m.1, one_pow]⟩, fun i => ?_⟩
  rw [Pi.one_apply, x.map_one]
  exact HasLim.one.congr ((k.and ((h.field τ).1 hτ.1.2)).mono fun m h => (h.1.2 i _ h.2 (I m)).symm)

end ArtinSoluble.L.Fam.FamilyFunctionalEquation
