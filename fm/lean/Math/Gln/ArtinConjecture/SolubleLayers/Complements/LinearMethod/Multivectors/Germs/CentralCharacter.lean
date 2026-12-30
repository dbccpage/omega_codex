import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.CentralCharacter
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.LocalExactness
import Gln.ArtinConjecture.SolubleLayers.Complements.ZetaCocycles.InducedUnramified
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Multivectors.Germ
open Fam Filter
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {L : LimitField p} [B.Over L.toSubgroup] {a : 𝔾 p}
  (hL : ∀ g ∈ L.toSubgroup, a * g * a⁻¹ ∈ L.toSubgroup)

theorem cc_pol {π : Z.Form} {ω a} (b : IsBasic B W π) (c : IsCC B π ω) (h : π.Polarised a) : ∀ g ∈ π.G, ω g = (ω (a * g * a⁻¹))⁻¹ := by
  have ne (g) (m : g ∈ π.G) : ω g ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← c.1.3 _ m _ (inv_mem m), mul_inv_cancel, c.1.2])
  refine LimitFieldTwists.cc_unique c ⟨⟨(c.1.1.inv₀ ne).comp (IsTopologicalGroup.continuous_conj a).continuousOn fun g => (h.field g).2, by simp [c.1.2],
    fun x hx y hy => by rw [← mul_inv, ← c.1.3 _ ((h.field x).2 hx) _ ((h.field y).2 hy), conj_mul], by simp⟩, ?_⟩
  have top := (Fam.Partner.locWell.2.2.1 π (Aut.tc b.le_E)).mono fun v u => show (π.H B.ι v).coeff π.N = B.ι (π.euler (π.pl v)).leadingCoeff by
    rw [(Z.Ind.le_natDegree (B := B.toZ) b.le_E u).antisymm (Fam.Partner.locWell.2.1 ..)]; exact Polynomial.coeff_map ..
  filter_upwards [Z.PartialLFunctionIdentity.ae_smul c.2, h.dual, top, Z.PartialLFunctionIdentity.ae_smul top] with v k ⟨s, e, e'⟩ t t' φ f
  rw [k a _ (Z.PartialLFunctionIdentity.frob_smul h.field f), t, t', e, e', top_inv]; simp

include hL in
theorem al_cen_sq_eq_one {π S C} (h : IsLim B W L π S C) {a'} (e : a⁻¹ * ofSeq p a' ∈ L) (pol : ∀ᶠ m in NatHyperfilter, (π m).Polarised (a' m)) :
    Scal.al B (cen B L π) ^ 2 = 1 := by
  obtain ⟨ω, l, cc⟩ := h.cen_spec
  have := congrArg (Scal.al B) <| h.cen_eq ((l.conj a hL a' e).zpow (-1)) <| by
    filter_upwards [cc, pol, h.basic, ((l.conj a hL a' e).zpow (-1)).alg _ h.field] with m c pol b w
    exact ⟨w.isChar, c.2.mono fun v k φ f => .trans (by simp [cc_pol b c pol φ f.1]) (k φ f)⟩
  rwa [map_zpow, centralScalar_conj, zpow_neg_one, eq_inv_iff_mul_eq_one, ← sq] at this

end ArtinSoluble.L.Multivectors.Germ
