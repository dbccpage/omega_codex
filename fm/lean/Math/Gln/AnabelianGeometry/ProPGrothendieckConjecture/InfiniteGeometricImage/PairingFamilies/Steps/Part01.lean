import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.DualClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.DualClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.LinearTopology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
variable (u : IsUniversalSurfaceCharacter x χ)
include u
theorem g2_on {l : U →* Multiplicative ℤ_[p]} (c : Continuous l) (n : l ≠ 1) : ∃ (m : U →* Multiplicative ℤ_[p]) (a : ℤ_[p]), Continuous m ∧ a ≠ 0 ∧ (∀ s, (l s).toAdd = a * (m s).toAdd) ∧
    ∀ s : Pt p U, Continuous s → l.ker ≤ s.ker → ∃ κ : Multiplicative ℤ_[p] →* ℂ_[p], Continuous κ ∧ s = κ.comp m := by
  have k := fv_holds₂ (ub_of_uv (proP_surfaceGroup Y) u)
  have := k.1
  have := k.2.1
  have : MeasureValuedCocycles.Pf U := {}
  obtain ⟨z, n⟩ := DFunLike.ne_iff.1 n
  obtain ⟨m, t, cm, e, w⟩ := exists_padicInt_hom_eq_ofAdd_one_ker_le c n
  obtain ⟨κ, hκ, -⟩ := (CuspidalExtension.padicPowersInProPGroups_holds p).2.2 U (MarkedSurfaceGroups.exists_index_eq_pow_of_proP₂ k.2.2.1) t
  have q : ∀ (f : U →* Multiplicative ℤ_[p]), Continuous f → ∀ a, f (κ (ofAdd a)) = ofAdd (a * (f t).toAdd) := fun f c a => by
    simpa using map_ofAdd_mul_eq_of_eq (f := f.comp κ.toMonoidHom) (g := .id _) (c.comp κ.continuous) continuous_id (a := 1) (b := (f t).toAdd) (congrArg f hκ) a
  have r : ∀ s, l (s * (κ (ofAdd (m s).toAdd))⁻¹) = 1 := fun s => w _ (by rw [map_mul, map_inv, q m cm, e]; simp)
  have v : ∀ s, (l s).toAdd = (l t).toAdd * (m s).toAdd := fun s => by have := r s; rw [map_mul, map_inv, mul_inv_eq_one, q l c] at this; rw [this, mul_comm]; rfl
  exact ⟨m, _, cm, fun o => n ((v z).trans (by rw [o, zero_mul]; rfl)), v, fun s cs le => ⟨s.comp κ.toMonoidHom, cs.comp κ.continuous, MonoidHom.ext fun z => by
    rw [← inv_mul_cancel_right z (κ (ofAdd (m z).toAdd)), map_mul s, le (r z), one_mul, inv_mul_cancel_right]; rfl⟩⟩
omit u
theorem g2_z (v3 : V3) {G} (a1 : IsCompactOverInner G) (a2 : (In Y).relIndex G = 0) (a3 : ∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) (a4 : ∀ a, HoldsForPowersOnAllLayers p G a → ∃ b, HoldsForPowersOnAllLayers p G b ∧ ¬ Og a b) (v : IsVertexSubgroup G F) {I} (pa : IsIntersectionPairingFamily I) {y} (m : y ∈ F) (V : Subgroup Y.Q) (o : IsOpen (V : Set Y.Q)) (g) (n : ∀ f ∈ F, f * g ∉ V) :
    ∀ f ∈ F, I V y (g⁻¹ * f * g) = 0 := fun f w => by
  obtain ⟨b, c⟩ := v3 p Y G a1 a2 a3 a4 F _ V v (vertex_map_mulAut (k := conj g⁻¹) (Subgroup.le_normalizer (a1.1 ⟨_, rfl⟩)) v) o
  refine (pairing_zero_iff pa o).1 ((c fun q s e => n (g * q)⁻¹ (inv_mem (b.le (Subgroup.mem_normalizer_iff.2 fun z => ?_))) (by simpa using s)).1 y m _ ⟨f, w, by simp⟩)
  have := (SetLike.ext_iff.1 e (q * z * q⁻¹)).symm
  rw [Subgroup.mem_map_equiv, Subgroup.mem_map_equiv] at this
  simpa [mul_assoc] using this
theorem on_holds : PrimitiveForms := fun _ _ Y U _ o => let ⟨_, _, _, u⟩ := u_as' universalStatement_holds Y U o; g2_on u
theorem df_of (pa : IntersectionNumbers) (v3 : V3) : ExistsDualClass := fun p _ Y _ a1 a2 a3 a4 => (exists_isIntersectionPairingFamily pa Y).imp fun _ k => ⟨k, fun _ _ h y v o m =>
  have : CompactSpace (SurfacePowerSeriesRing p h) := inferInstanceAs (CompactSpace (_ → ℤ_[p])); have := g2_lt (p := p) (J := Fin h ⊕ Fin h); g2_df k o y (g2_z v3 a1 a2 a3 a4 v k m) _ C WithPiTopology.continuous_C⟩
end ProPGrothendieck.SO.U
