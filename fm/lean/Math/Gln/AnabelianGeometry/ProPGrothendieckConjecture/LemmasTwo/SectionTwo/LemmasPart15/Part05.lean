import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.PlacesBaseChange

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)

theorem local_curve_over_fixed_field_of : SixthTripodClaim := by
  rintro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X - - ι ⟨N, κ, -, sub, op, ker, cj, k, fd, cm⟩
  let H : Subgroup (padicAbsGaloisGroup p) := N.map (MonoidHom.snd E (padicAbsGaloisGroup p))
  have hH : ∀ s, s ∈ H ↔ ∃ e, (e, s) ∈ N := fun s =>
    ⟨fun ⟨z, m, h⟩ => ⟨z.1, by rw [← h]; exact m⟩, fun ⟨e, m⟩ => ⟨_, m, rfl⟩⟩
  have oH : IsOpen (H : Set (padicAbsGaloisGroup p)) := op
  let Hc : ClosedSubgroup (padicAbsGaloisGroup p) := ⟨H, H.isClosed_of_isOpen oH⟩
  have fx : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  have f0 : FiniteDimensional ℚ_[p] (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fx]; exact oH)
  let L : IntermediateField ℚ_[p] (PadicAlgCl p) := k ⊔ fixedField H
  have fL : FiniteDimensional ℚ_[p] L := finiteDimensional_sup _ _
  refine ⟨L, PadicAlgCl p, inferInstance, inferInstance, inferInstance, inferInstance, ι, fL, ⟨inferInstance, inferInstance⟩, fun a => ⟨⟨_, ?_⟩, rfl⟩, ?_⟩
  · refine (le_sup_right : fixedField H ≤ L) ((mem_fixedField_iff _ _).2 fun s m => ?_)
    obtain ⟨e, m⟩ := (hH s).1 m
    exact ((sub m (algebraMap K Ω a)).symm.trans (congrArg ι ((X.π e).commutes a)))
  · have : IsAlgClosure k (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
    refine NodalFibres.nodalFibres_cb_holds p {p} P k (PadicAlgCl p) L (PadicAlgCl p) (CuspGroups₄ X.S) (inclusion (le_sup_left : k ≤ L)).toRingHom (RingEquiv.refl _) _ _ (fun a => rfl) (fun σ σ' c h ⟨e, a, b⟩ => ?_) cm
    have m : (σ'.restrictScalars ℚ_[p]) ∈ H := by
      rw [← fx]
      exact fun x => σ'.commutes ⟨x.1, (le_sup_right : fixedField H ≤ L) x.2⟩
    obtain ⟨e', m⟩ := (hH _).1 m
    have e₂ : X.π (e * e'⁻¹) = 1 := by
      rw [map_mul, map_inv, mul_inv_eq_one]
      exact AlgEquiv.ext fun y => ι.injective ((a y).trans (sub m y).symm)
    obtain ⟨q, hq⟩ := (X.ex _).1 e₂
    have m₂ : (e, σ'.restrictScalars ℚ_[p]) ∈ N := by
      have := N.mul_mem ((ker (X.j q, 1)).2 ⟨q, rfl⟩).1 m
      rwa [Prod.mk_mul_mk, one_mul, hq, inv_mul_cancel_right] at this
    exact ⟨⟨_, m₂⟩, trivial, funext fun y => h y, funext fun x => X.inj ((b x).trans (cj ⟨_, m₂⟩ x).symm)⟩
end ProPGrothendieck.MotivicMarkedExtensions.G
