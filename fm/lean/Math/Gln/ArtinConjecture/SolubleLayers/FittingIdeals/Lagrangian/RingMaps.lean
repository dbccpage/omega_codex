import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Lagrangian.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.EulerFactors

namespace ArtinSoluble.R.LagrangianExchange
open Iwasawa

variable {p d : ℕ} [Fact p.Prime] (X : SliceRing p d) {G H : Type} [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] (φ : G →ₜ* H) {y y' : PrimeSpectrum (Iwasawa X.Λbar H)}

theorem inflate_le (h : y' ≤ y) : X.inflate φ y' ≤ X.inflate φ y :=
  (PrimeSpectrum.asIdeal_le_asIdeal _ _).1 (Ideal.comap_mono ((PrimeSpectrum.asIdeal_le_asIdeal _ _).2 h))

variable [X.Principal] [IsFiniteZpModule p G] [IsFiniteZpModule p H]

theorem isUnit_of_map {A B O : Type} [CommRing A] [CommRing B] [CommRing O] [IsLocalRing O] (r : Reduction A B)
    {x : PrimeSpectrum B} (F : r.O x →+* O) (hF : ∀ a, IsUnit (F (algebraMap A _ a)) → r.π a ∉ x.asIdeal)
    {z : r.O x} (h : IsUnit (F z)) : IsUnit z := by
  obtain ⟨a, s, hs, c, hc⟩ := r.approx x 1 z
  rw [pow_one, sub_eq_iff_eq_add] at hc
  have := h.mul ((r.isUnit_algebraMap x hs).map F)
  rw [← map_mul, hc, map_add, map_mul] at this
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add this with h | h
  · exact (hF _ (isUnit_of_mul_isUnit_left h) (by simp)).elim
  · refine isUnit_of_mul_isUnit_left (y := algebraMap A _ s) (isUnit_of_map_unit (r.red x) _ ?_)
    rw [hc, map_add, (r.red_eq_zero_iff x _).2 (dvd_mul_right _ _), zero_add]
    exact (r.isUnit_algebraMap x (hF a h)).map _

theorem isUnit_of_isUnit_pushforward {z} (h : IsUnit (X.pushO φ y z)) : IsUnit z := by
  refine isUnit_of_map _ (X.pushO φ y) (fun a ha => ?_) h
  rw [X.pushO_algebraMap, Reduction.isUnit_algebraMap_iff] at ha
  simpa [push_mapCoeff] using ha

theorem pushforward_specialisation (h : y' ≤ y) (z) :
    X.pushO φ y' ((X.reduction G).spec (inflate_le X φ h) z) = (X.reduction H).spec h (X.pushO φ y z) := by
  refine RingHom.congr_fun (Reduction.hom_ext _ _ (Ideal.span {(X.reduction H).uO y'})
    (F := (X.pushO φ y').comp ((X.reduction G).spec (inflate_le X φ h)).toRingHom)
    (G := ((X.reduction H).spec h).toRingHom.comp (X.pushO φ y)) (Ideal.subset_span ?_) fun a => ?_) z <;>
  simp [Reduction.uO]

end ArtinSoluble.R.LagrangianExchange

namespace ArtinSoluble.R.Slice
open Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} [X.Principal] {y y' : D.Pt X.toSliceRing}
  {U : LimitField p} {S₁ S : Set (Place p)}

theorem spec_comp_twistO [IsFiniteZpModule p (D.T S₁)] (hU : U ≤ D.K) (h : S₁ ⊆ S)
    {x x' : PrimeSpectrum (Iwasawa X.Λbar (D.T S₁))} (hx : x' ≤ x) :
    ((X.reduction (D.T S₁)).spec hx).toRingHom.comp (X.twistO hU h x) = X.twistO hU h x' :=
  RingHom.ext fun _ => AlgHom.commutes _ _

namespace Graphs
variable (C : X.Graphs)

theorem incl_injective (y : D.Pt X.toSliceRing) : Function.Injective (C.incl y) :=
  Reduction.spec_injective _ _

theorem res_comp_twistO (hU : U ≤ D.K) (h : pPlaces p ⊆ S) (k : S ⊆ C.S₀) (y : D.Pt X.toSliceRing) :
    (C.res y).comp (X.twistO hU subset_rfl _) = (X.twistO hU h y).comp (System.lower U X.Λ k).toRingHom := by
  refine RingHom.ext fun a => (X.pushO_algebraMap C.toΓ y _).trans (congrArg (algebraMap _ _) ?_)
  refine (push_push _ _ a).trans (Eq.trans (congrArg (push X.Λ · a) ?_) (push_push _ _ a).symm)
  ext g
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ g
  simp only [Setting.toTorus, ContinuousMonoidHom.comp_toFun, ← cl_coe, Cl.map_cl _ _ g.2]
  simp [cl_of_mem (K := D.K.toSubgroup) (hU g.2)]

theorem isUnit_of_res {z : C.InflatedPointRing y} (h : IsUnit (C.res y z)) : IsUnit z := LagrangianExchange.isUnit_of_isUnit_pushforward _ _ h

theorem inflate_le (h : y' ≤ y) : X.inflate C.toΓ y' ≤ X.inflate C.toΓ y := LagrangianExchange.inflate_le _ _ h

theorem res_spec (h : y' ≤ y) (z : C.InflatedPointRing y) :
    C.res y' ((X.reduction _).spec (C.inflate_le h) z) = (X.reduction D.Γ).spec h (C.res y z) :=
  LagrangianExchange.pushforward_specialisation _ _ h z

end Graphs
end ArtinSoluble.R.Slice
