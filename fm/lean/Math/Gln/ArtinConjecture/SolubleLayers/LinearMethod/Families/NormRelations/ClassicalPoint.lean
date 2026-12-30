import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Theta.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Coefficients.Maps
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Divisibility
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Scalars.GlobalTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.LimitFields.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Ramified

noncomputable section
set_option maxHeartbeats 600000
namespace ArtinSoluble.L.Fam.NormRelations
open IsLocalRing Filter Ultra Topology Pointwise
open Z (Form IsFieldSeq IsSetSeq)
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {L : LimitField p}
  [B.Over L.toSubgroup] {S T S₀ U : Set (Place p)} [hS : Fact (IsLevel L.toSubgroup S)] [hT : Fact (IsLevel L.toSubgroup T)] {A A₁ : Type}
  [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] [IsAdicComplete (maximalIdeal A) A]
  [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [PComplete p A₁] [IsAdicComplete (maximalIdeal A₁) A₁] {ν χ : Ch L}
  {Θ Θ' : (edge B L S).𝔸 A} {F : (edge B L T).𝔸 A} {w : Place p} {φ : L.toSubgroup} {P : Polynomial A} {Q : Polynomial (Ultra ℂ_[p])}
  {π π' : ℕ → Form} {C : Coef p} {t : Bool} {x : A →+* Ultra ℂ_[p]}

theorem hasLim_of {a : ℕ → ℂ_[p]} {z} (h : Tendsto a NatHyperfilter (𝓝 z)) : HasLim a (algebraMap _ _ z) :=
  (HasLim.const z).of_sub (tendsto_sub_nhds_zero_iff.2 h)

theorem pt_dvd {G H : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H]
    {E : Edge p G} {E' : Edge p H} {φ} (h : E.IsHom E' φ) (y : Pt p A) {Θ : E.𝔸 A} {g}
    (k : ∃ y' : Pt p y.C.WW, y'.x = (taut y.C).x ∧ E'.spec y'.f (eul E' (P.map y.f) g) ∣ E'.spec y'.f (Edge.map h (.id _) (E.spec y.f Θ))) :
    ∃ y' : Pt p A, y'.x = y.x ∧ E'.spec y'.f (eul E' P g) ∣ E'.spec y'.f (Edge.map h (.id A) Θ) := by
  obtain ⟨y', e, d⟩ := k
  have c : ∀ a, E'.spec y'.f (E'.spec y.f a) = E'.spec (y'.f.comp y.f) a := Edge.map_map y.f E'.isHom_id E'.isHom_id y'.f E'.isHom_id
  rw [← spec_eul, ← Edge.spec_map, c, c] at d
  exact ⟨⟨y'.C, y'.f.comp y.f⟩, congrArg (·.comp y.f) e, d⟩

theorem level_diff (h : IsLevel L.toSubgroup U) (hw : w ∉ pPlaces p) : IsLevel L.toSubgroup (U \ w.prime L) :=
  ⟨h.diff (w.isPrimeSet_prime _).stable, Set.subset_diff.2 ⟨h.pPlaces_subset, System.disjoint_prime (isLevel_pPlaces _).stable hw⟩⟩

theorem tw_tw (ξ δ : Chars (Cl L.toSubgroup U) ℂ_[p]) : tw (tw ν ξ) δ = tw ν (ξ * δ) := DFunLike.ext _ _ fun g => mul_assoc (ν g) _ _

theorem theta_twist (h : V.IsTheta x π ν S t Θ) (η : Cl L.toSubgroup S →* Aˣ) (hη) {ξ : Chars (Cl L.toSubgroup S) ℂ_[p]}
    (e : ∀ g, x (η g) = algebraMap ℂ_[p] _ (ξ g)) : V.IsTheta x π (tw ν ξ) S t ((edge B L S).twist η hη Θ) :=
  ⟨h.1.twist η hη, ((h.2.translate ξ).and (far_of_near (h.1.valAt_twist η hη ξ e))).mono fun n δ _ k z => by
    rw [k.2 z, tw_tw, mul_left_comm]; exact k.1 z⟩

theorem theta_spec (y : Pt p A₁) (j : A →+* A₁) [IsLocalHom j] :
    V.IsTheta y.x π ν S t ((edge B L S).spec j Θ) ↔ V.IsTheta (y.x.comp j) π ν S t Θ := by
  have e : OverAt _ (y.x.comp j) Θ → ∀ᶠ χ in (edge B L S).near ℂ_[p], valAt _ y.x ((edge B L S).spec j Θ) χ = valAt _ (y.x.comp j) Θ χ :=
    y.valAt_map j (Edge.isHom_id _)
  refine ⟨fun h => ?_, fun h => ⟨(y.overAt_spec j).2 h.1, (h.2.and (far_of_near (e h.1))).mono fun n δ _ k z => by rw [k.2 z]; exact k.1 z⟩⟩
  have o := (y.overAt_spec j).1 h.1
  exact ⟨o, (h.2.and (far_of_near (e o))).mono fun n δ _ k z => by rw [← k.2 z]; exact k.1 z⟩

variable (hV : V.Laws) (hν : IsFix ν)
include hV hν

variable (S t) in
theorem exists_isCrit_scal_ne_zero (hπ : IsLim B W L π S₀ C) : ∃ δ : Chars (Cl L.toSubgroup S) ℂ_[p], ∀ {P}, (edge B L S).Far P → ∀ ξ, IsOfFinOrder ξ →
    ∃ᶠ n in atTop, P n (δ * ξ) ∧ IsCrit B W t (tw ν ((edge B L S).θ V.z n * (δ * ξ))) ∧
      V.scal t (cen B L π) n (tw ν ((edge B L S).θ V.z n * (δ * ξ))) ≠ 0 := by
  obtain ⟨δ, _, -, _, _, -, h⟩ := exists_isCriticalTwistSequence B W L S
  obtain ⟨χ, k, l, c, -⟩ := h t 0
  refine ⟨δ t 0, fun h ξ f => ((h.and (hV.isU.scal_ne_zero t hπ.isFix_cen hν)).frequently (δ t 0 * ξ)).mono fun n k =>
    ⟨k.2.1, (and_iff_left_of_imp (k.2.2 V.z)).2 ?_⟩⟩
  rw [mul_comm _ ξ, ← mul_assoc, ← tw_tw, tw, mul_comm]
  exact .mul ⟨χ, _, by simpa only [tw, one_mul] using l, c⟩ (hν.tw ((Edge.isOfFinOrder_θ ..).mul f)).fin

theorem theta_unique (hπ : IsLim B W L π S₀ C) (h : V.IsTheta x π ν S t Θ) (k : V.IsTheta x π ν S t Θ') : EqAt _ x Θ Θ' := by
  obtain ⟨δ, d⟩ := exists_isCrit_scal_ne_zero S t hV hν hπ
  obtain ⟨S', s⟩ := hπ.field.exists_setSeq hS.1.1
  refine h.1.eqAt k.1 V.z δ fun ξ f => (d (h.2.and k.2) ξ f).mono fun n ⟨e, c, ne⟩ => ?_
  obtain ⟨_, _, l, -⟩ := id c
  exact ne.isUnit.smul_left_cancel.1 ((e.1 V.z c _ _ _ l s).unique (e.2 V.z c _ _ _ l s))

end ArtinSoluble.L.Fam.NormRelations
