import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.TautologicalCharacterTwist
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Levels
noncomputable section
namespace ArtinSoluble.L.Fix.Grp
open Fam IsLocalRing
variable {p : ℕ} [Fact p.Prime] {B : Base p} [IsIso B] {W : Basic} {V : Values B W} {K K' : LimitField p} [B.Over K.toSubgroup]
  [B.Over K'.toSubgroup] {Λ Λ' U : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
  [CommGroup U] [Fintype U] {X : Forms B W K Λ} {X' : Forms B W K' Λ'} {b : Λ' →+* Λ} [IsLocalHom b]

variable (U) in
theorem exists_chars (C₀ : Coef p) : ∃ C ≥ C₀, ∃ (η : U → U →* (C.WW)ˣ) (ξ : U → U →* ℂ_[p]ˣ), ξ.Injective ∧ η.Injective ∧
    ∀ i u, (η i u).1.1 = algebraMap ℂ_[p] _ (ξ i u) := by
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity U (PadicAlgCl p)
  let s := Set.range fun x : U × U => (e.symm x.1 x.2).1
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ_[p]) (S := s) fun _ _ => Algebra.IsIntegral.isIntegral _
  let C : Coef p := C₀ ⊔ ⟨.adjoin ℚ_[p] s⟩
  let ξ (i) := (Units.map (algebraMap _ ℂ_[p]).toMonoidHom).comp (e.symm i)
  have inj : ξ.Injective := fun i j h => e.symm.injective ((MonoidHom.cancel_left (Units.map_injective (RingHom.injective _))).1 h)
  have mem (i u) : algebraMap ℂ_[p] _ (ξ i u) ∈ C.WW := C.mem_ultralimitRing.2 ⟨fun _ => ξ i u, fun _ => Coef.Oc_le_Br ⟨_, Coef.O_mono le_sup_right
    ⟨IntermediateField.subset_adjoin ℚ_[p] s ⟨(i, u), rfl⟩,
      (((Units.coeHom _).comp (e.symm i)).isOfFinOrder (isOfFinOrder_of_finite u)).norm_eq_one.le⟩, rfl⟩, .const _⟩
  refine ⟨C, le_sup_left, fun i => (((algebraMap ℂ_[p] (Ultra ℂ_[p])).toMonoidHom.comp ((Units.coeHom _).comp (ξ i))).codRestrict C.WW
    (mem i)).toHomUnits, ξ, inj, fun i j h => inj (MonoidHom.ext fun u => Units.ext ((algebraMap _ (Ultra ℂ_[p])).injective ?_)), fun _ _ => rfl⟩
  exact congrArg (fun η : U →* (C.WW)ˣ => (η u).1.1) h

variable [TopologicalSpace U] [DiscreteTopology U]

def ch {G : Type} [Group G] [TopologicalSpace G] (π : G →ₜ* U) (ξ : U →* ℂ_[p]ˣ) : G →ₜ* ℂ_[p]ˣ :=
  .comp ⟨ξ, continuous_of_discreteTopology⟩ π

theorem isOfFinOrder_ch {G : Type} [Group G] [TopologicalSpace G] (π : G →ₜ* U) (ξ : U →* ℂ_[p]ˣ) : IsOfFinOrder (ch π ξ) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨Fintype.card U, Fintype.card_pos, ContinuousMonoidHom.ext fun g => by
    rw [ContinuousMonoidHom.pow_apply]
    exact (map_pow ξ _ _).symm.trans (by rw [pow_card_eq_one, map_one]; rfl)⟩

variable (hU : IsPGroup p U) {S T : Set (Place p)} [Fact (IsLevel K.toSubgroup S)] [Fact (IsLevel K'.toSubgroup S)]
  [Fact (IsLevel K.toSubgroup T)] [Fact (IsLevel K'.toSubgroup T)] (le : K' ≤ K)

def nm (π : Cl K.toSubgroup S →ₜ* U) (x : (edge B K S).𝔸 Λ) : (edge B K S).𝔸 Λ :=
  Algebra.norm _ (Grp.tw hU π.toMonoidHom (edge B K S).isHom_id x)

theorem spec_norm {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {F : Edge p H} {φ} (h : (edge B K S).IsHom F φ)
    (π : Cl K.toSubgroup S →* U) [IsDomain Λ'] (j : Λ →+* Λ') [IsLocalHom j] {η : U → U →* Λ'ˣ} (inj : η.Injective) (x) :
    F.spec j (Algebra.norm (F.𝔸 Λ) (Grp.tw hU π h x)) =
      Edge.map h (.id Λ') (∏ i, (edge B K S).twist ((η i).comp π) (fun _ => sub_one_mem hU _ _) ((edge B K S).spec j x)) := by
  rw [norm_eq (Λ := Λ') (η := fun i => (Units.coeHom Λ').comp (η i)) _ fun i j h => inj ((MonoidHom.cancel_left Units.coeHom_injective).1 h), map_prod]
  exact Finset.prod_congr rfl fun i _ => val_tw ..

theorem spec_down {Λ₁ : Type} [CommRing Λ₁] [CA.IsCNL Λ₁] [PComplete p Λ₁] (j : Λ →+* Λ₁) [IsLocalHom j] (sub : S ⊆ T) (z) :
    (edge B K S).spec j (Fam.down B le sub b z) = Fam.down B le sub (j.comp b) z := map_map' _ _ _ (fun _ => rfl) ..

local instance instIsCNLSubtypeUltraPadicComplexMemSubringWW (C : Coef p) : CA.IsCNL C.WW := ⟨⟩

variable {π : K.toSubgroup →ₜ* U} (sur : Function.Surjective π) (ker : ∀ g, π g = 1 ↔ g.1 ∈ K') (rel : X.Rel X' b fun _ => Z.Form.IsBC)
include sur ker rel

omit sur ker rel in
theorem map_nm_eq_algebraNorm (X : Forms B W K Λ) {H : Type} [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {F : Edge p H} {φ} (h : (edge B K S).IsHom F φ)
    (π : Cl K.toSubgroup S →ₜ* U) (x) : Edge.map h (.id Λ) (nm hU π x) = Algebra.norm (F.𝔸 Λ) (Grp.tw hU π.toMonoidHom h x) := by
  refine eq_of_dense (X.dense.mono fun x hx => ?_)
  obtain ⟨y, rfl, -⟩ := X.lim x hx
  obtain ⟨C, hC, η, -, -, i, -⟩ := exists_chars U y.C
  refine ⟨y.up hC, rfl, ?_⟩
  rw [Edge.spec_map, nm, spec_norm hU _ _ (y.up hC).f i, spec_norm hU _ _ (y.up hC).f i]
  exact congrArg _ (Edge.spec_id _ _)

end ArtinSoluble.L.Fix.Grp
