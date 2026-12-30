import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Comparison.Primitivity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.NormRelations.Steps
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] {V : Values D.B .one} {T Z 𝓛 : Set (Place p)} [Fact (IsLevel D.K.toSubgroup T)]

namespace PrimUp
section
variable {B : Base p} {K L L₁ : LimitField p} [B.Over K.toSubgroup] [B.Over L.toSubgroup] [B.Over L₁.toSubgroup] [Fact (IsLevel K.toSubgroup T)]
  [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)] {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A]

theorem down_down (h : L ≤ K) (k : L₁ ≤ L) (x) :
    down B h (subset_refl T) (.id A) (down B k (subset_refl T) (.id A) x) = down B (k.trans h) (subset_refl T) (.id A) x := by
  have key : ∀ γ (c : (edge B L₁ T).IsHom (edge B K T) γ), γ = (Cl.map (K := K.toSubgroup) (L := L.toSubgroup) h subset_rfl).comp (Cl.map k subset_rfl) →
      down B h (subset_refl T) (.id A) (down B k (subset_refl T) (.id A) x) = Edge.map c (.id A) x := by rintro _ c rfl; exact Edge.map_map _ _ _ _ c x
  exact key _ _ (DFunLike.ext _ _ ((toCl_surjective _ _).forall.2 fun g => by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, FamilyComparison.map_toCl k, FamilyComparison.map_toCl h, FamilyComparison.map_toCl (k.trans h)]))

variable [IsIso B]

theorem bc (le : L₁ ≤ L) (C) : (isLim_triv B L C).forms.Rel (isLim_triv B L₁ C).forms (.id _) fun _ => ArtinSoluble.Z.Form.IsBC :=
  (isLim_triv B L C).forms.dense.mono fun _ h => ⟨h, h, ((isLim_triv B L C).field.le (isLim_triv B L₁ C).field le).mono fun m k =>
    ⟨k, .of_forall fun _ => ⟨{1}, (ArtinSoluble.C.trivial_euler (isPadicAvatar_triv B L C m) _).2.trans (by simp [ArtinSoluble.Z.ofRoots]),
      (ArtinSoluble.C.trivial_euler (isPadicAvatar_triv B L₁ C m) _).2.trans (by simp [ArtinSoluble.Z.ofRoots])⟩⟩⟩

theorem exists_mu (C : Coef p) : ∃ C', C ≤ C' ∧ ∃ ζ : C'.WW, IsPrimitiveRoot ζ p := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
  exact ⟨C ⊔ ⟨.adjoin ℚ_[p] {ζ}⟩, le_sup_left, ⟨_, (Coef.mem_ultralimitRing _).2 ⟨_, fun _ => Coef.Br_le_Br_of_le le_sup_right
    (Coef.Oc_le_Br ⟨ζ, ⟨IntermediateField.mem_adjoin_simple_self _ _, (h.isOfFinOrder (NeZero.ne _)).norm_eq_one.le⟩, rfl⟩), .const _⟩⟩,
    IsPrimitiveRoot.coe_submonoidClass_iff.1 ((h.map_of_injective (algebraMap _ ℂ_[p]).injective).map_of_injective (algebraMap _ (Ultra ℂ_[p])).injective)⟩
end

omit [IsIso D.B] in
theorem deg_K1 : D.K1.toSubgroup.relIndex D.Kω = p := by
  let f : D.Kω.toSubgroup →* Multiplicative (ZMod p) := .mk' (fun g => .ofAdd (D.rot g)) fun a b => D.rot_mul_Kω a.2 (D.K_le_F (D.Kω_le_K b.2))
  rw [Subgroup.relIndex, show D.K1.toSubgroup.subgroupOf D.Kω = f.ker from Subgroup.ext fun g => D.mem_K1.trans (and_iff_right g.2), Subgroup.index_ker,
    f.range_eq_top.2 fun a => (D.rot_surj a.toAdd).elim fun g h => ⟨⟨g, h.1⟩, h.2⟩]
  simp

variable {L L₁ : LimitField p} [D.B.Over L.toSubgroup] [D.B.Over L₁.toSubgroup] [Fact (IsLevel L.toSubgroup T)] [Fact (IsLevel L₁.toSubgroup T)]

omit [IsIso D.B] in
theorem through_prod {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [PComplete p A] (h : L ≤ D.K) {x} {y : ℕ → _}
    (k : Through D Z 𝓛 (down D.B h (subset_refl T) (.id A) x)) (e : ∀ i, y i - x ∈ Edge.𝕀 A _) {n z} (a : Associated (∏ i ∈ .range n, y i) z) :
    Through D Z 𝓛 (down D.B h (subset_refl T) (.id A) z) := by
  refine .of_dvd_pow ?_ (dvd_pow (map_dvd _ a.symm.dvd) one_ne_zero)
  rw [map_prod]
  exact Finset.prod_induction _ _ (fun _ _ => .mul) (k.of_dvd_pow (n := 0) (one_dvd _)) fun i _ =>
    k.congr (by rw [← RingHom.map_sub]; exact (Edge.extends_map _ _).mem (e i))

end PrimUp

end ArtinSoluble.L.Fam
