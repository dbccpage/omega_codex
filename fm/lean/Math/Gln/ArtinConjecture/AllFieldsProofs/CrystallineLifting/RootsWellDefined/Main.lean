import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentExistence
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.RepresentationRootsUnique
variable {p : ℕ} [Fact p.Prime]

theorem resDeg_spec (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] :
    0 < resDeg 𝒦 ∧ EichlerShimuraIwahori.ResidueFieldDegreeDivides 𝒦.fixingSubgroup (resDeg 𝒦) := by
  let u : 𝒦ˣ := Units.mk0 (p : 𝒦) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hu : ‖(u : 𝒦)‖ ^ Module.finrank ℚ_[p] 𝒦 = ‖(p : ℚ_[p])‖ ^ Module.finrank ℚ_[p] 𝒦 := by
    rw [Units.val_mk0, show (p : 𝒦) = algebraMap ℚ_[p] 𝒦 p from (map_natCast _ _).symm, norm_algebraMap']
  obtain ⟨h0, s, hs, hd⟩ : resDeg 𝒦 ∈ {f | 0 < f ∧ ∃ s ∈ 𝒦.fixingSubgroup, HasDeg s f} :=
    Nat.sInf_mem ⟨_, Module.finrank_pos, _, (art 𝒦 u).2, hasDeg_artinMap hu⟩
  exact ⟨h0, h0, fun x hx hx1 => by simpa [hx s hs] using hd x hx1⟩

theorem charpoly_eq {n : ℕ} {R : Type} [CommRing R] (X : GL (Fin n) R) {A A' : Matrix (Fin n) (Fin n) R}
    (h : A' * X.val = X.val * A) : A'.charpoly = A.charpoly := by
  have e : (X : Matrix (Fin n) (Fin n) R) * A * (X⁻¹ : GL (Fin n) R).val = A' := by
    rw [← h, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [← e]
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj X A

theorem perm_of_prod_eq {K : Type} [Field K] {n : ℕ} {α α' : Fin n → K}
    (h : ∏ i, (Polynomial.X - Polynomial.C (α' i)) = ∏ i, (Polynomial.X - Polynomial.C (α i))) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, α' i = α (σ i) := by
  have hr : ∀ β : Fin n → K, (∏ i, (Polynomial.X - Polynomial.C (β i))).roots = (List.ofFn β : Multiset K) := fun β => by
    rw [show ∏ i, (Polynomial.X - Polynomial.C (β i)) =
        ((Finset.univ.val.map β).map fun a => Polynomial.X - Polynomial.C a).prod by rw [Multiset.map_map]; rfl,
      Polynomial.roots_multiset_prod_X_sub_C, Fin.univ_val_map]
  classical
  have hm : Finset.univ.val.map α' = Finset.univ.val.map α := by
    rw [Fin.univ_val_map, Fin.univ_val_map, ← hr, ← hr, h]
  have hc : ∀ c : K, Fintype.card {i // α' i = c} = Fintype.card {i // α i = c} := fun c => by
    have e := congrArg (Multiset.count c) hm
    rw [Multiset.count_map, Multiset.count_map] at e
    simpa only [Fintype.card_subtype, Finset.card_def, Finset.filter_val, eq_comm] using e
  refine ⟨Equiv.ofFiberEquiv (f := α') (g := α) fun c => Fintype.equivOfCardEq (hc c), fun i => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ i).symm

theorem main : ST.frobeniusRootsUniqueUpToOrder (p := p) := by
  intro 𝒦 _ n V α α' ⟨A, hA, eA⟩ ⟨A', hA', eA'⟩
  obtain ⟨X, hX⟩ := (EichlerShimuraIwahori.laws_holds p).uniq _ _ _ _ A A' 𝒦.fixingSubgroup_isOpen (resDeg_spec 𝒦).2 hA hA'
  exact perm_of_prod_eq (by rw [← eA, ← eA', charpoly_eq X hX])

end ArtinAllFieldsProofs.RepresentationRootsUnique
