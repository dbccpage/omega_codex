import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.ClassificationAndLFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.IdentityTheorem
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.HeckeCharacter
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
open NumberField Filter Topology
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis
theorem CycExt.cyclicExtensionNormCharacter_of_cycExt (gr : GlobRec) {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s σ η}
    (C : CycExt k k' d s σ η) (hd : d.Prime) : CyclicExtensionNormCharacter k k' d σ η := by
  obtain ⟨le, mem, res, ⟨ξ, hξ, hs⟩, χ, hχ, hη⟩ := C
  have : NeZero d := ⟨hd.ne_zero⟩
  have pw : ∀ (j : ℕ) (a : k'), ((σ ^ j) a : Qb) = (s ^ j) a := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun a => by rw [pow_succ', pow_succ', AlgEquiv.mul_apply, ← ih]; exact res _
  have gm : ∀ {L : Fld} {g : G}, g ∈ Gal L ↔ ∀ x ∈ L, g x = x := IntermediateField.mem_fixingSubgroup_iff _ _
  refine ⟨le, fun a => ⟨fun h => ?_, fun h => Subtype.ext ((res a).trans (gm.1 mem _ h))⟩, ?_, fun a => ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup k]
    intro (g : Gal k)
    let j := (ξ g).toAdd.val
    have : ξ ((⟨s, mem⟩ ^ j)⁻¹ * g) = 1 := by
      rw [map_mul, map_inv, map_pow, hs, ← ofAdd_nsmul]; simp [j]
    have e := gm.1 ((hξ _).1 this) a a.2
    have e2 : (s ^ j) a = a := MulAction.mem_stabilizer_iff.1 (pow_mem (S := MulAction.stabilizer G (a : Qb))
      (MulAction.mem_stabilizer_iff.2 ((res a).symm.trans (congrArg _ h))) j)
    apply (s ^ j)⁻¹.injective
    exact e.trans ((AlgEquiv.symm_apply_eq _).2 e2.symm).symm
  · rw [← ZMod.addOrderOf_one d, ← orderOf_ofAdd_eq_addOrderOf, ← hs, orderOf_eq_orderOf_iff]
    intro j
    rw [← map_pow, hξ, gm]
    exact ⟨fun h x hx => (pw j ⟨x, hx⟩).symm.trans (by rw [h]; rfl),
      fun h => RingEquiv.ext fun x => Subtype.ext ((pw j x).trans (h _ x.2))⟩
  · have o : IsOpen (Gal k' : Set G) := IntermediateField.fixingSubgroup_isOpen k'
    have c : Continuous χ := continuous_of_continuousAt_one χ (by
      refine (continuousAt_const (y := 1)).congr ?_
      filter_upwards [(o.preimage continuous_subtype_val).mem_nhds (one_mem (Gal k'))] with g hg
      exact ((hχ g).2 hg).symm)
    obtain ⟨g, hg⟩ := WeilDeligneTheory.F.toAb_surj (globalArtinMap₂ k a)
    have e : η.χ a = (χ g)⁻¹ := (hη a).trans (WeilDeligneTheory.F.hecke_spec c a g hg)
    refine (iff_of_eq (congrArg (· = 1) e)).trans (inv_eq_one.trans ((hχ g).trans ?_))
    refine ((gr k).2.2 k' ⟨le, inferInstance, fun a ha b hb => ?_⟩).1 a g hg
    have cm (x y : Gal k) : ((x * y * x⁻¹ * y⁻¹ : Gal k) : G) ∈ Gal k' := (hξ _).1 (by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_cancel_comm, mul_inv_cancel])
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using cm ⟨a, ha⟩ ⟨b, hb⟩
open Lc Lt SymmetricPowerDeduction.Loc in
theorem LiftInd.h (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) {k k' : Fld} [NumberField k] [NumberField k']
    {n m r : ℕ} {π : Cusp k (Fin n)} {Pi : Fin r → Cusp k' (Fin m)} (H : LiftInd π Pi) : WLiftH π Pi := by
  obtain ⟨β, rfl, o, B0, H⟩ := H
  obtain ⟨B2, h2⟩ := GaloisRepresentationBasics.cof_ae (k := k') inferInstance (eventually_all.2 fun j => (F _ _ (Pi j)).unr)
  refine ⟨B0 ∪ B2, fun Q hQ f => ?_⟩
  obtain ⟨t, t', τ, ⟨g, q⟩, a, b, c⟩ := H Q hQ fun p hp => f p (by simp [hp])
  have l := fun j => (B k' m (Pi j) (ptk k' Q hQ).v).1
  have s := fun j => h2 Q hQ (fun p hp => f p (by simp [hp])) hQ j _ (l j)
  choose y y1 _ y3 using fun j => hecke_ex W P (x := ptk k' Q hQ) (l j).1 (s j)
  refine ⟨t, _, a, y1, c.trans ?_⟩
  have u := hecke_sat W P (x := ptk k' Q hQ) g b
  have e : ∑ i, rec' (ptk k' Q hQ) _ ((reidx (o i).symm.toEquiv ((Pi i).loc (ptk k' Q hQ).v)).tw 0) =
      ∑ i, rec' (ptk k' Q hQ) _ ((Pi i).loc (ptk k' Q hQ).v) :=
    Finset.sum_congr rfl fun i _ => (congrArg _ (AutomorphicComparison.tw_zero _)).trans (rec_reidx P _ (l i).1)
  rw [← u.2, ← sup_unr u.1, (supp W P (x := ptk k' Q hQ) _ _ _ τ (fun i => good_reidx _ (l i).1) g q).trans
    (congrArg sup e), sup_unr (AutomorphicComparison.unr_sum.2 fun i => (P.cas _ _ _ (l i).1).1 (s i))]
  exact (map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun j _ => y3 j)
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (gr : GlobRec)
include W P F B gr
theorem cyclicBaseChange_existence_descent_of_normChar (a : CuspidalBaseChangeExistsNormChar) (d : InvariantCuspidalDescentNormChar) (e : AutomorphicInductionExistsNormChar) : CyclicBaseChangeExistenceDescent := fun k k' _ _ n _ σ η C h =>
  ⟨a k k' n σ η (C.cyclicExtensionNormCharacter_of_cycExt gr h) h, d k k' n σ η (C.cyclicExtensionNormCharacter_of_cycExt gr h) h, fun m π' x y z =>
    (e k k' n σ η (C.cyclicExtensionNormCharacter_of_cycExt gr h) h m π' x y z).imp fun _ c => ⟨c.1, c.2.1.h W P F B, c.2.2⟩⟩
theorem cyclicBaseChangeSelfTwist'' (b : SelfTwistBaseChangeNormChar) : CyclicBaseChangeSelfTwistExistence := fun k k' _ _ n _ σ η C h m π x y z =>
  (b k k' n σ η (C.cyclicExtensionNormCharacter_of_cycExt gr h) h m π x y z).imp fun _ => .imp fun _ c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.h W P F B⟩
end AutomorphicRepresentationsGL
