import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part55

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements Kv CentralizerFixesRootsOfUnity)
open AbsoluteGrothendieck.L0 (Qb)
theorem card_continuousHom_trivialOn_quotient_eq {Q Q' A : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group Q'] [TopologicalSpace Q'] [T2Space Q'] [Group A] [TopologicalSpace A] (π : Q →* Q') (cπ : Continuous π)
    (J : Set Q) (kJ : ∀ d, π d = 1 → d ∈ J) (O : Subgroup Q) (cO : IsClosed (O : Set Q)) (hJ : J ⊆ O) :
    Nat.card {l : O.map π →* A // Continuous l ∧ ∀ d : O.map π, d.1 ∈ π '' J → l d = 1} = Nat.card {l : O →* A // Continuous l ∧ ∀ d : O, d.1 ∈ J → l d = 1} := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 cO.isCompact
  have cs : Continuous (π.subgroupMap O) := Continuous.subtype_mk (cπ.comp continuous_subtype_val) _
  have ss := π.subgroupMap_surjective O
  have qm : Topology.IsQuotientMap (π.subgroupMap O) := cs.isClosedMap.isQuotientMap cs ss
  refine Nat.card_eq_of_bijective (fun l => ⟨l.1.comp (π.subgroupMap O), l.2.1.comp cs, fun d hd => l.2.2 _ ⟨d.1, hd, rfl⟩⟩) ⟨fun l m e => Subtype.ext ?_, fun l => ?_⟩
  · exact (MonoidHom.cancel_right ss).1 (congrArg Subtype.val e)
  · have hk : (π.subgroupMap O).ker ≤ l.1.ker := fun x hx => l.2.2 x (kJ _ (congrArg Subtype.val hx))
    have e : ((π.subgroupMap O).liftOfSurjective ss ⟨l.1, hk⟩).comp (π.subgroupMap O) = l.1 := MonoidHom.liftOfRightInverse_comp _ _ _ ⟨l.1, hk⟩
    refine ⟨⟨(π.subgroupMap O).liftOfSurjective ss ⟨l.1, hk⟩, qm.continuous_iff.2 ?_, ?_⟩, Subtype.ext e⟩
    · exact (l.2.1.congr fun x => (DFunLike.congr_fun e x).symm)
    · rintro d ⟨j, hj, h⟩
      rw [show d = π.subgroupMap O ⟨j, hJ hj⟩ from Subtype.ext h.symm]
      exact (DFunLike.congr_fun e _).trans (l.2.2 _ hj)
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {Y' : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {π : Y.Q →* Y'.Q} {T' : BranchedGaloisCover (Qb p) Y'.Q} {ι : T'.KK →ₐ[Qb p] T.KK} {v' : AbsoluteValue T'.KK ℝ}
theorem inertia_quotient_eq_image (na : IsNonarchimedean v) (sπ : Function.Surjective π) (hr : ι.fieldRange = fx (Qb p) T.af π.ker) (hι : ∀ d a, ι (T'.af (π d) a) = T.af d (ι a)) (hv : ∀ a, v' a = v (ι a))
    {I : Subgroup Y.Q} (e : (I : Set Y.Q) = DistinguishedElements T v) (c : IsClosed (I : Set Y.Q)) (kI : π.ker ≤ I) : G.AuxiliaryGroupSubset T' v' = π '' DistinguishedElements T v := by
  refine Set.Subset.antisymm (fun d' h => ?_) ?_
  · obtain ⟨d, rfl⟩ := sπ d'
    refine ⟨d, e.le (A.P.mem_of_forall_openSubgroup_mem_of_isClosed Y I c fun U o => ?_), rfl⟩
    obtain ⟨b, b1, b2⟩ := exists_inertial_inv_mul_mem T v na U U.isOpen d fun a ha va => by
      have : a ∈ fx (Qb p) T.af π.ker := (tower_mem_fixedField_iff T _ _).2 fun k hk => (tower_mem_fixedField_iff T _ _).1 ha k (o (kI hk))
      rw [← hr] at this
      obtain ⟨a', rfl⟩ := this
      change v (T.af d (ι a') - ι a') < 1
      rw [← hι, ← map_sub, ← hv]
      exact h a' ((hv a').trans_le va)
    simpa using U.mul_mem (o (e.ge b1)) b2
  · rintro _ ⟨d, h, rfl⟩ a va
    rw [hv, map_sub, hι]
    exact h _ ((hv a).symm.trans_le va)
variable {D : Derivation (Qb p) T.KK T.KK} {x : T.KK} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {D' : Derivation (Qb p) T'.KK T'.KK} {x' : T'.KK}
theorem card_continuousHom_trivialOn_inertia_eq (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (hx : x ∈ fx (Qb p) T.af ⊤) (hD : D x = 1) (st : stD S T v D x Y' π T' ι v' D' x')
    {I : Subgroup Y.Q} (e : (I : Set Y.Q) = DistinguishedElements T v) (c : IsClosed (I : Set Y.Q)) (uI : ∀ i q, cu S i q ∈ I) (O : OpenSubgroup Y.Q) (hO : I ≤ O) :
    Nat.card {l : O.toSubgroup →* Multiplicative (ZMod p) // Continuous l ∧ ∀ d : O.toSubgroup, d.1 ∈ I → l d = 1} = p ^ (O.toSubgroup.index * (γ - 1) + 1) := by
  have kI : π.ker ≤ I := st.k ▸ st_le c uI
  have in' := inertia_quotient_eq_image na st.s st.rg st.eq (fun a => (st.hv a).symm) e c kI
  have ij : Function.Injective ι := ι.injective
  have a5 := y_A5 p Y' T' v' D' x' st.auxiliaryFullCondition (fun a b => by rw [← st.hv, ← st.hv, ← st.hv, map_add]; exact na _ _) (fun c => by rw [← st.hv, ι.commutes, vc])
    ((tower_mem_fixedField_top_iff T' x').2 fun d' => by
      obtain ⟨d, rfl⟩ := st.s d'
      exact ij (by rw [st.eq, st.hx, (tower_mem_fixedField_top_iff T x).1 hx]))
    (ij (by rw [st.hD, st.hx, hD, map_one])) st.oy
  have ix : (O.toSubgroup.map π).index = O.toSubgroup.index := Subgroup.index_map_eq _ st.s (kI.trans hO)
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  have : (O.toSubgroup.map π).FiniteIndex := ⟨ix ▸ Subgroup.FiniteIndex.index_ne_zero⟩
  have oo : IsOpen (O.toSubgroup.map π : Set Y'.Q) := (O.toSubgroup.map π).isOpen_of_isClosed_of_finiteIndex (O.isClosed.isCompact.image st.c).isClosed
  have h := (a5.2 ⟨_, oo⟩ (by rw [in', ← e]; exact Set.image_mono hO)).2.2
  have t := card_continuousHom_trivialOn_quotient_eq (A := Multiplicative (ZMod p)) π st.c I (fun d hd => kI hd) O.toSubgroup O.isClosed hO
  rw [in', ← e] at h
  rw [← ix, ← st.g]
  exact t.symm.trans h
end ProPGrothendieck.CurveTowers.W
