import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.Projectivity.CupProductExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.VertexGroupInjectivity.ClosedSubgroupsProjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SharpCount.SurfaceGroupHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.InfiniteIndexFreeness.CentralLiftInfiniteIndex

namespace AbsoluteGrothendieck.ClosedGroupLevels.LevelProjectivity
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem exists_sum_mul_sub_mul_eq_of_ne_zero {K : Type} [Field K] {g : ℕ} (s t : Fin g → K) (h : ¬ ((∀ i : Fin g, s i = 0) ∧ ∀ i : Fin g, t i = 0))
    (c : K) : ∃ u v : Fin g → K, ∑ i : Fin g, (s i * v i - t i * u i) = c := by
  classical
  rw [not_and_or, not_forall, not_forall] at h
  rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
  · refine ⟨0, Pi.single i (c / s i), ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [mul_div_cancel₀ _ hi]
  · refine ⟨Pi.single i (-c / t i), 0, ?_⟩
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp [mul_div_cancel₀ _ hi]

theorem map_prod_ofFn_commutators {G A : Type} [Group G] [Group A] (t : G →* A) {g : ℕ} (a b : Fin g → G) :
    t (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod =
      (List.ofFn fun i => t (a i) * t (b i) * (t (a i))⁻¹ * (t (b i))⁻¹).prod := by
  rw [PuncturedLineInertia.ProPGroups.map_prod_ofFn]
  simp only [map_mul, map_inv]

theorem projective_of_infinite_index : Prj_Cut p := by
  intro F _ _ _ _ _ _ g0 a0 b0 D hP hS hD hDo P Q _ _ q ⟨hf, hp, hs, hz, hcard⟩ t ht
  obtain ⟨U, h, ub, hU, hl, he⟩ := NodalDataConverse.VertexGroupInjectivity.exists_open_extension_of_locallyConstant_hom D t ht
  obtain ⟨g, a, b, -, hr, hu⟩ := OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p F hP ⟨g0, a0, b0, hS⟩ U hU
  have : Finite Q := Finite.of_surjective q hs
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  obtain ⟨y, hy, hyD⟩ : ∃ y ∈ U, y ∉ D := by
    by_contra hn
    push Not at hn
    exact hDo (le_antisymm h hn ▸ hU)
  obtain ⟨m, ⟨m1, m2⟩, ⟨x0, hx0⟩, m3⟩ := CuspedSurfaceGroupWeights.SharpEdgeCount.frattini_exists_hom_zmod_vanishing_on_closed_proper p (ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP U) (D.subgroupOf U)
    (hD.preimage continuous_subtype_val) (y := ⟨y, hy⟩) hyD
  let χ : U →* Multiplicative (ZMod p) := MonoidHom.mk' (fun u => Multiplicative.ofAdd (m u)) fun u v =>
    congrArg Multiplicative.ofAdd (m2 u v)
  have hχ : IsLocallyConstant χ := m1.comp Multiplicative.ofAdd
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (Multiplicative (ZMod p)) := Finite.of_equiv _ Multiplicative.ofAdd
  have un := fun t : U →* Multiplicative (ZMod p) =>
    hu _ (PuncturedLineInertia.ProPGroups.isPGroup_multiplicative_zmod₇ p) (fun i => t (a i)) (fun i => t (b i)) (by rw [← map_prod_ofFn_commutators, hr, map_one])
  have hne : ¬ ((∀ i : Fin g, m (a i) = 0) ∧ ∀ i : Fin g, m (b i) = 0) := fun hh => hx0 (by
    have := (un 1).unique (y₁ := χ) (y₂ := 1) ⟨hχ, fun i => congrArg Multiplicative.ofAdd (hh.1 i),
      fun i => congrArg Multiplicative.ofAdd (hh.2 i)⟩ ⟨IsLocallyConstant.const _, fun _ => rfl, fun _ => rfl⟩
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun this x0))
  let e : Multiplicative (ZMod p) ≃* q.ker := mulEquivOfPrimeCardEq (CuspedSurfaceGroupWeights.SharpEdgeCount.card_multiplicative_zmod p) hcard
  let ζ : Multiplicative (ZMod p) →* Subgroup.center P := (Subgroup.inclusion hz).comp e.toMonoidHom
  have hζ : ∀ r : ZMod p, q (pz ζ r) = 1 := fun r => (e (Multiplicative.ofAdd r)).2
  let x : Fin g → P := fun i => Function.surjInv hs (ub (a i))
  let x' : Fin g → P := fun i => Function.surjInv hs (ub (b i))
  have hx : ∀ i, q (x i) = ub (a i) := fun i => Function.surjInv_eq hs _
  have hx' : ∀ i, q (x' i) = ub (b i) := fun i => Function.surjInv_eq hs _
  have hc : (List.ofFn fun i => x i * x' i * (x i)⁻¹ * (x' i)⁻¹).prod ∈ q.ker := by
    rw [MonoidHom.mem_ker, map_prod_ofFn_commutators]
    simp only [hx, hx']
    rw [← map_prod_ofFn_commutators, hr, map_one]
  obtain ⟨u, v, huv⟩ := exists_sum_mul_sub_mul_eq_of_ne_zero _ _ hne (Multiplicative.toAdd (e.symm ⟨_, hc⟩⁻¹))
  have : Finite (CupProductExtension ζ) := Finite.of_equiv _ hzE.symm
  have hH : IsPGroup p (CupProductExtension ζ) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hp
    refine IsPGroup.of_card (n := k + 2) ?_
    rw [Nat.card_congr hzE, Nat.card_prod, Nat.card_prod, hk, Nat.card_zmod]
    ring
  obtain ⟨s, ⟨s1, s2, s3⟩, -⟩ := hu (CupProductExtension ζ) hH (fun i => ⟨x i, m (a i), u i⟩) (fun i => ⟨x' i, m (b i), v i⟩) (by
    rw [cupProductExtension_prod_commutator, cupProductExtension_one_def]
    refine CupProductExtension.ext ?_ rfl rfl
    dsimp only
    rw [huv]
    show _ * ((e (e.symm ⟨_, hc⟩⁻¹) : q.ker) : P) = 1
    rw [e.apply_symm_apply]
    exact mul_inv_cancel _)
  have e1 : hzA.comp s = χ := (un χ).unique
    ⟨s1.comp hzA, fun i => congrArg hzA (s2 i), fun i => congrArg hzA (s3 i)⟩ ⟨hχ, fun _ => rfl, fun _ => rfl⟩
  have e2 : (hzQ q hζ).comp s = ub :=
    (hu Q (hp.of_surjective q hs) (fun i => ub (a i)) (fun i => ub (b i)) (by rw [← map_prod_ofFn_commutators, hr, map_one])).unique
      ⟨s1.comp (hzQ q hζ), fun i => (congrArg (hzQ q hζ) (s2 i)).trans (hx i),
        fun i => (congrArg (hzQ q hζ) (s3 i)).trans (hx' i)⟩ ⟨hl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨MonoidHom.mk' (fun d : D => (s ⟨d, h d.2⟩).x) fun d d' => ?_,
    (s1.comp CupProductExtension.x).comp_continuous (continuous_subtype_val.subtype_mk _), fun d => ?_⟩
  · have h0 : (s ⟨d, h d.2⟩).a = 0 :=
      (congrArg Multiplicative.toAdd (DFunLike.congr_fun e1 (⟨d, h d.2⟩ : U))).trans (m3 (⟨d, h d.2⟩ : U) d.2)
    have h1 := congrArg CupProductExtension.x (map_mul s ⟨d, h d.2⟩ ⟨d', h d'.2⟩)
    rw [cupProductExtension_mul_def, h0, zero_mul, pz_zero_eq_one, mul_one] at h1
    exact h1
  · exact (DFunLike.congr_fun e2 ⟨d, h d.2⟩).trans (he d)

end
end AbsoluteGrothendieck.ClosedGroupLevels.LevelProjectivity
