import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.LevelGenerators
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.ActionUpToInner
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.PadicHomsOnQuotient

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField
open AbsoluteGrothendieck.L0 (Qb chi form GaussField₂)
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0 (Base Arith)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [TotallyDisconnectedSpace G] {T : BranchedGaloisCover (Qb p) G} {X : Base p} {A : Arith X} {q : X.F →* G}
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem exists_finset_action_conj (hM : Mea p T A q) (W : Subgroup (padicAbsGaloisGroup p)) (hW : IsOpen (W : Set (padicAbsGaloisGroup p))) :
    ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B → σ ∈ W ∧ ∃ hσ : σ ∈ A.G1, ∃ u, ∀ v, κ (q v) = q (u * A.ρ1 ⟨σ, hσ⟩ v * u⁻¹) := by
  classical
  obtain ⟨hg, -, hc, hq, -, U, i, r, hU, hi, hr, hs, ho⟩ := hM
  obtain ⟨BU, u1, -, u3⟩ := exists_finset_determining_map_up_to_subgroup U ⊤ isOpen_univ
  have hj : Function.Injective i := i.toRingHom.injective
  choose O hO hOr using ho
  obtain ⟨c', hc'⟩ := (openSubgroupsFiniteConstants_holds p).2 (W ⊓ (A.G1 ⊓ ⨅ z ∈ BU, O z)) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact hW.inter (A.G1_open.inter (isOpen_biInter_finset fun z _ => hO z)))
  refine ⟨BU.preimage i hj.injOn ∪ c'.image (algebraMap (Qb p) _), fun σ τ1 κ o1 => ?_⟩
  obtain ⟨h0, hσ, hσ'⟩ := hc' σ fun x hx => (algebraMap (Qb p) T.KK).injective
    ((o1.1 x).symm.trans (o1.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
  have hσ' : σ ∈ ⨅ z ∈ BU, O z := hσ'
  simp only [Subgroup.mem_iInf] at hσ'
  obtain ⟨s, hsi⟩ := exists_ringAut_extending_to_full_tower p hg T U hU q hq i hi hr σ.toRingEquiv τ1 κ _ o1
  obtain ⟨u, hu, eu⟩ := u3 σ (r ⟨σ, hσ⟩) s σ.surjective (hs ⟨σ, hσ⟩).1
    (fun x => by rw [← i.commutes, hsi, o1.1, i.commutes]) (fun z hz => hOr z _ (hσ' z hz)) fun y hy => by
      obtain ⟨z, rfl⟩ := (hr y).2 fun v _ => u1 y hy v trivial
      rw [hsi, o1.2.2 z (Finset.mem_union_left _ (Finset.mem_preimage.2 hy))]
  refine ⟨h0, hσ, u, fun v => T.inj (RingEquiv.ext fun z => hj ?_)⟩
  obtain ⟨z, rfl⟩ := τ1.surjective z
  rw [← o1.2.1, hi, ← hsi, ← hsi, hi, eu, eu, (hs ⟨σ, hσ⟩).2.1]
  show (U.af _ * U.af _) _ = (U.af _ * U.af u) _
  rw [← map_mul, ← map_mul, inv_mul_cancel_right]
theorem additive_map_conj_eq₂ {F R : Type} [Group F] [AddCommGroup R] {w : F → R} (h : ∀ v ∈ (⊤ : Subgroup F), ∀ v' ∈ (⊤ : Subgroup F), w (v * v') = w v + w v')
    (u v : F) : w (u * v * u⁻¹) = w v := by
  have h1 := h (u * v * u⁻¹) trivial u trivial
  rw [inv_mul_cancel_right, h u trivial v trivial, add_comm] at h1
  exact (add_right_cancel h1).symm
omit [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem Wt_of_comp_mem_WK (hM : Mea p T A q) (w : G → ℂ_[p]) (h : w ∘ q ∈ ClosedSurfaceTowers.CrossedProductTowers.SurfaceWeightOneHoms A ⊤) : HasWeightOneOn p T ⊤ w := by
  obtain ⟨h1, h2, W, hW, h3⟩ := h
  obtain ⟨B, hB⟩ := exists_finset_action_conj hM W hW
  have qc := hM.2.2.1
  have qs := hM.2.2.2.1
  refine ⟨continuousOn_univ.2 ((qc.isClosedMap.isQuotientMap qc qs).continuous_iff.2 (continuousOn_univ.1 h1)), fun v _ v' _ => ?_,
    B, fun σ τ κ o v _ => ?_⟩
  · obtain ⟨v, rfl⟩ := qs v
    obtain ⟨v', rfl⟩ := qs v'
    rw [← map_mul]; exact h2 v trivial v' trivial
  · obtain ⟨v, rfl⟩ := qs v
    obtain ⟨h0, hσ, u, hu⟩ := hB σ τ κ o
    rw [hu]
    exact (additive_map_conj_eq₂ h2 u _).trans (h3 ⟨σ, hσ⟩ h0 v trivial).2
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] in
theorem comp_mem_WK_of_Wt (hM : Mea p T A q) (w : G → ℂ_[p]) (hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p)) (h : HasWeightOneOn p T ⊤ w) : w ∘ q ∈ ClosedSurfaceTowers.CrossedProductTowers.SurfaceWeightOneHoms A ⊤ := by
  classical
  obtain ⟨h1, h2, B', h3⟩ := h
  obtain ⟨B, hB⟩ := exists_finset_action_conj hM ⊤ isOpen_univ
  obtain ⟨c, hc⟩ := hS B B'
  obtain ⟨W, hW, h4⟩ := (openSubgroupsFiniteConstants_holds p).1 c
  refine ⟨h1.comp hM.2.2.1.continuousOn fun _ _ => trivial, fun v _ v' _ => ?_, W, hW, fun σ hσ v _ => ⟨trivial, ?_⟩⟩
  · show w (q _) = _
    rw [map_mul]; exact h2 _ trivial _ trivial
  · obtain ⟨τ, τ', κ, o, o', -⟩ := hc σ ((h4 _).1 hσ)
    obtain ⟨-, _, u, hu⟩ := hB σ τ κ o
    have := h3 σ τ' κ o' (q v) trivial
    rw [hu, map_mul, map_mul, map_inv, additive_map_conj_eq₂ h2] at this
    exact this
end
theorem exists_representation_over_model {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
    [T2Space Q] [TotallyDisconnectedSpace Q] (T : BranchedGaloisCover k Q) (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M]
    [Algebra k M] [IsScalarTower k (RatFunc k) M] (j : M →ₐ[k] T.KK) (hF : ProfiniteSurfaceGroupLocal.Fix T.af j) :
    ∃ (ι : T.KK →+* AlgebraicClosure M) (π : GaM M →* Q), (∀ m, ι (j m) = algebraMap M _ m) ∧ Continuous π ∧ Function.Surjective π ∧
      (∀ γ z, ι (T.af (π γ) z) = γ (ι z)) ∧ ∀ w, w ∈ Set.range ι ↔ ∀ γ, π γ = 1 → γ w = w := by
  obtain ⟨ι, ρ, hc, hs, hj, h1, -, h3, h4⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group k M Q Q T.KK T.af _ (MonoidHom.id Q) T.lin hF
    continuous_id Function.surjective_id fun f hf => T.inj (hf.trans (map_one T.af).symm)
  have he : ∀ γ z, ι (T.af (ρ γ) z) = γ (ι z) := fun γ z => by
    obtain ⟨f, hf⟩ := h1 γ
    rw [h3 γ f hf]
    exact hf z
  refine ⟨ι, ρ, hj, hc, hs, he, fun w => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨z, rfl⟩ γ hγ
    rw [← he, hγ, map_one]
    rfl
  · refine h4 w fun γ hγ => h γ (h3 γ 1 fun z => ?_)
    rw [map_one, hγ]
    rfl
theorem rw_main : compactGroupSecondProperty := by
  intro p _ G _ _ _ _ _ _ T X A q hM
  refine ⟨fun w => ⟨Wt_of_comp_mem_WK hM w, comp_mem_WK_of_Wt hM w⟩, fun R => ?_⟩
  obtain ⟨hg, ht, hc, hq, -, U, i, r, hU, hi, hr, hs⟩ := hM
  have hj : Function.Injective i := i.toRingHom.injective
  have hF : ∀ z, z ∈ Set.range (i.comp R.j) ↔ ∀ d, U.af d z = z := fun z => ⟨by
    rintro ⟨m, rfl⟩ d
    exact (hi d _).symm.trans (congrArg i ((R.fix _).1 ⟨m, rfl⟩ _)), fun h => by
    obtain ⟨y, rfl⟩ := (hr z).2 fun v _ => h v
    obtain ⟨m, rfl⟩ := (R.fix y).2 fun d => hj (by obtain ⟨v, rfl⟩ := hq d; rw [hi, h])
    exact ⟨m, rfl⟩⟩
  obtain ⟨ι, π, a1, a2, a3, a4, a5⟩ := exists_representation_over_model U R.M (i.comp R.j) fun z => (hF z).symm
  let R' : TowerInAlgebraicClosure₂ U := ⟨R.M, i.comp R.j, ι, π, IntermediateField.ext fun z => (hF z).trans (tower_mem_fixedField_top_iff U z).symm, hF, a1, a2, a3, a4, a5⟩
  obtain ⟨b1, b2⟩ := ((rep_of p (Qb p) X.F U).2 R' hg.2.1).2 _ hU
  refine ⟨b1, fun h ab c hab hw => ?_⟩
  obtain ⟨E, hE⟩ := exists_algebraicClosure_hom_extending R (ι.comp (i : T.KK →+* U.KK))
  obtain ⟨δ, hδ⟩ := exists_galois_of_embeddings_agree (RingHom.id _) E fun m => by rw [← R.ovr, hE]; exact (a1 m).trans (R.ovr m).symm
  have e : ∀ γ, R.π (δ⁻¹ * γ * δ⁻¹⁻¹) = q (π γ) := fun γ => pi_eq_of_compatible_embedding R E γ _ _ (fun z => by
    rw [hE, hE]
    exact (a4 γ _).symm.trans (congrArg ι (hi _ _).symm)) fun z => by
    rw [← hδ, ← hδ]; simp
  have e' : ab ∘ R.π = (ab ∘ q) ∘ R'.π := funext fun γ => funext fun l => by
    show _ = ab (q (π γ)) l
    rw [← e, map_mul, map_mul, map_inv R.π δ⁻¹]
    exact (additive_map_conj_eq₂ (w := fun v => ab v l) (hab l).2 _ _).symm
  have hab' : ∀ l, IsHom p ⊤ fun v => (ab ∘ q) v l := fun l => ⟨(hab l).1.comp hc.continuousOn fun _ _ => trivial, fun x _ y _ => by
    show ab (q _) l = _
    rw [map_mul]; exact (hab l).2 _ trivial _ trivial⟩
  have m' : Mea p U A (MonoidHom.id _) := ⟨hg, ht, continuous_id, Function.surjective_id, by simp, U, AlgHom.id _ _, r, hU,
    fun _ _ => rfl, fun y => ⟨fun _ v hv => by rw [show v = 1 from hv, map_one]; rfl, fun _ => ⟨y, rfl⟩⟩, hs⟩
  obtain ⟨S, s1, -, s3⟩ := compactGroupFifthProperty_holds p X.F hg.2.1 U U R' h (ab ∘ q) c
    (sta_holds p X.F _ _ hg U _ ⟨U, AlgHom.id _ _, hU, fun _ _ => rfl, rfl⟩).1 hab' (Wt_of_comp_mem_WK m' _ hw)
  rw [e']
  refine ⟨s1, fun γ hγ => funext fun l => ?_, s3⟩
  have := (hab' l).2 1 trivial 1 trivial
  simp only [mul_one] at this
  show (ab ∘ q) (R'.π γ) l = 0
  rw [b2 γ hγ]; exact left_eq_add.1 this
end ProPGrothendieck.MetabelianQuotients
