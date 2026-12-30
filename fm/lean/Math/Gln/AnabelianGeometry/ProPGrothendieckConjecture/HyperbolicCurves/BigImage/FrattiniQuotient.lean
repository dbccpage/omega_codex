import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.CohomologyAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.BigSets

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Topology
theorem scalar_of_zero_or_mulVec_injective {K : Type} [Field K] [IsAlgClosed K] {r : ℕ} (r2 : 2 ≤ r) {Y : Submodule K (Matrix (Fin r) (Fin r) K)} (o : 1 ∈ Y) (h : ∀ B ∈ Y, B = 0 ∨ B.mulVec.Injective) {B} (m : B ∈ Y) :
    ∃ a : K, B = a • 1 := by
  have : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.2 r2
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue B.mulVecLin
  obtain ⟨v, hv⟩ := ha.exists_hasEigenvector
  refine ⟨a, sub_eq_zero.1 ((h _ (sub_mem m (Y.smul_mem a o))).resolve_right fun i => hv.2 (i ?_))⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero, sub_eq_zero]
  exact hv.apply_eq_smul
theorem two_le_card_complement_of_pair {h r : ℕ} {i : Ix h} {e : Fin r → Ix h} (h2 : 2 ≤ h) (en : EnumeratesComplementOfPair₂ i e) : 2 ≤ r := by
  classical
  have : (Finset.univ : Finset (Ix h)) ⊆ insert i (insert i.swap (Finset.univ.image e)) := fun j _ => by
    have := en.2 j
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] at this ⊢
    tauto
  have a := (Finset.card_le_card this).trans (Finset.card_insert_le _ _)
  have b := Finset.card_insert_le i.swap (Finset.univ.image e)
  have c := Finset.card_image_le (s := Finset.univ) (f := e)
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at a c
  omega
theorem isClosedSubnormal_subgroupOf {E : Type} [Group E] [TopologicalSpace E] {N : Subgroup E} (h : IsClosedSubnormal N) (D : Subgroup E) : IsClosedSubnormal (N.subgroupOf D) := by
  obtain ⟨s, c, rfl, t, h⟩ := h
  exact ⟨s, fun i => (c i).subgroupOf D, rfl, by simp [t], fun i => ⟨(h i).1.preimage continuous_subtype_val, Subgroup.comap_mono (h i).2.1, fun g hg n hn => (h i).2.2 _ hg _ hn⟩⟩
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] {O : Subgroup Q} (ch : SubgroupLayerCondition O)
variable (p) in
def frattiniTrivialAutomorphisms : Subgroup (MulAut Q) where
  carrier := {κ | ActsTriviallyOnFrattiniQuotient p O κ}
  mul_mem' := fun {a b} h h' => ⟨h.1.comp h'.1, ch _ (h.1.comp h'.1), fun u hu => by
    obtain ⟨v, m, e⟩ := h.2.2 _ ((h'.2.1 u).2 hu)
    obtain ⟨v', m', e'⟩ := h'.2.2 u hu
    exact ⟨_, mul_mem m m', fun l z => by rw [MulAut.mul_apply, e l z, e' l z, (z.2.2.2 _ m _ m').2, Pi.one_apply]; ring⟩⟩
  one_mem' := ⟨continuous_id, fun _ => Iff.rfl, fun u _ => ⟨1, one_mem _, fun l z => by simp [e1_one z]⟩⟩
  inv_mem' := fun {a} h => ⟨continuous_mulAut_inv₃ h.1, ch _ (continuous_mulAut_inv₃ h.1), fun u hu => by
    obtain ⟨v, m, e⟩ := h.2.2 _ ((ch _ (continuous_mulAut_inv₃ h.1) u).2 hu)
    refine ⟨_, inv_mem m, fun l z => ?_⟩
    have a := e l z
    have b := (z.2.2.2 _ m _ (inv_mem m)).2
    rw [mul_inv_cancel, e1_one z, Pi.one_apply] at b
    rw [MulAut.apply_inv_self] at a
    linear_combination p * b - a⟩
omit [CompactSpace Q] [T2Space Q] in
include ch in
theorem trivialOnFrattini_of_isTrivialOnHoms {κ : MulAut Q} (h : IsTrivialOnHoms p O κ) : ActsTriviallyOnFrattiniQuotient p O κ := ⟨h.1, ch _ h.1, fun u hu => ⟨1, one_mem _, fun l z => by simp [e1_one z, h.2 l z u hu]⟩⟩
end
theorem key_exists_open_commutator_mem_scalarActing (pl : IntertwinersOfPerfectCore) {p : ℕ} [Fact p.Prime] {Q E I : Type} [Fintype I] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E] {O : Subgroup Q} {κ : E →* MulAut Q} (cκ : Continuous fun z : E × Q => κ z.1 z.2) {r : ℕ} {x : I → Q} {ζ : CharacterSpace₂ p O}
    {L : (I → ℂ_[p]) →ₗ[ℂ_[p]] Fin r → ℂ_[p]} {b : Fin r → Q → ℂ_[p]} {t : ℂ_[p]} (H : isCohomologyCoordinateSystem x ζ L b t) (r2 : 2 ≤ r) (G : Subgroup (MulAut Q)) (hG : ∀ k ∈ G, k ∈ characterStabilizer₇ ζ ∧ quotientsConvergeUniformly p O k)
    (tG : ∀ k, IsTrivialOnHoms p O k → k ∈ G) (K : OpenSubgroup Q) (kG : ∀ k : MulAut Q, Continuous k → (∀ u, u⁻¹ * k u ∈ K) → k ∈ G) {N : Subgroup E} (sb : IsClosedSubnormal N) {n : MulAut Q} (cn : Continuous n)
    (bg : HasMaximalConjugationSpan (automorphismCoordinateMatrix x L b '' {k ∈ κ '' N | IsTrivialOnHoms p O k})) (sc : ∀ g ∈ N, IsTrivialOnHoms p O (κ g) → ActsByScalars p O (n * κ g * n⁻¹ * (κ g)⁻¹)) :
    ∃ W : OpenSubgroup E, ∀ g ∈ W, κ g ∈ G ∧ κ g * n * (κ g)⁻¹ * n⁻¹ ∈ scalarActingAutomorphisms H := by
  let κ' : E →* MulAut Q := (MulAut.conj n).toMonoidHom.comp κ
  have e' : ∀ g, κ' g = n * κ g * n⁻¹ := fun _ => rfl
  have cκ' : Continuous fun z : E × Q => κ' z.1 z.2 := cn.comp (cκ.comp (continuous_fst.prodMk ((continuous_mulAut_inv₃ cn).comp continuous_snd)))
  let D := G.comap κ ⊓ G.comap κ'
  obtain ⟨U, hU⟩ := exists_openSubgroup_inv_mul_action_mem cκ K
  obtain ⟨U', hU'⟩ := exists_openSubgroup_inv_mul_action_mem cκ' K
  have oD : IsOpen (D : Set E) := Subgroup.isOpen_mono (H₁ := (U ⊓ U').toSubgroup) (fun g m => ⟨kG _ (continuous_action_aut cκ g) (hU g m.1), kG _ (continuous_action_aut cκ' g) (hU' g m.2)⟩) (U ⊓ U').isOpen
  have : CompactSpace D := isCompact_iff_compactSpace.1 (D.isClosed_of_isOpen oD).isCompact
  obtain ⟨ρ, e1, c1, t1⟩ := exists_continuous_rep_on_cohomology cκ H D fun g m => hG _ m.1
  obtain ⟨ρ', e2, c2, -⟩ := exists_continuous_rep_on_cohomology cκ' H D fun g m => hG _ m.2
  let T := (trivialOnHomsSubgroup₃ p H.ch).comap κ
  have cT : IsClosed (T : Set E) := by
    rw [show (T : Set E) = ⋂ l : {l // NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l}, ⋂ u : O, {g | l.1 (κ g⁻¹⁻¹ u) = l.1 u} from Set.ext fun g => by
      simp only [Set.mem_iInter, inv_inv]
      exact ⟨fun h l u => h.2 _ l.2 _ u.2, fun h => ⟨continuous_action_aut cκ g, fun l z u m => h ⟨l, z⟩ ⟨u, m⟩⟩⟩]
    exact isClosed_iInter fun l => isClosed_iInter fun u => isClosed_eq ((continuous_cocycle_action_inv_apply cκ H.ch l.2 u.2).comp continuous_inv) continuous_const
  have sT : IsClosedSubnormal (N ⊓ T) := sb_of_closed_normal_le sb ((isClosed_of_sb sb).inter cT) inf_le_left fun g m y k => ⟨N.mul_mem (N.mul_mem m k.1) (N.inv_mem m), by
    change IsTrivialOnHoms p O (κ _)
    rw [map_mul, map_mul, map_inv]
    exact tv_conj₂ H.ch (continuous_action_aut cκ g) k.2⟩
  have q : ∀ g : D, κ' g * (κ g)⁻¹ ∈ characterStabilizer₇ ζ ∧ normalisedAutomorphismMatrix x L b t (κ' g * (κ g)⁻¹) = ρ' g * 1 * ρ g⁻¹ := fun g => ⟨mul_mem (hG _ g.2.2).1 (inv_mem (hG _ g.2.1).1), by
    rw [cocycle_rep_mul H (hG _ g.2.2).1 (inv_mem (hG _ g.2.1).1), e1, e2, mul_one, ← map_inv]; rfl⟩
  obtain ⟨Y, W, o, h⟩ := pl p r D ρ r2 c1 t1 r ρ' _ 1 c2 (isClosedSubnormal_subgroupOf sT D) (hasMaximalConjugationSpan_of_smul (by
    rintro _ ⟨_, ⟨⟨g, m, rfl⟩, v⟩, rfl⟩
    exact ⟨t, _, ⟨⟨g, tG _ v, tG _ (tv_conj₂ H.ch cn v)⟩, ⟨m, v⟩, rfl⟩, by rw [e1, normalisedAutomorphismMatrix, smul_inv_smul₀ H.ne]⟩) bg) fun g m => by
      obtain ⟨-, a, e⟩ := (mem_scalarActingAutomorphisms_iff H (q g).1).2 (sc g m.1 m.2 ζ)
      exact ⟨a, by rw [← e, (q g).2, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, mul_one]⟩
  refine ⟨⟨W.toSubgroup.map D.subtype, oD.isOpenMap_subtype_val _ W.isOpen⟩, ?_⟩
  rintro _ ⟨g, m, rfl⟩
  have := inv_mem (show _ ∈ scalarActingAutomorphisms H from ⟨(q g).1, (q g).2 ▸ scalar_of_zero_or_mulVec_injective r2 o (fun B k => (h B k).1) ((h 1 o).2.1 g m)⟩)
  simp only [e', mul_inv_rev, inv_inv, ← mul_assoc] at this
  exact ⟨g.2.1, this⟩
theorem pairActionStatement_of_intertwiners (pb : ProPGrothendieck.HyperbolicCurves.NormalSubgroupsOfBigGroup) (pl : ProPGrothendieck.HyperbolicCurves.IntertwinersOfPerfectCore) : ProPGrothendieck.HyperbolicCurves.SubnormalChainPairActionStatement := by
  clear pb
  intro p _ Y S₀ O h x sx ch X A tg nc P E _ _ _ _ _ _ _ _ _ A₀ μ κ N _ ⟨_, cκ, _, ea⟩ sb n A₁ r i₀ η ζ cn cm en tr ⟨n1, sn⟩ sc
  have hp := Y.odd
  replace n1 := sub_ne_zero.2 n1
  have H := coordinate_system_of_en sx ch tr S₀ characterDiscOfFreeGroup_holds en n1
  have tΓ : ∀ e, IsTrivialOnHoms p O e → e ∈ characterStabilizer₇ ζ := fun e h => mem_characterStabilizer_of_continuous H h.1 fun u hu => character_aut_apply_eq_of_tv sx ch tr h hu
  rw [Set.image_congr (g := automorphismCoordinateMatrix x (symplecticCoordinateMap i₀ η (ζ.1 ∘ x - 1)) fun k => kc O x i₀ ζ.1 (η k)) fun g hg => by
    rw [my, (tΓ g hg.2).2]; rfl] at sn
  obtain ⟨⟨c0, z0, b0, n0⟩, c1, z1, b1⟩ := exists_cocycle_bz_eq_zero_and_exists_bz_ne_zero sx ch tr S₀ characterDiscOfFreeGroup_holds kernelValuesFinrank_holds A tg nc
  obtain ⟨m, hm⟩ := tr
  obtain ⟨⟨d, y, l, pc⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y S₀ sx ch
  obtain ⟨K1, hK1⟩ := exists_openSubgroup_trivialOnFrattini pc sx.1 ch
  obtain ⟨K2, hK2⟩ := d1_ker ⟨O, sx.1⟩ ζ.2.1 hm
  obtain ⟨K', lK, cK⟩ := ((galoisActionAndLayers_holds p X hp Y.Q A tg).2.2.1 (K1 ⊓ K2.toOpenSubgroup)).2.1
  let K : OpenNormalSubgroup Y.Q := ⟨K', ⟨fun u hu q => (cK _ (continuous_mulAut_conj q) u).2 hu⟩⟩
  have KO : ∀ u ∈ K', u ∈ O ∧ ζ.1 u = 1 := fun u hu => hK2 u (lK hu).2
  have nK : ∀ u ∈ K', n u ∈ K' := fun u => (cK n cn u).2
  have C := (co_holds p X hp _ _ _ Y.Q _ A.mp K').2 1
  have zK : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K'.toSubgroup 1 c := fun c z => d1_mono (fun u hu => (KO u hu).1) z fun u hu => (KO u hu).2.symm
  have e1 : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz 1 c = A.bz ζ.1 c := fun c z => (C c (zK c z)).1 _ _ (fun u hu => (KO u hu).2.symm) fun _ _ => rfl
  obtain ⟨W, hW⟩ := key_exists_open_commutator_mem_scalarActing pl cκ H (two_le_card_complement_of_pair (by obtain ⟨-, _, -, f⟩ := sx; exact f.1) en) (characterStabilizer₇ ζ ⊓ frattiniTrivialAutomorphisms p ch) (fun k a => ⟨a.1, quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 S₀ sx ch a.2⟩) (fun k a => ⟨tΓ k a, trivialOnFrattini_of_isTrivialOnHoms ch a⟩) K'
    (fun k c a => ⟨mem_characterStabilizer_of_continuous H c fun u hu => by rw [← mul_inv_cancel_left u (k u), (ζ.2.1.2.2.2 _ hu _ (KO _ (a u)).1).1, (KO _ (a u)).2, mul_one], hK1 k c fun u => (lK (a u)).1⟩) sb cn sn sc
  have key := form_comp_eq_zero_iff co_holds j_sl weightsZeroAndOne_holds hp A tg K cK (cocycleSubmodule ζ) zK cn ?_ ⟨c0, z0, (e1 _ z0).trans b0, by_contra fun h => n0 (bo_of_vanish_on_openNormalSubgroup (generator_mem_subgroup₂ sx i₀) n1 K z0 fun u hu => by_contra fun e => h ⟨u, hu, e⟩)⟩
    ⟨c1, z1, e1 _ z1 ▸ b1⟩
  · obtain ⟨t, B, J, π, mp⟩ := A₁
    obtain ⟨rfl, rfl, rfl, rfl⟩ := cm
    intro w z
    have e2 : A.bz 1 (w ∘ n) = A.bz (ζ.1 ∘ n) (w ∘ n) := (C _ (zc_comp_mulAut_of_mapsTo (zK _ z) cn nK)).1 _ _ (fun u hu => (KO _ (nK u hu)).2.symm) fun _ _ => rfl
    have := key _ z
    rw [e1 _ z, e2] at this
    exact this.symm
  obtain ⟨S', fS', hS'⟩ := nearOne_inter (ea W) (R' := fun s => s (X.c (X.ζ m)) = X.c (X.ζ m)) ⟨{_}, Set.finite_singleton _, fun s hs => mem_pointwiseFixer_iff_forall.1 hs _ rfl⟩
  refine ⟨S', fS', fun s hs => ?_⟩
  obtain ⟨⟨g, gW, -, gκ⟩, fz⟩ := hS' s hs
  obtain ⟨k1, k2⟩ := hW g gW
  refine ⟨_, gκ, fun c z => ?_, ?_⟩
  · have z' := twisted_cocycle_comp_aut H (inv_mem k1.1) z
    have fx : ∀ u ∈ O, galoisRingHom₂ (X.res s) (ζ.1 u) = ζ.1 u := fun u hu => by
      obtain ⟨e, -, he⟩ := exists_zeta_pow_eq_of_pow_eq_one X (hm u hu)
      rw [← he, map_pow, ← smul_eq_galoisRingHom, padicAbsGalois_smul_coe, show X.res s (X.ζ m) = X.ζ m from X.c.injective ((c_res_eq_apply_c s _).trans fz)]
    exact ⟨z'.1, (galoisExtendCompletion_continuous (X.res s)).comp_continuousOn z'.2.1, z'.2.2.1, fun u hu v hv => ⟨(z'.2.2.2 u hu v hv).1, by
      rw [Function.comp_apply, (z'.2.2.2 u hu v hv).2, map_add, map_mul, fx u hu]; rfl⟩⟩
  · obtain ⟨a, ha⟩ := (mem_scalarActingAutomorphisms_iff H k2.1).1 k2
    refine ⟨a, fun c z u hu => ?_⟩
    obtain ⟨b, hb⟩ := ha c z
    have := hb u (KO u hu).1
    rw [(KO u hu).2, sub_self, mul_zero] at this
    exact sub_eq_zero.1 this
end ProPGrothendieck.HyperbolicCurves
