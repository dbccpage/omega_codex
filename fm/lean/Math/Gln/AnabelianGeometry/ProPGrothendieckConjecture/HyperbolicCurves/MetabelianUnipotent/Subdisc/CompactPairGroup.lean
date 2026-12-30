import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.CohomologyAction

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem bd_E (hp : p ≠ 2) {t : X.Ω} (ht : Transcendental (Qb p) t) (S : Set X.Ω) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
    (_ : TotallyDisconnectedSpace E) (ι : E →* X.Au), Tendsto ι (𝓝 1) (nearOneFilter₂ X) ∧ ∀ s, s ∈ X.PointwiseFixingSubgroup (insert t S) ↔ ∃ e, ι e = s := by
  let F := IntermediateField.adjoin ℚ_[p] (insert t S)
  have al := ((ev_holds₂ p X hp).2 t ht).1
  have : Algebra.IsAlgebraic F X.Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le
    (A := (IntermediateField.adjoin ℚ_[p] {t}).toSubalgebra) (B := F.toSubalgebra) (IntermediateField.adjoin.mono _ _ _ (by simp))⟩
  have : IsAlgClosure F X.Ω := ⟨inferInstance, inferInstance⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℚ_[p] _).injective
  refine ⟨X.Ω ≃ₐ[F] X.Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, .mk' (fun e => e.restrictScalars ℚ_[p]) fun _ _ => rfl,
    fun A ⟨T, f, k⟩ => mem_map.2 (mem_of_superset ((eventually_all_finite f).2 fun z _ =>
    (stabilizer_isOpen_of_isIntegral (K := F) z).mem_nhds (Subgroup.one_mem _)) fun e he => k _ (mem_Fx_iff_forall_apply_eq.2 he)), fun s => ⟨fun hs => ⟨{ s with commutes' := fun z => ?_ }, rfl⟩, ?_⟩⟩
  · have : F ≤ IntermediateField.fixedField (X.PointwiseFixingSubgroup (insert t S)) := IntermediateField.adjoin_le_iff.2 fun y hy g => mem_Fx_iff_forall_apply_eq.1 g.2 y hy
    exact this z.2 ⟨s, hs⟩
  · rintro ⟨e, rfl⟩
    exact mem_Fx_iff_forall_apply_eq.2 fun z hz => e.commutes ⟨z, IntermediateField.subset_adjoin _ _ hz⟩
theorem bd_act {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {ι : E →* X.Au} (ti : Tendsto ι (𝓝 1) (nearOneFilter₂ X)) (h : ∀ e, ∃ κ, A.IsCompatibleAutomorphismPair (ι e) κ) :
    ∃ κ : E →* MulAut Y.Q, (∀ e, A.IsCompatibleAutomorphismPair (ι e) (κ e)) ∧ Continuous fun z : E × Y.Q => κ z.1 z.2 := by
  obtain ⟨-, uq, nr, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  choose κ g using h
  obtain ⟨k, rfl⟩ : ∃ k : E →* MulAut Y.Q, ⇑k = κ := ⟨.mk' κ fun a b => uq _ _ _ (g _) (map_mul ι a b ▸ galoisAction_mul (g a) (g b)), rfl⟩
  refine ⟨k, g, continuous_iff_continuousAt.2 fun ⟨a, u⟩ => ?_⟩
  have kt : Tendsto (fun z : E × Y.Q => z.2⁻¹ * k (a⁻¹ * z.1) z.2) (𝓝 (a, u)) (𝓝 1) := tendsto_nhds.2 fun W w hu => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w hu
    exact ((ti.comp ((continuous_const.mul continuous_fst).tendsto' (a, u) 1 (inv_mul_cancel a))).eventually (p := fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ U.toOpenSubgroup)
      (nr U.toOpenSubgroup).1).mono fun e ⟨κ', b, c⟩ => hU (by obtain rfl := uq _ _ _ b (g _); exact c e.2)
  have := ((g a).1.tendsto _).comp (continuous_snd.continuousAt.tendsto.mul kt)
  rw [mul_one] at this
  exact this.congr fun z => by simp
theorem bd_grp {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} (tg₀ : A₀.IsProPGroupOfCurve₂) (tg : A.IsProPGroupOfCurve₂) {u} (uq : IsInjectiveLinearOnHoms A₀ A u) {S : Set X.Ω} (f : S.Finite) : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E)
    (_ : CompactSpace E) (_ : TotallyDisconnectedSpace E) (κ : E →* MulAut Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) ∧ (∀ g, IsTrivialOnHoms p ⊤ (κ g) ∧ ∃ s ∈ X.PointwiseFixingSubgroup S, IsHomTrivialGaloisPair A₀ A s (κ g)) ∧
      HoldsNearIdentity₃ X fun s => ∀ k, A.IsCompatibleAutomorphismPair s k → (IsHomTrivialGaloisPair A₀ A s k → ∃ g, κ g = k) ∧ ∃ c : E →* E, ∀ g, κ (c g) = k * κ g * k⁻¹ := by
  obtain ⟨-, u₀, n₀, -⟩ := galoisActionAndLayers_holds p X Y.odd Y₀.Q A₀ tg₀
  obtain ⟨-, u₁, n₁, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  obtain ⟨T, fT, hT⟩ := nearOne_and (nearOne_and (n₀ ⊤).1 (n₁ ⊤).1) (nearOne_and uq.2 (R' := (· ∈ X.PointwiseFixingSubgroup S)) ⟨S, f, fun _ => id⟩)
  obtain ⟨E, _, _, _, _, _, ι, ti, hι⟩ := bd_E Y.odd A.mp.rc.1 T
  replace hT := fun e => hT (ι e) (Fx_le_Fx_of_subset (Set.subset_insert _ _) ((hι _).2 ⟨e, rfl⟩))
  obtain ⟨μ, gμ, cμ⟩ := bd_act tg₀ ti fun e => (hT e).1.1.imp fun _ a => a.1
  obtain ⟨κ, gκ, cκ⟩ := bd_act tg ti fun e => (hT e).1.2.imp fun _ a => a.1
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y₀.Q) := fun _ _ _ => Iff.rfl
  let D := (trivialOnHomsSubgroup₃ p ch).comap μ
  have : D.Normal := ⟨fun n m g => show IsTrivialOnHoms p ⊤ _ by simpa using tv_conj₂ ch (gμ g).1 m⟩
  have : CompactSpace D := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    convert isClosed_iInter fun l : Y₀.Q → ℂ_[p] => isClosed_iInter fun z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l => isClosed_iInter fun u => isClosed_iInter fun hu : u ∈ ⊤ =>
      isClosed_eq ((continuous_cocycle_action_inv_apply cμ ch z hu).comp continuous_inv) (continuous_const (y := l u)) using 1
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Function.comp_apply, inv_inv]
    exact and_iff_right (continuous_action_aut cμ g)))
  refine ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ.comp D.subtype, cκ.comp (continuous_subtype_val.prodMap continuous_id),
    fun g => ⟨⟨(gκ _).1, fun l z v _ => ?_⟩, _, (hT g).2.2, gκ _, _, gμ _, g.2⟩, _, fT.insert A.t, fun s m k a => ?_⟩
  · have z' : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ κ g) := zc_comp_mulAut_of_mapsTo z (gκ g).1 fun _ => id
    have := (uq.1 _ (d1_lin (-1) z z')).2.1 (by
      rw [(uq.1 l z).2.2 _ _ z', ((hT g).2.1 _ _ (gμ g) (gκ g) l z).1]
      ext w
      simp [g.2.2 _ (uq.1 l z).1 w trivial])
    exact (neg_add_eq_zero.1 (by simpa using congrFun this v)).symm
  · obtain ⟨e, rfl⟩ := (hι s).1 m
    obtain rfl := u₁ _ _ _ a (gκ e)
    exact ⟨fun ⟨_, ν, b, c⟩ => ⟨⟨e, show IsTrivialOnHoms p ⊤ _ from u₀ _ _ _ b (gμ e) ▸ c⟩, rfl⟩, (MulAut.conjNormal e : MulAut D).toMonoidHom, fun g => by simp⟩
end ProPGrothendieck.HyperbolicCurves
