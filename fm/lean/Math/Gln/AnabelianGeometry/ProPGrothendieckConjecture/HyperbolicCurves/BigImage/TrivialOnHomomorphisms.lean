import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.EigenvectorSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CocycleFamily

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix Kronecker Topology
theorem bg_of_forall_exists_eq_smul {K : Type} [Field K] {r : ℕ} {S T : Set (Matrix (Fin r) (Fin r) K)} (h : HasMaximalConjugationSpan S) (s : ∀ a ∈ S, ∃ b ∈ T, ∃ c : K, a = c • b) : HasMaximalConjugationSpan T := by
  refine h.trans (Submodule.finrank_mono (Submodule.span_le.2 ?_))
  rintro _ ⟨a, m, rfl⟩
  obtain ⟨b, m', c, rfl⟩ := s a m
  simp only [Matrix.adjugate_smul, Matrix.transpose_smul, Matrix.smul_kronecker, Matrix.kronecker_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, m', rfl⟩))
theorem two_le_of_enumeratesComplementOfPair {h r : ℕ} {i : Ix h} {e : Fin r → Ix h} (en : EnumeratesComplementOfPair₂ i e) (l : 2 ≤ h) : 2 ≤ r := by
  have := Fintype.card_le_of_surjective (Sum.elim e ![i, i.swap]) fun j => by
    by_cases a : j = i
    · exact ⟨.inr 0, a.symm⟩
    by_cases b : j = i.swap
    · exact ⟨.inr 1, b.symm⟩
    obtain ⟨k, hk⟩ := (en.2 j).2 ⟨a, b⟩
    exact ⟨.inl k, hk⟩
  simp at this
  omega
theorem exists_index_ne_and_ne_swap {h : ℕ} (l : 2 ≤ h) (a : Ix h) : ∃ k, k ≠ a ∧ k ≠ a.swap := by
  have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 l
  obtain ⟨k, hk⟩ := exists_ne (a.elim id id)
  refine ⟨.inl k, ?_⟩
  cases a <;> simpa using hk
section
variable {p : ℕ} [Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {O : Subgroup Q} (ch : SubgroupLayerCondition O) {κ : E →* MulAut Q}
  (c : Continuous fun z : E × Q => κ z.1 z.2)
variable (p) in
def trivialOnHomsSubgroup : Subgroup E where
  carrier := {g | IsTrivialOnHoms p O (κ g)}
  one_mem' := ⟨c.comp (Continuous.prodMk_right 1), fun l _ u _ => by simp⟩
  mul_mem' := fun {a b} s t => ⟨c.comp (Continuous.prodMk_right _), fun l z u m => by
    rw [map_mul, MulAut.mul_apply, s.2 l z _ ((ch _ t.1 u).2 m), t.2 l z u m]⟩
  inv_mem' := fun {a} s => ⟨c.comp (Continuous.prodMk_right _), fun l z u m => by
    rw [← s.2 l z _ ((ch (κ a⁻¹) (c.comp (Continuous.prodMk_right _)) u).2 m)]; simp⟩
include ch c in
theorem continuous_cocycle_action_apply {ψ l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ l) {u : Q} (m : u ∈ O) : Continuous fun g => l (κ g u) :=
  z.2.1.comp_continuous (c.comp (Continuous.prodMk_left u)) fun g => (ch (κ g) (c.comp (Continuous.prodMk_right g)) u).2 m
theorem isClosed_trivialOnHomsSubgroup : IsClosed (trivialOnHomsSubgroup p ch c : Set E) := by
  have : (trivialOnHomsSubgroup p ch c : Set E) = ⋂ l ∈ {l | NodalCurveWithGroup.IsCharacterCocyclePair (p := p) O 1 l}, ⋂ u ∈ O, {g | l (κ g u) = l u} := by
    ext g
    simp only [Set.mem_iInter]
    exact ⟨fun t => t.2, fun t => ⟨c.comp (Continuous.prodMk_right g), t⟩⟩
  rw [this]
  exact isClosed_biInter fun l z => isClosed_biInter fun u m => isClosed_eq (continuous_cocycle_action_apply ch c z m) continuous_const
include ch in
theorem sm_of_tv {n : MulAut Q} (t : IsTrivialOnHoms p O n) : ActsTriviallyOnFrattiniQuotient p O n := ⟨t.1, ch n t.1, fun u m => ⟨1, one_mem _, fun l z => by
  have : l 1 = 0 := by simpa using (z.2.2.2 1 (one_mem _) 1 (one_mem _)).2
  rw [t.2 l z u m, this, mul_zero, add_zero]⟩⟩
end
theorem exists_continuous_rep_eq_smul_actionMatrix {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {O : Subgroup Y.Q} {h r : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} (hs : Y.IsSurfaceSystemOf O x) (H : analyticCocycleFamilyData p O x i) (en : EnumeratesComplementOfPair₂ i e)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {κ : E →* MulAut Y.Q} (c : Continuous fun z : E × Y.Q => κ z.1 z.2) (tv : ∀ g, IsTrivialOnHoms p O (κ g)) (ζ : CharacterSpace₂ p O) (n : ζ.1 (x i) ≠ 1) :
    ∃ ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p], Continuous ρ ∧ (∀ g, Tendsto (fun k => ρ g ^ p ^ k) atTop (𝓝 1)) ∧ ∀ g, ρ g = ((ζ.1 (x i) - 1) ^ 2)⁻¹ • my O x i e (κ g) ζ.1 := by
  have n' := pow_ne_zero 2 (sub_ne_zero.2 n)
  let ρ : E →* Matrix (Fin r) (Fin r) ℂ_[p] :=
    { toFun := fun g => ((ζ.1 (x i) - 1) ^ 2)⁻¹ • my O x i e (κ g) ζ.1
      map_one' := by rw [map_one, actionMatrix_one_eq_smul_one H.U en ζ.2.1, inv_smul_smul₀ n']
      map_mul' := fun a b => by
        have := actionMatrix_mul_eq_smul_actionMatrix H.U en H.ch (tv a).1 (tv b).1 (dp_sym (tv b).1) ζ.2.1
        rw [character_comp_eq_of_tv H (tv a), show ζ.1 (κ a (x i)) = ζ.1 (x i) from congrFun (character_comp_eq_of_tv H (tv a) ζ) _] at this
        rw [smul_mul_assoc, mul_smul_comm, this, inv_smul_smul₀ n', map_mul] }
  have f g j k : ρ g j k = ((ζ.1 (x i) - 1) ^ 2)⁻¹ * (symplecticIndexSign (e j) * ((ζ.1 (x i) - 1) * kc O x i ζ.1 (e k) (κ g⁻¹ (x (e j).swap)) -
      kc O x i ζ.1 (e k) (κ g⁻¹ (x i)) * (ζ.1 (x (e j).swap) - 1))) := by
    show _ * my O x i e (κ g) ζ.1 j k = _
    rw [my_apply, character_comp_eq_of_tv H (tv g), map_inv]
    rfl
  have z k := H.U.k ζ.2.1 i (e k)
  refine ⟨ρ, continuous_matrix fun j k => ?_, fun g => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun k => ?_, fun _ => rfl⟩
  · have a u := (continuous_cocycle_action_apply H.ch c (z k) (H.U.m u)).comp continuous_inv
    simp only [f]
    exact continuous_const.mul (continuous_const.mul ((continuous_const.mul (a _)).sub ((a _).mul continuous_const)))
  · have a u := p3_val (((quotientsConvergeUniformly_of_trivialOnFrattini characterDiscOfFreeGroup_holds j_p1 S hs H.ch (sm_of_tv H.ch (tv g⁻¹))).2 _ _ (z k)).tendsto_at (H.U.m u))
    rw [← map_one ρ]
    simp only [← map_pow ρ, f, ← inv_pow g, map_pow κ, inv_one, map_one κ, MulAut.one_apply]
    exact ((((a _).const_mul _).sub ((a _).mul_const _)).const_mul _).const_mul _
theorem bigImageClosedSubgroup_of_bigImageGeneric (pb : NormalSubgroupsOfBigGroup) (bt : BigImageGeneric) : BigImageClosedSubgroup := by
  intro p _ Y S O h x hs ch X A _ _ P E _ _ _ _ _ _ _ _ _ A₀ μ κ N _ ea ⟨_, C, c0, _, c1⟩ r i e M en cM le nm ⟨δ, δm, δ0, hδ⟩
  have H := analyticCocycleFamilyData_of_analytic_koszulCocycle S characterDiscOfFreeGroup_holds properRingLawsAndGerms_holds properSmallGrowthVanishing_holds qc_holds hs ch (fun i j => (koszulCocycleRows_holds p Y S O h x hs ch X A i j).1) i
  have h2 : 2 ≤ h := hs.2.elim fun _ z => z.2.1
  have r2 := two_le_of_enumeratesComplementOfPair en h2
  have c := ea.2.1
  by_cases b : ∃ ζ, HasBigImageAt (p := p) O x i e (κ '' M) ζ
  · exact .inl (b.elim (bt p Y S O h x hs ch r i e _))
  refine .inr fun n m t => isContinuousActionFixing_of_scalar_off_wall H (exists_index_ne_and_ne_swap h2) t fun ψ o => ?_
  let G := N ⊓ trivialOnHomsSubgroup p ch c
  have : CompactSpace G := isCompact_iff_compactSpace.1 ((c0 ▸ (c1 0).1).inter (isClosed_trivialOnHomsSubgroup ch c)).isCompact
  have t' : IsTrivialOnHoms p O (κ n⁻¹) := (trivialOnHomsSubgroup p ch c).inv_mem t
  have sc ζ (tr : Tr ζ) (d : δ ζ ≠ 0) : ∃ a : ℂ_[p], my O x i e (κ n⁻¹) ζ.1 = a • (1 : Matrix _ _ _) := by
    obtain ⟨o, bg⟩ := hδ ζ tr d
    have n' := pow_ne_zero 2 (sub_ne_zero.2 o)
    obtain ⟨ρ, ρ1, ρ2, ρ3⟩ := exists_continuous_rep_eq_smul_actionMatrix S hs H en (κ := κ.comp G.subtype) (c.comp (continuous_subtype_val.prodMap continuous_id)) (fun g => g.2.2) ζ o
    refine (pb p r G ρ r2 ρ1 ρ2 (bg_of_forall_exists_eq_smul bg ?_) (M.subgroupOf G) ⟨fun a m g => nm g g.2.1 a m⟩ (cM.preimage continuous_subtype_val)).elim (fun k => (b ⟨ζ, o, bg_of_forall_exists_eq_smul (k ⊤) ?_⟩).elim) fun k => ?_
    · rintro _ ⟨_, ⟨⟨g, m, rfl⟩, t⟩, rfl⟩
      exact ⟨_, ⟨⟨g, m, t⟩, rfl⟩, _, ((eq_inv_smul_iff₀ n').1 (ρ3 ⟨g, m, t⟩)).symm⟩
    · rintro _ ⟨g, m, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨g, m.1, rfl⟩, g.2.2⟩, rfl⟩, _, ρ3 g⟩
    · obtain ⟨a, ha⟩ := k ⟨n⁻¹, le (inv_mem m), t'⟩ (inv_mem m)
      rw [ρ3, inv_smul_eq_iff₀ n', smul_smul] at ha
      exact ⟨_, ha⟩
  obtain ⟨a, ha⟩ := exists_analytic_matrix_eq_actionMatrix (e := e) H t'
  have := H.dm
  let j₀ : Fin r := ⟨0, by omega⟩
  have k j k : a j k - (if j = k then a j₀ j₀ else 0) = 0 := by
    refine (mul_eq_zero.1 (?_ : (⟨δ, δm⟩ : AnalyticFunctionAlgebra₂ p O) * _ = 0)).resolve_left fun e => δ0 (congrArg Subtype.val e)
    by_contra ne
    refine (qc_holds p Y S O h x hs ch).2.1 ⟨_, Subtype.prop _, fun e => ne (Subtype.ext e), fun ζ tr d => ?_⟩
    obtain ⟨d1, d2⟩ := mul_ne_zero_iff.1 d
    obtain ⟨s, hs⟩ := sc ζ tr d1
    have v j k : (a j k).1 ζ = if j = k then s else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun ((ha ζ).trans hs) j) k
    apply d2
    split_ifs with q <;> simp [v, q]
  rw [map_inv] at t' ha
  refine ⟨_, fun c z => coboundary_sub_smul_of_actionMatrix_scalar H.U en ch t'.1 (dp_sym t'.1) (character_comp_eq_of_tv H t' ψ) o (a := (a j₀ j₀).1 ψ) ?_ z⟩
  rw [← ha]
  ext j l
  rw [Matrix.map_apply, sub_eq_zero.1 (k j l), Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> simp
end ProPGrothendieck.HyperbolicCurves
