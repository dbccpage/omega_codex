import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.KernelTrace.EigenvectorRows

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {O₀ : Subgroup P} {O : Subgroup Q}
variable (O) in
def isConjugateOperator (κ : MulAut Q) (σ : padicAbsGaloisGroup p) (T T' : (Q → ℂ_[p]) → Q → ℂ_[p]) : Prop := ∀ ψ c c' : Q → ℂ_[p], NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → (∀ u ∈ O, c' (κ u) = σ • c u) → ∀ u ∈ O, T' c' (κ u) = σ • T c u
theorem d4_c1 (ch : SubgroupLayerCondition O) (κ : MulAut Q) (σ : padicAbsGaloisGroup p) : (∀ μ, quotientsConvergeUniformly p O μ → isConjugateOperator O κ σ (lg μ) (lg (κ * μ * κ⁻¹))) ∧ isConjugateOperator O κ σ 0 0 ∧ ∀ T T', isConjugateOperator O κ σ T T' → (∀ s : ℂ_[p], isConjugateOperator O κ σ (s • T) ((σ • s) • T')) ∧
    ∀ R R', isConjugateOperator O κ σ R R' → isConjugateOperator O κ σ (T + R) (T' + R') := by
  refine ⟨fun μ h ψ c c' z e u n => log_eq_of_tendsto_autDifferenceQuotient ((((galoisExtendCompletion_continuous σ).tendsto _).comp ((h.2 ψ c z).tendsto_at n)).congr fun k => ?_), fun _ _ _ _ _ _ _ => (map_zero (galoisExtendCompletion σ)).symm,
    fun T T' a => ⟨fun s ψ c c' z e u o => (congrArg (σ • s * ·) (a ψ c c' z e u o)).trans (k2_m σ _ _).symm,
      fun _ _ b ψ c c' z e u o => (congrArg₂ _ (a ψ c c' z e u o) (b ψ c c' z e u o)).trans (map_add (galoisExtendCompletion σ) _ _).symm⟩⟩
  simp only [autDifferenceQuotient, Function.comp_apply, conj_pow, MulAut.mul_apply, MulAut.inv_apply_self, e u n, e _ ((ch _ (p3_con h.1 _) u).2 n), map_mul, map_inv₀, map_pow, map_natCast, map_sub]
  rfl
theorem exists_isConjugateOperator_mem_span (c₀ : SubgroupLayerCondition O₀) (ch : SubgroupLayerCondition O) {K : Set (MulAut P × MulAut Q)} {κ} (h : ∀ μ ∈ K, quotientsConvergeUniformly p O₀ μ.1 ∧ quotientsConvergeUniformly p O μ.2 ∧ κ * μ * κ⁻¹ ∈ K) (σ : padicAbsGaloisGroup p) :
    ∀ T ∈ Submodule.span ℂ_[p] (Prod.map lg lg '' K), ∃ T' ∈ Submodule.span ℂ_[p] (Prod.map lg lg '' K), isConjugateOperator O₀ κ.1 σ T.1 T'.1 ∧ isConjugateOperator O κ.2 σ T.2 T'.2 := fun T m => by
  obtain ⟨a1, a2, a3⟩ := d4_c1 c₀ κ.1 σ
  obtain ⟨b1, b2, b3⟩ := d4_c1 ch κ.2 σ
  induction m using Submodule.span_induction with
  | mem T m =>
    obtain ⟨μ, m, rfl⟩ := m
    exact ⟨_, Submodule.subset_span ⟨_, (h μ m).2.2, rfl⟩, a1 _ (h μ m).1, b1 _ (h μ m).2.1⟩
  | zero => exact ⟨0, zero_mem _, a2, b2⟩
  | add _ _ _ _ a b =>
    obtain ⟨T, m, a⟩ := a
    obtain ⟨T', n, b⟩ := b
    exact ⟨_, add_mem m n, (a3 _ _ a.1).2 _ _ b.1, (b3 _ _ a.2).2 _ _ b.2⟩
  | smul s _ _ a =>
    obtain ⟨T, m, a⟩ := a
    exact ⟨_, Submodule.smul_mem _ (σ • s) m, (a3 _ _ a.1).1 s, (b3 _ _ a.2).1 s⟩
variable {I : Type} [Fintype I] [DecidableEq I] {E : (I → ℂ_[p]) →ₗ[ℂ_[p]] Q → ℂ_[p]} (ch : SubgroupLayerCondition O) (E1 : ∀ a, NodalCurveWithGroup.IsCharacterCocyclePair O 1 (E a)) {T T' : (Q → ℂ_[p]) → Q → ℂ_[p]}
include ch E1
theorem d4_ex (op : p3O O T) (l a) (e : ∀ u ∈ O, E a u = l u) : ∀ u ∈ O, T l u = ∑ i, a i * T (E (Pi.single i 1)) u := fun u n => by
  rw [← (p3_sum op _ a (d1_zero O) fun i => E1 _).2 u n, ← op.cg O ch _ _ e n]
  simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ']
theorem weightedGaloisAction_row_eq_of_isConjugateOperator (op : p3O O T') {κ : MulAut Q} (sy : Continuous κ.symm) {σ} {k : I → ℤ} (a1 : ∀ a, ∀ u ∈ O, E (weightedGaloisAction k σ a) (κ u) = σ • E a u) {v : I × I → ℂ_[p]}
    (q : ∀ i, ∀ u ∈ O, E (fun i' => v (i, i')) u = T (E (Pi.single i 1)) u) (H : isConjugateOperator O κ σ T T') (i) :
    ∀ u ∈ O, E (fun i' => weightedGaloisAction (fun i => k i.2 - k i.1) σ v (i, i')) u = T' (E (Pi.single i 1)) u := fun u o => by
  have z0 : σ • (0 : ℂ_[p]) = 0 := map_zero (galoisExtendCompletion σ)
  have o' := (ch _ sy u).2 o
  have := H _ _ _ (E1 (Pi.single i 1)) (a1 _) _ o'
  rw [← q i _ o', ← a1 _ _ o', κ.apply_symm_apply, d4_ex ch E1 op _ _ (fun _ _ => rfl) u o, Finset.sum_eq_single i (fun j _ y => by rw [weightedGaloisAction, Pi.single_eq_of_ne y, z0, mul_zero, zero_mul]) (by simp),
    weightedGaloisAction, Pi.single_eq_same, show σ • (1 : ℂ_[p]) = 1 from map_one (galoisExtendCompletion _), mul_one] at this
  refine mul_left_cancel₀ (zpow_ne_zero (k i) (cyclotomicScalar_ne_zero σ)) (Eq.trans ?_ this.symm)
  refine (congrFun (E.map_smul _ _) u).symm.trans (congrFun (congrArg E (funext fun j => ?_)) u)
  simp only [weightedGaloisAction, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← zpow_add₀ (cyclotomicScalar_ne_zero σ), add_sub_cancel]
end
theorem d4_p3 {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Y Y₀ : ClosedProPSurfaceGroup p} (St' : NodalCurveWithGroup p Y.Q Y.g) (St₀ : NodalCurveWithGroup p Y₀.Q Y₀.g) {O h x} (fr : Y.IsSurfaceSystemOf O (h := h) x) (ch : SubgroupLayerCondition O) {O₀ h₀ x₀} (fr₀ : Y₀.IsSurfaceSystemOf O₀ (h := h₀) x₀) (ch₀ : SubgroupLayerCondition O₀)
    (A : Cu X Y.Q) (tg : A.IsProPGroupOfCurve₂) (A₀ : Cu X Y₀.Q) (tg₀ : A₀.IsProPGroupOfCurve₂) (ky : CurveLayerCondition A O) {D : CharacterSpace₂ p O → Prop} (hD : ∀ ζ ψ l z, D ζ → A.HasWeight₂ O 1 l → (∀ u ∈ O, ψ.1 u = ζ.1 u * NormedSpace.exp (z * l u)) → D ψ)
    {S₀ : Set X.Ω} (f₀ : S₀.Finite) (sm : ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∃ μ κ, A₀.IsCompatibleAutomorphismPair s μ ∧ A.IsCompatibleAutomorphismPair s κ ∧ ActsTriviallyOnFrattiniQuotient p O₀ μ ∧ ActsTriviallyOnFrattiniQuotient p O κ) (sc : ∀ θ : MulAut Y₀.Q × MulAut Y.Q →₀ ℂ_[p], (∀ k ∈ θ.support, ∃ s ∈ X.PointwiseFixingSubgroup S₀, A₀.IsCompatibleAutomorphismPair s k.1 ∧ A.IsCompatibleAutomorphismPair s k.2) →
      (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O₀ 1 l → ∀ u ∈ O₀, lw (θ.mapDomain Prod.fst) l u = 0) → ∀ ψ, D ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (lw (θ.mapDomain Prod.snd) c - a • c)) :
    ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ (ζ : CharacterSpace₂ p O) c, D ζ → IsNontrivialFiniteOrder ζ → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → A.bz ζ.1 c = 0 → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (lg κ c) ∧ A.bz ζ.1 (lg κ c) = 0 := by
  classical
  obtain ⟨qe, wa, -, -, tt, -, ga, we⟩ := j_B
  have rj := koszulCocycleRows_holds
  have p1 := j_p1
  have hp := Y.odd
  obtain ⟨-, uq, gN, -⟩ := ga p X hp Y.Q A tg
  obtain ⟨-, uq₀, -⟩ := ga p X hp Y₀.Q A₀ tg₀
  let 𝒦 : Set (MulAut Y₀.Q × MulAut Y.Q) := {κ | ∃ s ∈ X.PointwiseFixingSubgroup S₀, A₀.IsCompatibleAutomorphismPair s κ.1 ∧ A.IsCompatibleAutomorphismPair s κ.2}
  have sK : ∀ κ ∈ 𝒦, ActsTriviallyOnFrattiniQuotient p O₀ κ.1 ∧ ActsTriviallyOnFrattiniQuotient p O κ.2 := fun κ ⟨s, m, g⟩ => let ⟨_, _, a, b, c, d⟩ := sm s m; ⟨uq₀ _ _ _ a g.1 ▸ c, uq _ _ _ b g.2 ▸ d⟩
  have cK := fun κ m => And.intro (quotientsConvergeUniformly_of_trivialOnFrattini qe p1 St₀ fr₀ ch₀ (sK κ m).1) (quotientsConvergeUniformly_of_trivialOnFrattini qe p1 St' fr ch (sK κ m).2)
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = Submodule.span ℂ_[p] (Prod.map (lg (p := p)) (lg (p := p)) '' 𝒦) := ⟨_, rfl⟩
  have pj := fun T (m : T ∈ 𝒮) => Submodule.apply_mem_span_image_of_mem_span (LinearMap.snd ℂ_[p] _ _) (h𝒮 ▸ m)
  have op : ∀ T ∈ 𝒮, p3O O T.2 := fun T m => condition_of_mem_span_operators (by rintro _ ⟨_, ⟨κ, m, rfl⟩, rfl⟩; exact p3_op hp ch (cK κ m).2) _ (pj T m)
  have op₀ : ∀ T ∈ 𝒮, p3O O₀ T.1 := fun T m => condition_of_mem_span_operators (by rintro _ ⟨_, ⟨κ, m, rfl⟩, rfl⟩; exact p3_op hp ch₀ (cK κ m).1) _
    (Submodule.apply_mem_span_image_of_mem_span (LinearMap.fst ℂ_[p] _ _) (h𝒮 ▸ m))
  have cj : ∀ s ∈ X.PointwiseFixingSubgroup S₀, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ T ∈ 𝒮, ∃ T' ∈ 𝒮, (∃ ν, A₀.IsCompatibleAutomorphismPair s ν ∧ isConjugateOperator O₀ ν (X.res s) T.1 T'.1) ∧ isConjugateOperator O κ (X.res s) T.2 T'.2 := fun s m κ g T n => by
    obtain ⟨ν, -, g', -⟩ := sm s m
    obtain ⟨T', n', a, b⟩ := exists_isConjugateOperator_mem_span (κ := (ν, κ)) (K := 𝒦) ch₀ ch (fun μ n => ⟨(cK μ n).1, (cK μ n).2, let ⟨_, a, b⟩ := n
      ⟨_, mul_mem (mul_mem m a) (inv_mem m), galois_action_graph_mul (galois_action_graph_mul g' b.1) (galois_action_graph_inv g'), galois_action_graph_mul (galois_action_graph_mul g b.2) (galois_action_graph_inv g)⟩⟩) (X.res s) T (h𝒮 ▸ n)
    exact ⟨T', h𝒮 ▸ n', ⟨ν, g', a⟩, b⟩
  replace sc : ∀ T ∈ 𝒮, (∀ l, NodalCurveWithGroup.IsCharacterCocyclePair O₀ 1 l → ∀ u ∈ O₀, T.1 l u = 0) → ∀ ψ, D ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (T.2 c - a • c) := fun T m => by
    obtain ⟨θ, n, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 (h𝒮 ▸ m)
    have e : ∀ {Q : Type} [Group Q] (θ : MulAut Q →₀ ℂ_[p]), Finsupp.linearCombination ℂ_[p] lg θ = lw θ := fun θ => funext fun f => by simp [Finsupp.linearCombination_apply, lw, Finsupp.sum]
    have := sc θ n
    rw [← e, ← e, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_mapDomain] at this
    rw [show (Finsupp.linearCombination ℂ_[p] (Prod.map lg lg) θ).1 = _ from Finsupp.apply_linearCombination _ (LinearMap.fst _ _ _) _ θ,
      show (Finsupp.linearCombination ℂ_[p] (Prod.map lg lg) θ).2 = _ from Finsupp.apply_linearCombination _ (LinearMap.snd _ _ _) _ θ]
    exact this
  intro s₀ m₀ κ₀ g₀ ζ c₀ dζ ⟨⟨μ, tr⟩, u₀, mu, nu⟩ z₀ b₀
  obtain ⟨T₁, T₀, e₀⟩ : ∃ T ∈ 𝒮, T.2 = lg κ₀ := let ⟨ν, _, g, _⟩ := sm s₀ m₀; ⟨_, h𝒮.ge <| Submodule.subset_span ⟨(ν, κ₀), ⟨_, m₀, g, g₀⟩, rfl⟩, rfl⟩
  rw [← e₀]
  have zT : ∀ T ∈ 𝒮, ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 (T.2 c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by
    rw [(op T m).ex 0 ζ 0 _ ⟨d1_zero O, by simp⟩ ⟨μ, tr⟩ (by simpa using k2_p0 (p := p)) (by simp) u n, mul_zero, zero_mul]
  have z1 : ∀ T ∈ 𝒮, ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → NodalCurveWithGroup.IsCharacterCocyclePair O 1 (T.2 c) := fun T m c z => cocycle_map_of_map_character_sub_one_eq_zero (op T m) z fun u n => by rw [sub_self, p3_z0 (op T m) n]
  refine ⟨zT _ T₀ z₀, ?_⟩
  obtain ⟨i₀, x0⟩ : ∃ i, ζ.1 (x i) ≠ 1 := Function.ne_iff.1 fun e => nu ((((systemsCocyclesSecondHomology_holds p Y O).2 h x fr).2.2.1 _ _ _ _ ζ.2.1 (d1_zero O) e).1 mu)
  obtain ⟨r, η, en⟩ := exists_enumeratesComplementOfPair i₀
  obtain ⟨a₀⟩ : Nonempty (Fin r) := by
    have : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.2 fr.2.choose_spec.2.1
    obtain ⟨k, n⟩ := exists_ne (i₀.elim id id)
    exact ⟨((en.2 (.inl k)).2 (by rcases i₀ with i | i <;> simpa using n)).choose⟩
  have sy : ∀ {κ : MulAut Y.Q}, Continuous κ → Continuous κ.symm := fun {κ} h => h.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  obtain ⟨N, NO, ζN⟩ := q2_N fr.1 ζ tr
  obtain ⟨K, le, chK⟩ := (gN N).2.1
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => ⟨NO (le h), ζN u (le h)⟩
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  obtain ⟨I, _, k, E, hk, E1, E2, E3, E4, -⟩ := exists_weight_basis co_holds we hp A tg ⟨⟨O, fr.1⟩, normal_of_ch ch⟩
  obtain ⟨J, _, k', F, hk', -, F2, -, F4, F5⟩ := exists_weight_basis co_holds we hp A tg ⟨K, normal_of_ch chK⟩
  obtain ⟨I₀, _, k₀, G, -, G1, G2, -, G4, -⟩ := exists_weight_basis co_holds we hp A₀ tg₀ ⟨⟨O₀, fr₀.1⟩, normal_of_ch ch₀⟩
  replace F5 := fun c a => F5 ζ.1 c a fun u h => (hK u h).2
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and (nearOne_and (nearOne_and E4 G4) F4) (gN N).1) (nearOne_and (k2_root X μ) ⟨S₀, f₀, fun _ m => m⟩)
  obtain ⟨U, hU⟩ := p3_op' hp A.mp.rc.1 fS
  have z0 : ∀ σ : padicAbsGaloisGroup p, σ • (0 : ℂ_[p]) = 0 := fun σ => map_zero (galoisExtendCompletion σ)
  have ex := fun T m => d4_ex ch E1 (op T m)
  obtain ⟨a, ha⟩ := F2 _ (zK z₀)
  refine (weightedGaloisAction_eigenvector_induction tt hp U k' (W := fun a => (∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, F a u = c u) ∧ ∀ j, k' j ≠ 0 → a j = 0)
    (Φ := fun a => ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ (∀ u ∈ K, F a u = c u) ∧ ∀ b, (∀ u ∈ K, F b u = T₁.2 c u) → ∀ j, k' j ≠ 0 → b j = 0)
    (fun t v v' ⟨⟨c, z, e⟩, o⟩ ⟨⟨c', z', e'⟩, o'⟩ => ⟨⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m]⟩, fun j n => by simp [o j n, o' j n]⟩) ?_
    ⟨0, ζ.2.1, by simp, fun b e => (F5 _ b e).1 ((F5 _ 0 fun u m => by simp [p3_z0 (op _ T₀) (hK u m).1]).2 fun _ _ => rfl)⟩ ?_ ?_ a ⟨⟨_, z₀, ha⟩, (F5 _ _ ha).1 b₀⟩).elim fun c ⟨z, e, b⟩ => ?_
  rotate_right
  · obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z₀))
    exact (F5 _ _ hd).2 (b d fun u m => (hd u m).trans ((op _ T₀).cg _ chK _ _ (fun u m => (ha u m).symm.trans (e u m)) m))
  · rintro σ m' v ⟨⟨c, z, e⟩, o⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨⟨-, a⟩, κ, g, b⟩, d, -⟩ := hS s m
    refine ⟨⟨_, d1_mono le_rfl (cocycle_comp_mulAut (cocycle_galoisExtendCompletion z (X.res s)) _ (sy g.1) (ch _ (sy g.1))) fun u n => ?_, fun u n => ?_⟩, fun j n => by rw [weightedGaloisAction, o j n, z0, mul_zero]⟩
    · have n' := (ch _ (sy g.1) u).2 n
      have := (ζ.2.1.2.2.2 _ n' _ (NO (b (κ.symm u)))).1
      rw [ζN _ (b _), mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      exact this.trans (d _ (tr _ n')).symm
    · have n' := (chK _ (sy g.1) u).2 n
      have := a κ g v _ n'
      rwa [κ.apply_symm_apply, e _ n'] at this
  · rintro t v v' ⟨c, z, e, o⟩ ⟨c', z', e', o'⟩
    refine ⟨_, d1_lin t z z', fun u m => by simp [e u m, e' u m], fun b q => (F5 _ b q).1 ?_⟩
    obtain ⟨d, hd⟩ := F2 _ (zK (zT _ T₀ z))
    obtain ⟨d', hd'⟩ := F2 _ (zK (zT _ T₀ z'))
    exact (F5 _ (t • d + d') fun u m => by simp [hd u m, hd' u m, (op _ T₀).lin _ _ _ t z z' u (hK u m).1]).2 fun j n => by simp [o d hd j n, o' d' hd' j n]
  rintro a j ⟨⟨c, z, e⟩, o⟩ a1 ei -
  rw [show k' j = 0 from by_contra fun n => one_ne_zero (a1.symm.trans (o j n))] at ei
  refine ⟨c, z, e, fun b hb => ?_⟩
  let w : ((I × I) ⊕ (I₀ × I₀)) ⊕ J → ℤ := Sum.elim (Sum.elim (fun i => k i.2 - k i.1) fun i => k₀ i.2 - k₀ i.1) k'
  let Rp := fun (v : ((I × I) ⊕ (I₀ × I₀)) ⊕ J → ℂ_[p]) (T : ((Y₀.Q → ℂ_[p]) → Y₀.Q → ℂ_[p]) × ((Y.Q → ℂ_[p]) → Y.Q → ℂ_[p])) => ((∀ i, ∀ u ∈ O, E (fun i' => v (.inl (.inl (i, i')))) u = T.2 (E (Pi.single i 1)) u) ∧
    ∀ i, ∀ u ∈ O₀, G (fun i' => v (.inl (.inr (i, i')))) u = T.1 (G (Pi.single i 1)) u) ∧ ∀ u ∈ K, F (fun j => v (.inr j)) u = T.2 c u
  have st : ∀ s ∈ X.PointwiseFixingSubgroup S, ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∀ v T, ∀ T' ∈ 𝒮, Rp v T → (∃ ν, A₀.IsCompatibleAutomorphismPair s ν ∧ isConjugateOperator O₀ ν (X.res s) T.1 T'.1) ∧ isConjugateOperator O κ (X.res s) T.2 T'.2 → Rp (weightedGaloisAction w (X.res s) v) T' := fun s m κ g v T T' n q ⟨⟨ν, g', H'⟩, H⟩ => by
    obtain ⟨⟨⟨⟨a1, a0⟩, a2⟩, -⟩, -⟩ := hS s m
    refine ⟨⟨weightedGaloisAction_row_eq_of_isConjugateOperator ch E1 (op _ n) (sy g.1) (a1 κ g) (v := fun i => v (.inl (.inl i))) q.1.1 H,
      weightedGaloisAction_row_eq_of_isConjugateOperator ch₀ G1 (op₀ _ n) (galois_action_graph_inv g').1 (a0 ν g') (v := fun i => v (.inl (.inr i))) q.1.2 H'⟩, fun u o => ?_⟩
    · have o' := (chK _ (sy g.1) u).2 o
      have := H _ _ (fun u => X.res s • c (κ.symm u)) z (fun u _ => by rw [κ.symm_apply_apply]) _ (hK _ o').1
      rw [← q.2 _ o', ← a2 κ g _ _ o', κ.apply_symm_apply] at this
      refine this.symm.trans ((op _ n).cg _ chK _ _ (fun u o => ?_) o)
      have o' := (chK _ (sy g.1) u).2 o
      rw [← e _ o', ← a2 κ g _ _ o', κ.apply_symm_apply, ei _ ((hU _).2 ⟨s, m, rfl⟩), zpow_zero, one_smul, e u o]
  have ln : ∀ (t : ℂ_[p]) v v' T T', Rp v T → Rp v' T' → Rp (t • v + v') (t • T + T') := fun t v v' T T' q q' =>
    ⟨⟨fun i u m => (congrFun ((E.map_add (t • _) _).trans (congrArg (· + _) (E.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.1.1 i u m) (q'.1.1 i u m)),
      fun i u m => (congrFun ((G.map_add (t • _) _).trans (congrArg (· + _) (G.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.1.2 i u m) (q'.1.2 i u m))⟩,
      fun u m => (congrFun ((F.map_add (t • _) _).trans (congrArg (· + _) (F.map_smul _ _))) u).trans (congrArg₂ (t * · + ·) (q.2 u m) (q'.2 u m))⟩
  choose M hM using fun i => E2 _ (z1 _ T₀ (E1 (Pi.single i 1)))
  choose M₀ hM₀ using fun i => G2 _ (cocycle_map_of_map_character_sub_one_eq_zero (op₀ _ T₀) (G1 (Pi.single i 1)) fun u n => by rw [sub_self, p3_z0 (op₀ _ T₀) n])
  refine weightedGaloisAction_eigenvector_induction tt hp U w (W := fun v => ∃ T ∈ 𝒮, Rp v T) (Φ := fun v => ∀ j, k' j ≠ 0 → v (.inr j) = 0)
    (fun t v v' ⟨T, m, q⟩ ⟨T', m', q'⟩ => ⟨_, add_mem (Submodule.smul_mem _ t m) m', ln t _ _ _ _ q q'⟩) ?_ (fun _ _ => rfl) (fun t v v' o o' j n => by simp [o j n, o' j n]) ?_
    (Sum.elim (Sum.elim (fun i => M i.1 i.2) fun i => M₀ i.1 i.2) b) ⟨_, T₀, ⟨hM, hM₀⟩, hb⟩
  · rintro σ m' v ⟨T, n, q⟩
    obtain ⟨s, m, rfl⟩ := (hU σ).1 m'
    obtain ⟨⟨-, κ, g, -⟩, -, d⟩ := hS s m
    obtain ⟨T', n', H⟩ := cj s d κ g T n
    exact ⟨T', n', st s m κ g v T T' n' q H⟩
  rintro v j ⟨T, n, q⟩ - ev wt
  by_cases j1 : w j = -1
  swap
  · exact fun i y => wt _ fun y' => j1 (y'.symm.trans ((hk' i).resolve_left y))
  rw [j1] at ev wt
  refine (F5 _ _ q.2).1 ((zeros_lemma_holds p X hp A.t A.B A.mp.rc.1 A.mp.rc.2.1).1 _ ((rj p Y St' O h x fr ch X A i₀ i₀).2.2.1 ζ _ ⟨μ, tr⟩ (zT _ n z)) fun fi => ?_)
  obtain ⟨l, m, V, lf, hV⟩ := ky _ (preimage_mem_comap fi.compl_mem_cofinite)
  refine (d4_leaf qe wa ga rj j_l1 St' fr ch A tg en a₀ ζ tr x0 lf (op T n) (fun j u o => exists_isGermAt_of_mem_span lf.hb.1 ζ (fun ψ => kc O x i₀ ψ.1 j) u (by
    rintro _ ⟨_, ⟨κ, y, rfl⟩, rfl⟩
    exact (p1 p Y St' O h x fr ch κ.2 (sK κ y).2).1 l i₀ j lf.hb.1 u o ζ ⟨μ, tr⟩) _ (pj T n)) (fun u o => ?_) ⟨S, fS, fun s m κ g ψ' ψ c c' ⟨t, dψ⟩ z z' y => ?_⟩ z ((F5 _ _ e).2 o)).elim fun i hi => hV i ⟨_, hi, rfl⟩
  · obtain ⟨d, hd⟩ := E2 _ lf.hb.1.1
    obtain ⟨S', fS', hS'⟩ := nearOne_and (nearOne_and E4 (gN N).1) lf.hb.2.1.2
    obtain ⟨U', hU'⟩ := p3_op' hp A.mp.rc.1 fS'
    rw [ex T n l d hd u o]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero.2 ((hk i).imp (fun y => (tt p U' _ hp).1 (-1) (fun σ m' => ?_) (by simp)) fun y => ?_)
    · obtain ⟨s, m, rfl⟩ := (hU' σ).1 m'
      obtain ⟨⟨a1, κ, g, -⟩, a2⟩ := hS' s m
      have := congrFun (E3 (cyclotomicScalar (X.res s) • weightedGaloisAction k (X.res s) d - d) fun u o => by
        have o' := (ch _ (sy g.1) u).2 o
        have b1 := a1 κ g d _ o'
        have b2 := a2 κ g _ o'
        rw [κ.apply_symm_apply] at b1 b2
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, b1, hd _ o, hd _ o', b2, pow_one]
        exact sub_self _) i
      rw [Pi.sub_apply, Pi.smul_apply, weightedGaloisAction, y, zpow_zero, one_mul, Pi.zero_apply, sub_eq_zero] at this
      rw [zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (cyclotomicScalar_ne_zero _)]
      exact this
    · rw [← q.1.1 i u o, show (fun i' => v (.inl (.inl (i, i')))) = 0 from funext fun i' => wt _ (by rcases hk i' with t | t <;> simp [w, t, y]), map_zero]
      rfl
  · obtain ⟨T', n', H⟩ := cj s (hS s m).2.2 κ g T n
    have q' := ln (-(cyclotomicScalar (X.res s))⁻¹) _ _ _ _ q (st s m κ g v T T' n' q H)
    have n'' := add_mem (Submodule.smul_mem _ (-(cyclotomicScalar (X.res s))⁻¹) n) n'
    rw [ev _ ((hU _).2 ⟨s, m, rfl⟩), zpow_neg_one, neg_smul _ v, neg_add_cancel] at q'
    obtain ⟨α, hα⟩ := sc _ n'' (fun l y u o => by
      obtain ⟨d, hd⟩ := G2 _ y
      rw [d4_ex ch₀ G1 (op₀ _ n'') l d hd u o]
      exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((q'.1.2 i u o).symm.trans (congrFun G.map_zero u))) ψ' (hD ζ _ l t dζ lf.hb.2.1 dψ)
    obtain ⟨β, hβ⟩ := hα c' z'
    refine ⟨α, β, fun u o => ?_⟩
    have := hβ _ ((ch κ g.1 u).2 o)
    rw [← H.2 ψ c c' z y u o]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, Pi.zero_apply, Prod.snd_add, Prod.smul_snd] at this ⊢
    linear_combination -this
end ProPGrothendieck.HyperbolicCurves
