import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Places.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem m5_of (hB : ProPGrothendieck.HyperbolicCurves.CharacterDiscOfFreeGroup ∧ ProPGrothendieck.HyperbolicCurves.ProperRingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.ProperSmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.AnalyticAlgebraDomainProperties ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers ∧ ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) (cq : ProPGrothendieck.HyperbolicCurves.KernelValuesFinrank) : ProPGrothendieck.HyperbolicCurves.M5 := by
  obtain ⟨-, -, -, -, -, sl, ga, we⟩ := hB
  intro p _ Y St₀ O h x sx ch X A tg nc P _ _ _ _ A₀ A₁ φ N r i e ζ tg₀ cm pa en t ⟨x0, sn⟩ ⟨c₀, u₀, z₀, m₀, e₀, n₀⟩
  classical
  have hp := Y.odd
  have cφ := pa.1
  have fr := cq p Y St₀ O h x sx ch X A tg nc ζ t
  have h2 : 2 ≤ h := let ⟨_, _, c⟩ := sx.2; c.1
  have xO : ∀ i, x i ∈ O := fun i => let ⟨z, hz, _⟩ := sx.2; hz i ▸ (z i).2
  obtain ⟨m, tr⟩ := id t
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A₀.t ∧ B₁ = A₀.B ∧ J₁ = A₀.J ∧ π₁ = φ ∘ A₀.π := cm
  obtain ⟨_, _⟩ : CompactSpace P ∧ TotallyDisconnectedSpace P := by
    obtain ⟨M, C, k, g, -⟩ := tg₀
    exact (existsUnramifiedContinuousMap_holds p X hp M C P k g).imp_right (·.1)
  have sy : ∀ {κ : MulAut Y.Q}, Continuous κ → Continuous κ.symm := fun {κ} h => h.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  obtain ⟨K₀, hK₀⟩ := d1_ker ⟨O, sx.1⟩ ζ.2.1 tr
  obtain ⟨K₁, le, cK⟩ := ((ga p X hp _ A tg).2.2.1 K₀.toOpenSubgroup).2.1
  let K : OpenNormalSubgroup Y.Q := ⟨K₁, ⟨fun u hu q => (cK (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩⟩
  let K' : OpenNormalSubgroup P := ⟨K₁.comap φ cφ, K.isNormal'.comap φ⟩
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => hK₀ u (le h)
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  obtain ⟨I, _, k, E, hk, E1, E2, E3, E4, E5⟩ := exists_weight_basis co_holds we hp A tg K
  obtain ⟨J, _, k', E', hk', -, F2, F3, F4, F5⟩ := exists_weight_basis co_holds we hp A₀ tg₀ K'
  choose L hL using fun j => E2 _ (zK (koszulCocycle_isCocycle_and_values_at_point sx t (i := i) (e j)).1)
  choose M hM using fun i => F2 _ (continuousHom_comp_of_map_mul (E1 (Pi.single i 1)) cφ.continuousOn (fun _ _ _ _ => map_mul φ _ _) fun _ h => h)
  replace hM : ∀ a, ∀ u ∈ K', E' (a ᵥ* .of M) u = E a (φ u) := fun a u h => by
    rw [linearMap_vecMul_apply, E.pi_apply_eq_sum_univ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ((hM i u h).trans (congrFun (congrArg E ?_) _))
    ext j
    simp [Pi.single_apply, eq_comm]
  have inj : ∀ a a', (∀ u ∈ K, E a u = E a' u) → a = a' := fun a a' h => sub_eq_zero.1 (E3 _ fun u n => by rw [map_sub, Pi.sub_apply, h u n, sub_self])
  have f0 := fun c a => E5 ζ.1 c a fun u h => (hK u h).2
  have nK : ∀ n ∈ N, ∀ u, n.1 u ∈ K' ↔ u ∈ K' := fun n h u => by
    change φ _ ∈ K₁ ↔ _
    rw [(pa.2.1 n h).2.2]
    exact cK _ (pa.2.1 n h).2.1 _
  have β := sub_ne_zero.2 x0
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and (nearOne_and E4 F4) (nearOne_and ((ga p X hp _ A tg).2.2.1 K₁).1 ((ga p X hp P A₀ tg₀).2.2.1 K'.toOpenSubgroup).1)) (nearOne_and (pa.2.2 K₁) (nearOne_res_smul_eq (X.ζ m)))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 0).1
  obtain ⟨W, hW⟩ := exists_openSubgroup_res_lift_stabilizer v.1 fS
  let H : Submodule ℂ_[p] (I → ℂ_[p]) := .ofLinearComb {a | ∃ c, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c ∧ ∀ u ∈ K, E a u = c u} ⟨0, 0, ζ.2.1, by simp⟩ (by
    rintro a ⟨c, z, f⟩ a' ⟨c', z', f'⟩ b b'
    exact ⟨_, dp_lin b (-b') z z', fun u m => by simp [f u m, f' u m]⟩)
  intro c z
  obtain ⟨a, ha⟩ := E2 _ (zK z)
  obtain ⟨a₀, ha₀⟩ := E2 _ (zK z₀)
  refine (f0 c a ha).trans ((intertwiner_strict_of_irreducible sl hp W k k' hk hk' H (ι := {n // n ∈ N ∧ IsTrivialOnHoms p O n.2}) (fun n a a' => ∀ u ∈ K, E a' (n.1.2 u) = E a u)
    (fun n => ⟨⟨⟨{b | ∀ u ∈ K', E' b.2 (n.1.1 u) = E' b.1 u}, fun a b u h => by simp [a u h, b u h]⟩, by simp⟩, fun c b a u h => by simp [a u h]⟩) ?_ ?_
    (fun n b h => F3 b fun u a => by simpa using h (n.1.1.symm u) ((nK _ n.2.1 _).1 (by simpa using a))) ?_ (.of M) (fun n a a' h u b => ?_) ⟨a₀, ⟨c₀, z₀, ha₀⟩, fun h => n₀ ?_⟩ ?_ ?_ _ ⟨c, z, ha⟩).trans
    (F5 (ζ.1 ∘ φ) (c ∘ φ) _ (fun u h => (hK _ h).2) fun u h => (hM _ u h).trans (ha _ h)).symm)
  · rintro σ s0 w ⟨c, z, hw⟩
    obtain ⟨s, s1, -, rfl⟩ := hW σ s0
    obtain ⟨⟨⟨a, -⟩, ⟨κ, g, b⟩, -⟩, -, d⟩ := hS s s1
    have z := d1_mono (ψ' := ζ.1) le_rfl (dp_gal (σ := MulSemiringAction.toRingHom _ _ (X.res s)) (galoisExtendCompletion_continuous _) (dp_comp ch (sy g.1) z)) fun u h => by
      have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      obtain ⟨e, -, e2⟩ := ((X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one (tr u h)
      have := (ζ.2.1.2.2.2 _ ((ch _ (sy g.1) u).2 h) _ (hK _ (b (κ.symm u))).1).1
      rw [(hK _ (b _)).2, mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      rw [Function.comp, ← this, ← e2, map_pow]
      exact congrArg (· ^ e) d.symm
    refine ⟨_, z, fun u h => ?_⟩
    have h' := (cK _ (sy g.1) u).2 h
    have := a κ g w _ h'
    rw [κ.apply_symm_apply, hw _ h'] at this
    exact this
  · rintro σ s0 ⟨n, n1, n2⟩
    obtain ⟨s, s1, -, rfl⟩ := hW σ s0
    obtain ⟨⟨⟨a, a'⟩, ⟨κ, g, -⟩, κ', g', b⟩, d, -⟩ := hS s s1
    obtain ⟨q, q1, q2⟩ := d κ' κ g' g n n1
    refine ⟨⟨_, q2, (pa.2.1 _ q2).2.1, fun l z u h => ?_⟩, fun c c' e u h => ?_, fun c c' e u h => ?_⟩
    · have h' := (ch _ (sy g.1) u).2 h
      exact (additive_cocycle_conj z (hK q q1).1 ((ch _ g.1 _).2 ((ch _ n2.1 _).2 h'))).trans ((n2.2 _ (dp_comp ch g.1 z) _ h').trans (congrArg l (κ.apply_symm_apply u)))
    · have h' := (cK _ (sy g.1) u).2 h
      have h2 := (cK _ n2.1 _).2 h'
      refine (additive_cocycle_conj (E1 _) q1 ((cK _ g.1 _).2 h2)).trans ((a κ g _ _ h2).trans ?_)
      rw [e _ h', ← a κ g _ _ h', κ.apply_symm_apply]
    · have := e (κ' u) (by simpa using mul_mem h (b u))
      simp only [MulAut.mul_apply, MulAut.inv_apply_self, a' κ' g' _ _ h, a' κ' g' _ _ ((nK n n1 u).2 h)] at this
      exact smul_left_cancel (X.res s) this
  · intro T le h
    have key : ∀ {c a}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → (∀ u ∈ K, E a u = c u) → cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) ᵥ* .of L = (ζ.1 (x i) - 1) ^ 2 • a := fun {c a} z f => inj _ _ fun u n => by
      have := sum_cohomologyCoordMap_mul_koszulCocycle sx t en z (hK u n).1
      rw [(hK u n).2, sub_self, mul_zero, sub_zero] at this
      rw [map_smul, Pi.smul_apply, f u n, linearMap_vecMul_apply, smul_eq_mul, ← this]
      exact Finset.sum_congr rfl fun j _ => congrArg _ (hL j u n)
    refine or_iff_not_imp_left.2 fun ne => ?_
    obtain ⟨a, a1, a2⟩ := (Submodule.ne_bot_iff _).1 ne
    obtain ⟨c, z, f⟩ := le a1
    have all : ∀ B ∈ Submodule.span ℂ_[p] ((my O x i e · ζ.1) '' {n | IsTrivialOnHoms p O n ∧ ∃ m, (m, n) ∈ N}), (B *ᵥ cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x)) ᵥ* .of L ∈ T := fun B b => by
      induction b using Submodule.span_induction with
      | mem B b =>
        obtain ⟨n, ⟨n2, m, n1⟩, rfl⟩ := b
        have g := character_comp_eq_of_isTrivialOnHoms sx t ch n2
        have z' := dp_comp ch (sy n2.1) z
        rw [show ζ.1 ∘ n.symm = ζ.1 by ext u; simpa using (congrFun g (n.symm u)).symm] at z'
        obtain ⟨a', f'⟩ := E2 _ (zK z')
        beta_reduce
        rw [actionMatrix_mulVec_cohomologyCoordMap sx t ch en n2 z, Matrix.smul_vecMul, key z' f']
        refine T.smul_mem _ (T.smul_mem _ (h ⟨(m, n), n1, n2⟩ _ a1 _ ⟨_, z', f'⟩ fun u b => (f' _ ((cK _ n2.1 u).2 b)).trans ?_))
        simpa using (f u b).symm
      | zero => simp
      | add _ _ _ _ a b => rw [Matrix.add_mulVec, Matrix.add_vecMul]; exact add_mem a b
      | smul _ _ _ a => rw [Matrix.smul_mulVec, Matrix.smul_vecMul]; exact T.smul_mem _ a
    obtain ⟨j, hj⟩ : ∃ j, cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) j ≠ 0 := Function.ne_iff.1 fun g => by
      have := key z f
      rw [show cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c ∘ x) = 0 from g] at this
      exact a2 ((smul_eq_zero.1 (this.symm.trans (Matrix.zero_vecMul _))).resolve_left (pow_ne_zero 2 β))
    rintro a' ⟨c', z', f'⟩
    have := all (Matrix.vecMulVec (cohomologyCoordMap i e (ζ.1 ∘ x - 1) (c' ∘ x)) (Pi.single j 1)) (sn ▸ trivial)
    rw [Matrix.vecMulVec_mulVec, single_one_dotProduct, op_smul_eq_smul, Matrix.smul_vecMul, key z' f'] at this
    exact (T.smul_mem_iff (pow_ne_zero 2 β)).1 ((T.smul_mem_iff hj).1 this)
  · exact (hM _ _ ((nK _ n.2.1 u).2 b)).trans ((congrArg _ ((pa.2.1 _ n.2.1).2.2 u)).trans ((h _ b).trans (hM _ _ b).symm))
  · refine cocycle_eq_zero_of_vanishing_on_powers K₁ z₀ m₀ e₀ fun n b => ?_
    rw [← map_pow] at b ⊢
    rw [← ha₀ _ b, ← hM _ _ b]
    exact (congrArg (E' · _) h).trans (congrFun E'.map_zero _)
  · obtain ⟨_, ⟨c, z, rfl, w1⟩, w2⟩ := Set.not_subset.1 (mt Submodule.span_le.2 fun h : A.KernelCocycleValues O x ζ.1 ≤ ℂ_[p] ∙ (ζ.1 ∘ x - 1) => by
      have := ((h2.trans fr.ge).trans (Submodule.finrank_mono h)).trans (finrank_span_le_card _)
      simp at this)
    obtain ⟨a, f⟩ := E2 _ (zK z)
    refine ⟨a, ⟨c, z, f⟩, fun g => w2 (Submodule.mem_span_singleton.2 ⟨c (x i) / (ζ.1 (x i) - 1), funext fun j => ?_⟩), (f0 c a f).1 w1⟩
    have := cocycle_proportional_of_vanishing_on_open K₁ z (fun u b => (f u b).symm.trans ((congrArg (E · u) g).trans (congrFun E.map_zero u))) (xO i) (xO j)
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp, Pi.one_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  · by_contra! o
    have fi : LinearMap.ker (formLinearMap (ζ.1 ∘ x - 1)) ≤ A.KernelCocycleValues O x ζ.1 := fun w u => by
      obtain ⟨c, z, g⟩ := (symplectic_eq_zero_iff_exists_cocycle sx t w).1 u
      obtain ⟨a, f⟩ := E2 _ (zK z)
      exact Submodule.subset_span ⟨c, z, g, (f0 c a f).2 (o a ⟨c, z, f⟩)⟩
    have a := Submodule.finrank_mono fi
    have b := q3_dim (ζ.1 ∘ x - 1)
    omega
end ProPGrothendieck.HyperbolicCurves
