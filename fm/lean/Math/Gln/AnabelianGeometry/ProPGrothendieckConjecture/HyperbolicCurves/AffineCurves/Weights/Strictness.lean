import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Weights.WeightBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.PointsAndLines

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix
theorem additive_cocycle_conj {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {O : Subgroup Q} {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l) {q u : Q} (m : q ∈ O) (n : u ∈ O) : l (q * u * q⁻¹) = l u := by
  simpa using d1_conj z (inv_mem m) n rfl
theorem n5_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (we : ProPGrothendieck.HyperbolicCurves.WeightsZeroAndOne₂) : ProPGrothendieck.HyperbolicCurves.N5 := by
  obtain ⟨ec', wa, -, -, cn, -, sl, co, -, -, -, -, -, rp, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ _ N O r x ζ pa ch fr ⟨m, tr⟩ ⟨x0, sn⟩ ⟨c₀, u₀, z₀, m₀, e₀, n₀⟩ f2 ft
  classical
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A₀.t ∧ B₁ = A₀.B ∧ J₁ = A₀.J ∧ π₁ = φ ∘ A₀.π := cm
  obtain ⟨_, _⟩ : CompactSpace P ∧ TotallyDisconnectedSpace P := by
    obtain ⟨M, C, k, g, -⟩ := tg₀
    exact (rp p X hp M C P k g).imp_right (·.1)
  have r1 : 1 ≤ r := by
    have := (A.Fi O x ζ.1).finrank_le
    rw [Module.finrank_fin_fun] at this
    omega
  have U : dp_U p O x := ⟨fun i => by obtain ⟨-, -, z, e, -⟩ := fr; exact e i ▸ (z i).2, fun ψ w z =>
    have := (ec' p Q O r x hp r1 fr).2.2.2.1 ψ w z
    ⟨this.1, this.2.1, fun c h e => (this.2.2.2 ψ c h rfl e).2⟩⟩
  have Z := fun w => U.2 _ w ζ.2.1
  have sy : ∀ {κ : MulAut Q}, Continuous κ → Continuous κ.symm := fun {κ} h => h.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)
  obtain ⟨K₀, hK₀⟩ := d1_ker ⟨O, fr.1⟩ ζ.2.1 tr
  obtain ⟨K₁, le, cK⟩ := ((ga p X hp Q A tg).2.2.1 K₀.toOpenSubgroup).2.1
  let K : OpenNormalSubgroup Q := ⟨K₁, ⟨fun u hu q => (cK (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩⟩
  let K' : OpenNormalSubgroup P := ⟨K₁.comap φ cφ, K.isNormal'.comap φ⟩
  have hK : ∀ u ∈ K, u ∈ O ∧ ζ.1 u = 1 := fun u h => hK₀ u (le h)
  have zK : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → NodalCurveWithGroup.IsCharacterCocyclePair K.toSubgroup 1 c := fun z => d1_mono (fun u h => (hK u h).1) z fun u h => (hK u h).2.symm
  obtain ⟨I, _, k, E, hk, E1, E2, E3, E4, E5⟩ := exists_weight_basis co we hp A tg K
  obtain ⟨J, _, k', E', hk', -, F2, F3, F4, F5⟩ := exists_weight_basis co we hp A₀ tg₀ K'
  choose L hL using fun j => E2 _ (zK (Z (Pi.single j 1)).1)
  replace hL : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → ∀ u ∈ K, E ((c ∘ x) ᵥ* .of L) u = c u := fun z u h => by
    rw [linearMap_vecMul_apply, dp_exp U z (hK u h).1]
    exact Finset.sum_congr rfl fun j _ => congrArg _ (hL j u h)
  have hL' : ∀ w, ∀ u ∈ K, E (w ᵥ* .of L) u = ec O x ζ.1 w u := fun w => by simpa only [(Z w).2.1] using hL (Z w).1
  choose M hM using fun i => F2 _ (continuousHom_comp_of_map_mul (E1 (Pi.single i 1)) cφ.continuousOn (fun _ _ _ _ => map_mul φ _ _) fun _ h => h)
  replace hM : ∀ a, ∀ u ∈ K', E' (a ᵥ* .of M) u = E a (φ u) := fun a u h => by
    rw [linearMap_vecMul_apply, E.pi_apply_eq_sum_univ, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ((hM i u h).trans (congrFun (congrArg E ?_) _))
    ext j
    simp [Pi.single_apply, eq_comm]
  have inj : ∀ a a', (∀ u ∈ K, E a u = E a' u) → a = a' := fun a a' h => sub_eq_zero.1 (E3 _ fun u n => by rw [map_sub, Pi.sub_apply, h u n, sub_self])
  have fi : ∀ (B : Cu X Q) w, w ∈ B.Fi O x ζ.1 ↔ B.bz ζ.1 (ec O x ζ.1 w) = 0 := fun B w => by
    obtain ⟨T, a, b⟩ := exists_linearMap_form_of_cocycle ec' co hp B r1 fr ζ.2.1
    rw [b _ (Z w).1, (Z w).2.1, ← a, LinearMap.mem_ker]
  have f0 := fun w => (fi A w).trans (E5 _ _ _ (fun u h => (hK u h).2) (hL' w))
  have nK : ∀ n ∈ N, ∀ u, n.1 u ∈ K' ↔ u ∈ K' := fun n h u => by
    change φ _ ∈ K₁ ↔ _
    rw [(pa.2.1 n h).2.2]
    exact cK _ (pa.2.1 n h).2.1 _
  have β := sub_ne_zero.2 x0
  obtain ⟨S, fS, hS⟩ := nearOne_and (nearOne_and (nearOne_and E4 F4) (nearOne_and ((ga p X hp Q A tg).2.2.1 K₁).1 ((ga p X hp P A₀ tg₀).2.2.1 K'.toOpenSubgroup).1)) (nearOne_and (pa.2.2 K₁) (nearOne_res_smul_eq (X.ζ m)))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 A.t A.mp.rc.1).2.1 0).1
  obtain ⟨W, hW⟩ := exists_openSubgroup_res_lift_stabilizer v.1 fS
  ext w
  refine (f0 w).trans ((intertwiner_strict_of_irreducible sl hp W k k' hk hk' (LinearMap.range (Matrix.of L).vecMulLinear) (ι := {n // n ∈ N ∧ IsTrivialOnHoms p O n.2}) (fun n a a' => ∀ u ∈ K, E a' (n.1.2 u) = E a u)
    (fun n => ⟨⟨⟨{b | ∀ u ∈ K', E' b.2 (n.1.1 u) = E' b.1 u}, fun a b u h => by simp [a u h, b u h]⟩, by simp⟩, fun c b a u h => by simp [a u h]⟩) ?_ ?_
    (fun n b h => F3 b fun u a => by simpa using h (n.1.1.symm u) ((nK _ n.2.1 _).1 (by simpa using a))) ?_ (.of M) (fun n a a' h u b => ?_) ⟨_, ⟨c₀ ∘ x, rfl⟩, fun h => n₀ ?_⟩ ?_ ?_ _ ⟨w, rfl⟩).trans
    ((fi ⟨_, _, _, _, mp₁⟩ w).trans (F5 (ζ.1 ∘ φ) (ec O x ζ.1 w ∘ φ) _ (fun u h => (hK _ h).2) fun u h => (hM _ u h).trans (hL' w _ h))).symm)
  · rintro σ s0 _ ⟨w, rfl⟩
    obtain ⟨s, s1, -, rfl⟩ := hW σ s0
    obtain ⟨⟨⟨a, -⟩, ⟨κ, g, b⟩, -⟩, -, d⟩ := hS s s1
    have z := d1_mono (ψ' := ζ.1) le_rfl (dp_gal (σ := MulSemiringAction.toRingHom _ _ (X.res s)) (galoisExtendCompletion_continuous _) (dp_comp ch (sy g.1) (Z w).1)) fun u h => by
      have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
      obtain ⟨e, -, e2⟩ := ((X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective).eq_pow_of_pow_eq_one (tr u h)
      have := (ζ.2.1.2.2.2 _ ((ch _ (sy g.1) u).2 h) _ (hK _ (b (κ.symm u))).1).1
      rw [(hK _ (b _)).2, mul_inv_cancel_left, κ.apply_symm_apply, mul_one] at this
      rw [Function.comp, ← this, ← e2, map_pow]
      exact congrArg (· ^ e) d.symm
    refine ⟨_, inj _ _ fun u h => (hL z u h).trans ?_⟩
    have h' := (cK _ (sy g.1) u).2 h
    have := a κ g (w ᵥ* .of L) _ h'
    rw [κ.apply_symm_apply, hL' w _ h'] at this
    exact this.symm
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
    have key : ∀ {c}, NodalCurveWithGroup.IsCharacterCocyclePair O ζ.1 c → dp_P x ζ.1 c ᵥ* .of (L ∘ .succ) = (ζ.1 (x 0) - 1) • ((c ∘ x) ᵥ* .of L) := fun {c} z => inj _ _ fun u n => by
      have := hL (dp_lin (ζ.1 (x 0) - 1) (c (x 0)) z (dp_bd z)) u n
      rw [linearMap_vecMul_apply, Fin.sum_univ_succ] at this
      rw [map_smul, Pi.smul_apply, hL z u n, linearMap_vecMul_apply]
      simpa [(hK u n).2, dp_P, mul_comm (c (x 0))] using this
    refine or_iff_not_imp_left.2 fun ne => ?_
    obtain ⟨a, a1, a2⟩ := (Submodule.ne_bot_iff _).1 ne
    obtain ⟨w, rfl⟩ := le a1
    have all : ∀ B ∈ Submodule.span ℂ_[p] ((mx O x · ζ.1) '' {n | IsTrivialOnHoms p O n ∧ ∃ m, (m, n) ∈ N}), (B *ᵥ dp_P x ζ.1 (ec O x ζ.1 w)) ᵥ* .of (L ∘ .succ) ∈ T := fun B b => by
      induction b using Submodule.span_induction with
      | mem B b =>
        obtain ⟨n, ⟨n2, m, n1⟩, rfl⟩ := b
        have e := character_fixed_of_isTrivialOnHoms_free ec' wa cn hp r1 fr ch n2 ζ
        have z := dp_comp ch (sy n2.1) (Z w).1
        rw [show ζ.1 ∘ n.symm = ζ.1 by ext u; simpa using (congrFun e (n.symm u)).symm] at z
        have K := dp_K U ch n2.1 (e.symm ▸ (Z w).1)
        rw [e] at K
        beta_reduce
        rw [K, Matrix.smul_vecMul, key z]
        refine T.smul_mem _ (T.smul_mem _ (h ⟨(m, n), n1, n2⟩ _ a1 _ ⟨_, rfl⟩ fun u b => (hL z _ ((cK _ n2.1 u).2 b)).trans ?_))
        simpa using (hL' w u b).symm
      | zero => simp
      | add _ _ _ _ a b => rw [Matrix.add_mulVec, Matrix.add_vecMul]; exact add_mem a b
      | smul _ _ _ a => rw [Matrix.smul_mulVec, Matrix.smul_vecMul]; exact T.smul_mem _ a
    obtain ⟨i, hi⟩ : ∃ i, dp_P x ζ.1 (ec O x ζ.1 w) i ≠ 0 := Function.ne_iff.1 fun e => by
      have := key (Z w).1
      rw [e, (Z w).2.1] at this
      exact a2 ((smul_eq_zero.1 (this.symm.trans (Matrix.zero_vecMul _))).resolve_left β)
    rintro _ ⟨w', rfl⟩
    have := all (Matrix.vecMulVec (dp_P x ζ.1 (ec O x ζ.1 w')) (Pi.single i 1)) (sn ▸ trivial)
    rw [Matrix.vecMulVec_mulVec, single_one_dotProduct, op_smul_eq_smul, Matrix.smul_vecMul, key (Z w').1, (Z w').2.1] at this
    exact (T.smul_mem_iff β).1 ((T.smul_mem_iff hi).1 this)
  · exact (hM _ _ ((nK _ n.2.1 u).2 b)).trans ((congrArg _ ((pa.2.1 _ n.2.1).2.2 u)).trans ((h _ b).trans (hM _ _ b).symm))
  · refine cocycle_eq_zero_of_vanishing_on_powers K₁ z₀ m₀ e₀ fun n b => ?_
    rw [← map_pow] at b ⊢
    rw [← hL z₀ _ b, ← hM _ _ b]
    exact (congrArg (E' · _) h).trans (congrFun E'.map_zero _)
  · obtain ⟨w, w1, w2⟩ := SetLike.not_le_iff_exists.1 fun h : A.Fi O x ζ.1 ≤ ℂ_[p] ∙ (ζ.1 ∘ x - 1) => by
      have := (f2.trans (Submodule.finrank_mono h)).trans (finrank_span_le_card _)
      simp at this
    refine ⟨_, ⟨w, rfl⟩, fun e => w2 (Submodule.mem_span_singleton.2 ⟨w 0 / (ζ.1 (x 0) - 1), funext fun j => ?_⟩), (f0 w).1 w1⟩
    have := cocycle_proportional_of_vanishing_on_open K₁ (Z w).1 (fun u b => (hL' w u b).symm.trans ((congrArg (E · u) e).trans (congrFun E.map_zero u))) (U.1 0) (U.1 j)
    rw [dp_val U ζ.2.1, dp_val U ζ.2.1] at this
    simp only [Pi.smul_apply, Pi.sub_apply, Function.comp, Pi.one_apply, smul_eq_mul]
    field_simp
    linear_combination -this
  · obtain ⟨w, w1⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 ft)
    exact ⟨_, ⟨w, rfl⟩, mt (f0 w).2 w1⟩
end ProPGrothendieck.HyperbolicCurves
