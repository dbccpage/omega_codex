import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PrimePowerLengths.RankAtOneLevel
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LengthModule
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.NormalisedLength

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical ValLat PeriodBoundConeSystems.Gw
theorem primePowerLengths_laws (hL : LevelwiseModuleStatement) (hD : GradingProjectionStatement) : SecondFoundationStatement := by
  intro A dg b F W m _
  have D : ∀ j (v : Plc (F.L j)), ResidueQuotientAtPlace v := fun j v => (Gw.qd v).some
  choose Z hZ using fun v : Win F => sysGoal (fun j => A.res (v j).p) (fun j => (D j (v j)).rp) b
  have mZ := fun v => (hL (Z v)).some
  choose f hf using fun v j (ι : Type) (_ : Fintype ι) (x : (m.mo j).M.Sub ι) =>
    (((mZ v).mo j).range ι).ge ((integrallyStable_reduction _ (Ww.stable_embedding (m.mo j) x)).stable_of_stable_under_integers (D j (v j)))
  replace hf : ∀ v j ι (i : Fintype ι) x, ((mZ v).mo j).ε ι (f v j ι i x) = reductionAtPrime (D j (v j)) ((m.mo j).ε ι x) := hf
  have fm : ∀ v j ι (i : Fintype ι), Monotone (f v j ι i) := fun v j ι _ x y l => ((mZ v).mo j).le_of (by
    rw [hf, hf]; exact reductionAtPrime_mono _ (OrderHomClass.mono _ l))
  have fl : ∀ v j ι (i : Fintype ι) x, lg (f v j ι i x) = lg x := fun v j ι _ x => by
    have g : (card (B (F.L j)) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
    have k := Ww.by_dense dg (f := fun S => lg (reductionAtPrime (D j (v j)) S)) (c := 1) (m := card (D j (v j)).rp.B / card (B (F.L j))) (fun S S' => by
      rw [one_mul]
      exact sub_le_iff_le_add'.1 ((le_abs_self _).trans ((abs_val_sub_le (reductionAtPrime _ S) (reductionAtPrime _ S')).trans ((d1_map _ _ _).trans
        (d1_map_le (f := A.red (v j).p (ι := ι × B (F.L j))) (A.red _).monotone (A.reduction_length _) _ _)))))
      (fun S s w => (eq_div_of_mul_eq g (length_reductionAtPrime_mul_card _ dg s w)).trans (by ring)) (Ww.stable_embedding (m.mo j) x)
    beta_reduce at k
    rw [← hf, StableSubobjectModule.length_eq_card_mul_length, StableSubobjectModule.length_eq_card_mul_length, ← mul_assoc, div_mul_cancel₀ _ g] at k
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) k
  let E : ∀ v, DgL m (mZ v).ms fun j => (v j).ρ := fun v =>
    { r := fun j ι _ => ⟨f v j ι _, fm v j ι _⟩
      preserves_length := fl v
      r_map := fun j _ _ _ _ θ x => ((mZ v).mo j).le_of ((StableSubobjectModule.ε_map _ _ _).trans_le (le_of_eq_of_le (congrArg _ (hf _ _ _ _ _))
        ((reductionAtPrime_map_le _ θ).trans_eq ((hf _ _ _ _ _).trans (congrArg _ (StableSubobjectModule.ε_map _ _ _))).symm)))
      r_act := fun j ι _ g x => ((mZ v).mo j).inj ((hf _ _ _ _ _).trans ((congrArg _ (StableSubobjectModule.ε_act _ _ _ _)).trans ((reductionAtPrime_rename _ _).trans
        ((StableSubobjectModule.ε_act _ _ _ _).trans (congrArg _ (hf _ _ _ _ _))).symm)))
      v := fun ι j => m.ms.vm (mZ v).ms ⟨f v j _ _, fm v j _ _⟩ (fl v j _ _)
      e_v := fun _ => (mZ v).e.apply_symm_apply _ }
  let r : ∀ v ι j, LengthPreservingMonotoneMap (W.L.T ι j) ((Z v).T ι j) := fun v => (E v).v
  have hr : ∀ v ι j x, (Z v).e ((r v ι j).f x) = reductionAtPrime (D j (v j)) (W.L.e x) := fun v ι j x =>
    ((mZ v).ε_e _).symm.trans ((congrArg _ ((E v).e_v x)).trans ((hf _ _ _ _ _).trans (congrArg _ (m.ε_e x))))
  let R := fun v ι => um (W.L.U ι) ((Z v).U ι) (r v ι)
  haveI : ∀ H, CountableInterFilter (Most b F H) := fun H => by unfold Most; infer_instance
  have ds : ∀ v ι j (z : ι.ι j → A.M.Sub Unit), (r v ι j).f ((W.L.dsV ι j).f z) = ((Z v).dsV ι j).f fun a => A.red (v j).p (z a) :=
    fun v ι j z => eq_of_le_of_val_le ((Z v).le_of (by rw [hr, W.L.lattice_directSum_eq, (Z v).lattice_directSum_eq]; exact reduction_directSum₂ _ z)) (by
      refine (LengthPreservingMonotoneMap.hv _ _).trans_le (le_of_le_of_eq ?_ ((LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _)).symm)
      exact (congrArg (fun s => (weightAux (ι.ι j)).1 * s) (Finset.sum_congr rfl fun a _ => A.reduction_length _ (z a))).le)
  refine ⟨{
    rp := fun j v => (D j v).rp
    Z := Z
    mZ := mZ
    D := E
    up := fun v j U => ?_
    hZ := hZ
    hD := fun v => hD (E v)
    red_par := fun v ι z h => (ultraproductMap_lim _ _ _ (W.L.ui h)).2.trans (congrArg _ (funext fun j => Fil.ext (funext fun c => ds v ι j _)))
    red_iso := fun H ι hH x hx y hy => most_dist (R · ι) (identityValuationMap _) ?_ hx hy
    red_gr := fun H ι d ρ hH f x hx => most_eq (fun v => (R v ι).comp (um _ _ _)) (fun v => LengthPreservingMonotoneMap.comp (um _ _ _) (R v ι)) ?_ hx
    red_Gr := fun H ι c hH hn x hx y hy => most_dist (fun v => ((Z v).g c ι).comp (R v ι)) (W.L.g c ι) ?_ hx hy }⟩
  · have l : ∀ {F k : Type} [Field F] [Field k] {W : LeveledPartitionPartyModel F} {ρ : FieldMatrixRepresentation F k} (m : StableSubobjectModule W ρ) U, lg (m.up U) = lg U := fun m U => by
      have := m.length_eq_card_mul_length _ (m.up U)
      rw [m.ε_up, length_pow₃, card_prod, card_unit, one_mul] at this
      exact (mul_left_cancel₀ (Nat.cast_ne_zero.2 card_ne_zero) this).symm
    refine eq_of_le_of_val_le (((mZ v).mo j).le_of ((hf _ _ _ _ _).trans_le ?_)) (((l _ _).trans (A.reduction_length _ _)).trans ((fl _ _ _ _ _).trans (l _ _)).symm).le
    rw [← Sub.pow_unit (StableSubobjectModule.up _ _), StableSubobjectModule.ε_pow, ← Sub.pow_unit (StableSubobjectModule.up _ _), StableSubobjectModule.ε_pow]
    exact reduction_directSum₂ _ fun _ => U
  · rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
    have k : ∀ {L : Type} [RkLat L], PeriodBoundGradedLattices.Chn (fun i => if i = 0 then (⊤ : L) else ⊥) 1 :=
      ⟨fun i i' l => by dsimp only; split_ifs <;> first | omega | simp, rfl, rfl⟩
    have q : ∀ {L : Type} [RkLat L] {c : ℕ → L}, PeriodBoundGradedLattices.Chn c 1 → ∀ x y, PeriodBoundGradedLattices.jt c 1 x y = val (x ⊔ y) := fun h x y => by
      simp [PeriodBoundGradedLattices.jt, h.2.1, h.2.2, RkLat.val_bot]
    have hc := fun j => PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => if i = 0 then ⊤ else ⊥) (n := 1)
      ⟨fun _ _ l _ => k.1 l, rfl, rfl⟩
    refine (chain_colength_small_at_most_primes D hH (fun _ i => if i = 0 then ⊤ else ⊥) (fun _ => 1) (fun _ i => by
      split_ifs; exacts [A.top_mem_steps, A.bot_mem_steps]) (fun j => by have := b.ge j; have := hH j; push_cast; nlinarith)
      _ (fun _ _ => rfl) hc hx hy).mono fun v t => ?_
    have t := t (Z v) (r v ι) (hr v ι)
    simp only [q (hc _), q (PeriodBoundGradedLattices.Gd.chain_map_valuation_map (r v ι _) (hc _))] at t
    simp only [R, ultraproductMap_class, ← SupHomClass.map_sup]
    exact (sub_eq_zero.1 (tendsto_nhds_unique ((((Z v).U ι).tendsto_val _).sub ((W.L.U ι).tendsto_val (x ⊔ y))) t)).trans
      (congrArg _ (SupHomClass.map_sup _ _ _))
  · rintro _ ⟨x, C, rfl, hx⟩
    refine (most_gr D hH @cutGoal f hx).mono fun v t => ?_
    simp only [LengthPreservingMonotoneMap.comp, OrderHom.comp_coe, Function.comp, R, ultraproductMap_class]
    exact (eq_of_d1 (tendsto_nhds_unique (((Z v).U ι).tendsto_d1 _ _) (t (Z v) (r v ι) (hr v ι)))).symm
  · rintro _ ⟨x, C, rfl, hx⟩ _ ⟨y, C', rfl, hy⟩
    refine (chain_colength_small_at_most_primes D hH (fun j i => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i) (fun j => 2 * c.n j) (fun j i => by
      unfold PeriodBoundGradedLattices.chn; split_ifs; exacts [A.top_mem_steps, ⟨_, _, c.plus j, rfl⟩, A.bot_mem_steps])
      (fun j => by push_cast; linarith [hn j]) _ (fun _ _ => rfl) (fun j =>
        have k := PeriodBoundGradedLattices.Gd.isChain_filtrationChain (A.F (c.x j)) _ (c.pos j)
        PeriodBoundGradedLattices.Gd.chain_map_valuation_map (W.L.dsV ι j) (c := fun i _ => PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i)
          ⟨fun _ _ l _ => k.1 l, funext fun _ => k.2.1, funext fun _ => k.2.2⟩) hx hy).mono fun v t => ?_
    have e : ∀ j i, A.red (v j).p (PeriodBoundGradedLattices.chn (A.F (c.x j)) (c.n j) i) = PeriodBoundGradedLattices.chn ((A.res (v j).p).F (c.x j)) (c.n j) i := fun j i => by
      unfold PeriodBoundGradedLattices.chn; split_ifs; exacts [Arith.red_top _, A.red_F _ _ _ (c.plus j), Arith.red_bot _]
    have t := t (Z v) (r v ι) (hr v ι)
    simp only [ds, e] at t
    simp only [LengthPreservingMonotoneMap.comp, OrderHom.comp_coe, Function.comp, R, ultraproductMap_class]
    exact sub_eq_zero.1 (tendsto_nhds_unique (((Z v).tendsto_pair_law c ι _ _).sub (W.L.tendsto_pair_law c ι x y)) t)

end JetModuleSystems
