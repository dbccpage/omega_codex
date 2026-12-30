import Gln.AbelianVarieties.PadicPeriodBound.ConeSystems.ColengthAlongChains

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundConeSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PP ValLat
open PeriodBoundJetGap (Fld)
open PeriodBoundJetGap.Lq (zM cast_integralMatrix_eq_rationalMatrix)
namespace Gw
theorem _root_.PeriodBoundConeSystems.cones_at_primes (hS : SysGoal) (hC : CutGoal) : WinGoal := by
  intro A dg b F W _
  have D : ∀ j (v : Plc (F.L j)), ResidueQuotientAtPlace v := fun j v => (qd v).some
  choose Z hZ using fun v : Win F => hS (fun j => A.res (v j).p) (fun j => (D j (v j)).rp) b
  choose r hr using fun v ι j => exists_map_reductionAtPrime W D (Z v) ι j
  let R := fun v ι => um (W.L.U ι) ((Z v).U ι) (r v ι)
  haveI : ∀ H, CountableInterFilter (Most b F H) := fun H => by unfold Most; infer_instance
  have ds : ∀ v ι j (z : ι.ι j → A.M.Sub Unit), (r v ι j).f ((W.L.dsV ι j).f z) = ((Z v).dsV ι j).f fun a => A.red (v j).p (z a) :=
    fun v ι j z => eq_of_le_of_val_le ((Z v).le_of (by rw [hr, W.L.lattice_directSum_eq, (Z v).lattice_directSum_eq]; exact reduction_directSum₂ _ z)) (by
      refine (LengthPreservingMonotoneMap.hv _ _).trans_le (le_of_le_of_eq ?_ ((LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _)).symm)
      exact (congrArg (fun s => (weightAux (ι.ι j)).1 * s) (Finset.sum_congr rfl fun a _ => A.reduction_length _ (z a))).le)
  refine ⟨{
    Z := fun v => (Z v).sys (hZ v)
    red := fun v {ι} => (R v ι).fil
    red_lip := fun v ι => ⟨LengthPreservingMonotoneMap.lip _, fun x => (Fil.inner_le_mapVal _ _ _ x x).2, LengthPreservingMonotoneMap.smul _⟩
    reduce_rename₂ := fun v ι g => fil_eq (W.L.U ι) ((R v ι).comp (um _ _ _)) (LengthPreservingMonotoneMap.comp (um _ _ _) (R v ι)) fun x => ?_
    red_cp := fun v ι ν ρ => fil_eq (W.L.U ι) ((R v _).comp (um _ _ _)) (LengthPreservingMonotoneMap.comp (um _ _ _) (R v ι)) fun x => ?_
    red_par := fun v ι z h => (ultraproductMap_lim _ _ _ (W.L.ui h)).2.trans (congrArg _ (funext fun j => Fil.ext (funext fun c => ds v ι j _)))
    red_int := fun v ι κ θ h x => ?_
    red_iso := fun H ι hH x hx y hy => most_dist (R · ι) (identityValuationMap _) ?_ hx hy
    red_gr := fun H ι d ρ hH f x hx => most_eq (fun v => (R v ι).comp (um _ _ _)) (fun v => LengthPreservingMonotoneMap.comp (um _ _ _) (R v ι)) ?_ hx
    red_Gr := fun H ι c hH hn x hx y hy => most_dist (fun v => ((Z v).g c ι).comp (R v ι)) (W.L.g c ι) ?_ hx hy }⟩
  · simp only [LengthPreservingMonotoneMap.comp, OrderHom.comp_coe, Function.comp, R, ultraproductMap_class]
    exact (Z v).cls_le (.of_forall fun j => by rw [hr, W.L.e_rn, (Z v).e_rn, hr]; exact (reductionAtPrime_rename _ _).le)
  · simp only [LengthPreservingMonotoneMap.comp, OrderHom.comp_coe, Function.comp, R, ultraproductMap_class]
    exact (Z v).cls_le (.of_forall fun j => by
      rw [hr, W.L.copies_apply_eq_pi, (Z v).copies_apply_eq_pi, hr]; exact (reductionAtPrime_productSub _ _).trans (productSub_mono fun q => (reductionAtPrime_rename _ _).le))
  · have h' : IsQuasiIsomorphism₂ (k := F.L) fun j => up (θ j) := squeeze_zero (fun j => div_nonneg (by
        have a := Nat.cast_le (α := ℝ).2 (rank_le_card_width (up (θ j)))
        have a' := Nat.cast_le (α := ℝ).2 (rank_le_card_height (up (θ j)))
        linarith) (Nat.cast_nonneg _)) (fun j => div_le_div_of_nonneg_right (by
        have a := Nat.cast_le (α := ℝ).2 (rank_le (D j (v j)) dg (θ j))
        linarith) (Nat.cast_nonneg _)) h
    change (R v κ).fil (W.L.op _ x) = (Z v).op _ _
    rw [W.L.op_eq h', (Z v).op_eq h]
    refine (fil_eq (W.L.U ι) (((Z v).opV _ h).comp (R v ι)) ((R v κ).comp (W.L.opV _ h')) (fun x => ?_) x).symm
    simp only [LengthPreservingMonotoneMap.comp, OrderHom.comp_coe, Function.comp, R, ultraproductMap_class, StableSubobjectLattices.op_cls]
    exact (Z v).cls_le (.of_forall fun j => by rw [hr, W.L.e_mp, (Z v).e_mp, hr]; exact reductionAtPrime_map_le _ _)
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
    refine (most_gr D hH hC f hx).mono fun v t => ?_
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

end Gw
end PeriodBoundConeSystems
