import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.CurveAndBox

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open MumfordTateTateForms.N (mx Tri)
open ValLat PeriodBoundGradedLattices PP NearJoinPreservingMaps
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {W : BoundedHeightWordSystem dg b (cF K)} {m : LevelwiseModuleStructure W.L} {d : CurveBoxChainData m} {ι κ ν : ExponentialSizeIndexSets b}
namespace CurveBoxChainData
theorem lo_of {P : ℕ → Type} {f : ∀ j, P j → W.L.T ι j → W.L.T κ j} (h : W.Lw d.H f) (p : ∀ j, P j) {u : ∀ j, W.L.T ι j}
    (l : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), u j ∈ (W.g d.H ι).Low C j) : ∃ C, ∀ᶠ j in (b.U : Filter ℕ), f j (p j) (u j) ∈ (W.g d.H κ).Low C j :=
  let ⟨C, l⟩ := l; (h C).imp fun _ h => (h.and l).mono fun _ a => a.1 _ _ a.2
theorem leaf {x} (h : x ∈ W.K d.H ι) : (d.E ι).Rel (m.ms.cp 1 x) fun i => i.ϱ.S.cp 1 (i.ϱ.red x) := fun c => by
  simp only [CurveBoxReadingData.red]
  refine ⟨fun ε e => ?_, .of_forall fun i => (LengthPreservingMonotoneMap.hv _ _).trans_le ((LengthPreservingMonotoneMap.hv _ _).trans (LengthPreservingMonotoneMap.hv _ _).symm).le⟩
  obtain ⟨_, ⟨u, C, rfl, l⟩, k⟩ := h c ε e
  rw [d1_eq] at k
  refine ⟨fun j => (W.L.cpV ι d.ix j 1).f (u j), lo_of (d.hW.low_copy₂ _ _ _) _ ⟨C, l⟩, ?_, .of_forall fun i => ?_⟩
  · exact (congrArg (rel _) (ultraproductMap_class (m.ms.U ι) (m.ms.U _) (fun j => m.ms.cpV ι d.ix j ((1 : Rg CoverAuxTypeFamily d.ix) j)) u)).ge.trans
      ((rel_map_le (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) _ _).trans (by linarith [rel_nonneg ((W.L.U ι).cls u) (x.step c)]))
  · let F := (um (i.ϱ.S.U ι) (i.ϱ.S.U _) fun j => i.ϱ.S.cpV ι i.ϱ.Ω j ((1 : Rg CoverAuxTypeFamily i.ϱ.Ω) j)).comp (um (m.ms.U ι) (i.ϱ.S.U ι) (i.D.v ι))
    refine (rel_mono_left (a' := F.f ((W.L.U ι).cls u)) ?_ _).trans
      ((rel_map_le F.f.monotone F.hv _ (x.step c)).trans (by linarith [rel_nonneg (x.step c) ((W.L.U ι).cls u)]))
    refine le_of_le_of_eq (i.ϱ.S.cls_le (.of_forall fun j => ?_)) ((congrArg (LengthPreservingMonotoneMap.f _) (ultraproductMap_class (m.ms.U ι) _ _ u)).trans (ultraproductMap_class _ _ _ _)).symm
    exact (i.e_ev _).trans_le ((volume_mono₂ ((congrArg _ (m.ms.embed_copies_one_eq_pi (ν := d.ix) (u j))).trans_le (i.r_pi _))).trans ((valueOnModule_pi_le _).trans_eq
      ((i.ϱ.S.embed_copies_one_eq_pi _).trans (congrArg (fun y => Sub.pi fun _ => y) (i.D.e_v _))).symm))
theorem cm_gr (i : CurveBoxReadingData d) {e} {s : RenamingFamily ι} (f : Fib e s) (C) : ∀ ε > 0, ∀ᶠ j in (b.U : Filter ℕ), ∀ x ∈ (W.g d.H (ι.mul d.ix)).Low C j,
    rel (i.ev ι j ((W.L.grV (ι.mul d.ix) j (fun a => e j a.1) fun a => s j a.1).f x))
      ((i.ϱ.S.grV (ι.mul i.ϱ.Ω) j (fun a => e j a.1) fun a => s j a.1).f (i.ev ι j x)) ≤ ε := fun ε p =>
  (i.fine.gr (ι.mul d.ix) (fun j a => e j a.1) (fun j a => s j a.1) C (fun j _ _ => f j _ _) ε p).mono fun j k x a => (d.E ι).wt_le (i.rel_le (k x a)
    (i.ϱ.S.le_of ((i.value_eq_valueOnModule _).trans_le ((congrArg _ (i.ϱ.S.e_gr _ _ _ fun _ _ => f j _ _)).trans_le ((valueOnModule_gradedTranslate_le (f j)).trans_eq
      ((i.ϱ.S.e_gr _ _ _ fun _ _ => f j _ _).trans (congrArg _ (i.value_eq_valueOnModule _))).symm))))) p
theorem gr {x z e} {s : RenamingFamily ι} (f : Fib e s) (h : (d.E ι).Rel x z) : (d.E ι).Rel (m.ms.gr (ι := ι.mul d.ix) (fun j a => e j a.1) (fun j a => s j a.1) x)
    fun i => i.ϱ.S.gr (ι := ι.mul i.ϱ.Ω) (fun j a => e j a.1) (fun j a => s j a.1) (z i) := fun c =>
  (h c).jointLawSecondRelation_pieces (E₂ := d.E ι) (P := fun _ => Unit) (π := fun j _ => (W.L.grV (ι.mul d.ix) j (fun a => e j a.1) fun a => s j a.1).f)
    (π' := fun i j _ => (i.ϱ.S.grV (ι.mul i.ϱ.Ω) j (fun a => e j a.1) fun a => s j a.1).f) (fun _ _ => by rw [Fintype.sum_unique, LengthPreservingMonotoneMap.hv]; simp) (fun _ _ _ => by rw [Fintype.sum_unique, LengthPreservingMonotoneMap.hv]; simp)
    (fun _ => le_rfl) (fun _ => ()) (by exact d.hW.low_fibre₂ _ (ι.mul d.ix) (fun j a => e j a.1) (fun j a => s j a.1) fun j _ _ => f j _ _)
    (fun i C ε p => by exact (cm_gr i f C ε p).mono fun _ k _ => k) (fun _ k => by exact m.ms.gr_step _ _ _ k) fun i _ k => by exact i.ϱ.S.gr_step _ _ _ k
theorem pc {x z} {C : ℝ} (c : ∀ j, (card (ν.ι j) : ℝ) ≤ C) (q) (h : (d.E (ι.mul ν)).Rel x z) :
    (d.E ι).Rel (componentAtIndex m.ms ι ν d.ix q x) fun i => componentAtIndex i.ϱ.S ι ν i.ϱ.Ω q (z i) := fun a => by
  have p : 0 < C := (ν.pos 0).trans_le (c 0)
  have n : ∀ (Ω : ExponentialSizeIndexSets b) j, (card (((ι.mul ν).mul Ω).ι j) : ℝ) ≤ C * card ((ι.mul Ω).ι j) := fun Ω j => by
    simp only [card_prod, Nat.cast_mul]; nlinarith [c j, mul_pos (ι.pos j) (Ω.pos j)]
  refine (h a).jointLawSecondRelation_pieces (E₂ := d.E ι) (pieces_of_graded_parts m.ms) (fun i => pieces_of_graded_parts i.ϱ.S) c q (fun D => ?_) (fun i D ε e => ?_) (fun _ k => componentAtIndex_step m.ms c q x k)
    fun i _ k => componentAtIndex_step i.ϱ.S c q _ k
  · obtain ⟨D', k⟩ := d.hW.low_fibre₂ d.H ((ι.mul ν).mul d.ix) (fun j a => equivFin _ a.1.2) 1 (fun _ _ _ _ => rfl) D
    refine (low_of_eventually_height_le m (ι := ι.mul d.ix) (κ := (ι.mul ν).mul d.ix) (fun j p => mx _ (jn p)) 0 C d.bud
      (.of_forall fun j => ⟨n _ j, fun p => hs_ite (fun _ _ => @ite_eq_or_eq _ _ (_) _ _) _⟩) D').imp fun _ l => (k.and l).mono fun j t p x y => ?_
    have := t.2 p _ (t.1 () x y)
    simp only [PeriodBoundConeSystems.up, indexMapMatrix_map] at this
    exact this
  · refine (cm_gr i (ι := ι.mul ν) (e := fun j a => equivFin _ a.2) (s := 1) (fun _ _ _ _ => rfl) D _ (div_pos e p)).mono fun j k s x y => ?_
    refine (rel_mono_left (i.ϱ.S.le_of ?_) _).trans ((rel_levelComap_le _ _ (n _ j) _ _).trans ((le_div_iff₀' p).1 (k x y)))
    refine (i.e_ev _).trans_le (((volume_mono₂ ?_).trans (valueOnModule_comap_le s _)).trans_eq ((equiv_levelComap_eq_comap i.ϱ.S (ι := ι.mul i.ϱ.Ω) (κ := (ι.mul ν).mul i.ϱ.Ω) (mx _ (jn s)) _).trans (congrArg _ (i.e_ev (ι := ι.mul ν) _))).symm)
    rw [← indexMapMatrix_map (i.ρ j)]
    exact (congrArg _ ((equiv_levelComap_eq_comap m.ms _ _).trans (congrArg (Sub.comap · _) (indexMapMatrix_map (algebraMap (𝓞 K) K) _).symm))).trans_le (i.r_cm _ _)
variable (d) in
structure BoxMatrixModel (t : PM (fun _ => 𝓞 K) Bool κ ι) where
  θ : Mat (fun _ => 𝓞 K) (κ.mul d.ix) (ι.mul d.ix)
  E : ∀ j, d.ix.ι j → Prop
  C : ℝ
  hs : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C * d.H j) (θ j)
  eq : ∀ᶠ j in (b.U : Filter ℕ), ∀ k a e, ¬E j e → d.f ∣ t j k a * mn K e - ∑ e', .C (θ j (k, e') (a, e)) * mn K e'
  isNegligibleSize : d.ix.Lil fun j => card {e // E j e}
namespace BoxMatrixModel
variable {t : PM (fun _ => 𝓞 K) Bool κ ι} (β : d.BoxMatrixModel t) {u : ∀ j, W.L.T (ι.mul d.ix) j}
abbrev θ' : Mat (fun _ => K) (κ.mul d.ix) (ι.mul d.ix) := fun j => up (β.θ j)
def Z (j : ℕ) : W.L.T (ι.mul d.ix) j := cmT m.ms (κ := ι.mul d.ix) (up (pjR (𝓞 K) fun a => β.E j a.2)) ⊥
theorem e_Z (j) : m.e (β.Z j) = Sub.comap (up (pjR (𝓞 K) fun a => β.E j a.2)) ⊥ := (equiv_levelComap_eq_comap m.ms _ _).trans (congrArg _ m.e.map_bot)
theorem lo_Z : (d.E ι).Lo β.Z := lo_of (low_of_eventually_height_le m (P := fun _ => Unit) (fun j _ => pjR (𝓞 K) fun a : (ι.mul d.ix).ι j => β.E j a.2) 0 1 d.bud
  (.of_forall fun _ => ⟨(one_mul _).ge, fun _ => hs_ite (fun _ _ => @ite_eq_or_eq _ _ (_) _ _) _⟩)) (fun _ => ()) (lo_ends (E := d.E ι)).2
theorem cls_Z : (W.L.U _).cls β.Z = ⊤ := RkLat.eq_top_of_val (m.ms.mass_N.trans_le (by
  refine le_of_tendsto_of_tendsto' (by simpa only [sub_zero] using Tendsto.const_sub 1 β.isNegligibleSize) ((W.L.U _).tendsto_val β.Z) fun j => ?_
  have a := card_sub_card_le_length_vanishingOnSubmodule (m.mo j).mass fun a : ι.ι j × d.ix.ι j => β.E j a.2
  rw [show card {a : ι.ι j × d.ix.ι j // β.E j a.2} = card (ι.ι j × {e // β.E j e}) from card_congr
    ⟨fun a => (a.1.1, ⟨a.1.2, a.2⟩), fun a => ⟨(a.1, a.2.1), a.2.2⟩, fun _ => rfl, fun _ => rfl⟩] at a
  rw [m.val_e, e_Z, PeriodBoundConeSystems.up, Ww.coordinateProjection_map]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a (inv_pos.2 ((ι.mul d.ix).pos j)).le)
  have := ι.pos j; have := d.ix.pos j
  rw [card_prod (ι.ι j), card_prod (ι.ι j), Nat.cast_mul, Nat.cast_mul]; field_simp))
theorem eventually_value_map_eq (i : CurveBoxReadingData d) : ∀ᶠ j in (b.U : Filter ℕ), ∀ x ≤ β.Z j, i.vl κ j (i.ϱ.S.mp ((β.θ j).map (i.ρ j)) ((i.D.v _ j).f x)) = i.ϱ.S.mp (i.ϱ.on t j) (i.ev ι j x) :=
  (β.eq.and i.on).mono fun j a x l => i.ϱ.S.ext' ((i.value_eq_valueOnModule _).trans ((congrArg _ (i.ϱ.S.e_mp _ _)).trans ((valueOnModule_map a.2 a.1 (by
    refine (i.D.e_v x).trans_le (((i.D.r j _).monotone ((m.e.monotone l).trans_eq (β.e_Z j))).trans ((i.r_cm _ _).trans_eq ?_))
    rw [i.r_bot, Ww.coordinateProjection_map]; rfl)).trans ((i.ϱ.S.e_mp (i.ϱ.on t j) _).trans (congrArg _ (i.value_eq_valueOnModule (ι := ι) _))).symm)))
theorem ge (i : CurveBoxReadingData d) (l : u ≤ β.Z) : (i.ϱ.S.U _).cls (fun j => i.ϱ.S.mp (i.ϱ.on t j) (i.ev ι j (u j))) ≤ (d.E κ).cv i fun j => W.L.mp (β.θ' j) (u j) :=
  i.ϱ.S.cls_le ((β.eventually_value_map_eq i).mono fun j k => i.ϱ.S.e.monotone ((k _ (l j)).ge.trans ((i.vl κ j).monotone (i.ϱ.S.le_of
    ((i.ϱ.S.e_mp _ _).trans_le ((congrArg _ (i.D.e_v _)).trans_le ((i.D.r_map j _ _).trans_eq ((i.D.e_v _).trans (congrArg _ (m.e_mp _ _))).symm)))))))
variable (s : ι.Sim κ)
include s
theorem le (i : CurveBoxReadingData d) (l : u ≤ β.Z) (o : (d.E ι).Lo u) :
    ((d.E κ).cv i fun j => W.L.mp (β.θ' j) (u j)) ≤ (i.ϱ.S.U _).cls fun j => i.ϱ.S.mp (i.ϱ.on t j) (i.ev ι j (u j)) := let ⟨C, o⟩ := o
  cls_le _ fun ε e => by
    filter_upwards [i.fine.map _ _ β.θ β.C C (s.mul (.refl _)) β.hs ε e, β.eventually_value_map_eq i, o] with j k k' o
    exact (d.E κ).wt_le (i.rel_le (k _ o) (k' _ (l j)).le) e
theorem lo_mp (o : (d.E ι).Lo u) : (d.E κ).Lo fun j => W.L.mp (β.θ' j) (u j) := lo_of (GK.lowCone_map_and_comap W β.θ β.C d.bud (s.mul (.refl _)) β.hs).1 (fun _ => ()) o
theorem lo_cm {u} (o : (d.E κ).Lo u) : (d.E ι).Lo ((fun j => cmT m.ms (β.θ' j) (u j)) ⊓ β.Z) :=
  (Lo.lat (E := d.E ι) (lo_of (low_of_eventually_height_le m (P := fun _ => Unit) (fun j _ => β.θ j) β.C 2 d.bud
    (((s.mul (.refl d.ix)).le.and β.hs).mono fun _ a => ⟨a.1.1, fun _ => a.2⟩)) (fun _ => ()) o) β.lo_Z).2
omit s
theorem cls_inf (u) : (W.L.U _).cls (u ⊓ β.Z) = (W.L.U _).cls u := by rw [InfHomClass.map_inf, cls_Z, inf_top_eq]
theorem matrixAction_comm_at_reading (i : CurveBoxReadingData d) (q : i.ϱ.S.AsymptoticMatrixCondition (i.ϱ.on t)) (u) : (i.ϱ.S.opV _ q).f ((d.E ι).cv i ((fun j => cmT m.ms (β.θ' j) (u j)) ⊓ β.Z)) ≤ (d.E κ).cv i u :=
  (i.ϱ.S.op_cls' q _).trans_le ((β.ge i inf_le_right).trans (cv_mono (E := d.E κ) i fun j => m.ms.le_of ((m.e_mp _ _).trans_le
    (Sub.map_le_iff.2 ((m.e.monotone inf_le_left).trans_eq (equiv_levelComap_eq_comap m.ms _ _))))))
theorem quasiIso_up {i : CurveBoxReadingData d} (p : pure i ≤ d.Φ) (q : i.ϱ.S.AsymptoticMatrixCondition (i.ϱ.on t)) : m.ms.AsymptoticMatrixCondition β.θ' := quasiIso_of_val_ker_nonpos _ ((sim_cancel q.sim).mul (.refl _))
  ((congrArg val (β.cls_inf _)).ge.trans (le_trans (p (β.lo_cm (sim_cancel q.sim) lo_ends.2).val) ((LengthPreservingMonotoneMap.hv _ _).ge.trans ((val_mono (β.matrixAction_comm_at_reading i q ⊥)).trans_eq
    ((congrArg val ((congrArg _ (funext ((d.E κ).bot i))).trans (i.ϱ.S.U _).cls_bot)).trans RkLat.val_bot)))))
variable (q : m.ms.AsymptoticMatrixCondition β.θ')
include q
theorem eventually_quasiInvertible_on : ∀ᶠ i in d.Φ, i.ϱ.S.AsymptoticMatrixCondition (i.ϱ.on t) := have s := sim_cancel q.sim
  (β.lo_mp s β.lo_Z).val.mono fun i k => quasiIso_of_one_le_val_map_top _ (s.mul (.refl _)) (le_trans (le_of_eq (m.ms.mass_N.symm.trans (congrArg val
    (((m.ms.opV _ q).ht.symm.trans (congrArg _ β.cls_Z.symm)).trans (m.ms.op_cls' q _))))) (k.trans (val_mono ((β.le s i le_rfl β.lo_Z).trans
      (OrderHomClass.mono (i.ϱ.S.U _).cls fun _ => OrderHom.monotone _ le_top)))))
theorem op {x z} (h : (d.E ι).Rel x z) : (d.E κ).Rel (m.ms.op β.θ' x) fun i => i.ϱ.S.op (i.ϱ.on t) (z i) := fun c => by
  have s := sim_cancel q.sim
  rw [m.ms.op_eq q]
  refine ⟨(h c).1.map one_pos fun u o => ⟨_, β.lo_mp s (o.lat β.lo_Z).2, ?_, (β.eventually_quasiInvertible_on q).mono fun i q' => ?_⟩, ((h c).2.and (β.eventually_quasiInvertible_on q)).mono fun i a => ?_⟩
  · exact (congrArg (rel _) ((m.ms.op_cls' q _).symm.trans (congrArg _ (β.cls_inf u)))).trans_le
      ((rel_map_le (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) _ _).trans_eq (one_mul _).symm)
  · simp only [i.ϱ.S.op_eq q']
    exact (rel_mono_left ((β.le s i inf_le_right (o.lat β.lo_Z).2).trans ((i.ϱ.S.op_cls' q' _).ge.trans
      (OrderHom.monotone _ (cv_mono (E := d.E ι) i inf_le_left)))) _).trans ((rel_map_le (OrderHom.monotone _) (LengthPreservingMonotoneMap.hv _) _ _).trans_eq (one_mul _).symm)
  · simp only [i.ϱ.S.op_eq a.2]
    exact (LengthPreservingMonotoneMap.hv _ _).trans_le (a.1.trans (LengthPreservingMonotoneMap.hv _ _).ge)
theorem inv {x z} (h : (d.E κ).Rel (m.ms.op β.θ' x) fun i => i.ϱ.S.op (i.ϱ.on t) (z i)) : (d.E ι).Rel x z := fun c => by
  have s := sim_cancel q.sim
  rw [m.ms.op_eq q] at h
  refine ⟨(h c).1.map one_pos fun u o => ⟨_, β.lo_cm s o, ?_, (β.eventually_quasiInvertible_on q).mono fun i q' => ?_⟩, ((h c).2.and (β.eventually_quasiInvertible_on q)).mono fun i a => ?_⟩
  · refine (rel_map_eq_of_inf (m.ms.op_inf _ q) _ _).ge.trans ((rel_anti_right _ ?_).trans_eq (one_mul _).symm)
    refine le_of_le_of_eq ?_ ((congrArg _ (β.cls_inf _)).trans (m.ms.op_cls' q _)).symm
    refine (le_inf (le_top.trans (((m.ms.opV _ q).ht.symm.trans (congrArg _ (m.ms.U _).cls_top.symm)).trans (m.ms.op_cls' q ⊤)).le) le_rfl).trans
      ((InfHomClass.map_inf (m.ms.U _).cls _ u).ge.trans (m.ms.cls_le (.of_forall fun j => ?_)))
    rw [Pi.inf_apply, OrderIso.map_inf, UltrafilterModuleSystem.e_mp, UltrafilterModuleSystem.e_mp, equiv_levelComap_eq_comap, Sub.map_comap]
    exact inf_le_inf_right _ (Sub.map_mono _ le_top)
  · simp only [i.ϱ.S.op_eq q']
    exact (rel_map_eq_of_inf (i.ϱ.S.op_inf _ q') _ _).ge.trans ((rel_mono_left (β.matrixAction_comm_at_reading i q' u) _).trans_eq (one_mul _).symm)
  · have := a.1
    simp only [i.ϱ.S.op_eq a.2] at this
    exact (LengthPreservingMonotoneMap.hv _ _).ge.trans (this.trans (LengthPreservingMonotoneMap.hv _ _).le)
end BoxMatrixModel
theorem word (B : ∀ {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool κ ι) (ϱ : Rdg W), ϱ.Low d.H t → Nonempty (d.BoxMatrixModel t)) {i₀ : CurveBoxReadingData d} (p : pure i₀ ≤ d.Φ) :
    ∀ {ι} (w : LowPointMatrixWord W ι), i₀.ϱ.Fit d.H w → (∀ᶠ i in d.Φ, i.ϱ.Fit d.H w) ∧ ∃ x, (d.E ι).Rel x fun i => i.ϱ.ev w := by
  intro ι w
  induction w with
  | leaf x => exact fun h => ⟨.of_forall fun _ => h, _, leaf h⟩
  | op t w ih =>
    rintro ⟨l, h⟩
    obtain ⟨β⟩ := B t _ l
    obtain ⟨f, x, r⟩ := ih h
    exact ⟨((β.eventually_quasiInvertible_on (β.quasiIso_up p l.1)).and f).mono fun i a => ⟨⟨a.1, l.2⟩, a.2⟩, _, β.op (β.quasiIso_up p l.1) r⟩
  | inv t w ih =>
    rintro ⟨l, h⟩
    obtain ⟨β⟩ := B t _ l
    obtain ⟨f, x, r⟩ := ih h
    have q := β.quasiIso_up p l.1
    obtain ⟨y, rfl⟩ := ((moduleSystemLawsStatement_holds _ _ _ m.ms).op_iso _ q).2 x
    exact ⟨((β.eventually_quasiInvertible_on q).and f).mono fun i a => ⟨⟨a.1, l.2⟩, a.2⟩, y, β.inv q (r.congr ((β.eventually_quasiInvertible_on q).mono fun i a =>
      (@Function.invFun_eq _ _ ⟨0⟩ _ _ (((moduleSystemLawsStatement_holds _ _ _ i.ϱ.S).op_iso _ a).2 _)).symm))⟩
  | gr e s w ih => exact fun h => let ⟨f, _, r⟩ := ih h.2; ⟨f.mono fun _ a => ⟨h.1, a⟩, _, gr h.1 r⟩
  | box c w w' ih ih' => exact fun h => let ⟨f, _, r⟩ := ih h.1; let ⟨f', _, r'⟩ := ih' h.2; ⟨f.and f', _, (r.box r').smul c⟩
  | pc q w ih => exact fun h => let ⟨f, _, r⟩ := ih h.2; let ⟨C, c⟩ := h.1; ⟨f.mono fun _ a => ⟨h.1, a⟩, _, pc (C := C) (fun j => Nat.cast_le.2 (c j)) q r⟩
theorem pair (B : ∀ {ι κ : ExponentialSizeIndexSets b} (t : PM (fun _ => 𝓞 K) Bool κ ι) (ϱ : Rdg W), ϱ.Low d.H t → Nonempty (d.BoxMatrixModel t)) {i₀ : CurveBoxReadingData d} (p : pure i₀ ≤ d.Φ)
    {w w' : LowPointMatrixWord W ι} (h : i₀.ϱ.Fit d.H w) (h' : i₀.ϱ.Fit d.H w') : ∃ s t, ∀ᶠ i in d.Φ, i.ϱ.Fit d.H w ∧ dist (i.ϱ.ev w) (i.ϱ.ev w') = s ∧
      dist (i.g.D.red (i.ϱ.ev w)) (i.g.D.red (i.ϱ.ev w')) = t :=
  let ⟨f, _, r⟩ := word B p w h; let ⟨_, _, r'⟩ := word B p w' h'; ⟨_, _, f.and ((r.dist r').and (r.gd (d.gd ι) r'))⟩
end CurveBoxChainData

end TranscendenceDegreeOne.E
