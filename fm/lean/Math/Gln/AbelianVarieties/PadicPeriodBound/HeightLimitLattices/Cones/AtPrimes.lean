import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ReductionKeepsMeets

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open FiniteLengthSystem
namespace Gr
variable {A : Arith} {dg : Degree A} {R : Reg}

instance (R : Reg) (j : ℕ) : Nonempty (R.Pm j) := (R.Pm_ne j).to_subtype
abbrev PrimeConeIndex (R : Reg) (j : ℕ) := R.Pm j × R.σ j
theorem most_eq (R : Reg) : R.most = mo R.U (PrimeConeIndex R) := by
  refine le_antisymm (fun s hs => mem_generate_of_mem ?_) (le_generate_iff.2 fun s hs => ?_)
  · exact Tendsto.congr (fun j => by unfold complementProportion; congr!) hs
  · exact Tendsto.congr (fun j => by unfold complementProportion; congr!) hs
abbrev PrimeConeLevelLattice (A : Arith) (R : Reg) := DependentFamilyLattice (I := fun j => R.Pm j) fun j P => Tm (A.res P.1) (R.σ j)
abbrev PrimeConeIndexLattice (A : Arith) (R : Reg) (j : ℕ) (i : PrimeConeIndex R j) := (A.res i.1.1).M.Sub Unit
theorem mean_const (P : Type) [Fintype P] [Nonempty P] (c : ℝ) : (weightAux P).1 * ∑ _p : P, c = c := by
  have : (card P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ this c
def redV (A : Arith) (R : Reg) (j : ℕ) : LengthPreservingMonotoneMap (T0 A R j) (PrimeConeLevelLattice A R j) where
  f := ⟨fun x P _ => A.red P.1 (x ()), fun _ _ h P _ => (A.red P.1).monotone (h ())⟩
  hv x := by
    refine Eq.trans (congrArg (fun a => (weightAux (R.Pm j)).1 * a) (Finset.sum_congr rfl fun P _ => ?_)) (mean_const (R.Pm j) (val x))
    rw [val_eq_inv_card_mul_length, val_eq_inv_card_mul_length]
    exact congrArg _ (A.reduction_length P.1 _)
  ht := funext fun P => funext fun _ => Arith.red_top P.1
def actV (A : Arith) (g : ∀ j, R.Pm j → GG Name) (t : R.OperatorFamilyAtPrimes) (j : ℕ) : LengthPreservingMonotoneMap (PrimeConeLevelLattice A R j) (PrimeConeLevelLattice A R j) where
  f := ⟨fun x P => (mvV (A.res P.1) (g j P) (t j P)).f (x P), fun _ _ h P => (mvV _ _ _).f.monotone (h P)⟩
  hv x := congrArg (fun a => (weightAux (R.Pm j)).1 * a) (Finset.sum_congr rfl fun P _ => (mvV _ _ _).hv (x P))
  ht := funext fun _ => (mvV _ _ _).ht
def dsV (hM : ConeLatticeAuxiliaryStatement) (A : Arith) (R : Reg) (j : ℕ) : LengthPreservingMonotoneMap (DependentFamilyLattice (PrimeConeIndexLattice A R) j) (PrimeConeLevelLattice A R j) where
  f := ⟨fun x P => (hM _ (A.res P.1) (R.σ j)).ds.choose.f fun s => x (P, s),
    fun _ _ h P => (hM _ (A.res P.1) (R.σ j)).ds.choose.f.monotone fun s => h (P, s)⟩
  hv x := by
    refine (congrArg (fun a => (weightAux (R.Pm j)).1 * a) (Finset.sum_congr rfl fun P _ =>
      (hM _ (A.res P.1) (R.σ j)).ds.choose.hv _)).trans ?_
    change _ * ∑ P, ((weightAux (R.σ j)).1 * ∑ s, val (x (P, s))) = (weightAux (PrimeConeIndex R j)).1 * ∑ i, val (x i)
    rw [← Finset.mul_sum, ← mul_assoc, Fintype.sum_prod_type]
    simp only [weightAux, card_prod, Nat.cast_mul, mul_inv]
  ht := funext fun P => (hM _ (A.res P.1) (R.σ j)).ds.choose.ht
theorem directSumMap_apply (hM : ConeLatticeAuxiliaryStatement) (j) (x : DependentFamilyLattice (PrimeConeIndexLattice A R) j) (P) : (dsV hM A R j).f x P () = HarderNarasimhan.directSumSub fun s => x (P, s) :=
  (hM _ (A.res P.1) (R.σ j)).ds.choose_spec.2 _
theorem cls_eq {N : Type} [RkLat N] (U : RkLat.IsUltra R.U (PrimeConeLevelLattice A R) N) {x y : ∀ j, PrimeConeLevelLattice A R j}
    (h : ∀ ε > 0, ∀ᶠ j in (R.U : Filter ℕ), ValLat.d1 (x j) (y j) ≤ ε) : U.cls x = U.cls y :=
  ValLat.eq_of_d1 (le_antisymm (le_of_forall_pos_le_add fun ε hε =>
    (le_of_tendsto (U.tendsto_d1 x y) (h ε hε)).trans (by rw [zero_add])) (ValLat.d1_nonneg _ _))
theorem valDist_le_of_forall_prime {j} {x y : PrimeConeLevelLattice A R j} {ε : ℝ} (h : ∀ P, ValLat.d1 (x P) (y P) ≤ ε) : ValLat.d1 x y ≤ ε := by
  rw [FamD.d1_eq, ← mean_const (R.Pm j) ε]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun P _ => h P) (weightAux _).2.le

theorem red_inf (h : Head) (Z : Lat0 dg R) {N : Type} [RkLat N] (U : RkLat.IsUltra R.U (PrimeConeLevelLattice A R) N) :
    ∀ x ∈ Z.g.K Z.U, ∀ y ∈ Z.g.K Z.U, (um Z.U U (redV A R)).f (x ⊓ y) =
      (um Z.U U (redV A R)).f x ⊓ (um Z.U U (redV A R)).f y := by
  obtain ⟨Ta, ⟨C, H, -⟩, -⟩ := h.2.2.2 A dg
  rintro _ ⟨x, c, rfl, hx⟩ _ ⟨y, c', rfl, hy⟩
  rw [← InfHomClass.map_inf, ultraproductMap_class, ultraproductMap_class, ultraproductMap_class, ← InfHomClass.map_inf]
  obtain ⟨c₁, hc⟩ := R.small
  refine cls_eq U fun ε hε => ?_
  have t := R.many.const_mul (4 * (c + c' + 30 * C * c₁))
  rw [mul_zero] at t
  filter_upwards [hx, hy, hc, t.eventually_lt_const hε] with j a b d e
  rw [Z.low] at a b
  have k := defect_le Ta H a.1 b.1 (R.Pm j)
  have hs : (0 : ℝ) < card (R.σ j) := Nat.cast_pos.2 card_pos
  have hp : (0 : ℝ) < (R.Pm j).card := Nat.cast_pos.2 (R.Pm_ne j).card_pos
  have l : card (R.σ j) ≤ card ((R.G j × R.σ j) × B (R.L j)) := by
    rw [card_prod, card_prod]
    exact (Nat.le_mul_of_pos_left _ card_pos).trans (Nat.le_mul_of_pos_right _ Wa.card_B_pos)
  have l' : (card (R.σ j) : ℝ) ≤ card ((R.G j × R.σ j) × B (R.L j)) := Nat.cast_le.2 l
  have m : mu (card (R.σ j)) ≤ card (R.σ j) * (c₁ * R.H₀ j) :=
    mul_le_mul_of_nonneg_left ((Real.log_le_log (by positivity) (by linarith)).trans d.2) hs.le
  have m' := mul_le_mul_of_nonneg_left m (zero_le_one.trans H.one_le)
  refine le_trans ?_ e.le
  rw [FamD.d1_eq]
  simp only [valDist_eq_inv_card_mul]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (k.trans (show _ ≤ card (R.σ j) *
    (4 * (c + c' + 30 * C * c₁) * R.H₀ j) by linarith [a.2, b.2])) (inv_pos.2 hs).le) (weightAux _).2.le).trans (le_of_eq ?_)
  simp only [weightAux, Fintype.card_coe]
  field_simp

theorem barGoal (h : Head) (_hP : ConeLatticeDataStatement) (hM : ConeLatticeAuxiliaryStatement) : BarGoal := by
  intro A dg R Z
  have hm : ∀ j i, mass (PrimeConeIndexLattice A R j i) ≤ 1 := fun j i => (A.res i.1.1).mass.le
  have mD : ∀ j, mass (DependentFamilyLattice (PrimeConeIndexLattice A R) j) ≤ 1 := fun j => by
    rw [← mean_const (PrimeConeIndex R j) 1]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hm j i) (weightAux _).2.le
  obtain ⟨ND, _, ⟨UD⟩⟩ := RkLat.exists_ultra R.U (DependentFamilyLattice (PrimeConeIndexLattice A R)) 1 mD
  obtain ⟨N, _, ⟨U⟩⟩ := RkLat.exists_ultra R.U (PrimeConeLevelLattice A R) 1 fun j => by
    rw [AbcFoundations.mass, ← (dsV hM A R j).ht, LengthPreservingMonotoneMap.hv]; exact mD j
  have ti : ∀ {z : R.FamilyAtPrimes A}, Reg.Tight z ↔ IsTightFamily (L := PrimeConeIndexLattice A R) R.U z := by
    intro z; rw [Reg.Tight, most_eq]; rfl
  let D := um UD U (dsV hM A R)
  have Di : Iso D.fil := LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j x y => funext fun P =>
    (hM _ (A.res P.1) (R.σ j)).ds.choose_spec.1 _ _)
  have ext : ∀ {F F' : LengthPreservingMonotoneMap N N}, (∀ x, F.f (U.cls x) = F'.f (U.cls x)) → ∀ x, F.fil x = F'.fil x := fun {F F'} e x =>
    Fil.ext (funext fun a => (U.surj.forall (p := fun y => F.f y = F'.f y)).2 e (x.step a))
  have st : ∀ {N' : Type} [RkLat N'] (F : LengthPreservingMonotoneMap ND N') {z : FiltrationFamily (PrimeConeIndexLattice A R)}, IsTightFamily R.U z → ∀ a, (F.fil (pd UD z)).step a =
      ⨅ b ∈ Set.Iio a, F.f (UD.cls fun j => (td z j).step b) := fun F z hz a => by
    rw [LengthPreservingMonotoneMap.fil_step, tightLimit_step UD hm R.le hz, WF.map_biInf F.f.monotone F.hv (WF.cls_anti (T := R.tower) UD _)]
  have lawt : ∀ {z z' : FiltrationFamily (PrimeConeIndexLattice A R)}, IsTightFamily R.U z → (∀ i, (z' i).law = (z i).law) → IsTightFamily R.U z' := fun hz e ε hε =>
    (hz ε hε).imp fun a ha => ha.mono fun i hi => le_trans (le_of_eq <|
      (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [Fil.dist_clip_sq, Fil.dist_clip_sq, e])) hi
  refine ⟨{ Y := Fil N
            φ := constSys (fun _ => Classical.arbitrary _) (Z.g.cn Z.U) (isoOn_b _ (red_inf h Z U))
            act := fun g t => (um U U (actV A g t)).fil
            act_iso := fun g t _ => LengthPreservingMonotoneMap.iso (ultraproductMap_inf _ _ _ fun j x y => funext fun P => (hM _ _ _).inf _ _ _ _)
            act_one := fun g t e x => ?_
            act_mul := fun g g' t t' a b => ext (F' := (um U U (actV A g t)).comp (um U U (actV A g' t'))) fun x => ?_
            act_fam := fun g t u x _ x' _ e => Fil.ext (funext fun a => ?_)
            par := fun z => D.fil (pd UD z)
            par_red := fun z hz => Fil.ext (funext fun a => ?_)
            par_box := fun z z' a b => ⟨ti.2 ((ti.1 a).box (ti.1 b)),
              (congrArg D.fil (tightLimit_boxAdd UD hm R.le (ti.1 a) (ti.1 b))).trans (Di.2.2 _ _)⟩
            par_smul := fun c z a => ⟨ti.2 ((ti.1 a).smul c),
              (congrArg D.fil (tightLimit_smul UD hm R.le (ti.1 a) c)).trans (Di.2.1 _ _)⟩
            par_dist := fun z z' c a b t => (Di.1.dist_eq _ _).trans
              (tightLimit_dist UD hm R.le (ti.1 a) (ti.1 b) (most_eq R ▸ t))
            inner_partitionPoint_of_tight := fun z z' c a b t => (map_coneInner Di.1 (by simpa using Di.2.1 0 0) _ _).trans
              (tightLimit_inner UD hm R.le (ti.1 a) (ti.1 b) (most_eq R ▸ t))
            partition_rename := fun g z hz => Fil.ext (funext fun a => ?_)
            par_near := fun t z z' u hz hz' e => Fil.ext (funext fun a => ?_) }⟩
  · refine (ext (F' := ⟨OrderHom.id, fun _ => rfl, rfl⟩) (fun x => ?_) x).trans (Fil.ext rfl)
    rw [ultraproductMap_class]
    refine U.cls_congr (e.mono fun j e => funext fun P => ?_)
    change (mvV _ (g j P) (t j P)).f _ = _
    rw [e.1, e.2]
    exact (hM _ _ _).one _
  · change _ = (um U U _).f ((um U U _).f _)
    rw [ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
    exact U.cls_congr ((Eventually.and a b).mono fun j e => funext fun P => (hM _ _ _).mul _ _ _ _ (e.1 P) (e.2 P) _)
  · obtain ⟨s, hs⟩ := Z.U.surj (x.step a)
    obtain ⟨s', hs'⟩ := Z.U.surj (x'.step a)
    change (um U U _).f ((um Z.U U _).f (x.step a)) = (um Z.U U _).f (x'.step a)
    rw [← hs, ← hs', ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
    choose p hp using fun j => Finite.exists_max fun P : R.Pm j =>
      ValLat.d1 ((mvV A.toLeveledPartitionPartyModel (g j P) (intCastMatrix₂ ℚ (t j P))).f (s j)) (s' j)
    have e' := congrArg (fun y => Fil.step y a) (e p)
    change (um Z.U Z.U _).f (x.step a) = x'.step a at e'
    rw [← hs, ← hs', ultraproductMap_class] at e'
    have k := Z.U.tendsto_d1 (fun j => (mvV A.toLeveledPartitionPartyModel (g j (p j)) (intCastMatrix₂ ℚ (t j (p j)))).f (s j)) s'
    rw [e', ValLat.d1_self] at k
    refine cls_eq U fun ε hε => ?_
    filter_upwards [k.eventually_lt_const hε, u] with j b u
    refine valDist_le_of_forall_prime fun P => le_trans ?_ ((hp j P).trans b.le)
    rw [valDist_eq_inv_card_mul, valDist_eq_inv_card_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact (congrArg (ValLat.d1 · _) (red_mv P.1 (g j P) (u P) (s j))).trans_le
      (ValLat.d1_map_le (A.red P.1).monotone (A.reduction_length P.1) _ _)
  · have tz : IsTightFamily (L := PrimeConeIndexLattice A R) R.U fun i => A.reduceFiltration i.2.1 (z i.1 i.2.2) := fun ε hε => by
      obtain ⟨C, hC⟩ := hz
      obtain ⟨b, hb⟩ := WF.dist_truncation_le_of_partition A C hε
      refine ⟨b, eventually_most_of_eventually_forall (hC.mono fun j k i => le_trans (le_of_eq ?_) (hb _ (k i.2).1 (k i.2).2))⟩
      exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
        rw [Fil.dist_clip_sq, Fil.dist_clip_sq]
        exact congrArg (fun μ => ∫ a : ℝ, (max (|a| - (b : ℝ)) 0) ^ 2 ∂μ) (Fil.law_mapVal _ _ _ _))
    obtain ⟨ui, e⟩ := ultraproductMap_lim Z.U U (redV A R) (Z.partition_uniformIntegrable z hz)
    refine (congrArg (fun y => Fil.step y a) e).trans ((U.lim_step ui a).trans (Eq.trans ?_ (st D tz a).symm))
    refine iInf_congr fun b => iInf_congr fun _ => ?_
    rw [ultraproductMap_class]
    refine congrArg _ (funext fun j => funext fun P => funext fun _ => ?_)
    refine Eq.trans ?_ (directSumMap_apply hM j _ P).symm
    exact (congrArg (A.red P.1) (Z.ds_eq j fun s => (z j s).step b)).trans (Arith.red_tensorDirectSum P.1 fun s => (z j s).step b)
  · refine (st ((um U U (actV A g 1)).comp D) (ti.1 hz) a).trans (Eq.trans ?_
      (st D (lawt (ti.1 hz) fun i => FiniteLengthSystem.law_mapFiltration _ _ _) a).symm)
    refine iInf_congr fun b => iInf_congr fun _ => ?_
    change (um U U _).f ((um UD U _).f _) = _
    rw [ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
    refine congrArg _ (funext fun j => funext fun P => funext fun _ => ?_)
    change (((A.res P.1).act.hom (g j P)).app _ ((dsV hM A R j).f _ P ())).map (un 1) = (dsV hM A R j).f _ P ()
    rw [invertibleReplacement_eq_of_isUnit isUnit_one, PP.Sub.map_one, directSumMap_apply, directSumMap_apply, (hM _ _ _).ren]
    rfl
  · refine (st ((um U U (actV A 1 t)).comp D) (ti.1 hz) a).trans (Eq.trans ?_ (st D (ti.1 hz') a).symm)
    refine iInf_congr fun b => iInf_congr fun _ => ?_
    change (um U U _).f ((um UD U _).f _) = _
    rw [ultraproductMap_class, ultraproductMap_class, ultraproductMap_class]
    refine cls_eq U fun ε hε => ?_
    filter_upwards [e ε hε, u] with j k u
    refine valDist_le_of_forall_prime fun P => ?_
    rw [valDist_eq_inv_card_mul, inv_mul_le_iff₀' (Nat.cast_pos.2 card_pos)]
    change ValLat.d1 (L := (A.res P.1).M.Sub (R.σ j))
      ((((A.res P.1).act.hom 1).app _ ((dsV hM A R j).f _ P ())).map (un (t j P))) ((dsV hM A R j).f _ P ()) ≤ _
    rw [invertibleReplacement_eq_of_isUnit (u P), (A.res P.1).act.one, directSumMap_apply, directSumMap_apply]
    exact k P b

end Gr
end HeightLimitLattices
