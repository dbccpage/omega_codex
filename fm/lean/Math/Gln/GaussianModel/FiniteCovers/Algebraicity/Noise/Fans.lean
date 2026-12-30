import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.ReductionRules
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Reductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.Fan.Defs
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Index Model

variable {I : Index}

theorem Fibre.State.IsSelfPairedStateNoise.gap_le_sqDist {φ : Fibre I} {A : FinAb I} {Y Z : φ.State A} (h : Y.IsSelfPairedStateNoise) (k : Z.IsSelfPairedStateNoise) :
    2 * Y.gap Z ≤ ((Y.prod Z).flag.move fun i => gate (FinAb.Hom.id A i)).sqDist₂ (Y.prod Z).flag := by
  have le : (Y.prod Z).map ((FinAb.Hom.fst A A).prod ((FinAb.Hom.id A).coprod (.id A))) ⊓ Y.prod Z ≤ (Y ⊓ Z).prod Z := by
    simp only [State.le_iff, State.mem_inf, State.mem_map, State.mem_prod]
    rintro _ ⟨⟨x, m, rfl⟩, a, b⟩
    exact ⟨⟨a, by simpa using sub_mem b m.2⟩, b⟩
  have e := (h.prod k).pair_eq (((h.prod k).map ((FinAb.Hom.fst A A).prod ((FinAb.Hom.id A).coprod (.id A)))).le_one.trans_eq
    State.one_smul.symm)
  rw [State.one_smul, State.pair, State.flag_shear] at e
  have := State.dim_mono le
  rw [Flag.sqDist₂, Flag.pair_move, e, show (Y.prod Z).flag.pair _ = _ from (h.prod k).pair_self, State.gap_eq]
  simp only [State.dim_prod] at this ⊢
  linarith

structure Bits (w : I.K) where
  n : I → ℕ
  is : I.IsTameRepresentative (fun i => n i * Real.log 2 / I.U i) w

namespace Bits
variable {w τ θ L L' ξ : I.K} (b : Bits w)

theorem nonempty (h : 0 ≤ w) : Nonempty (Bits w) := by
  have two : 0 < I.real (Real.log 2) := real_pos.2 (by positivity)
  have := (K.is_floor_div (div_nonneg h two.le)).mul (I.is_const (Real.log 2))
  rw [div_mul_cancel₀ _ two.ne'] at this
  exact ⟨_, this.congr (.of_forall fun _ => div_mul_eq_mul_div ..)⟩

include b in
theorem nonneg : 0 ≤ w := I.is_zero.le b.is (.of_forall fun i => by have := I.U_pos i; positivity)

theorem exists_le (h : 0 ≤ τ) (le : τ ≤ w) : ∃ c : Bits τ, ∀ i, c.n i ≤ b.n i := by
  obtain ⟨c⟩ := nonempty h
  refine ⟨⟨fun i => min (c.n i) (b.n i), (min_eq_left le ▸ c.is.min b.is :).congr (.of_forall fun i => ?_)⟩, fun _ => min_le_right ..⟩
  rw [Nat.cast_min, min_mul_of_nonneg _ _ (by positivity), min_div_div_right (I.U_pos i).le]

theorem tame_le (pos : 0 < w) {f : I → ℝ} (h : I.Tame f) : ∀ᶠ i in I.𝒰, f i ≤ b.n i :=
  ((is_zero_iff.2 (h.mul (I.tame_const (Real.log 2))).div_U).eventually_lt b.is pos).mono fun i h =>
    le_of_mul_le_mul_right ((div_le_div_iff_of_pos_right (I.U_pos i)).1 h.le) (by positivity)

theorem exists_log (pos : 0 < w) : ∃ ν, I.IsTameRepresentative (fun i => Real.log (b.n i)) ν ∧ 0 ≤ ν ∧ ν < 2 * I.logU := by
  have two : 0 < I.real (Real.log 2) := real_pos.2 (by positivity)
  have s := I.isTameRepresentative_logU.add ((b.is.div (I.is_const _) two.ne').log (div_pos pos two))
  replace s := s.congr (g := fun i => Real.log (b.n i)) <| (b.tame_le pos (I.tame_const 1)).mono fun i h => by
    have := I.U_pos i
    rw [← Real.log_mul this.ne' (by positivity)]
    field_simp
  refine ⟨_, s, I.is_zero.le s (.of_forall fun _ => by positivity), ?_⟩
  have := K.mul_log_le_logU (w / I.real (Real.log 2)) 2
  push_cast at this
  linarith [le_abs_self (w / I.real (Real.log 2)).log, I.large_logU.pos]

abbrev carrier : FinAb I := ⟨⟨fun i => ZMod (2 ^ b.n i), by simpa using b.is.tame⟩⟩

def π : (int I).To b.carrier := fun _ => Int.castAddHom _

theorem separates : (int I).Separates b.π w := by
  have s : I.IsTameRepresentative (fun i => Real.log (2 ^ b.n i : ℤ) / I.U i) w := by simpa using b.is
  have e := Z.out_mk (N := fun i => 2 ^ b.n i) s.tame
  refine ⟨.mk fun i => 2 ^ b.n i, Z.ne_zero_iff.2 (e.mono fun i e => by simp [e]),
    (s.unique (Z.is_size _) (e.mono fun _ e => by rw [e])).le, e.mono fun i e a h => ?_⟩
  rw [e]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd a _).1 h

variable (φ : Fibre I)

def ray (N : I → ℤ) (τ : I.K) : φ.State b.carrier := φ.ray (A := b.carrier) (fun i => (N i : ZMod (2 ^ b.n i))) τ

theorem dim_ray_one (h : 0 ≤ τ) (le : τ ≤ w) : (b.ray φ 1 τ).dim = τ :=
  (dim_ray h (by simpa using b.is)).trans (min_eq_left le)

theorem is_box (c : Bits τ) (le : ∀ i, c.n i ≤ b.n i) : (b.ray φ 1 τ).RepresentsState fun i => Fan.box (φ.S i) (b.n i) (c.n i) := by
  have dv (i) (_ : Unit) : 2 ^ c.n i ∣ 2 ^ b.n i := pow_dvd_pow 2 (le i)
  have h := isCells_boxCells (A := b.carrier) (J := fun _ => Unit) (I.tame_const _) (fun _ => (AddEquiv.funUnique Unit _).symm) dv
  have : φ.cells h = b.ray φ 1 τ := by
    refine State.eq_of_dim_le ((spans_cells h).le (spans_mults c.is).receives (.of_forall fun i x m => ?_))
      (dim_ray_le.trans ((max_eq_left c.nonneg).trans (c.is.unique (is_dim_cells h) (.of_forall fun i => ?_))).le)
    · obtain ⟨n, lt, e⟩ := (mem_cellDiffs_boxCells _ (dv i)).1 m
      refine ⟨n (), ?_, by simpa using congrFun e ()⟩
      rw [Real.exp_nat_mul, Real.exp_log two_pos]
      exact_mod_cast (lt ()).le
    · rw [card_boxCells _ (dv i)]
      simp
  refine this ▸ (is_cells h).congr (.of_forall fun i => congrArg (fun q => (((φ.S i).read q) + _ : GaussianFoundations.Flag _)) (Setoid.ext fun x y => ?_))
  exact ⟨fun e => congrFun e (), fun e => funext fun _ => e⟩

theorem is_turn {Y : φ.State b.carrier} {y} (h : Y.RepresentsState y) (u : ∀ i, (ZMod (2 ^ b.n i))ˣ) :
    (Y.map (B := b.carrier) fun i => .mulLeft (u i).1).RepresentsState fun i => Fan.turn (φ.S i) (u i) (y i) :=
  (congrArg (Flag.RepresentsFlag · _) (Y.flag_map (B := b.carrier) fun i => DistribMulAction.toAddEquiv _ (u i))).mpr (h.move _)

variable {X : Primes} (W : Ground X.G)

theorem embeds : ((W.gen I).β w).Embeds b.π := (Noise.faithful le_rfl b.separates).embeds box_zero.ge

theorem state_β : ((W.gen I).β w).state b.π = 1 := by
  refine State.eq_of_dim_le (Noise.isSelfPairedNoise_state ..).le_one ?_
  rw [Noise.state_β, State.dim_one]
  exact ((Space.is_size _).unique b.is (by simp)).trans_le (b.dim_ray_one _ b.nonneg le_rfl).ge

theorem gap_eq {Y : (W.gen I).Noise (int I)} {N : I.Z} (le : Y ≤ (W.gen I).β w) (ne : N ≠ 0) (pos : 0 ≤ τ) (h : τ + N.size ≤ w) (p ξ) :
    (W.marking₂ p none ξ).gap (N • (W.loc I).β τ) Y.hat =
      τ - (∑ γ, (Y.state b.π).term (p, γ) ξ (b.ray _ N.out τ)) / Fintype.card X.G := by
  have f := (b.embeds W).faithful_hat.mono (sup_le (Noise.hat_mono le) ((smul_β_le h).trans ((W.hatHom I).free_β w).ge))
  rw [Rank.gap_eq, Rank.dim_smul _ _ ne, Rank.dim_β _ pos, inf_comm]
  refine congrArg (fun x => τ - x / _) (Finset.sum_congr rfl fun γ _ => ?_)
  rw [(f.mono inf_le_sup).dim_eq, f.under_inf, ((b.embeds W).mono le).under_hat, Noise.smul_def, Noise.under_map, Noise.under_β]
  refine .trans ?_ (State.dim_hat_inf ⟨p, γ, ξ⟩ (Noise.isSelfPairedNoise_state ..).le_one (State.isMark_ray _ τ))
  simp [State.hat_ray, π, ray]

def marks (c : Bits τ) (le : ∀ i, c.n i ≤ b.n i) (s : PrimeSet I) (θ : I.K) : Marks W b.carrier :=
  let Δ (i) (v : ℕ × X.G) : ℝ := if v.1 ∈ s.set i then ((s.set i).card : ℝ)⁻¹ else 0
  let u (i q) := Fan.oddUnit (b.n i) q ^ ⌊θ.out i * I.U i⌋₊
  { flag i v := ((Δ i v : ℝ) • Fan.turn W.toSystem (u i v.1) (Fan.box W.toSystem (b.n i) (c.n i)))
    weight := ⟨Δ, fun _ _ => by positivity, fun i => ⟨⟨s.set i, fun _ h => ite_eq_right h⟩, fun _ _ _ _ => rfl⟩,
      (I.tame_const 1).mono <| .of_forall fun i => by
        rw [Av.mass_eq_sum (A := s.set i) fun _ h => ite_eq_right h]
        simp +contextual [(s.nonempty i).ne_empty]⟩
    isMarking i := ⟨⟨s.set i, fun _ h => dil_nonpos (ite_eq_right h).le _⟩, fun _ _ _ _ => rfl⟩
    neutral := .of_forall fun i v => Av.neutral_dil (by positivity) <| W.neutral_move _ <|
      let ⟨_, c, h, e⟩ := Fan.box_eq_chart W.toSystem (le i); e ▸ W.neutral_chart c h
    state v := ⟨_, _, (isSelfPairedNoise_ray.map _).le_one, b.is_turn _ (b.is_box (W.generic I) c le) fun i => u i (v i).1, .of_forall fun _ => rfl⟩ }

theorem loc_marks (c : Bits τ) (le) (large : L.Large) (Y : (W.generic I).State b.carrier) :
    (b.marks W c le (.window L) θ).loc (fun i => ξ.out i + Real.log ((PrimeSet.window L).set i).card) Y =
      (PrimeSet.window L).family.mean fun p => (∑ γ, Y.term (p, γ) ξ (b.ray _ (p.pow θ).out τ)) / Fintype.card X.G := by
  have h := (PrimeSet.window L).is_terms (m := fun p _ => b.ray _ (p.pow θ).out τ) (c := fun i v =>
      Fan.turn W.toSystem (Fan.oddUnit (b.n i) v.1 ^ ⌊θ.out i * I.U i⌋₊) (Fan.box W.toSystem (b.n i) (c.n i)))
    Y.flag.is_out (ξ.is_out.add (PrimeSet.window L).is_logCard) fun p m _ => by
    have h := b.is_turn _ (b.is_box (W.generic I) c le) fun i => Fan.oddUnit (b.n i) (p.out i) ^ ⌊θ.out i * I.U i⌋₊
    have odd : p.Has Odd := PrimeSet.has_of_mem large m ((eventually_ne_atTop 2).mono fun _ h k => k.odd_of_ne_two h)
    rwa [ray, map_ray, ray_congr (A := b.carrier) (α' := fun i => ((p.pow θ).out i : ZMod (2 ^ b.n i)))
      (((p.out_pow θ).and odd).mono fun i h => by simp [h.1, Fan.val_oddUnit h.2])] at h
  rw [add_sub_cancel_right] at h
  refine (Marks.is_loc _ _ Y.flag.is_out).unique h (.of_forall fun i => congrArg (· / _) ?_)
  rw [Av.loc, Av.mass_eq_sum (A := (PrimeSet.window L).set i) fun v h => by simp [marks, h, dil_nonpos le_rfl, Av.J_zero]]
  refine Finset.sum_congr rfl fun p m => ?_
  simp only [marks, m, ite_true]
  rw [GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity)]
  rfl

structure Fan (θ ξ L τ : I.K) (c : Bits τ) (z : (W.generic I).State b.carrier) (F : (W.gen I).Noise (int I)) : Prop where
  isFan : ∀ᶠ i in I.𝒰, Fan.IsFan W.toMarked (b.n i) (c.n i) ⌊θ.out i * I.U i⌋₊ (L.out i) (Real.exp (ξ.out i))
  is : z.RepresentsState fun i => Fan.fan W.toMarked (b.n i) (c.n i) ⌊θ.out i * I.U i⌋₊ (L.out i) (Real.exp (ξ.out i))
  le : F ≤ (W.gen I).β w
  near : z.flag.sqDist₂ (F.state b.π).flag ≤ 8 * θ * I.logU ^ 3
  dim : |(W.generic I).rank.dim F - τ| ≤ 16 * θ * I.logU ^ 3
  ht : F.FreeCarrierHeightLE (ξ + L + 10 * I.logU) 0
  gap : (PrimeSet.window L).family.mean (fun p => (W.marking₂ p none ξ).gap (p.pow θ • (W.loc I).β τ) F.hat) ≤ 16 * θ * I.logU ^ 3

variable {W}

theorem exists_fan (fans : Fan.HasFans W.toMarked) (θ0 : 0 < θ) (long : 8 * I.logU ^ 3 + 1 ≤ L) (wide : 2 * θ * L ≤ w) (ξ) :
    ∃ c z F, b.Fan W θ ξ L (w - θ * (L + 1 / 2)) c z F := by
  have f1 := I.large_logU.one_le
  have large : L.Large := I.large_logU.mono (by linarith [le_self_pow₀ f1 three_ne_zero])
  have L1 := large.one_le
  have w0 : 0 < w := lt_of_lt_of_le (by positivity) wide
  have τ0 : 0 ≤ w - θ * (L + 1 / 2) := by nlinarith
  have fits (p) (m : p ∈ (PrimeSet.window L).family) : w - θ * (L + 1 / 2) + (p.pow θ).size ≤ w := by
    rw [p.size_pow θ0.le]
    nlinarith [PrimeSet.log_le large ((PrimeSet.mem_family _).1 m)]
  obtain ⟨c, le⟩ := b.exists_le τ0 (sub_le_self _ (by positivity))
  generalize w - θ * (L + 1 / 2) = τ at *
  obtain ⟨ν, hν, ν0, ν2⟩ := b.exists_log w0
  have isFan : ∀ᶠ i in I.𝒰, Fan.IsFan W.toMarked (b.n i) (c.n i) ⌊θ.out i * I.U i⌋₊ (L.out i) (Real.exp (ξ.out i)) := by
    obtain ⟨n, h⟩ := eventually_atTop.1 fans
    filter_upwards [b.tame_le w0 (I.tame_const n), b.tame_le w0 L.is_out.tame, (K.is_floor_div θ0.le).eventually_pos θ0,
      (hν.pow 3).eventually_lt L.is_out (by linarith [pow_le_pow_left₀ ν0 ν2.le 3])] with i n0 a k d
    exact h _ (mod_cast n0) _ _ _ _ (le i) (Nat.pos_of_ne_zero fun e => by simp [e] at k) d.le a (Real.exp_pos _)
  let C := b.marks W c le (.window L) θ
  let x (i) := ξ.out i + Real.log ((PrimeSet.window L).set i).card
  have is : (C.av x).RepresentsState fun i => Fan.fan W.toMarked (b.n i) (c.n i) ⌊θ.out i * I.U i⌋₊ (L.out i) (Real.exp (ξ.out i)) := by
    refine (C.av_is_translateAverage x).congr ((PrimeSet.window_set large).mono fun i e => ?_)
    have pos : (0 : ℝ) < ((PrimeSet.window L).set i).card := by simpa using (PrimeSet.window L).nonempty i
    rw [Av.translateAverage, Fan.fan, Real.exp_add, Real.exp_log pos, ← e]
    refine congrArg (fun C => ((_ : ℝ) • Av.av C)) (funext fun v => ?_)
    simp only [Av.turn, C, marks, Fan.marking, ← e]
    split_ifs
    · rw [GaussianFoundations.Flag.smul_smul _ (by positivity) (by positivity), mul_inv_cancel_right₀ pos.ne']
    · simp [dil_nonpos le_rfl]
  have loc {Y} (h : Y ≤ (W.gen I).β w) : C.loc x (Y.state b.π) =
      τ - (PrimeSet.window L).family.mean fun p => (W.marking₂ p none ξ).gap (p.pow θ • (W.loc I).β τ) Y.hat := by
    rw [Family.mean_congr _ fun p m => b.gap_eq W h (p.pow_ne_zero θ) τ0 (fits p m) p ξ, Family.mean_sub _ (hg := ?_),
      Family.mean_const, sub_sub_cancel, b.loc_marks W c le large]
    have : Internal fun p : I.P => b.ray (W.generic I) (p.pow θ).out τ := internal_ray (A := b.carrier)
      (Indexed.map (f := fun p : I.P => (p.pow θ).out) ⟨(internal_id.primePow (exact_const θ)).plot⟩ fun _ => Int.cast) (internal_const _)
    fun_prop
  have dim : (C.av x).dim ≤ τ := by
    refine (((one_mul _).symm.trans (C.one_loc (ξ := x) 1).symm).trans (b.state_β W ▸ loc le_rfl :)).trans_le (sub_le_self _ ?_)
    exact Family.mean_nonneg _ fun _ _ => Rank.gap_nonneg ..
  have size : τ - (C.av x).pair (C.av x) ≤ 8 * θ * I.logU ^ 3 := by
    refine ((c.is.sub is.size).le ((K.is_floor_div θ0.le).mul (hν.pow 3)) (isFan.mono fun i h => ?_)).trans ?_
    · rw [← sub_div, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h.size (I.U_pos i).le
    · linear_combination θ * pow_le_pow_left₀ ν0 ν2.le 3
  obtain ⟨N, piece, -⟩ := C.exists_piece_is x (K.is_out _) le_rfl (K.is_out (1 / 2)) (by norm_num)
  obtain ⟨F, sub, rfl⟩ := Noise.exists_state piece.isSelfPairedNoise (piece.isSelfPairedNoise.le_one.trans (b.state_β W).ge)
  have one : C.av x ≤ 1 := C.av_le_total_smul_one.trans <| (State.smul_le_smul (C.weight.is_total.le I.is_one (.of_forall fun i => by
    rw [Av.mass_eq_sum (f := C.weight.val i) (A := (PrimeSet.window L).set i) fun _ h => ite_eq_right h]
    simp +contextual [C, marks, ((PrimeSet.window L).nonempty i).ne_empty])) le_rfl).trans_eq State.one_smul
  have near := piece.isLayer.sqDist_le_dim_sub_pair one
  have expand : (C.av x).flag.sqDist₂ (F.state b.π).flag = (C.av x).pair (C.av x) + (F.state b.π).dim - 2 * (C.av x).pair (F.state b.π) :=
    congrArg (_ + · - _) piece.isSelfPairedNoise.pair_self
  have p := (State.pair_mono (le_refl (C.av x)) piece.isSelfPairedNoise.le_one).trans_eq State.pair_one
  have q := (State.pair_mono one (le_refl (F.state b.π))).trans_eq State.one_pair
  refine ⟨c, _, F, isFan, is, sub, by linarith, ?_, ?_, by linarith [loc sub, piece.ht.nonneg, piece.isLayer.pair_eq]⟩
  · rw [← ((b.embeds W).mono sub).faithful.dim_state, abs_le]
    constructor <;> linarith
  · obtain ⟨H, H0, h⟩ : ∃ H > 0, (F.state b.π).StateTrueHeightLE x H := ⟨_, lt_max_of_lt_right one_pos, piece.ht.mono (le_max_left ..)⟩
    refine ((b.embeds W).mono sub).ht_iff.2 (State.ht_closed fun H' pos => ?_)
    have a := K.mul_log_le_logU (H / H') 1
    refine ((State.ht_unit (ξ := x) (ξ' := fun i => x i + (H / H').log.out i) (div_pos H0 pos) (by simpa using K.is_out _)).2
      (by rwa [div_mul_cancel₀ _ pos.ne'])).mono_scale ((((ξ.is_out.add (PrimeSet.window L).is_logCard).add (K.is_out _)).eventually_lt
      (K.is_out _) ?_).mono fun _ => le_of_lt)
    push_cast at a
    linarith [le_abs_self (H / H').log, PrimeSet.logCard_le large, K.log_nonneg L1]

end Bits

theorem Ground.hasFans {X : Primes} {W : Ground X.G} (fans : Fan.HasFans W.toMarked) (I : Index) {C : ℕ} (big : 40 ≤ C) :
    (W.pretheory I).HasFans C := by
  intro θ L w ξ θ0 long wide
  have f1 := I.large_logU.one_le
  have f4 := I.large_logU.mul_pow_le 200 (m := 5) (show 5 < C by omega)
  have f2 := pow_le_pow_right₀ f1 (show 3 ≤ 5 by norm_num)
  have f := le_self_pow₀ f1 three_ne_zero
  push_cast at f4
  have w0 : 0 < w := lt_of_lt_of_le (mul_pos (by positivity) (by linarith)) wide
  obtain ⟨b⟩ := Bits.nonempty w0.le
  obtain ⟨c, z, F, h⟩ := b.exists_fan (L := L - 10 * I.logU) fans θ0 (by linarith) (by nlinarith) ξ
  refine ⟨F, h.le, by simpa [add_assoc] using h.ht, ?_, fun L' le wide => ?_⟩
  · have := abs_le.1 h.dim
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨c', z', F', h'⟩ := b.exists_fan (L := L') fans θ0 (by linarith) wide ξ
  obtain ⟨ν, hν, ν0, ν2⟩ := b.exists_log w0
  have k := K.is_floor_div θ0.le
  have sway := (((h'.is.oplus h.is).move fun i => gate (FinAb.Hom.id b.carrier i)).representsFlag_sqDist (h'.is.oplus h.is)).le (k.mul (hν.pow 5)) <| by
    filter_upwards [h.isFan, ((L - 10 * I.logU).is_out.add ((I.is_ofNat 5).mul hν)).eventually_lt L'.is_out (by linarith),
      b.tame_le w0 L'.is_out.tame,
      (c'.is.add (k.mul L'.is_out)).eventually_lt (c.is.add (k.mul ((L - 10 * I.logU).is_out.add I.is_one))) (by linarith)] with i h p q r
    simp only [div_mul_eq_mul_div, ← add_div, div_lt_div_iff_of_pos_right (I.U_pos i)] at r
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (h.nearlyContainsAverage _ _ p.le q r.le) (I.U_pos i).le
  have gap : (W.generic I).rank.gap F' F ≤ 112 * θ * I.logU ^ 5 := by
    rw [Rank.gap, ← ((b.embeds W).mono (sup_le h'.le h.le)).faithful.dim_state, ← ((b.embeds W).mono h.le).faithful.dim_state,
      Noise.state_sup, ← State.gap]
    have p := ((F'.isSelfPairedNoise_state b.π).gap_le_sqDist (F.isSelfPairedNoise_state b.π)).trans
      (Flag.sqDist_le_two_mul_add _ ((z'.flag.oplus z.flag).move fun i => gate (FinAb.Hom.id b.carrier i)) _)
    have q := Flag.sqDist_le_two_mul_add ((z'.flag.oplus z.flag).move fun i => gate (FinAb.Hom.id b.carrier i)) (z'.flag.oplus z.flag)
      ((F'.state b.π).prod (F.state b.π)).flag
    simp only [State.flag_prod, Flag.sqDist_move, Flag.sqDist_oplus, Flag.sqDist_comm (Noise.state _ _).flag] at p q
    linear_combination p / 2 + q + 2 * sway + 3 * h.near + 3 * h'.near + 2 * θ * pow_le_pow_left₀ ν0 ν2.le 5 + 48 * θ * f2
  have large : L'.Large := I.large_logU.mono (by linarith)
  have int {τ : I.P → I.K} (_ : Internal τ) (F : (W.gen I).Noise (int I)) :
      Internal fun p => (W.marking₂ p none ξ).gap (p.pow θ • (W.loc I).β (τ p)) F.hat := by
    unfold Rank.gap
    fun_prop
  refine (Family.mean_mono _ (g := fun p => (W.marking₂ p none ξ).gap (p.pow θ • (W.loc I).β (w - θ * (L' + 1 / 2))) F'.hat +
    (θ + 112 * θ * I.logU ^ 5)) (fun p m => ?_) (int (by fun_prop) F) ((int (by fun_prop) F').add (by fun_prop))).trans ?_
  · have a := PrimeSet.le_log large ((PrimeSet.mem_family _).1 m)
    have τ0 : 0 ≤ w - θ * (L' + 1 / 2) := by nlinarith
    have d := ((W.marking₂ p none ξ).gap_smul_le ((W.loc I).β (w - θ * p.log)) ((W.loc I).β (w - θ * (L' + 1 / 2))) (p.pow θ)).trans
      (Rank.gap_mono _ (β_mono (w' := w - θ * (L' + 1 / 2) + θ) (by nlinarith)) le_rfl)
    rw [Rank.gap_of_ge _ (β_mono (le_add_of_nonneg_right θ0.le)), Rank.dim_β _ τ0, Rank.dim_β _ (by linarith)] at d
    refine (Rank.gap_triangle _ _ _ _).trans ((add_le_add d ((Rank.gap_triangle _ _ F'.hat _).trans
      (add_le_add le_rfl (((W.reductions I).gap_hat_le ..).trans gap)))).trans (by linarith))
  · rw [Family.mean_add _ (int (by fun_prop) F'), Family.mean_const]
    nlinarith [h'.gap]

end FiniteCoverTheory.DivisibilityMarkings
