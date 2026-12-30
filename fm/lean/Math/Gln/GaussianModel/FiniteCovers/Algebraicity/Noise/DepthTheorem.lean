import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.DepthComparison
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.TwistsTranslates
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.FreeReductionsHeights
open scoped FiniteCoverTheory.Flags

noncomputable section
set_option backward.isDefEq.respectTransparency false
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre Heights Index

variable {I : Index} {G : Type} {W : Ground G} {A B : FinAb I} {Ω : Space I}

def HasConductor (S : I → Finset ℕ) (p : I.P) (c : I.K) : Prop := ∃ k : I → ℝ, I.IsTameRepresentative (fun i => Real.log (k i)) c ∧
  ∀ᶠ i in I.𝒰, Real.log (I.U i) ≤ k i ∧ Real.log (p.out i) ≤ k i ∧ ∑ q ∈ S i, Real.log q ≤ 10 * k i

theorem Fibre.exists_source (φ : Fibre I) (α : ∀ i, A i) {τ : I.K} (h : 0 ≤ τ) : ∃ (B : FinAb I) (N : φ.State B) (n : φ.Seq B)
    (f : B.Hom A), N.IsSelfPairedStateNoise ∧ N.RepresentsState n ∧ (∀ i, IsChartFlag (φ.S i) (n i)) ∧ N.dim = τ ∧ N.map f = φ.ray α τ := by
  have t : I.IsTameRepresentative (fun i => τ.out i * I.U i / I.U i) τ := τ.is_out.congr (.of_forall fun i => (mul_div_cancel_right₀ _ (I.U_pos i).ne').symm)
  let d (i) := ⌊Real.exp (τ.out i * I.U i)⌋₊ + 1
  have hd : I.IsTameRepresentative (fun i => Real.log (d i) / I.U i) τ := t.of_near (I.tame_const 1).div_U <| (K.out_nonneg h).mono fun i p => by
    have k := log_floor_exp (τ.out i * I.U i)
    rw [max_eq_left (mul_nonneg p (I.U_pos i).le)] at k
    rw [← sub_div, abs_div, abs_of_pos (I.U_pos i), abs_of_nonneg (sub_nonneg.2 k.1)]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.2 k.2) (I.U_pos i).le
  have _ (i : I) : NeZero (Nat.card (A i) * d i) := ⟨mul_ne_zero Nat.card_pos.ne' (Nat.succ_ne_zero _)⟩
  let B : FinAb I := ⟨⟨fun i => Unit → ZMod (Nat.card (A i) * d i), (A.tame.add hd.tame).mono <| .of_forall fun i => by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_unique (α := Unit), pow_one, Nat.cast_mul,
      Real.log_mul (mod_cast Nat.card_pos.ne') (by positivity), add_div]⟩⟩
  have dv (i) (_ : Unit) : d i ∣ Nat.card (A i) * d i := dvd_mul_left ..
  have c := isCells_boxCells (A := B) (J := fun _ => Unit) (I.tame_const _) (fun _ => .refl _) dv
  have kills (i) : zmultiplesHom _ (α i) (Nat.card (A i) * d i : ℕ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul, mul_nsmul, card_nsmul_eq_zero', nsmul_zero]
  let f : B.Hom A := fun i => (ZMod.lift _ ⟨_, kills i⟩).comp (Pi.evalAddMonoidHom _ ())
  refine ⟨B, φ.cells c, _, f, isSelfPairedNoise_cells c, is_cells c, fun i => (isChartFlag_chart _ (c.reading i).isChart _).isChartFlag_add_whole _,
    (is_dim_cells c).unique hd (.of_forall fun i => ?_), ((spans_cells c).map f).unique ((spans_mults t).congr (.of_forall fun i => ?_))⟩
  · rw [card_boxCells _ (dv i), Fintype.prod_unique]
  · have e (n : ℤ) : |n| < d i ↔ |n| ≤ Real.exp (τ.out i * I.U i) := by
      rw [← Int.natCast_natAbs, Nat.cast_lt, Nat.lt_succ_iff, Nat.le_floor_iff (Real.exp_nonneg _), Int.cast_natCast]
    have app (n : Unit → ℤ) : f i (fun j => n j) = n () • α i := ZMod.lift_coe _ ⟨_, kills i⟩ (n ())
    ext x
    simp only [Set.mem_image, mem_cellDiffs_boxCells _ (dv i), e]
    constructor
    · rintro ⟨n, le, rfl⟩
      exact ⟨fun _ => n, ⟨fun _ => n, fun _ => le, rfl⟩, app _⟩
    · rintro ⟨_, ⟨n, le, rfl⟩, rfl⟩
      exact ⟨n (), le _, app n⟩

variable [Group G] [Finite G] (L : Laws W)

section
variable {X : Type} [Finite X] [Nonempty X] {y : W.Flag X} {C : ℕ × G → W.Flag X} {s : ℝ} (q : ℕ) (σ : G)

private theorem translateAverage_only (n : Neutral y) (h : 0 < s) : translateAverage (only G q y) s σ = y := by
  have : turn (only G q y) s σ = fun v => ((only G q s v : ℝ) • y) := funext fun v => by
    simp only [turn, only]
    split_ifs <;> simp [dil_nonpos le_rfl]
  rw [translateAverage, this, av_smul_of_neutral (isMarking_only q s) (fun _ => ite_nonneg h.le le_rfl) n, mass_only, GaussianFoundations.Flag.smul_smul _ (inv_pos.2 h).le h.le,
    inv_mul_cancel₀ h.ne', GaussianFoundations.Flag.one_smul]

private theorem translateAverage_whole (m : IsMarking W.Split C) (k : ∀ v, IsChartFlag W.toSystem (C v)) (h : 0 < s) (b : ℝ) :
    translateAverage (fun v => (C v + only G q (W.whole X b) v)) s σ = (translateAverage C s σ + W.whole X b) := by
  have : turn (fun v => (C v + only G q (W.whole X b) v)) s σ = fun v => (turn C s σ v + W.whole X (only G q (s * b) v)) :=
    funext fun v => by
      simp only [turn, only]
      split_ifs <;> simp [flag_smul_add, W.dil_whole _ h.le]
  rw [translateAverage, this, W.average_add_whole (m.turn s σ) (isMarking_only _ _) fun _ => (k _).dil _, mass_only, flag_smul_add, W.dil_whole _ (inv_pos.2 h).le,
    inv_mul_cancel_left₀ h.ne', translateAverage]

end

def Ground.Fixes (W : Ground G) (p : I.P) (σ : G) : Prop := p.Has W.Split → σ = 1

namespace Laws

abbrev spot (p : I.P) (γ : G) : Fibre I := L.place fun i => (p.out i, γ)

abbrev toSpot (p : I.P) (γ : G) (i : I) : ((W.generic I).S i).Hom ((L.spot p γ).S i) := L.reduce (fun i => (p.out i, γ)) i

def depthConst : ℕ := ⌈L.depth.choose⌉₊

theorem term_move_le {D : ∀ i, ℕ × G → W.Flag (Ω i)} {S p γ y} {Z : (I → ℝ) → G → (W.generic I).Flag Ω} {e : ∀ i, Ω i ≃ Ω i}
    {m : (W.generic I).Flag Ω} {c g ε : I.K} (tame : IsTame Ω D)
    (hD : ∀ᶠ i in I.𝒰, MarkedAt W.Split L.Good (S i) (D i) ∧ ∀ v, IsChartFlag W.toSystem (D i v))
    (hp : ∀ᶠ i in I.𝒰, L.Good (p.out i) ∧ p.out i ∉ S i) (hc : HasConductor S p c)
    (hZ : ∀ ξ σ, (Z ξ σ).RepresentsFlag fun i => translateAverage (D i) (Real.exp (ξ i)) σ) (hm : m.RepresentsFlag y) (hy : ∀ i, IsChartFlag W.toSystem (y i))
    (pos : 0 < m.pair m) (fix : ∀ ξ σ, W.Fixes p σ → ((Z ξ σ).red (L.toSpot p γ)).move e = (Z ξ σ).red (L.toSpot p γ))
    (g0 : 0 < g) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (ξ : I.K) (σ : G) :
    ((Z ξ.out σ).move e).term (p, γ * σ) (ξ + (ε ^ 2 * g * p.log).log - c) m -
      (Z ξ.out σ).term (p, γ * σ) (ξ + (ε ^ 2 * g * p.log).log - c) m ≤
      L.depthConst * (225 * ε * g * m.pair m + ε ^ 3 / g * (Z ξ.out σ).sqDist₂ ((Z ξ.out σ).move e)) := by
  classical
  obtain ⟨k, hk, cond⟩ := hc
  obtain ⟨η, tη, η0, small⟩ := tiny_uniform (J := fun _ : I => ℝ × G) (e := fun i x => if W.Split (p.out i) → x.2 = 1 then
      dist ((L.red (p.out i, γ)).flag (translateAverage (D i) (Real.exp x.1) x.2))
        ((L.red (p.out i, γ)).flag (W.move (e i) (translateAverage (D i) (Real.exp x.1) x.2))) ^ 2 / I.U i else 0) fun x => by
    obtain ⟨σ, hσ⟩ : ∃ σ, ∀ᶠ i in I.𝒰, (x i).2 = σ := Ultrafilter.eventually_exists_iff.1 (.of_forall fun _ => ⟨_, rfl⟩)
    by_cases h : W.Fixes p σ
    · have s := hZ (fun i => (x i).1) σ
      refine (((s.red (L.toSpot p γ)).eq_iff ((s.move e).red (L.toSpot p γ))).1 (by rw [Flag.red_move, fix _ _ h])).mono (hσ.mono ?_)
      rintro i rfl
      split_ifs
      exacts [le_rfl, abs_zero.trans_le (abs_nonneg _)]
    · rw [Ground.Fixes, Classical.not_imp] at h
      exact I.tiny_zero.mono ((hσ.and h.1).mono fun i k => by simp [k.1, k.2, h.2])
  have x0 : 0 < ε ^ 2 * g * p.log := by have := p.log_pos; positivity
  have hx := ((ε.is_out.pow 2).mul g.is_out).mul p.is_log
  have k1 : ∀ᶠ i in I.𝒰, 1 ≤ k i := (cond.and ((Real.tendsto_log_atTop.comp I.tendsto).eventually_ge_atTop 1)).mono fun _ h => h.2.trans h.1.1
  let Δ (i) := ε.out i ^ 2 * g.out i * Real.log (p.out i) / k i
  have Δ0 : ∀ᶠ i in I.𝒰, 0 < Δ i := (k1.and (hx.eventually_pos x0)).mono fun _ h => div_pos h.2 (by linarith)
  have hδ : I.IsTameRepresentative (fun i => Real.log (Real.exp (ξ.out i) * Δ i)) (ξ + (ε ^ 2 * g * p.log).log - c) :=
    ((ξ.is_out.add (hx.log x0)).sub hk).congr <| by
      filter_upwards [k1, hx.eventually_pos x0, Δ0] with i a b d
      rw [Real.log_mul (Real.exp_ne_zero _) d.ne', Real.log_exp, Real.log_div b.ne' (by linarith), add_sub_assoc]
  have term {Y : (W.generic I).Flag Ω} {z} (h : Y.RepresentsFlag z) := h.term hm (p, γ * σ) (Δ0.mono fun _ => mul_pos (Real.exp_pos _)) hδ
  have tame : I.Tame fun i => 2 + (mass fun v => ‖D i v‖) / √(I.U i) * (ε.out i ^ 2 * g.out i * Real.log (p.out i) * √(‖(y i : GaussianFoundations.Flag _)‖ ^ 2 / I.U i))⁻¹ :=
    (I.tame_const 2).add ((tame_root.1 tame.size).mul ((hx.mul hm.size.sqrt).inv (mul_pos x0 (K.sqrt_pos pos)).ne').tame)
  refine ((term ((hZ _ _).move e)).sub (term (hZ _ _))).le_of_near ((I.is_natCast _).mul (((((I.is_ofNat 225).mul ε.is_out).mul g.is_out).mul
    hm.size).add (((ε.is_out.pow 3).div g.is_out g0.ne').mul ((hZ _ _).representsFlag_sqDist ((hZ _ _).move e)))))
    ((((I.is_natCast L.depthConst).mul ((I.is_ofNat 16).div ε.is_out ε0.ne').sqrt).mul hm.size.sqrt).tame.mul_tiny tη.sqrt) ?_
  filter_upwards [hD, hp, cond, small, k1, Δ0, K.out_pos ε0, K.out_pos g0, K.le_iff_out.1 ε1, K.out_one I, hm.size.eventually_pos pos,
    tame 1 one_pos, p.is_log.eventually_pos p.log_pos] with i hD hp cond small k1 Δ0 ε0 g0 ε1 one y0 tame p0
  have U0 := I.U_pos i
  have y0 : 0 < ‖(y i : GaussianFoundations.Flag _)‖ := (GaussianFoundations.Flag.norm_nonneg _).lt_of_ne' fun h => by simp [h] at y0
  have m0 := mass_nonneg fun v => GaussianFoundations.Flag.norm_nonneg (D i v)
  have T2 : √(16 / ε.out i) ^ 2 = 16 / ε.out i := Real.sq_sqrt (by positivity)
  rw [Real.sqrt_div' _ U0.le, Real.sqrt_sq y0.le] at tame ⊢
  have h := L.depth.choose_spec (v := (p.out i, γ)) (e i) (c := 14 * k i) (η := √(η i) * √(I.U i)) (T := √(16 / ε.out i)) σ hD.1 hD.2
    ((hy i).dil (Δ i)) hp.1 hp.2 (Real.one_le_sqrt.2 ((one_le_div ε0).2 (by linarith))) (Real.exp_pos (ξ.out i)) (by
      have : 2 + (mass fun v => ‖D i v‖) / (Δ i * ‖(y i : GaussianFoundations.Flag _)‖) ≤ I.U i * k i := by
        rw [Real.rpow_one] at tame
        refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_of_abs_le tame) (by linarith))
        rw [add_mul]
        exact add_le_add (by linarith) (le_of_eq (by simp only [Δ]; field_simp))
      have := Real.log_le_log (by positivity) this
      rw [Real.log_mul U0.ne' (by linarith)] at this
      rw [GaussianFoundations.Flag.norm_smul _ Δ0.le]
      dsimp only
      linarith [Real.log_le_sub_one_of_pos (one_pos.trans_le k1)]) fun s s0 σ h => by
    have := le_of_abs_le (small (Real.log s, σ))
    rw [ite_eq_left h, Real.exp_log s0, div_le_iff₀ U0] at this
    exact (Real.le_sqrt_of_sq_le this).trans_eq (Real.sqrt_mul' _ U0.le)
  rw [GaussianFoundations.Flag.smul_smul _ (Real.exp_nonneg _) Δ0.le, GaussianFoundations.Flag.norm_smul _ Δ0.le, T2, abs_sub_comm] at h
  have ex : Real.exp (-(16 / ε.out i) / 8) ≤ ε.out i ^ 2 := by
    rw [show -(16 / ε.out i) / 8 = (2 : ℕ) * -(ε.out i)⁻¹ by push_cast; ring, Real.exp_nat_mul, Real.exp_neg]
    gcongr
    exact inv_le_of_inv_le₀ ε0 (by linarith [Real.add_one_le_exp (ε.out i)⁻¹])
  have d0 := dist_nonneg (x := translateAverage (D i) (Real.exp (ξ.out i)) σ) (y := W.move (e i) (translateAverage (D i) (Real.exp (ξ.out i)) σ))
  generalize dist (translateAverage (D i) (Real.exp (ξ.out i)) σ) _ = d at h d0 ⊢
  have am : d * Real.exp (-(16 / ε.out i) / 8) ≤ ε.out i * g.out i * ‖(y i : GaussianFoundations.Flag _)‖ + ε.out i ^ 3 / g.out i * d ^ 2 / ‖(y i : GaussianFoundations.Flag _)‖ := by
    refine (mul_le_mul_of_nonneg_left ex d0).trans ?_
    field_simp
    nlinarith [sq_nonneg (g.out i * ‖(y i : GaussianFoundations.Flag _)‖ - ε.out i * d)]
  rw [← sub_div, ← sub_div, div_div, div_le_iff₀ (by positivity)]
  calc _ ≤ _ := le_of_abs_le h
    _ ≤ L.depthConst * Real.exp (ξ.out i) * (Δ i * ‖(y i : GaussianFoundations.Flag _)‖) * (√(16 / ε.out i) * (√(η i) * √(I.U i)) +
        16 / ε.out i * (Δ i * ‖(y i : GaussianFoundations.Flag _)‖) * (14 * k i) / Real.log (p.out i) +
        (ε.out i * g.out i * ‖(y i : GaussianFoundations.Flag _)‖ + ε.out i ^ 3 / g.out i * d ^ 2 / ‖(y i : GaussianFoundations.Flag _)‖)) := by
      gcongr ?_ * _ * _ * (_ + ?_)
      exact Nat.le_ceil _
    _ = _ := by
      have r0 := Real.sqrt_pos.2 U0
      have r := Real.sq_sqrt U0.le
      generalize √(I.U i) = u at r r0
      simp only [Δ, ← r]
      field_simp
      ring

theorem depth_ray {C : Marks W A} {S p γ σ α P} {c g ε u τ ξ : I.K} (hC : C.IsSupportedAtGoodPrimes L S) (ne : ∀ᶠ i in I.𝒰, (S i).Nonempty)
    (chart : ∀ᶠ i in I.𝒰, ∀ v, IsChartFlag W.toSystem (C.flag i v)) (hp : ∀ᶠ i in I.𝒰, L.Good (p.out i) ∧ p.out i ∉ S i)
    (hc : HasConductor S p c) (g0 : 0 < g) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (τ0 : 0 < τ)
    (level : ∀ ξ σ, W.Fixes p σ → (g + u) • (L.spot p γ).ray α τ ≤ ((C.turn σ).av ξ).red (L.toSpot p γ))
    (gen : (g + u - 2 * g / ε) • (W.generic I).ray α τ ≤ (C.turn σ).av ξ.out) (layer : ((C.turn σ).av ξ.out).IsLayer u P) :
    (W.reduced I).dim ⟨p, γ * σ, ξ + (ε ^ 2 * g * p.log).log - c⟩ (((W.generic I).ray α τ).hat ⊔ P.hat) ≤
      P.dim + 241 * L.depthConst * ε * τ := by
  obtain ⟨B, N, n, f, hN, hn, cn, dim, eN⟩ := (W.generic I).exists_source α τ0.le
  obtain ⟨q, hq⟩ := ne.choice
  have a0 : 0 ≤ g + u := by linarith [layer.pos]
  have neutral : N.Neutral := ⟨n, hn, fun i => (cn i).neutral⟩
  have tame {Ω : Space I} {Y : (W.generic I).Flag Ω} {y} (h : Y.RepresentsFlag y) : IsTame (W := W) Ω fun i => only G (q i) (y i) :=
    ⟨fun _ => isMarking_only _ _, by simpa only [map_only (@norm (GaussianFoundations.Flag _) _) GaussianFoundations.Flag.norm_zero, mass_only] using h.tame.size⟩
  have sN := hn.smul (g + u).is_out
  have s1 := is_one (φ := W.generic I) (Ω := B.toSpace.prod A) (-u).is_out
  have t1 := (tame sN).oplus C.isTame
  let V (ξ σ) := ((g + u) • N).prod ((C.turn σ).av ξ)
  have key := L.term_move_le (S := S) (p := p) (γ := γ) (Z := fun ξ σ => (V ξ σ).flag + (W.generic I).one _ (-u))
    (e := fun i => gate (f i)) (t1.isTame_add (tame s1)) ?marked hp hc (fun ξ σ => ?is) ((hn.oplus Flag.is_zero).move fun i => gate (f i))
    (fun i => ((cn i).oplus (isChartFlag_zero _)).move _) ?pos (fun ξ σ h => ?fix) g0 ε0 ε1 ξ σ
  case marked =>
    filter_upwards [hC, chart, hq] with i h chart hq
    have o {X : Type} [Zero X] (y : X) := (markedAt_only (G := G) (Split := W.Split) (h.good _ hq) y).mono (by simpa) h.good
    refine ⟨((o _).map₂ h W.oplus).map₂ (o _) (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd), fun v => ?_⟩
    unfold only
    split_ifs
    · exact (((cn i).dil _).oplus (chart v)).isChartFlag_add_whole _
    · simpa using (isChartFlag_zero _).oplus (chart v)
  case is =>
    refine ((sN.oplus (C.av_turn_is_translateAverage ξ σ)).add s1).congr (chart.mono fun i chart => ?_)
    rw [translateAverage_whole _ _ (t1.1 i) (fun v => .oplus (by unfold only; split_ifs; exacts [(cn i).dil _, isChartFlag_zero _]) (chart v))
      (Real.exp_pos _), W.translateAverage_oplus (isMarking_only _ _) (C.isMarking i), translateAverage_only _ _ ((cn i).dil _).neutral (Real.exp_pos _)]
  case pos => simpa [← dim, ← hN.pair_self, State.pair] using τ0
  case fix =>
    have : Flag.Mor (fun i => f i) _ _ := State.mor_iff.2 (((State.red_map_le (L.toSpot p γ) (Y := (g + u) • N) le_rfl).trans_eq
      (by rw [State.map_smul, eN, State.red_smul, red_ray])).trans (level ξ σ h))
    rw [Flag.red_add _ (by rw [Flag.red_one, (V ξ σ).isState.pair_red_one]), Flag.move_add, Flag.red_one, Flag.move_one,
      State.flag_prod, Flag.red_oplus]
    exact congrArg (· + _) this
  have far : ((V ξ.out σ).flag + (W.generic I).one _ (-u)).sqDist₂
      (((V ξ.out σ).flag + (W.generic I).one _ (-u)).move fun i => gate (f i)) ≤ 16 * (g / ε) ^ 2 * τ := by
    have e := State.mor_iff.2 (show ((g + u - 2 * g / ε) • N).map f ≤ (C.turn σ).av ξ.out by rwa [State.map_smul, eN])
    have near : ((g + u) • N).flag.sqDist₂ ((g + u - 2 * g / ε) • N).flag ≤ 4 * (g / ε) ^ 2 * τ := by
      have b0 := le_max_right (g + u - 2 * g / ε) 0
      have : (g + u - max (g + u - 2 * g / ε) 0) ^ 2 * τ ≤ (2 * g / ε) ^ 2 * τ := by
        gcongr
        exacts [sub_nonneg.2 (max_le (sub_le_self _ (by positivity)) a0), sub_le_comm.1 (le_max_left ..)]
      rw [State.flag_smul, State.flag_smul, ← Flag.max_smul (a := _ - _)]
      simp only [Flag.sqDist₂, Flag.pair_smul, Flag.pair_smul_right, a0, b0, show N.flag.pair N.flag = τ from hN.pair_self.trans dim]
      linear_combination this
    rw [Flag.move_add, Flag.move_one]
    refine (Flag.sqDist_add_le ..).trans ((Flag.sqDist_le_two_mul_add _ (((g + u - 2 * g / ε) • N).flag.oplus ((C.turn σ).av ξ.out).flag) _).trans ?_)
    nth_rw 2 [← show _ = _ from e]
    simp only [V, State.flag_prod, Flag.sqDist_move, Flag.sqDist_oplus, Flag.sqDist_self, Flag.sqDist_comm _ ((g + u) • N).flag]
    linarith
  have cut := L.term_sub_le (v := (p, γ * σ)) (δ := ξ + (ε ^ 2 * g * p.log).log - c) (hp.mono fun _ h => h.1) layer hN neutral g0.le f
  generalize ξ + (ε ^ 2 * g * p.log).log - c = δ at key cut ⊢
  have graph : (N.map ((FinAb.Hom.id B).prod f)).flag = (N.flag.oplus (0 : (W.generic I).Flag A)).move fun i => gate (f i) := by
    refine .trans (congrArg _ ?_) ((N.prod ⊥).flag_shear f)
    rw [← State.map_inl, State.map_map]
    exact State.map_congr (by simp)
  have ker := State.term_mono (Y := N.prod P) (v := (p, γ * σ)) (δ := δ) (neutral.map ((FinAb.Hom.id B).prod f))
    (State.neutral_one.pull (FinAb.Hom.coprod (-f) (.id A)) State.neutral_bot)
    (State.le_pull_iff.2 ⟨(hN.map _).le_one, by simp [State.map_map, State.map_le_iff, -le_bot_iff]⟩)
  have neg (f : B.Hom A) : N.map (-f) ≤ N.map f := State.map_le_iff.2 fun x h => by simpa using State.app_mem_map f h
  have split := Local.dim_add ⟨p, γ * σ, δ⟩ N.hat (-f) P.hat
  have mark : N.IsMark := ⟨neutral, hN.le_one⟩
  rw [State.dim_hat_pull, State.dim_hat, State.dim_hat, mark.hat_eq hN, ← mark.mark_map, (neg f).antisymm (by simpa using neg (-f)), eN,
    ← State.hat_ray] at split
  simp only [Flag.term_move, Flag.pair_move, Flag.pair_oplus, Flag.pair_zero, add_zero,
    show N.flag.pair N.flag = τ from hN.pair_self.trans dim] at key
  rw [graph] at cut
  have : L.depthConst * (225 * ε * g * τ + ε ^ 3 / g * (16 * (g / ε) ^ 2 * τ)) = g * (241 * L.depthConst * ε * τ) := by
    field_simp
    ring
  have := le_of_mul_le_mul_left (((cut.trans key).trans (by gcongr)).trans_eq this) g0
  linarith

end Laws
end FiniteCoverTheory.DivisibilityMarkings
