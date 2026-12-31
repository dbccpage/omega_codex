import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.DepthTheorem
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.MarkingPieces
import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.MarkingsLocalTerms

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Index Model

variable {I : Index} {A A' : Carrier I} {B : FinAb I} {T : Type*} [Plots I T]

private theorem exists_is_iSup {J : I → Type} [∀ i, Nonempty (J i)] {g : I.Seq J → I.K} {h : ∀ i, J i → ℝ}
    (e : ∀ j : I.Seq J, I.IsTameRepresentative (fun i => h i (j i)) (g j)) : ∃ a, IsGreatest (Set.range g) a ∧ I.IsTameRepresentative (fun i => ⨆ j, h i j) a := by
  obtain ⟨t, -, -, le⟩ := tame_uniform (e := h) fun j => (e j).tame
  have le : ∀ᶠ i in I.𝒰, ∀ j, h i j ≤ ⨆ j, h i j := le.mono fun i k => le_ciSup ⟨t i, Set.forall_mem_range.2 fun j => le_of_abs_le (k j)⟩
  choose j lt using fun i => exists_lt_of_lt_ciSup (f := h i) (sub_lt_self _ (one_div_pos.2 (I.U_pos i)))
  have s : I.IsTameRepresentative (fun i => ⨆ j, h i j) (g j) := (e j).of_near (I.tame_const 1).div_U <| le.mono fun i k => by
    rw [abs_of_nonneg (sub_nonneg.2 (k _))]
    linarith [lt i]
  exact ⟨g j, ⟨⟨j, rfl⟩, Set.forall_mem_range.2 fun k => (e k).le s (le.mono fun _ h => h _)⟩, s⟩

theorem Internal.exists_greatest {J : I → Type} [∀ i, Nonempty (J i)] {g : T → I.Seq J → I.K}
    (h : Internal fun x : T × I.Seq J => g x.1 x.2) : ∃ f : T → I.K, Internal f ∧ ∀ x, IsGreatest (Set.range (g x)) (f x) := by
  have ex (x) : ∃ a, IsGreatest (Set.range (g x)) a :=
    let ⟨_, e⟩ := (h.comp ((internal_const x).prodMk internal_id)).isPlot; (exists_is_iSup e).imp fun _ => And.left
  choose f hf using ex
  refine ⟨f, .of_seq fun {J'} p hp => Plots.IsPlot.internal ?_, hf⟩
  obtain ⟨k, e⟩ := (h.comp ((hp.comp (indexed_id.map fun i (x : J' i × J i) => x.1).internal).prodMk
    (indexed_id.map fun i (x : J' i × J i) => x.2).internal)).isPlot
  refine ⟨fun i a => ⨆ j, k i (a, j), fun a => ?_⟩
  obtain ⟨b, hb, s⟩ := exists_is_iSup (g := g (p a)) (h := fun i j => k i (a i, j)) fun j => e fun i => (a i, j i)
  rwa [hb.unique (hf _)] at s

section
variable {φ ψ : Fibre I} (r : ∀ i, (φ.S i).Hom (ψ.S i))

@[fun_prop] theorem Fibre.State.internal_red {Y : T → φ.State B} (h : Internal Y) : Internal fun x => (Y x).red r :=
  ⟨fun p => let ⟨⟨y, s⟩, b, le⟩ := h.plot p
    ⟨⟨fun i j => (r i).flag (y i j), fun j => (s j).red r⟩, b, fun j => by simpa using State.red_mono r (le j)⟩⟩

theorem Fibre.State.smul_le_of_lt {Y Z : φ.State B} {a b : I.K} (lt : a < b) (pos : 0 ≤ a) (h : ∀ c ∈ Set.Ioo a b, c • Y ≤ Z) :
    b • Y ≤ Z := by
  refine gap_eq_zero.1 ((le_of_forall_pos_le_add fun ε ε0 => ?_).antisymm (gap_nonneg ..))
  obtain ⟨d, d0, small⟩ := exists_pos_mul_lt ε0 Y.dim
  obtain ⟨c, ac, cb⟩ := exists_between (max_lt lt (sub_lt_self b d0))
  rw [max_lt_iff] at ac
  refine (gap_mono le_rfl (h c ⟨ac.1, cb⟩)).trans ?_
  rw [gap, sup_eq_left.2 (State.smul_le_smul cb.le le_rfl), dim_smul (by linarith), dim_smul (by linarith)]
  nlinarith [Y.dim_nonneg]

def Fibre.redHom : φ.model.Hom ψ.model where
  toFun Y := ⟨_, (Fibre.SelfPairedStateNoise.isSelfPairedNoise Y).red r⟩
  map_le h := State.red_map_le r h
  dim_eq k := ⟨k, fun _ => State.dim_red r⟩
  ray _ _ := SetLike.coe_injective (congrArg SetLike.coe (red_ray r) :)
  internal := ⟨(State.internal_red r (Y := Fibre.SelfPairedStateNoise.state) ⟨id⟩).plot⟩

namespace Model.Noise
variable {Y Z : φ.free.Noise A} {π : A.To B} {t : I.K}

def red (Y : φ.free.Noise A) : ψ.free.Noise A := (redHom r).free Y

theorem state_red_le : (Y.red r).state π ≤ (Y.state π).red r := (redHom r).under_free_le

theorem state_red (le : Y ≤ φ.free.box 0 t) (h : A.Separates π t) : (Y.red r).state π = (Y.state π).red r :=
  congrArg Fibre.SelfPairedStateNoise.state ((redHom r).under_free le h)

theorem red_le_box (le : Y ≤ φ.free.box 0 t) : Y.red r ≤ ψ.free.box 0 t := (redHom r).free_le_box le
theorem map_red_le {f : A.Hom A'} {Z} (le : Y.map f ≤ Z) : (Y.red r).map f ≤ red r Z := (redHom r).free_map_le le
theorem red_mono (le : Y ≤ Z) : Y.red r ≤ Z.red r := by simpa using map_red_le r (f := .id A) (Y := Y) (Z := Z) (by simpa)
@[simp] theorem red_β : (φ.free.β t).red r = ψ.free.β t := (redHom r).free_β t

theorem state_ray (φ : Fibre I) (α : Point A) (π : A.To B) (t) :
    ((φ.free.β t).map α.hom).state π = φ.ray (fun i => π i (α.out i)) t := by simp [state_map, state_β]

end Model.Noise
end

theorem Marking.is_logConductor {X : Primes} {ι : Type} [Fintype ι] (M : Marking X ι A) (p : I.P) : I.IsTameRepresentative (fun i =>
    Real.log (Real.log (I.U i) + Real.log (p.out i) + ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q)) (M.logConductor p) := by
  have _ (b : ι) (i : I) := ((M.primes b).nonempty i).to_subtype
  choose t tame one le using fun b => tame_uniform (e := fun i (q : (M.primes b).set i) => Real.log q.1)
    fun q => (M.primes b).tame _ fun i => (q i).2
  have big := is_sum .univ fun b _ => (M.primes b).is_logCard
  refine ((big.add ((I.isTameRepresentative_logU.add p.is_log).add (is_sum .univ fun b _ => (tame b).is))).tame.of_le ?_).is
  filter_upwards [eventually_all.2 le, (Real.tendsto_log_atTop.comp I.tendsto).eventually_ge_atTop 1] with i le (U1 : 1 ≤ Real.log _)
  have p0 := Real.log_natCast_nonneg (p.out i)
  have : 0 ≤ ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q := by positivity
  rw [abs_of_nonneg (Real.log_nonneg (by linarith)), Real.log_le_iff_le_exp (by linarith), Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ((lt_add_one _).le.trans (Real.add_one_le_exp _)) (Real.exp_nonneg _))
  rw [mul_add, Finset.mul_sum]
  refine add_le_add (le_mul_of_one_le_left (by linarith) (Real.one_le_exp (by positivity))) (Finset.sum_le_sum fun b m => ?_)
  refine (Finset.sum_le_card_nsmul _ _ _ fun q m => le_of_abs_le (le b ⟨q, m⟩)).trans ((nsmul_eq_mul ..).trans_le ?_)
  exact mul_le_mul_of_nonneg_right (Real.le_exp_of_log_le (Finset.single_le_sum (f := fun b => Real.log ((M.primes b).set i).card)
    (fun _ _ => by positivity) m)) (zero_le_one.trans (one b i))

namespace Primes.Laws
variable {X : Primes} {W : Ground X.G} (L : X.Laws W) {ι : Type} [Fintype ι]

def HasLevel (M : Marking X ι A) (p : I.P) (γ : Option X.G) (t u τ : I.K) (α : Point A) : Prop :=
  ∀ u' > u, ∀ ξ σ, γ = none ∨ σ = 1 →
    ((L.spot p (γ.getD 1)).free.β τ).map α.hom ≤ (L.piece (M.turn σ) t ξ u').red (L.toSpot p (γ.getD 1))

variable {M : Marking X ι A} {p : I.P} {γ : Option X.G} {t t' u u' τ τ' R s : I.K} {α : Point A} {N : I.Z}

theorem smul_piece_le (ξ) (le : t + N.size ≤ t') (lt : u < u') : N • L.piece M t ξ u ≤ L.piece M t' ξ u' := by
  let T := L.reductions I fun _ _ _ _ _ _ _ => 0
  have P : T.HasPieces ι := L.hasPieces _
  obtain ⟨H₁, H₂, a, b, h⟩ := P.gain_split (c := 0) (δ := 0) (s := .window 0) ((Marking.maps_id (M := M)).smul N)
    (P.ht_piece M t ξ u) (P.ht_piece M t' ξ u') (absurd · (lt_irrefl 0))
  have a := P.le_h0 M u (Noise.pull_le.trans (P.piece_le ..)) a
  have b := P.le_h0 M u' (sup_le ((Noise.smul_mono (P.piece_le ..)).trans (smul_box_le le)) (P.piece_le ..)) b
  have e := T.rk.dim_pull (T.piece M t ξ u) (T.piece M t' ξ u') (N • .id A)
  simp only [K.log_one, add_zero, one_mul, zero_mul] at h
  refine T.rk_faithful (le_antisymm (nonpos_of_mul_nonpos_right ?_ (sub_pos.2 lt)) (Rank.gap_nonneg ..))
  change _ * (T.rk.dim ((T.piece M t ξ u).map (N • .id A) ⊔ T.piece M t' ξ u') - T.rk.dim (T.piece M t' ξ u')) ≤ _
  linear_combination a + b + h - u * e

variable {L}

namespace HasLevel

theorem ray_le (h : L.HasLevel M p γ t u τ α) (lt : u < u') (ξ) {σ} (k : γ = none ∨ σ = 1) (π : A.To B) :
    (L.spot p (γ.getD 1)).ray (fun i => π i (α.out i)) τ ≤ ((L.piece (M.turn σ) t ξ u').state π).red (L.toSpot p (γ.getD 1)) :=
  (Noise.state_ray ..).ge.trans ((Noise.state_mono (h u' lt ξ σ k)).trans (Noise.state_red_le _))

theorem narrow (h : L.HasLevel M p γ t u τ α) (le : τ' + N.size ≤ τ) : L.HasLevel M p γ t u τ' (N • α) := fun u' lt ξ σ k =>
  Noise.map_le_iff.2 fun x m => by simpa using Noise.map_le_iff.1 (h u' lt ξ σ k) _ (smul_mem m le)

theorem smul (h : L.HasLevel M p γ t u τ α) (le : t + N.size ≤ t') (le' : u ≤ u') : L.HasLevel M p γ t' u' τ (N • α) := by
  refine fun v lt ξ σ k => Noise.map_le_iff.2 fun x m => ?_
  obtain ⟨w, a, b⟩ := exists_between (le'.trans_lt lt)
  simpa using Noise.map_le_iff.1 (Noise.map_red_le _ (L.smul_piece_le ξ le b)) _ (Noise.map_le_iff.1 (h w a ξ σ k) x m)

theorem widen (h : L.HasLevel M p γ t u τ' α) (pos : 0 < τ') (τ) : L.HasLevel M p γ (t + τ) u τ α := fun u' lt ξ σ k => by
  rcases le_total τ 0 with τ0 | τ0
  · simp [β_nonpos τ0]
  obtain ⟨N, ne, rfl⟩ := Z.exists_size pos.le
  have : (L.spot p (γ.getD 1)).free.Faithful := ⟨fun h => le_of_gap (h _)⟩
  refine (Noise.map_mono ((β_mono ?_).trans (β_le_iSup (n := (τ / N.size).floor + 1) (t := N.size) (N := N.npow)
    fun j _ => ⟨Z.npow_ne_zero ne j, by simp [add_mul]⟩))).trans ?_
  · simpa [← div_le_iff₀ pos] using (K.lt_floor_add_one _).le
  rw [Z.npow_zero, β_nonpos (by simp), bot_sup_eq, Noise.map_iSup]
  refine Noise.iSup_le fun j lt' => Noise.map_le_iff.2 fun _ mem => ?_
  obtain ⟨x, m, rfl⟩ := Noise.mem_smul.1 mem
  have le : j.val * N.size ≤ τ := (le_div_iff₀ pos).1 ((K.le_floor_iff (by positivity)).1 (Index.N.lt_add_one_iff.1 lt'))
  simpa using Noise.map_le_iff.1 (h.smul (N := N.npow j) (t' := t + τ) (by simpa) le_rfl u' lt ξ σ k) x m

theorem le_box (h : L.HasLevel M p γ t u τ α) (le : (W.gen I).box M.width t ≤ (W.gen I).box 0 s) :
    ((L.spot p (γ.getD 1)).free.β τ).map α.hom ≤ (L.spot p (γ.getD 1)).free.box 0 s :=
  (h _ (lt_add_one u) 0 1 (.inr rfl)).trans (Noise.red_le_box _ ((L.piece_le ..).trans le))

theorem smul_ray_le (h : L.HasLevel M p γ t u τ α) (free : M.Free p γ) (r : L.Realisation M t R s p) (lt : u < R) (ξ : I → ℝ) {σ}
    (k : γ = none ∨ σ = 1) : (r.top - u) • (L.spot p (γ.getD 1)).ray (fun i => A.toQuot r.N i (α.out i)) τ ≤
      ((r.piles.marks.turn σ).av ξ).red (L.toSpot p (γ.getD 1)) := by
  obtain ⟨ξ', σ', mem, same, e⟩ := r.at.exists_period (v := fun i => (p.out i, γ.getD 1))
    ((Eventually.and free.good r.notMem).mono fun _ h => ⟨(L.good h.1).1, h.2⟩) 0 ξ σ
  have s := (p.is_log.tame.of_le (f := ξ') (mem.mono fun i h => by simpa [abs_of_nonneg h.1] using h.2)).is
  have near := (r.piles.marks.turn σ').average_le_shift ((I.st ξ').is_out.sub s).abs
  rw [sub_self (I.st ξ'), abs_zero, zero_mul, State.zero_smul, State.add_bot] at near
  refine le_of_le_of_eq (State.smul_le_of_lt (sub_lt_sub_left lt _) (sub_nonneg.2 r.realises.lt.le) fun c m => ?_) e.symm
  have l := (((L.isPiece r.realises (sub_le_comm.1 m.1.le) σ' (I.st ξ')).isLayer).red (L.toSpot p (γ.getD 1))).smul_le
  rw [sub_sub_cancel] at l
  exact ((State.smul_le_smul le_rfl (h.ray_le (lt_sub_comm.1 m.2) _ (k.elim .inl fun k => free.split.imp_right fun h =>
    (same (Eventually.mono h fun _ => L.split)).trans k) _)).trans l).trans (State.red_mono _ near)

end HasLevel

theorem Realisation.hasLevel (r : L.Realisation M t R s p) (lt : u < R) (le : (W.gen I).box M.width t ≤ (W.gen I).box 0 s)
    (box : ((L.spot p (γ.getD 1)).free.β τ).map α.hom ≤ (L.spot p (γ.getD 1)).free.box 0 s)
    (h : ∀ (ξ : I.K) σ, γ = none ∨ σ = 1 → (r.top - u) • (L.spot p (γ.getD 1)).ray (fun i => A.toQuot r.N i (α.out i)) τ ≤
      ((r.piles.marks.turn σ).av ξ.out).red (L.toSpot p (γ.getD 1))) : L.HasLevel M p γ t u τ α := fun u' lt' ξ σ k => by
  obtain ⟨v, a, b⟩ := exists_between (lt_min lt lt')
  rw [lt_min_iff] at b
  have small := (L.piece_le (M.turn σ) t ξ v).trans le
  refine le_trans (((Noise.faithful le_rfl r.separates).le_iff_state box (Noise.red_le_box (L.toSpot p (γ.getD 1)) small)).2 ?_)
    (Noise.red_mono _ (by simpa using L.smul_piece_le (M := M.turn σ) (N := 1) (t := t) (t' := t) ξ (by simp) b.2))
  rw [Noise.state_ray, Noise.state_red _ small r.separates]
  exact ((L.isPiece r.realises b.1.le σ ξ).isLayer.red _).le_of_smul_le isSelfPairedNoise_ray (h ξ σ k) (sub_lt_sub_left a _)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Model.Noise.ray_le_box {φ ψ : Fibre I} (r : ∀ i, (φ.S i).Hom (ψ.S i))
    (h : (φ.free.β τ).map α.hom ≤ φ.free.box 0 s) : (ψ.free.β τ).map α.hom ≤ ψ.free.box 0 s := by
  simpa using (Noise.map_red_le r h).trans (Noise.red_le_box r le_rfl)

theorem HasLevel.depth {σ ξ} {g ε : I.K} (h : L.HasLevel M p γ t u τ α) (free : M.Free p γ) (τ0 : 0 < τ) (g0 : 0 < g) (ε0 : 0 < ε)
    (ε1 : ε ≤ 1) (gen : ((W.gen I).β τ).map α.hom ≤ L.piece (M.turn σ) t ξ (u + g / ε)) :
    (W.marking₂ p (γ.map (· * σ)) (ξ + (ε ^ 2 * g * p.log).log - M.logConductor p)).gap
      (((W.loc I).β τ).map α.hom) (L.piece (M.turn σ) t ξ (u + g)).hat ≤ 241 * L.depthConst * ε * τ := by
  obtain ⟨s, le⟩ := (W.gen I).le_box ((W.gen I).box M.width t)
  obtain ⟨r⟩ := L.nonempty_realisation M t (u + g / ε) s free.unmarked
  have far : g ≤ g / ε := le_div_self g0.le ε0 ε1
  have embeds := (Noise.faithful le r.separates).embeds le_rfl
  have inside (v) : L.piece (M.turn σ) t ξ v ≤ (W.gen I).box M.width t := L.piece_le ..
  have cond : HasConductor r.supp p (M.logConductor p) := by
    refine ⟨_, M.is_logConductor p, r.conductor.mono fun i h => ?_⟩
    have : 0 ≤ ∑ b, ∑ q ∈ (M.primes b).set i, Real.log q := by positivity
    have := Real.log_nonneg (I.one_le i)
    have := Real.log_natCast_nonneg (p.out i)
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have key (γ' : X.G) (k : γ = none ∨ γ' = γ.getD 1 * σ) :
      ((W.boxes I).rank ⟨p, γ', ξ + (ε ^ 2 * g * p.log).log - M.logConductor p⟩).dim
        (((W.loc I).β τ).map α.hom ⊔ (L.piece (M.turn σ) t ξ (u + g)).hat) ≤
      (W.generic I).rank.dim (L.piece (M.turn σ) t ξ (u + g)) + 241 * L.depthConst * ε * τ := by
    obtain ⟨σ', rfl⟩ := mul_left_surjective (γ.getD 1) γ'
    obtain ⟨ρ, rfl⟩ := mul_right_surjective σ' σ
    have turn (σ ξ) : ((r.piles.marks.turn ρ).turn σ).av ξ = (r.piles.marks.turn (ρ * σ)).av ξ :=
      Marks.average_congr₂ (.of_forall fun i v => by simp only [Marks.turn_flag, mul_inv_rev, mul_assoc])
    rw [(embeds.faithful_hat.mono (sup_le (((W.hatHom I).free_β τ).symm ▸ Noise.map_hat_le (gen.trans (inside _)))
      (Noise.hat_mono (inside _)))).dim_eq, Noise.under_sup, (embeds.mono (inside _)).under_hat, Noise.under_map, Noise.under_β,
      ← (embeds.mono (inside _)).faithful.dim_state]
    simp only [AddMonoidHom.comp_apply, Point.hom_out, one_zsmul]
    refine L.depth_ray (u := r.top - (u + g)) (r.at.turn ρ) (.of_forall r.nonempty) (.of_forall fun _ _ => WeightedNestedPair.isChartFlag ..)
      ((Eventually.and free.good r.notMem).mono fun _ h => ⟨(L.good h.1).1, h.2⟩) cond g0 ε0 ε1 τ0 (fun ξ σ fix => ?_) ?_ ?_ <;> rw [turn]
    · rw [show g + (r.top - (u + g)) = r.top - u by ring]
      exact h.smul_ray_le free r (by linarith) ξ (k.elim .inl fun k => free.split.imp_right fun h => by
        simpa [fix (Eventually.mono h fun _ => L.split)] using k)
    · exact (State.smul_le_smul (by rw [mul_div_assoc]; linarith) ((Noise.state_ray ..).ge.trans (Noise.state_mono gen))).trans
        (L.isPiece r.realises le_rfl _ ξ).isLayer.smul_le
    · exact (L.isPiece r.realises (by linarith) _ ξ).isLayer
  have n0 : (0 : I.K) < Fintype.card X.G := mod_cast Fintype.card_pos
  rw [Rank.gap, show (W.marking₂ ..).dim (L.piece ..).hat = _ from (W.reduces I).reductionRank_hat .., sub_le_iff_le_add']
  refine (div_le_iff₀' n0).2 ((Finset.sum_le_card_nsmul _ _ _ fun γ' _ => key _ ?_).trans_eq (nsmul_eq_mul ..))
  cases γ <;> simp

variable (L)

theorem exists_lack (M : Marking X ι A) (p γ t u τ) : ∃ f : Point A → I.K, M.Free p γ → Internal f ∧ (∀ α, 0 ≤ f α) ∧
    (∀ α α', f (α + α') ≤ f α + f α') ∧ ∀ α, f α = 0 ↔ L.HasLevel M p γ t u τ α := by
  classical
  by_cases free : M.Free p γ
  swap
  · exact ⟨0, (absurd · free)⟩
  obtain ⟨s, le⟩ := (W.gen I).le_box ((W.gen I).box M.width t)
  obtain ⟨r⟩ := L.nonempty_realisation M t (u + 1) s free.unmarked
  let ψ := L.spot p (γ.getD 1)
  let ray (α : Point A) := (r.top - u) • ψ.ray (fun i => A.toQuot r.N i (α.out i)) τ
  let av (ξ : I.Seq fun _ => ℝ) (σ) := ((r.piles.marks.turn σ).av ξ).red (L.toSpot p (γ.getD 1))
  have iray : Internal ray := State.internal_smul (internal_const _)
    (internal_ray (Indexed.map (f := fun α : Point A => α.out) ⟨id⟩ fun i => A.toQuot r.N i) (internal_const _))
  have iav (σ) : Internal (av · σ) := State.internal_red _ <| Plots.IsPlot.internal
    ⟨⟨fun i ξ => Av.translateAverage _ (Real.exp ξ) σ, fun ξ => r.piles.marks.av_turn_is_translateAverage ξ σ⟩, _, fun _ => Marks.av_le_total_smul_one _⟩
  obtain ⟨f, int, max⟩ := Internal.exists_greatest (g := fun α ξ => ∑ σ with γ = none ∨ σ = 1, (ray α).gap (av ξ σ))
    (.finset_sum _ fun σ _ => State.internal_gap (iray.comp internal_id.fst) ((iav σ).comp internal_id.snd))
  have nonneg (α) : 0 ≤ f α := let ⟨_, e⟩ := (max α).1; (Finset.sum_nonneg fun _ _ => State.gap_nonneg ..).trans_eq e
  refine ⟨fun α => ψ.rank.gap ((ψ.free.β τ).map α.hom) (ψ.free.box 0 s) + f α, fun _ =>
    ⟨by fun_prop, fun α => add_nonneg (Rank.gap_nonneg ..) (nonneg α), fun α α' => ?_, fun α => ?_⟩⟩
  · obtain ⟨ξ, e⟩ := (max (α + α')).1
    refine (add_le_add (le_trans (Rank.gap_mono _ ?_ le_rfl) (Rank.gap_sup_le ..))
      (le_trans ?_ (add_le_add ((max α).2 ⟨ξ, rfl⟩) ((max α').2 ⟨ξ, rfl⟩)))).trans_eq (add_add_add_comm ..)
    · exact Noise.map_le_iff.2 fun x m => Noise.mem_sup.2 ⟨_, Noise.mem_map.2 ⟨x, m, rfl⟩, _, Noise.mem_map.2 ⟨x, m, rfl⟩, by simp⟩
    · rw [← e, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun σ _ => (State.gap_mono ?_ le_rfl).trans (State.gap_sup_le ..)
      exact (State.smul_le_smul le_rfl ((ray_congr ((Point.out_add α α').mono fun i e => by rw [e, map_add]; rfl)).trans_le
        ray_add_le)).trans_eq State.smul_sup
  · rw [add_eq_zero_iff_of_nonneg (Rank.gap_nonneg ..) (nonneg α)]
    refine ⟨fun h => r.hasLevel (lt_add_one u) le (le_of_gap h.1) fun ξ σ k => ?_, fun h => ⟨Rank.gap_of_le _ (h.le_box le), ?_⟩⟩
    · exact State.gap_eq_zero.1 (le_antisymm ((Finset.single_le_sum (f := fun σ => (ray α).gap (av ξ.out σ))
        (fun _ _ => State.gap_nonneg ..) (by simpa using k)).trans (((max α).2 ⟨ξ.out, rfl⟩).trans_eq h.2)) (State.gap_nonneg ..))
    · obtain ⟨ξ, e⟩ := (max α).1
      exact e.symm.trans (Finset.sum_eq_zero fun σ m => State.gap_eq_zero.2 (h.smul_ray_le free r (lt_add_one u) ξ (by simpa using m)))

@[irreducible] def lack (M : Marking X ι A) (p : I.P) (γ : Option X.G) (t u τ : I.K) : Point A → I.K := (L.exists_lack M p γ t u τ).choose

theorem lack_spec (free : M.Free p γ) (t u τ) : let f := L.lack M p γ t u τ; Internal f ∧ (∀ α, 0 ≤ f α) ∧
    (∀ α α', f (α + α') ≤ f α + f α') ∧ ∀ α, f α = 0 ↔ L.HasLevel M p γ t u τ α := by
  unfold lack
  exact (L.exists_lack M p γ t u τ).choose_spec free

theorem lack_eq_zero (free : M.Free p γ) : L.lack M p γ t u τ α = 0 ↔ L.HasLevel M p γ t u τ α := (L.lack_spec free t u τ).2.2.2 α

theorem hasVectors_of_lang {C : ℕ} (big : 241 * L.depthConst < C)
    (lang : ∀ {A B : Carrier I} {M : Marking X ι A} {p γ t u u' ξ₀ n} {g : B.Hom A} {Y : (W.gen I).Noise B} {w : B.Widths}
      (bad : ∀ i, Finset (B i)), M.Free p γ → u < u' → Y ≤ (W.gen I).box w 0 →
      (∀ ξ ∈ Set.Icc ξ₀ (ξ₀ + p.log), ∀ σ, γ = none ∨ σ = 1 → Y.map g ≤ L.piece (M.turn σ) t ξ u) →
      I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n → n < (W.generic I).rank.dim Y →
      ∃ α : Point B, (∀ᶠ i in I.𝒰, α.out i ∉ bad i ∧ ∀ j, |B.coord i (α.out i) j| ≤ Real.exp (w.out i j * I.U i)) ∧
        ∃ ζ > 0, L.HasLevel M p γ t u' ζ (g α)) : (L.reductions I L.lack).HasVectors C ι where
  lack_nonneg t u τ α free := (L.lack_spec free t u τ).2.1 α
  lack_zero _ _ _ free := (L.lack_eq_zero free).2 fun _ _ _ _ _ => Noise.map_le_iff.2 (by simp)
  lack_add t u τ α α' free := (L.lack_spec free t u τ).2.2.1 α α'
  lack_smul _ _ _ free le h := (L.lack_eq_zero free).2 (((L.lack_eq_zero free).1 h).narrow le)
  lack_widen _ _ free le lt h := (L.lack_eq_zero free).2 (((L.lack_eq_zero free).1 h).smul le lt.le)
  internal_lack t u τ free := (L.lack_spec free t u τ).1
  lang bad free a b c d e := (lang bad free a b c d e).imp fun _ => .imp_right fun ⟨_, pos, h⟩ τ _ =>
    (L.lack_eq_zero free).2 (h.widen pos τ)
  depth {A M p γ t u τ α σ ξ g ε} free h τ0 g0 ε0 gen := by
    by_cases! k : 0 < τ ∧ ε ≤ 1
    · exact (((L.lack_eq_zero free).1 h).depth free k.1 g0 ε0 k.2 gen).trans (by gcongr; exact_mod_cast big.le)
    refine (Rank.gap_le_dim ..).trans ((Rank.dim_map_le ..).trans ((Rank.dim_β _ τ0).trans_le ?_))
    rcases τ0.eq_or_lt with rfl | pos
    · simp
    · exact le_mul_of_one_le_left τ0 (one_le_mul_of_one_le_of_one_le (mod_cast by omega) (k pos).le)

end Primes.Laws
end FiniteCoverTheory.DivisibilityMarkings
