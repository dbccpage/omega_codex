import Gln.GaussianModel.FiniteCovers.Algebraicity.LangTheorem.OnePlace
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Vector
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Fibre Carrier Index Model Filter Lang

variable {I : Index} {A B : Carrier I}

theorem ClassicalMarkFamily.isClassical {G : Type} [Group G] [Finite G] {W : Ground G} {B : FinAb I} (P : ClassicalMarkFamily W B) : P.marks.IsClassical :=
  ⟨P.rank, P.tame_rank, .of_forall fun i v =>
    .add (.cell (P.pile i v).up_nonneg (P.pile i v).isCell_pole) (.cell (P.pile i v).down_nonneg (P.pile i v).isCell_cong)⟩

namespace Lang

theorem slim_quotient_modulus (A : Carrier I) (N : Modulus I) : IsSmallFiniteAbelian (A.quot N) := ⟨_, A.tame, fun _ => fewRoots_of_equiv (.refl _)⟩

theorem exists_bound (M : Model I) (w : B.Widths) (g : B.Hom A) : ∃ s, ∀ a : ∀ i, B i,
    (∀ᶠ i in I.𝒰, ∀ j, |B.coord i (a i) j| ≤ Real.exp (w.out i j * I.U i)) →
    ∃ α : Point B, (∀ᶠ i in I.𝒰, α.out i = a i) ∧ (M.β 1).map (g α).hom ≤ M.box 0 s := by
  obtain ⟨t, tame, le⟩ := w.tame
  obtain ⟨s, box⟩ := M.le_box ((M.box 0 (1 + I.st fun i => |t i|)).map g)
  refine ⟨s, fun a h => ?_⟩
  replace h : ∀ᶠ i in I.𝒰, ∀ j, |B.coord i (a i) j| ≤ Real.exp (|t i| * I.U i) := h.mono fun i h j => (h j).trans <|
    Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((le i j).trans (le_abs_self _))) (I.U_pos i).le
  have short : B.Short a := ⟨fun i => ⌊Real.exp (|t i| * I.U i)⌋, short_iff.2 ⟨_, tame.abs, .of_forall fun i =>
    (abs_of_nonneg (by positivity)).trans_le (Int.floor_le _)⟩, h.mono fun _ h j => Int.le_floor.2 (h j)⟩
  have out := Point.out_of short
  generalize Point.of a short = α at out
  refine ⟨α, out, Noise.map_le_iff.2 fun x m => box _ (M.mem_map.2 ⟨α.hom x, M.mem_box_iff.2 fun j => ?_, Point.app_hom g α x⟩)⟩
  rw [Point.app_hom, Point.hom_int, (Widths.is_val 0 j).unique I.is_zero (.of_forall fun i => by cases j i <;> rfl), zero_add]
  refine M.hom_mem m (add_le_add_right ((Z.short _).is.le tame.abs.is ?_) _)
  filter_upwards [Point.out_val (Hom.proj B j α), Point.out_app (.proj B j) α, out, h] with i e₁ e₂ e₃ h
  have := I.U_pos i
  rw [e₁, e₂, e₃, div_le_iff₀ this]
  dsimp only [Hom.proj]
  obtain _ | k := j i
  · exact le_of_eq_of_le (b := 0) (by simp) (by positivity)
  change Real.log (B.coord i (a i) k) ≤ _
  by_cases z : (B.coord i (a i) k : ℝ) = 0
  · rw [z, Real.log_zero]; positivity
  rw [← Real.log_abs, Real.log_le_iff_le_exp (abs_pos.2 z)]
  exact mod_cast h k

end Lang

variable {X : Primes} {W : Ground X.G} (L : X.Laws W) {ι : Type} [Fintype ι]

theorem Primes.Laws.lang {M : Marking X ι A} {p γ t u u' ξ₀ n} {g : B.Hom A} {Y : (W.gen I).Noise B} {w : B.Widths}
    (bad : ∀ i, Finset (B i)) (free : M.Free p γ) (lt : u < u') (sub : Y ≤ (W.gen I).box w 0)
    (le : ∀ ξ ∈ Set.Icc ξ₀ (ξ₀ + p.log), ∀ σ, γ = none ∨ σ = 1 → Y.map g ≤ L.piece (M.turn σ) t ξ u)
    (hn : I.IsTameRepresentative (fun i => Real.log (bad i).card / I.U i) n) (big : n < (W.generic I).rank.dim Y) :
    ∃ α : Point B, (∀ᶠ i in I.𝒰, α.out i ∉ bad i ∧ ∀ j, |B.coord i (α.out i) j| ≤ Real.exp (w.out i j * I.U i)) ∧
      ∃ ζ > 0, L.HasLevel M p γ t u' ζ (g α) := by
  classical
  obtain ⟨s₁, point⟩ := exists_bound (L.spot p (γ.getD 1)).free w g
  obtain ⟨s₂, box⟩ := (W.gen I).le_box ((W.gen I).box M.width t)
  obtain ⟨r⟩ := L.nonempty_realisation M t (u' + 1) (max s₁ s₂) free.unmarked
  obtain ⟨N₀, -, faithful⟩ := Y.exists_faithful.imp fun N h => And.intro h.1 (h.2 N h.1 dvd_rfl)
  let d (i j) := ⌊Real.exp (w.out i j * I.U i)⌋₊ + 1
  have side (i j) (a : ℤ) : |a| < d i j ↔ |a| ≤ Real.exp (w.out i j * I.U i) := by
    rw [Nat.cast_succ, Int.lt_add_one_iff, Int.natCast_floor_eq_floor (by positivity), Int.le_floor]
  obtain ⟨N, eN⟩ : ∃ N : Modulus I, ∀ i, N.val i = r.N.val i * N₀.nat i * ∏ j, d i j := by
    obtain ⟨b, tame, le⟩ := w.tame
    have ne (i) : NeZero (∏ j, d i j) := ⟨by positivity⟩
    refine ⟨⟨fun i => r.N.val i * N₀.nat i * ∏ j, d i j, ((r.N.tame.add N₀.is_log_nat.tame).add
      (B.tame.mul (tame.add (I.tame_const 1)))).of_le (.of_forall fun i => ?_)⟩, fun _ => rfl⟩
    have U0 := I.U_pos i
    rw [abs_of_nonneg (by positivity), Nat.cast_mul, Real.log_mul (NeZero.ne _) (NeZero.ne _), Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _), add_div, add_div, add_le_add_iff_left, Nat.cast_prod,
      Real.log_prod fun _ _ => by positivity, Finset.sum_div, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun j _ => (div_le_iff₀ U0).2 ((log_floor_exp _).2.trans ?_)
    rw [add_one_mul]
    exact add_le_add (max_le (by gcongr; exact (le_abs_self _).trans (le i j)) (mul_nonneg ((abs_nonneg _).trans (le i j)) U0.le)) (I.one_le i)
  have dvd (i j) : d i j ∣ N.val i := eN i ▸ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _
  have ker {i a} (h : B.toQuot N i a = 0) : ∃ b, a = N.val i • b := by
    choose b e using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h j)
    exact ⟨(B.coord i).symm b, (B.coord i).injective (funext fun j => by rw [map_nsmul]; simpa using e j)⟩
  have kill {C : Carrier I} {i m} (h : m ∣ N.val i) (x : C.J i → ZMod m) : N.val i • x = 0 :=
    funext fun j => by simp [(ZMod.natCast_eq_zero_iff _ _).2 h]
  obtain ⟨f, hf⟩ := exists_factor (π := B.toQuot N) (C := A.quot r.N) (π' := fun i => (A.toQuot r.N i).comp (g.out i))
    (.of_forall (B.toQuot_surjective N)) <| .of_forall fun i a h => by
      obtain ⟨b, rfl⟩ := ker h
      rw [map_nsmul]
      exact kill (eN i ▸ (dvd_mul_right _ _).mul_right _) _
  replace faithful : Y.Faithful (B.toQuot N) := fun x m h => faithful x m <| BoxModel.ev_eq_zero h <| .of_forall fun i a h => by
    obtain ⟨b, rfl⟩ := ker h
    rw [map_nsmul]
    exact kill (eN i ▸ (dvd_mul_left _ _).mul_right _) _
  obtain ⟨n', hn'⟩ := exists_size (A := B.quot N) fun i => (bad i).image (B.toQuot N i)
  have few : n' ≤ n := hn'.le hn <| .of_forall fun i => div_le_div_of_nonneg_right (log_le_log_nat Finset.card_image_le) (I.U_pos i).le
  obtain ⟨ζ, ζ0, x, mem, vec⟩ := Lang.lang (L := L.toLaws) (v := fun i => (p.out i, γ.getD 1)) (g := f) (all := γ = none) (ξ₀ := ξ₀.out)
    (s := r.top - u) (s' := r.top - u') (slim_quotient_modulus B N) (slim_quotient_modulus A r.N) (isBox (A := B.quot N) B.tame (fun _ => .refl _) dvd)
    r.piles.isClassical r.at ((Eventually.mono free.good fun _ h => (L.good h).1).and r.notMem) p.tame
    (free.split.imp_right (Eventually.mono · fun _ => L.split)) (Y.isSelfPairedNoise_state (B.toQuot N))
    ((Noise.state_mono sub).trans <| (Noise.spans_box (v := w.out) _ ⟨_, I.tiny_zero, (K.out_zero I).mono fun i h => by simp [h]⟩).le
      (receives_cells _) <| .of_forall fun i => Set.image_subset_iff.2 fun a h =>
        (mem_cellDiffs_boxCells _ (dvd i)).2 ⟨B.coord i a, fun j => (side ..).2 (h j), rfl⟩)
    (fun ξ σ h ok => by
      have top := ξ₀.is_out.add p.is_log
      have hξ : I.IsTameRepresentative ξ _ := Tame.is <| (ξ₀.is_out.tame.abs.max top.tame.abs).of_le (h.mono fun _ h => abs_le_max_abs_abs h.1 h.2)
      have near := (r.piles.marks.turn σ).average_le_shift ((I.st ξ).is_out.sub hξ).abs
      rw [sub_self, abs_zero, zero_mul, State.zero_smul, State.add_bot] at near
      rw [State.map_smul, Noise.map_state hf, ← Noise.state_map]
      exact (State.smul_le_smul le_rfl (Noise.state_mono (le _ ⟨ξ₀.is_out.le hξ (h.mono fun _ h => h.1),
        hξ.le top (h.mono fun _ h => h.2)⟩ σ ok))).trans ((L.isPiece r.realises (by linarith) σ _).isLayer.smul_le.trans near))
    (by linarith [r.realises.lt]) (by linarith) hn' (by linarith [faithful.dim_state])
  obtain ⟨a, ha⟩ := (eventually_exists (I := I) (Q := fun i a =>
      (∀ j, |B.coord i a j| ≤ Real.exp (w.out i j * I.U i)) ∧ x i = B.toQuot N i a)).1 <| mem.mono fun i h => by
    obtain ⟨a, lt, e⟩ := (mem_cellDiffs_boxCells _ (dvd i)).1 h.1
    obtain ⟨a, rfl⟩ := (B.coord i).surjective a
    exact ⟨a, fun j => (side ..).1 (lt j), e⟩
  obtain ⟨α, out, ray⟩ := point a (ha.mono fun _ h => h.1)
  refine ⟨α, ?_, min ζ 1, by positivity, r.hasLevel (lt_add_one _) (le_trans box (box_mono (le_max_right ..)))
    (le_trans (by gcongr; exact min_le_right ..) (ray.trans (box_mono (le_max_left ..)))) fun ξ σ ok =>
      (State.smul_le_smul le_rfl ((ray_mono (min_le_left ..)).trans_eq (ray_congr ?_))).trans (vec _ σ ok)⟩
  · filter_upwards [out, ha, mem] with i e h m
    exact e ▸ ⟨fun k => m.2 (Finset.mem_image.2 ⟨_, k, h.2.symm⟩), h.1⟩
  · filter_upwards [out, ha, hf, Point.out_app g α] with i e h k l
    rw [l, e, h.2, k]; rfl

theorem Primes.Laws.hasVectors {C : ℕ} (big : 241 * L.depthConst < C) : (L.reductions I L.lack).HasVectors C ι :=
  L.hasVectors_of_lang big L.lang

end FiniteCoverTheory.DivisibilityMarkings
