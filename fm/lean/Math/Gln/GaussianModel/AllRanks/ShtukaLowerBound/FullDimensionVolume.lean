import Gln.GaussianModel.AllRanks.ShtukaLowerBound.LineHeightVolume
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.EvenBoxes

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Grand.Count FarHeightComposite
open scoped Classical
variable {L : Lin} [World L] [Arith L] {n m d : ℕ} [HasField n]

def Steep (s : FarHeightComposite L n) (ζ : Exponent n) : Prop := ∃ D > (0 : ℝ), ∀ j : ℕ, ∀ Λ ≥ 0, (s.ρ (j • ζ.val)).tilt Λ = min Λ (j * D)

structure Low [NeZero n] (S : Finset (FarHeightComposite L n)) (d : ℕ) (A : Set (Exponent n)) : Prop where
  boxes : ∃ e : Fin d → Exponent n, A ⊆ .range e ∧ (∀ j, (e j).exponentFieldMirror.exponentFieldMirror = e j) ∧ ∀ v : _ → ℕ → _, (∀ j, Tracks S (hyperfilter ℕ) (v j) fun _ => e j) →
    ∃ N, ∀ a > (0 : ℕ), ∀ᶠ i in hyperfilter ℕ, (heights S).Gains d N ((Sht.scaling _ n).box (cubeSys (Sht.consts _ n) v i) 0 a) (2 ^ a)
  tame (S') : ∃ N : ℕ, ∀ t ≥ 1, ∃ V, (heights S').Size V (N * t) ∧ (heights S).Gains d N V t

section
variable [NeZero n] {S : Finset (FarHeightComposite L n)} {s : FarHeightComposite L n} {ζ : Exponent n} {A : Set (Exponent n)}

theorem Steep.gains (h : Steep s ζ) (mem : s ∈ S) {v} (t : Tracks S (hyperfilter ℕ) v fun _ : ℕ => ζ) :
    ∃ N, ∀ a > (0 : ℕ), ∀ᶠ i in hyperfilter ℕ, Count.Sizes.Gains {s.height} 1 N ((Sht.scaling _ n).box (pairSys (Sht.consts _ n) (v i)) 0 a) (2 ^ a) := by
  obtain ⟨D, D0, slope⟩ := h
  have r := Sht.rich_shtuka_constants (matrices L) n
  refine (Count.Sizes.Gains.of_even (k := Sht.consts (matrices L) n) (c := 4 * D + 2 / D) (by positivity)).imp fun N main a a0 => ?_
  have span := IsSpan.box (fun j i => (isPair_pairSys r (v i)).flow (Sht.scaling _ n) (2 ^ j)) (t.agree_pow mem) a
  obtain ⟨p, e⟩ := Nat.exists_eq_add_of_le' (Nat.one_lt_two_pow a0.ne')
  rw [e] at span
  refine (span.even (p := p + 1) (η := (2 ^ a)⁻¹) r (agree_of_sizes (s.agree_of_gap (t.gap mem) (t.gap mem))) (fun j Λ l => ?_) D0 (by positivity)).mono fun i h =>
    main _ _ _ _ ((p + 1 : ℕ) * D) r (mem_singleton_self _) (Scaling.over_box _ (over_pairSys r _) ..) (by positivity) ?_ ?_
  · have := (agree_of_sizes (h := (⟨s.world, (SitedFieldEmbedding.id _).toPartialFieldEmb ⊤, le_top, id⟩ : Maass.Height (Integers.constants s.world) ⊤)) (l := hyperfilter ℕ)
      (v := fun i => InvertibleMatrixClass.emb s.emb (v i ^ j)) (w := fun _ => s.ρ (j • ζ.val)) <| (Maass.Height.agree_matrixSizes (F := ⊤) (fun _ => trivial) fun _ => trivial).2 <| by
        simpa only [InvertibleMatrixClass.map_toPartialFieldEmb, InvertibleMatrixClass.emb_id] using! (t.pow j).gap mem).price Λ |>.tendsto tendsto_const_nhds
    simp only [tiltedCostHeight_toFun, abs_of_nonneg l] at this ⊢
    rw [← slope j Λ l]; exact this.congr fun _ => InvertibleMatrixClass.tilt_emb s.emb ..
  · rw [show (2 : ℝ) ^ a = p + 2 from mod_cast e]; push_cast; field_simp; nlinarith [sq_nonneg D, p.cast_nonneg (α := ℝ)]
  · rw [Finset.prod_apply, ← box_eq_prod] at h; exact h.mono (le_add_of_nonneg_right (by positivity)) le_rfl

theorem Low.succ (low : Low S d A) {M} (leg : (Sht.scaling _ n).Leg s.height M) (finite : IsFinite M) (zero : (heights S).Size M 0) (steep : Steep s ζ)
    (even : ζ.exponentFieldMirror.exponentFieldMirror = ζ) (flat : ∀ s ∈ S, (s.ρ ζ).Size 0 0) : Low (insert s S) (d + 1) (insert ζ A) := by
  have r := Sht.rich_shtuka_constants (matrices L) n
  have one := singleton_subset_iff.2 (mem_heights (mem_insert_self s S))
  have rest := heights_mono (subset_insert s S)
  have mul := Count.Sizes.Gains.mul (k := Sht.consts (matrices L) n) 1 d
  rw [add_comm] at mul
  constructor
  · obtain ⟨e, sub, sym, h⟩ := low.boxes
    refine ⟨Fin.cons ζ e, Fin.range_cons ζ e ▸ Set.insert_subset_insert sub, Fin.cons even sym, fun v t => ?_⟩
    obtain ⟨N, g⟩ := steep.gains (mem_insert_self ..) (t 0)
    obtain ⟨N', g'⟩ := h _ fun j => (t j.succ).mono (subset_insert ..)
    refine (mul (N + N' + 2)).imp fun C mul a a0 => ?_
    filter_upwards [g a a0, g' a a0, Volume.within_pairSys (H := heights S) (s := 0) (T := 2 ^ a) (t := (2 ^ a)⁻¹)
      (forall_heights.2 fun s m => (t 0).within (mem_insert_of_mem m) fun _ => flat s m) (by positivity) (by simp)] with i g g' small
    convert mul _ _ _ _ _ _ r one rest (g.mono le_rfl (by omega)) (g'.mono le_rfl (by omega)) ?_
    · simp only [Scaling.box, cubeSys, Fin.prod_univ_succ, map_mul, prod_mul_distrib]
    grw [Count.Sizes.tilt_box scales_heights small.1 _ _ (by positivity), zpow_zero, div_one, small.2, ← Nat.le_add_left 2]; simp
  intro S'
  obtain ⟨N, g⟩ := leg.gains r
  obtain ⟨N', g'⟩ := low.tame S'
  obtain ⟨b, size⟩ := finite S'
  obtain ⟨C, mul⟩ := mul (N + N')
  refine ⟨⌈b⌉₊ + N' + C, fun t t1 => ?_⟩
  obtain ⟨u, u0, p, rfl, g⟩ := g t t1
  obtain ⟨V, v, g'⟩ := g' _ t1
  exact ⟨_, (((size.flow scales_heights u0).pow p).mul v).mono (by grw [← Nat.le_add_right _ C, Nat.cast_add, ← Nat.le_ceil b]; exact le_of_eq (by ring)),
    (mul _ _ _ _ _ _ r one rest (g.mono le_rfl (by omega)) (g'.mono le_rfl (by omega))
      ((((zero.flow scales_heights u0).pow p).le (by positivity)).trans (by simp only [mul_zero]; positivity))).mono le_rfl (C.le_add_left _)⟩

theorem Low.exists_setting [HasFarUnits (matrices L) n] (low : Low S (2 * frank n) A) (D : TameData L n)
    (leg : ∃ ζ ∈ A, ∃ ψ : Test (Fin n) ℝ, ∫ x, ψ x = 0 ∧ ζ.val = Chain.shrink 2 ψ - ψ) {S'} (le : S ⊆ S') {T : Set (FarHeightComposite L n)} (c : T.Countable) :
    ∃ 𝓖 : Setting L n, 𝓖.sights = S' ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  obtain ⟨u, agree⟩ := HasFarUnits.out.exists_seq (Set.image_subset_iff.2 fun s _ => s.isFar)
    ((c.union (S'.countable_toSet.image2 Set.countable_univ fun s (t : ℚ) => s.flow (Real.log t))).image FarHeightComposite.toSight)
  have tracks (ψ) : Tracks S' atTop (u ψ) fun _ => ψ := fun s m t p => by
    simpa only [Operator.smul_apply, Real.exp_log (Rat.cast_pos.2 p)] using! Sight.agrees_comp.1 (agree _ ⟨_, .inr (Set.mem_image2_of_mem m (Set.mem_univ t)), rfl⟩ ψ)
  have tracks' (ψ) : Tracks S' (hyperfilter ℕ) (u ψ) fun _ => ψ := fun s m t p => (tracks ψ s m t p).mono_left Nat.hyperfilter_le_atTop
  have U := isUnits tracks'
  have r := Sht.rich_shtuka_constants (matrices L) n
  obtain ⟨e, sub, even, gains⟩ := low.boxes
  have upLow : (heights S').UpLow (2 * frank n) fun _ => True := ⟨by simp, fun ne e => let ⟨B, near, x⟩ := D.exists_isFinite ne e; ⟨B, _, near, trivial, (x _).choose_spec⟩,
    ⟨2, fun N t _ two x => (D.dim.up_units (𝒯 := fun _ => True) trivial (by simp) (by simp) trivial x.over two).imp fun O h =>
      ⟨trivial, by simpa using h.2.1 _ 1 scales_heights (by simpa), by push_cast; linarith [h.2.2]⟩⟩,
    (low.tame S').imp fun N h => ((eventually_ge_atTop 1).mono fun t l => (h t l).imp fun V v => ⟨trivial, v.1, v.2.mono (heights_mono le) le_rfl⟩).frequently⟩
  have rough : Rough _ _ _ (2 * frank n) _ := ⟨r, scales_heights, ⟨_, upLow⟩, bounded_cube U e, .of_forall fun i => (size_cubeSys r _ i).trans_eq (by simp),
    (gains _ fun j => (tracks' _).mono le).imp fun N h => (eventually_gt_atTop 0).mono fun a p => (h a p).mono fun _ g => g.mono (heights_mono le) le_rfl⟩
  obtain ⟨𝓢, one⟩ := exists_stable_vol U e rough
  exact ⟨⟨S', u, tracks, upLow, 𝓢, e, even, by obtain ⟨_, m, h⟩ := leg; obtain ⟨j, rfl⟩ := sub m; exact ⟨j, h⟩, rough, U, one⟩, rfl, fun s m => agree _ ⟨s, .inl m, rfl⟩⟩

end

theorem FarData.low [NeZero n] [HasFarUnits (matrices L) n] [NeZero m] (F : FarData L n m) (rank : frank n = m + 1) (μ) (D : TameData L n) {a M} (legs : Legs (F.lines μ) a M) :
    Low (F.lines μ) (m + m) ∅ := by
  obtain ⟨⟨e, even, boxes⟩, tame⟩ := F.first_round rank μ D legs
  exact ⟨⟨e ∘ finSumFinEquiv.symm, by simp, fun _ => even _, fun v h => (boxes (v ∘ finSumFinEquiv) fun j => by simpa using h (finSumFinEquiv j)).imp fun N h a _ => by
    simpa only [cubeSys, ← finSumFinEquiv.prod_comp] using! h a⟩, tame⟩

end Grand.Lower
