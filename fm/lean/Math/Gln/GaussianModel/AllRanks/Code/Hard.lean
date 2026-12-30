import Gln.GaussianModel.Ramanujan.HardFields.Flags
import Gln.GaussianModel.Ramanujan.Pigeonhole.ControlledFlags
import Gln.GaussianModel.AllRanks.AmbientModel.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.GeneratedSubfields

noncomputable section
namespace Grand.Code
open GaussianFoundations RamanujanBound Lin.Sub Filter Maass.HardSubspace₂.Copies
open scoped BigOperators

variable {L : Lin} [Ranked L] [Complete L] {α β κ γ : Type} [Fintype α] [Fintype β] [Fintype κ] [Fintype γ] [Nonempty κ] [Nonempty γ]

theorem exists_forget (Y : GaussianFoundations.Flag (L.Sub (κ × α))) : ∃ y, Nearest (fun X => ∃ Z : L.Sub α, Z.right κ = X) Y (rep κ y) := by
  let m : Flag.Map (L.Sub (κ × α)) (L.Sub α) := ⟨comap (.pull Prod.snd), fun _ _ => comap_mono _, by ext; simp [funext_iff], rfl, 1, fun a b l => by
    linarith [excess_of_ge₂ l, excess_comap_le₄ (.pull Prod.snd) b a, rk_le_rk_add_excess (b.comap (.pull Prod.snd)) (a.comap (.pull Prod.snd))]⟩
  have e (Z : L.Sub α) : m (Z.right κ) = Z := by ext; change _ ∈ Lin.Sub.comap _ _ ↔ _; simp
  have c : Continuous fun Z : L.Sub α => Z.right κ := (repMap κ).continuous
  obtain ⟨A, h⟩ := exists_nearest (P := fun X => ∃ Z : L.Sub α, Z.right κ = X)
    ⟨⟨⊥, (repMap κ).bot⟩, ⟨⊤, (repMap κ).top⟩, by rintro _ _ ⟨X, rfl⟩ ⟨Z, rfl⟩; exact ⟨_, repMap_inf X Z⟩,
      by rintro _ _ ⟨X, rfl⟩ ⟨Z, rfl⟩; exact ⟨_, scales_repMap.sup (repMap_inf X Z)⟩⟩
    (Function.LeftInverse.isClosed_range e m.continuous c) Y
  exact ⟨A.map m, by convert h; ext1 t; obtain ⟨Z, z⟩ := h.mem t; simp [← z, e]⟩

def forget (Y : GaussianFoundations.Flag (L.Sub (κ × α))) : GaussianFoundations.Flag (L.Sub α) := (exists_forget Y).choose

variable (Y : GaussianFoundations.Flag (L.Sub (κ × α))) (z : GaussianFoundations.Flag (L.Sub α))

theorem forget_pythagoras : normalisedDist Y (rep κ (forget Y)) ^ 2 + normalisedDist (forget Y) z ^ 2 ≤ normalisedDist Y (rep κ z) ^ 2 := by
  rw [← normalisedDist_rep (κ := κ) _ z]; simp only [normalisedDist_sq, ← add_div]; gcongr
  exact (exists_forget Y).choose_spec.le fun _ => ⟨_, rfl⟩

theorem ndist_forget : normalisedDist (forget Y) z ≤ normalisedDist Y (rep κ z) :=
  le_of_sq_le_sq (le_of_add_le_of_nonneg_right (forget_pythagoras Y z) (sq_nonneg _)) (by simp)

theorem forget_rep [Nonempty α] : forget (rep κ z) = z := by
  rw [← Flag.d2_eq_zero, d2_eq_normalisedDist, le_antisymm ((ndist_forget _ z).trans_eq (normalisedDist_self _)) (by simp), mul_zero]

variable {Y} in
theorem mem_forget {Z : GaussianFoundations.Flag (L.Sub (κ × β))} (e : β → α) (h : ∀ t, ∀ x ∈ Y t, (fun p => x (p.1, e p.2)) ∈ Z t) {t x} (m : x ∈ forget Y t) :
    (fun b => x (e b)) ∈ forget Z t := by
  have k := (exists_forget Z).choose_spec
  have := (exists_forget Y).choose_spec.lowers (f := .pull fun p => (p.1, e p.2)) (l := 0) k (fun t x m => by simpa using h t x m) (by
    rintro _ V ⟨X, rfl⟩ v
    refine ⟨by obtain ⟨V, rfl⟩ := v; exact ⟨X ⊓ V.comap (.pull e), by ext; simp [forall_and]⟩, k.lat.sup ⟨X.map (.pull e), ?_⟩ v⟩
    ext y; simp only [mem_right, Lin.Sub.mem_map, Mat.pull_app, Classical.skolem]
    exact ⟨fun ⟨x, h⟩ => ⟨x.uncurry, fun k => (h k).1, funext fun p => congrFun (h p.1).2 p.2⟩, by rintro ⟨x, h, rfl⟩; exact ⟨x.curry, fun k => ⟨h k, rfl⟩⟩⟩)
    t (x := fun p => x p.2) (mem_right.2 fun _ => m)
  simpa [forget] using this

variable {Y} in
theorem forget_mono {Z} (h : Y ≤ Z) : forget Y ≤ forget Z := fun _ _ => mem_forget id fun t _ m => h t m

variable (γ κ α) in
@[simps] def leftComm : γ × κ × α ≃ κ × γ × α := ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩

theorem forget_comm : forget (move (leftComm α κ γ) (rep γ Y)) = rep γ (forget Y) := by
  refine Flag.eq_of_le_of_mean_le (fun t x m => mem_right.2 fun g => mem_forget (g, ·) (fun t x m => mem_right.1 (mem_reindex.1 m) g) m) ?_
  have mean {α : Type} [Fintype α] (Y : GaussianFoundations.Flag (L.Sub (κ × α))) : Nat.card κ * (forget Y).mean = Y.mean :=
    (mean_rep _).symm.trans (exists_forget Y).choose_spec.mean_eq
  refine (mul_left_cancel₀ (Nat.cast_ne_zero.2 (Nat.card_pos (α := κ)).ne') ?_).le
  rw [mean, mean_move, mean_rep, mean_rep, ← mean Y]; ring

theorem exists_word (q : Equiv.Perm (κ × α)) (m : ℕ) (e : Fintype.card γ = Fintype.card κ ^ m) : ∃ G : Equiv.Perm (γ × α), ∀ y z : GaussianFoundations.Flag (L.Sub α),
    normalisedDist ((fun y => forget (move q (rep κ y)))^[m] y) z ≤ normalisedDist (rep γ y) (move G (rep γ z)) := by
  induction m generalizing γ with
  | zero => exact ⟨.refl _, by simp⟩
  | succ m ih =>
    obtain ⟨G, h⟩ := ih (γ := Fin m → κ) (by simp)
    let ρ : γ ≃ κ × (Fin m → κ) := Fintype.equivOfCardEq (by simp [e, pow_succ'])
    let a : γ × α ≃ κ × (Fin m → κ) × α := (ρ.prodCongr (.refl α)).trans (.prodAssoc ..)
    let b := ((a.trans (leftComm ..)).trans ((Equiv.refl _).prodCongr q)).trans (leftComm ..)
    have u (y : GaussianFoundations.Flag (L.Sub α)) : move a (rep γ y) = rep κ (rep _ y) := by rw [← move_move, move_rep, move_refl, rep_rep]
    have v (y : GaussianFoundations.Flag (L.Sub α)) : move (leftComm ..) (rep κ (rep (Fin m → κ) y)) = rep _ (rep κ y) := by ext; simpa using forall_comm
    refine ⟨(a.trans ((Equiv.refl κ).prodCongr G)).trans b.symm, fun y z => (h _ z).trans ?_⟩
    rw [← forget_comm, ← normalisedDist_move _ _ b]; refine (ndist_forget ..).trans_eq ?_
    rw [move_move _ _ b, Equiv.trans_assoc _ b.symm, Equiv.symm_trans_self]
    simp only [b, ← move_move, u, v, move_rep, move_refl]

theorem exists_still [Nonempty α] (Q : Equiv.Perm (κ × α)) (m : ℕ) (e : Fintype.card γ = (4 * Fintype.card κ) ^ m) :
    ∃ G : Equiv.Perm (γ × α), ∀ y : GaussianFoundations.Flag (L.Sub α), y ∈ Set.Icc (.const (-1)) (.const 1) → ∃ z ∈ Set.Icc (.const (-1)) (.const 1),
      normalisedDist z y ≤ normalisedDist (rep γ y) (move G (rep γ y)) ∧ m * normalisedDist (rep κ z) (move Q (rep κ z)) ^ 2 ≤ 16 * normalisedDist y 0 ^ 2 := by
  let g (b : Bool × Bool) : Equiv.Perm (κ × α) := (cond b.1 Q 1) * (cond b.2 Q 1)⁻¹
  have gg (b p) : g b.swap (g b p) = p := by simp only [g, ← Equiv.Perm.mul_apply, Prod.swap]; group; rfl
  let q' : Equiv.Perm ((Bool × Bool) × κ × α) := Function.Involutive.toPerm (fun p => (p.1.swap, g p.1 p.2)) fun p => by simp [gg]
  have qq (p) : q' (q' p) = p := Prod.ext rfl (gg ..)
  let q := (Equiv.prodAssoc ..).symm.permCongr q'
  obtain ⟨G, h⟩ := exists_word (L := L) q m (γ := γ) (by simpa using e)
  set T := fun y : GaussianFoundations.Flag (L.Sub α) => forget (move q (rep _ y))
  let d (y z : GaussianFoundations.Flag (L.Sub α)) := normalisedDist (move q (rep _ y)) (rep _ z) ^ 2
  have symm (y z) : d y z = d z y := by
    unfold d; rw [← normalisedDist_move _ _ q, move_move, normalisedDist_comm, show q.trans q = .refl _ by ext1; simp [q, qq], move_refl]
  have pyth (y z) : d y (T y) + normalisedDist (T y) z ^ 2 ≤ d y z := forget_pythagoras ..
  refine ⟨G, fun y b => ⟨T^[m] y, Function.Iterate.rec (· ∈ Set.Icc (Flag.const (-1)) (Flag.const 1)) b (fun y b => ?_) m, h y y, ?_⟩⟩
  · have mono : Monotone T := fun _ _ l => forget_mono (Flag.map_mono _ (Flag.map_mono _ l))
    have fix (c : ℝ) : T (.const c) = .const c := .trans (congrArg forget (by simp [rep, move])) (forget_rep _)
    exact ⟨fix _ ▸ mono b.1, fix _ ▸ mono b.2⟩
  have energy (m : ℕ) : m * d (T^[m] y) (T (T^[m] y)) + normalisedDist (T^[m] y) 0 ^ 2 ≤ normalisedDist y 0 ^ 2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']; generalize T^[m] y = z at ih
      have zero : d z 0 = normalisedDist z 0 ^ 2 := by rw [symm]; unfold d; rw [rep_zero, move_zero, ← rep_zero, normalisedDist_rep, normalisedDist_comm]
      have : d (T z) (T (T z)) ≤ d z (T z) := by linarith [pyth (T z) z, symm z (T z), sq_nonneg (normalisedDist (T (T z)) z)]
      grw [this]; push_cast; linarith [pyth z 0]
  specialize energy m; generalize T^[m] y = z at energy
  have : d z (T z) = 𝔼 b : Bool × Bool, normalisedDist (move (g b.swap) (rep κ z)) (rep κ (T z)) ^ 2 := by
    unfold d; rw [← normalisedDist_move _ _ (.prodAssoc ..)]
    refine normalisedDist_of_pi (fun t => ?_) fun t => by rw [← rep_rep]; rfl
    ext x; simp [q, q', -Bool.forall_bool]; exact forall_comm
  have k : normalisedDist (rep κ z) (move Q (rep κ z)) ^ 2 ≤ 16 * d z (T z) := by
    grw [this, normalisedDist_triangle _ (rep κ (T z)), normalisedDist_comm (rep κ (T z))]; swap; simp
    simp [Finset.expect_eq_sum_div_card, Fintype.sum_prod_type, g, show move (L := L) (1 : Equiv.Perm (κ × α)) = id from funext move_refl]
    nlinarith [sq_nonneg (normalisedDist z (T z) - normalisedDist (move Q (rep κ z)) (rep κ (T z))), sq_nonneg (normalisedDist (move Q⁻¹ (rep κ z)) (rep κ (T z)))]
  grw [k]; linarith [sq_nonneg (normalisedDist z 0)]

section
open Maass.HardSubspace₂.SeparatingFlags₂.Mixing RamanujanBound.HardFields
open Maass.HardSubspace₂ (Bits Unimodular displacement repeats moved Separating unimodular_swap)

omit [Complete L] in
theorem exists_constant {c : ℝ} (c0 : 0 < c) (C : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {α : Type} [Fintype α] [Nonempty α] {n r : ℕ} [NeZero n] [NeZero r]
    {π : α → Equiv.Perm (Fin r × Bits (4 * n))} {F : GaussianFoundations.Flag (L.Sub α)} {S}, (∀ a i, (π a i).1 = i.1) →
    (Pairwise fun a b => Fintype.card (Fin r × Bits (4 * n)) < 2 * hammingDist (π a ·) (π b ·)) →
    F.LawSupportedIn (.Icc (-1) 1) → c ≤ mixSet F S → displacement F (unimodular_permute π) ≤ C / √n → Nonempty (HardFlag L K n) := by
  have m0 := Maass.HardSubspace₂.Permutations.meanPos_pos
  obtain ⟨γ, γ0, eγ⟩ : ∃ γ > 0, 3 * γ = Maass.HardSubspace₂.Permutations.meanPos / 24576 * c := ⟨_, by positivity, mul_div_cancel₀ _ three_ne_zero⟩
  obtain ⟨T, T0, signs⟩ := exists_signs (L := L) γ0
  refine ⟨max 1 (max C (T / γ)), le_max_left .., fun {α _ _ n r _ _ π F S} blocks apart s wide still =>
    nonempty_hardFlag s (still.trans (by gcongr; simp)) ?_⟩
  have := (mix_large F blocks apart S).trans (signs π .univ s)
  grw [← wide, ← eγ] at this
  grw [← le_max_right, ← le_max_right, inv_div, div_le_iff₀ T0]; linarith

omit [Complete L] [Nonempty κ] in
theorem displacement_ind (X : L.Sub α) {g : Mat (κ × α) (κ × α)} (h : Unimodular g) : displacement (.ind X) h ^ 2 = 2 * moved X g := by
  rw [displacement_eq, d_sq, Flag.map_ind, Flag.map_ind, Flag.d2_ind, Real.sq_sqrt dist_nonneg, dist_comm, dist_eq_two_mul_excess, (isEmb h).rk_eq]
  simp [moved, map_eq, repeats_eq, mul_div_assoc]

omit [Complete L] [Nonempty κ] in
theorem displacement_pull (e : Equiv.Perm (κ × α)) (h : Unimodular (.pull e.symm)) : displacement z h = normalisedDist (rep κ z) (move e (rep κ z)) :=
  congrArg (normalisedDist (rep κ z)) (GaussianFoundations.Flag.ext fun _ => (reindex_eq_map ..).symm)

theorem isHard_of_separating {P : Class L} (h : Separating P) : IsHard L := by
  obtain ⟨c, c0, h⟩ := h
  obtain ⟨ε, ε0, eε⟩ : ∃ ε > 0, 4 * ε = c * (c / 1000) ^ 2 := ⟨_, by positivity, mul_div_cancel₀ _ four_ne_zero⟩
  obtain ⟨M, small, M3⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).rpow_const (.inr c0.le)).eventually_le_const (u := ε)
    (by rwa [Real.zero_rpow c0.ne'])).and (eventually_ge_atTop 3)).exists
  obtain ⟨K, K1, hard⟩ := exists_constant (L := L) (c := c / 200) (by positivity) (4 * √M)
  refine ⟨K, K1, frequently_atTop.2 fun m => ⟨M * (m + 1), by nlinarith, ?_⟩⟩
  have n3 : 3 ≤ M * (m + 1) := by nlinarith
  generalize en : M * (m + 1) = n at n3
  obtain ⟨l, h, big⟩ := ((h 3 ε ε0).and_eventually (eventually_gt_atTop (n * 2 ^ (4 * n)))).exists
  obtain ⟨r, lo, hi⟩ : ∃ r, l ≤ n * ((r + 1) * 2 ^ (4 * n)) ∧ n * ((r + 1) * 2 ^ (4 * n)) ≤ 2 * l :=
    ⟨l / (n * 2 ^ (4 * n)), by linarith [Nat.lt_mul_div_succ l (show 0 < n * 2 ^ (4 * n) by positivity)], by linarith [Nat.mul_div_le l (n * 2 ^ (4 * n))]⟩
  obtain ⟨π, blocks, apart⟩ := exists_perms (α := Bits l) (Λ := Bits (4 * n)) (r := r + 1) n3 (by simp) (by simpa using Nat.pow_le_pow_right two_pos lo)
  obtain ⟨G, still⟩ := exists_still (L := L) (γ := Bits (((r + 1) * 2 ^ (4 * n) + 2) * (m + 1))) (question π).symm (m + 1) (by
    simp; rw [pow_mul]; congr 1; ring)
  have u : Unimodular (.pull G.symm) := fun N _ => by convert G.symm.bijective.comp_right (γ := N); simp; rfl
  obtain ⟨X, -, far, near⟩ := h (fun j => Fin.rec (fun j _ => Nat.casesOn j (((r + 1) * 2 ^ (4 * n) + 2) * (m + 1)) fun _ => 0) j)
    fun | ⟨0, _⟩ => .pull G.symm | ⟨j + 1, _⟩ => inside (Bits 0) (shears _ (j = 0) 1)
  have tiny {κ : Type} [Fintype κ] {g : Mat (κ × Bits l) _} (u : Unimodular g) (k : c * moved X g ≤ ε + ε) : displacement (.ind X) u ≤ c / 1000 :=
    le_of_sq_le_sq (le_of_mul_le_mul_left (by rw [displacement_ind]; linarith) c0) (by positivity)
  have scores {y : GaussianFoundations.Flag (L.Sub (Bits l))} (b : y ∈ Set.Icc (.const (-1)) (.const 1)) : y.LawSupportedIn (.Icc (-1) 1) :=
    Flag.lawSupportedIn_Icc_iff.2 ⟨by simpa [Flag.const_apply] using b.1 (-1), fun t l => by simpa [Flag.const_apply, l.not_ge] using b.2 t⟩
  have b : Flag.ind X ∈ Set.Icc (.const (-1)) (.const 1) := by
    constructor <;> intro t <;> simp only [Flag.const_apply, Flag.ind_apply] <;> split_ifs <;> first | (exfalso; linarith) | simp
  obtain ⟨S, wide⟩ := exists_wide (κ := Bits 0) (scores b) (ε := c / 1000) fun b => tiny _ (by
    cases b
    exacts [(near ⟨2, by simp⟩).trans (by simp [c0.ne', ε0.le]), (near ⟨1, by simp⟩).trans (by simp [c0.ne', ε0.le])])
  obtain ⟨z, bz, close, still⟩ := still _ b
  have : NeZero n := ⟨by omega⟩
  refine hard (S := S) blocks apart (scores bz) ?_ ?_
  · rw [← displacement_pull _ G u] at close
    replace close := close.trans (tiny u ((near ⟨0, by simp⟩).trans (add_le_add le_rfl (le_trans (Real.rpow_le_rpow (by positivity) (by
      have : 0 < (r + 1) * 2 ^ (4 * n) := by positivity
      rw [div_le_div_iff₀ (by norm_cast; omega) (by positivity)]; norm_cast
      change ((r + 1) * 2 ^ (4 * n) + 2) * (m + 1) * M ≤ _
      rw [mul_assoc, mul_comm _ M, en]; nlinarith only [hi, this]) c0.le) small))))
    have := mix_sub_le (.ind X) z (S.indicator 1)
    have one : rootMeanSquare₂ (S.indicator 1) ≤ 1 := Real.sqrt_le_one.2 (Finset.expect_le Finset.univ_nonempty fun a _ => by by_cases h : a ∈ S <;> simp [h])
    rw [normalisedDist, Nat.card_eq_fintype_card, ← d, d_comm] at close
    rw [mix_indicator, mix_indicator] at this; rw [displacement_ind] at wide
    nlinarith only [this, one, close, wide, far, c0, d_nonneg (.ind X) z]
  · have one : normalisedDist (.ind X) 0 ^ 2 ≤ 1 := pow_le_one₀ (by simp) (by simpa [normalisedDist, d] using d_zero_le (scores b))
    refine (displacement_pull z (question π).symm _).trans_le (le_of_sq_le_sq ?_ (by positivity))
    rw [div_pow, mul_pow, Real.sq_sqrt M.cast_nonneg, Real.sq_sqrt n.cast_nonneg, le_div_iff₀ (by positivity), show (n : ℝ) = M * (m + 1 : ℕ) from mod_cast en.symm]
    nlinarith only [still, one, M.cast_nonneg (α := ℝ)]

instance {L : Lin} [World L] [Arith L] : IsHard (Integers.constants L).lin := by
  obtain ⟨c, p, h⟩ := Arith.separating (L := L)
  refine isHard_of_separating (P := ⊤) ⟨c, p, fun J ε q => (h J ε q).mono fun n h k g => ?_⟩
  obtain ⟨_, x, h⟩ := h k g
  obtain ⟨X, rfl⟩ := (Integers.constants L).exists_incl x
  exact ⟨X, trivial, by simpa only [moved, ← Lax.map_right, ← Hom.map_map, Emb.excess_hom_eq] using h⟩

end

open Laurent in
instance instIsHardLinOp {L : Lin} [Tensor L] [Complete L] [Products L] [IsHard L] : IsHard (lin (Op L)) := .map (toOp (Op L)).toSitedFieldEmbedding.toEmb

end Grand.Code
