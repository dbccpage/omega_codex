import Gln.GaussianModel.MaassForms.HardSubspace.Scales.SeparatingSubspace

noncomputable section
namespace GaussianFoundations.Points.Hardness
open Maass Maass.HardSubspace₂ Maass.HardSubspace₂.Scales GaussianFoundations.Galois MeasureTheory Set Lin.Sub Function
open GaussianFoundations.Flag (Integrates)
open Equiv (sumArrowEquivProdArrow)
variable {L : Lin} {β κ ρ : Type} [Finite β] [Finite κ] [Finite ρ] {a : ℝ}

section
variable [Ranked L] {X Y : L.Sub β}

def cross (g : Mat (κ × β) (κ × β)) (X Y : L.Sub β) : ℝ := exc ((X.right κ).map g) (Y.right κ) / (Nat.card κ * Nat.card β)

theorem cross_nonneg {g : Mat (κ × β) (κ × β)} : 0 ≤ cross g X Y := div_nonneg (exc_nonneg ..) (by positivity)

theorem cross_one [Nonempty β] : cross (κ := Unit) 1 X Y = 0 ↔ X ≤ Y := by
  simp [cross, excess_right₃, (card_pos β).ne']

end

variable [World L] (s : (Neutral : Class L).HasSwaps)
include s

theorem exists_downs {E' E : L.Sub Unit} {X : ℕ → L.Sub β} (e' : Neutral E') (e : Neutral E) (x : ∀ i, Neutral (X i)) (l : E' < E)
    (lo : ∀ i, E'.pow β ≤ X i) (hi : ∀ i, X i ≤ E.pow β) : ∃ Z : ℕ → L.Sub β, (∀ i, Neutral (Z i)) ∧ ∀ {κ : Type} [Finite κ] g i j,
      exc (((Z i).right κ).map g) ((Z j).right κ) = exc (((X i).right κ).map g) ((X j).right κ) / (rk E - rk E') := by
  obtain ⟨S, cS, o⟩ := exists_on_family ![E', E]
  obtain ⟨T, cT, t⟩ := exists_on_family X
  obtain ⟨c, n, d⟩ := (SubField.Rich.of_hasSwaps (k := Integers.constants L) (Integers.hasPackings le_rfl) s le_rfl).exists_cancel
    (Nullstellensatz.Constants.le_baseConstantPart e') e l cS (o 0) (o 1) cT
  refine ⟨fun i => c.down (X i), fun i => n.down e' (x i), fun {κ} _ g i j => ?_⟩
  have t i : On c.newᶜ ((X i).right κ) := Class.right _ (On.mono (t i) d.symm.subset_compl_right)
  have lo' i : E'.pow _ ≤ (X i).right κ := by simpa using right_mono (κ := κ) (lo i)
  have hi : (X i).right κ ≤ E.pow _ := by simpa using right_mono (κ := κ) (hi i)
  have this i : (c.down (X i)).right κ = c.down ((X i).right κ) := by
    ext v; simp only [mem_right, c.mem_down, sup_eq_left.2 (lo i), sup_eq_left.2 (lo' i)]; exact forall_comm
  rw [this, this, ← c.down_map (t i) hi, c.excess_down (Class.map _ (t i)) (t j), sup_eq_left.2 (lo' j),
    inf_eq_left.2 (Lin.Sub.map_le_iff.2 (hi.trans (pow_le_comap _ g)))]

variable [Nonempty ρ]

theorem exists_downs' {E' E : L.Sub ρ} {X : ℕ → L.Sub (β × ρ)} (e' : Neutral E') (e : Neutral E) (x : ∀ i, Neutral (X i)) (l : E' < E)
    (lo : ∀ i, E'.right β ≤ X i) (hi : ∀ i, X i ≤ E.right β) : ∃ Z : ℕ → L.Sub β, (∀ i, Neutral (Z i)) ∧ ∀ {κ : Type} [Finite κ] g i j,
      exc (((Z i).right κ).map g) ((Z j).right κ) = exc ((copies κ (X i)).map (g.left ρ)) (copies κ (X j)) / (rk E - rk E') := by
  obtain ⟨S, cS, o⟩ := exists_on_family ![E', E]
  obtain ⟨T, cT, t⟩ := exists_on_family X
  obtain ⟨Φ, p, b, h, f⟩ := exists_fresh_packing L ρ (cS.union cT)
  have n : Neutral Φ := ⟨b, h⟩
  have i' : Indep E' Φ := On.indep (o 0) f (by grind)
  have i : Indep E Φ := On.indep (o 1) f (by grind)
  obtain ⟨Z, z, k⟩ := exists_downs s (Neutral.pack n e') (Neutral.pack n e) (fun u => Neutral.pack (Neutral.packAlong n) (x u))
    ((pack_mono l.le).lt_of_not_ge (mt (p.packs.pack_le_iff i.base i'.base p.base_ne_bot).1 l.not_ge))
    (fun u => p.pack_right (κ := β) E' ▸ pack_mono (lo u)) fun u => p.pack_right (κ := β) E ▸ pack_mono (hi u)
  refine ⟨Z, z, fun {κ} _ g u v => ?_⟩
  have t u : On T (copies κ (X u)) := Class.reindex _ (Class.left _ (t u))
  have j : Indep (copies κ (X v)) Φ := On.indep (t v) f (by grind)
  have this u : pack (packAlong _ Φ) (copies κ (X u)) = (pack (packAlong β Φ) (X u)).right κ := (p.along _).pack_eq fun v w m => by
    rw [mem_copies, mem_right]
    exact forall_congr' fun k => ((p.along β).mem_pack_iff (mem_packAlong.2 fun b => mem_packAlong.1 m (k, b))).symm
  rw [k, ← this, ← this, ← p.pack_map g (On.indep (t u) f (by grind)), (p.along _).excess_pack_eq_mul_rank (On.indep (Class.map _ (t u)) f (by grind)).base j.base,
    p.rk_base, p.rk_pack i, p.rk_pack i', ← sub_div, ← div_eq_mul_inv, div_div_div_cancel_right₀ (card_pos ρ).ne']

theorem exists_windows {x : SubspaceFlag₂ L ρ} {Y : ℕ → SubspaceFlag₂ L (β × ρ)} (b : Scales.Bounded x) (nx : ∀ t, Neutral (x t)) (n : ∀ i t, Neutral (Y i t)) (p : 0 < a)
    (lo : ∀ i t, (x (t + a)).right β ≤ Y i t) (hi : ∀ i t, Y i t ≤ (x (t - a)).right β) :
    ∃ Z : ℕ → L.Sub β, (∀ i, Neutral (Z i)) ∧ ∀ {κ : Type} [Finite κ] g i j, Integrates
      (fun t => exc ((copies κ (Y i t)).map (g.left ρ)) (copies κ (Y j t))) (2 * a * Nat.card ρ * exc (((Z i).right κ).map g) ((Z j).right κ)) := by
  obtain ⟨B, B0, top, bot⟩ : ∃ B > 0, (∀ t ≤ a - B, x t = ⊤) ∧ ∀ t ≥ B - a, x t = ⊥ := let ⟨B, u, v⟩ := b
    ⟨|B| + a, by positivity, fun t o => top_unique (u ▸ x.antitone (by linarith [le_abs_self B])), fun t o => bot_unique (v ▸ x.antitone (by linarith [le_abs_self B]))⟩
  obtain ⟨S, cS, o⟩ := exists_on_of_separable x.antitone.stronglyMeasurable.isSeparable_range
  obtain ⟨T, cT, o'⟩ := exists_on_of_separable (.iUnion fun i => (Y i).antitone.stronglyMeasurable.isSeparable_range)
  obtain ⟨u, U, w, i, -, d, t⟩ := (Integers.hasPackings (L := L) le_rfl).exists_isUniform (cS.union cT)
  have I (c : ℝ) := Label.hasIntegral_of_antitone (u := u) (A := fun t => x (2 * B * t - B + c)) (fun _ _ _ => x.antitone (by gcongr))
    fun _ => t.off_of_disjoint (d.mono_left subset_union_left) (o _ ⟨_, rfl⟩)
  have J j := Label.hasIntegral_of_antitone (u := u) (A := fun t => Y j (2 * B * t - B)) (fun _ _ _ => (Y j).antitone (by gcongr))
    fun _ => t.off_of_disjoint (d.mono_left subset_union_right) (o' _ (mem_iUnion.2 ⟨j, _, rfl⟩))
  have sum (f : ℝ → ℝ) (l : ∀ t ≤ -B, f t = 0) (r : ∀ t > B, f t = 0) : ∫ t in 0..1, f (2 * B * t - B) = (∫ t, f t) / (2 * B) := by
    rw [intervalIntegral.integral_comp_mul_sub f (by positivity), intervalIntegral.integral_eq_integral_of_support_subset, smul_eq_mul, inv_mul_eq_div]
    exact fun t n => ⟨lt_of_not_ge fun o => n (l _ (by linarith)), le_of_not_gt fun o => n (r _ (by linarith))⟩
  have le := (I a).le (I (-a)) fun _ => x.antitone (by linarith)
  have e := (w.exc_eq_intervalIntegral (I (-a)) (I a)).trans <| sum (fun t => exc (x (t + -a)) (x (t + a))) (fun t o => by simp [top (t + a) (by linarith)])
    fun t o => by simp [bot (t + -a) (by linarith)]
  rw [excess_of_ge₂ le, (((x.shift a).integrates_rk_sub (x.shift (-a))).congr (v := 2 * a * Nat.card ρ) (g := fun t => exc (x (t + -a)) (x (t + a)))
    (fun t => by rw [excess_of_ge₂ (x.antitone (by linarith))]; simp [sub_eq_add_neg]) (by simp; ring)).2] at e
  have r := card_pos ρ
  obtain ⟨Z, z, k⟩ := exists_downs' s ((I a).mem closed_neutral i fun _ => nx _) ((I (-a)).mem closed_neutral i fun _ => nx _)
    (fun j => (J j).mem closed_neutral i fun _ => n _ _) (le.lt_of_ne fun h => by rw [h, sub_self] at e; exact e.not_lt (by positivity))
    (fun j => (I a).right.le (J j) fun _ => lo ..) fun j => (J j).le (I (-a)).right fun _ => hi ..
  refine ⟨Z, z, fun {κ} _ g i j => ⟨?_, ?_⟩⟩
  · have c : Continuous fun X : L.Sub (β × ρ) × L.Sub (β × ρ) => exc ((copies κ X.1).map (g.left ρ)) (copies κ X.2) := by fun_prop
    refine ((((Y i).integrates_dist 0).add ((Y j).integrates_dist 0)).1.const_mul (Nat.card κ)).mono'
      (c.comp_stronglyMeasurable ((Y i).antitone.stronglyMeasurable.prodMk (Y j).antitone.stronglyMeasurable)).aestronglyMeasurable (.of_forall fun t => ?_)
    have z : (copies κ ((0 : SubspaceFlag₂ L _) t)).map (g.left ρ) ≤ copies κ ((0 : SubspaceFlag₂ L _) t) := by rw [GaussianFoundations.Flag.zero_apply]; split <;> simp
    rw [Real.norm_of_nonneg (exc_nonneg ..), mul_add, ← dist_copies, ← dist_copies, dist_comm (copies κ (Y j t))]
    exact (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_rfl z).trans ((excess_map_le₃ ..).trans (excess_le_dist₂ ..))) (excess_le_dist₂ ..))
  have K j : u.HasIntegral (fun t => copies κ (Y j (2 * B * t - B))) (copies κ _) := (J j).left.comap _
  rw [k, e, w.exc_eq_intervalIntegral ((K i).map _) (K j)]
  erw [sum (fun t => exc ((copies κ (Y i t)).map (g.left ρ)) (copies κ (Y j t)))]
  · field_simp
  · intro t o; have := lo j t; rw [top _ (by linarith), right_top, top_le_iff] at this; simp [this]
  · intro t o; have := hi i t; rw [bot _ (by linarith), right_bot, le_bot_iff] at this; simp [this]

variable {A P : Type} [Finite A] [Finite P]

theorem exists_shifts {y : SubspaceFlag₂ L (P → Bool)} (b : Scales.Bounded y) (n : ∀ t, Neutral (y t)) (e₀ : A ↪ P) (p : 0 < a) {σ : ℕ → ℝ} (mono : Monotone σ)
    (small : ∀ i, σ i ∈ Icc 0 a) : ∃ X : ℕ → L.Sub (A → Bool), (∀ i, Neutral (X i)) ∧ Antitone X ∧
      (∀ i, tail (ex y (range e₀)) 0 ≤ 4 * a * cross (.pull Prod.swap) (X i) (X i) + 2 * tail (ex y (range e₀)) a) ∧
      ∀ {B : Type} [Finite B] (e : B ⊕ A ↪ P) (g l), (∀ a, e (.inr a) = e₀ a) → (∀ t, ∀ v ∈ y t, (onBits e g).app v ∈ y (t - l)) →
        ∀ i j, j ≤ i → 2 * a * cross g (X i) (X j) ≤ tail (ex y (range fun b => e (.inl b))) ((σ i - σ j - l) / 2) := by
  let two (e : P ↪ A ⊕ P) := (y.map (push e)).map (rename (sumArrowEquivProdArrow ..))
  have x t : two .inr t = (y t).right _ := rename_push_inr _
  have m e t : Neutral (two e t) := Class.reindex _ (Class.left _ (Class.reindex _ (Class.left _ (n t))))
  let Y := clip (two (out e₀)) (two .inr) a
  obtain ⟨X, m, I⟩ := exists_windows s (Y := fun i => Y.shift (-σ i)) (a := 2 * a) b n (fun i t => by rw [GaussianFoundations.Flag.shift_apply, clip_apply]; in_class) (by positivity)
    (fun i t => by rw [← x, GaussianFoundations.Flag.shift_apply]; exact le_trans ((two _).antitone (by linarith [(small i).2])) (apply_add_le_clip p.le _))
    fun i t => by rw [← x, GaussianFoundations.Flag.shift_apply]; exact (clip_le _).trans ((two _).antitone (by linarith [(small i).1]))
  replace I {B : Type} [Finite B] [Nonempty B] (g : Mat (B × _) _) i j : Integrates (fun t => exc ((copies B (Y (t + (σ i - σ j)))).map (g.left _)) (copies B (Y t)))
      (Nat.card ((B × (A → Bool)) × (P → Bool)) * (4 * a * cross g (X i) (X j))) := by
    refine (integrates_shift (I g i j) (-σ j)).congr (fun t => by simp only [GaussianFoundations.Flag.shift_apply]; congr 4 <;> ring_nf) ?_
    have := card_pos (A → Bool); have := card_pos B
    simp only [cross, Nat.card_prod, Nat.cast_mul]; field_simp; ring
  let three {B : Type} [Finite B] (e : P ↪ (B ⊕ A) ⊕ P) := (y.map (push e)).map (rename triple)
  let f B : P ↪ (B ⊕ A) ⊕ P := (out e₀).trans (.sumMap .inr (.refl P))
  have c B [Finite B] t : copies (B → Bool) (two (out e₀) t) = three (f B) t := (copies_rename _).trans (congrArg _ (push_push ..))
  refine ⟨X, m, fun j i l => cross_one.1 ?_, fun i => ?_, fun {B} _ e g l es h i j o => ?_⟩
  · have := (I (B := Unit) 1 i j).unique .zero fun t => excess_eq_zero₂.2 <| Lin.Sub.map_le_iff.2 fun v m => by
      simpa using (copies Unit).mono (Y.antitone (le_add_of_nonneg_right (sub_nonneg.2 (mono l)))) m
    simpa only [mul_eq_zero, (card_pos _).ne', p.ne', four_ne_zero, false_or] using this
  · have J := integrates_tail (three ((f A).trans ((Equiv.sumComm A A).sumCongr (.refl P)).toEmbedding)) (three (f A)) 0
    have K := (integrates_tail (two .inr) (two (out e₀)) a).add (integrates_tail' (two (out e₀)) (two .inr) a)
    simp only [two, gap_rename, (apart_out e₀).gap_eq, (apart_out e₀).symm.gap_eq] at K
    rw [gap_rename, Apart.gap_eq (S := range e₀)] at J
    · refine le_of_mul_le_mul_left ((J.le ((I (.pull Prod.swap) i i).add (K.mul (Nat.card (A → Bool)))) fun t => ?_).trans_eq ?_) (card_pos _)
      · refine le_trans (b := mapExcess ((Mat.pull Prod.swap).left _) (copies _ (two (out e₀) t))) ?_ ?_
        · simp only [c, mapExcess, three, GaussianFoundations.Flag.map_apply, swap_rename, push_push, add_zero, le_rfl]
        grw [mapExcess_le_add_dist _ _ (copies _ (Y t)), dist_copies, dist_comm, dist_clip_le p.le, sub_self, add_zero, mapExcess]
      simp only [Nat.card_prod, Nat.cast_mul]; ring
    intro p q
    obtain ⟨p, rfl⟩ | u := em (p ∈ range e₀) <;> obtain ⟨q, rfl⟩ | v := em (q ∈ range e₀) <;> simp (disch := assumption) [f, out_off, -mem_range]
    all_goals grind
  have A : Scales.Apart (range fun b => e (.inl b)) (f B) (out e) := by
    have k p (u : p ∉ range e) : out e₀ p = .inr p := out_off fun ⟨a, h⟩ => u ⟨_, (es a).trans h⟩
    have j b : out e₀ (e (.inl b)) = .inr (e (.inl b)) := out_off (by simp [← es])
    have i a : out e₀ (e (.inr a)) = .inl a := by simp [es]
    intro p q; clear es
    obtain ⟨p | p, rfl⟩ | u := em (p ∈ range e) <;> obtain ⟨q | q, rfl⟩ | v := em (q ∈ range e) <;>
      simp only [f, Embedding.trans_apply, i, j, out_at] <;> simp (disch := assumption) [k, out_off] <;> grind
  replace I := I g i j
  obtain ⟨b, k, pos⟩ : ∃ b, σ i - σ j = b + l + b ∧ 0 ≤ b + l + b := ⟨(σ i - σ j - l) / 2, by ring, by linarith [mono o]⟩
  have J := (integrates_shift (integrates_tail (three (f B)) (three (out e)) b) (b + l)).add (integrates_tail (three (out e)) (three (f B)) b)
  rw [gap_rename, gap_rename, A.gap_eq, A.symm.gap_eq, ← mul_add] at J
  rw [show (σ i - σ j - l) / 2 = b by linarith]; rw [k] at I
  suffices _ by linarith [le_of_mul_le_mul_left (I.le J this) (card_pos _)]
  intro t
  have w : (copies _ (Y (t + (b + l + b)))).map (g.left _) ≤
      ((three (f B) (t + (b + l) + b)).map (g.left _) ⊔ copies _ ((y (t + a)).right _)) ⊓ copies _ ((y (t - a)).right _) := by
    have z {u v} (o : u ≤ v) := (map_copies_le g (y v)).trans ((copies _).mono (right_mono (y.antitone o)))
    rw [clip_apply, x, x, copies, spread_inf, spread_sup, ← copies, c, ← add_assoc]
    exact le_inf ((map_mono _ inf_le_left).trans ((Lin.Sub.map_sup ..).trans_le (sup_le_sup_left (z (by linarith)) _)))
      ((map_mono _ inf_le_right).trans (z (by linarith)))
  grw [w, clip_apply, x, x, copies, spread_inf, spread_sup, ← copies, excess_inf_right_le, excess_sup_right_le, c]
  refine (excess_triangle₄ ..).trans (add_le_add (excess_map_le₃ ..) (excess_mono₃ ?_ le_rfl))
  exact map_rename_le (by simpa only [← add_assoc, add_sub_cancel_right] using h (t + (b + l)))

end GaussianFoundations.Points.Hardness
