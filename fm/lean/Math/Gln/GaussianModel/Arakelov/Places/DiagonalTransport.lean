import Gln.GaussianModel.Arakelov.Places.PascalLineStrips
import Gln.GaussianModel.Arakelov.Places.DiagonalIdealPowers

noncomputable section
namespace Arakelov.Places
open GaussianFoundations Lin.Sub Filter Topology GaussianVarieties.Pascal Function RankTwoForms.Planes
open Maass (Scale AllFields)
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Sheaf (box mem_box)
open RankTwoForms.Integers.Pascal.Intrinsic (stair)
variable {τ : Scale} {L L' : Lin} {ι : Type} [Fintype ι] {ε r : ℝ} {M : Width τ} [M.Linear] {m w c : ℕ} {B B' X Y : Option Qbar → ℕ → L.Sub Unit}

def transported (B Y : Option Qbar → ℕ → L.Sub Unit) (m w c : ℕ) (A : L.Sub Unit) : L.Sub (Fin m) :=
  (coded Y m w A ⊓ (B none (c + 6)).pow _ ⊔ (diagonal B (head Y w) w c).pow _) ⊓ (Y none c).pow _

theorem code_mem {P : Class L} {S : ι → L.Sub Unit} {Q J A} (s : ∀ l, P (S l)) (q : P Q) (j : P J) (a : P A) : P (code S Q J A) :=
  P.inf (P.sup (P.inf (box_mem s) (P.comap a)) (P.pow j)) (P.pow q)

theorem coded_mem {P : Class L} {A} (y : ∀ o k, P (Y o k)) (a : P A) : P (coded Y m w A) := code_mem (fun _ => P.inf (y ..) (y ..)) (y ..) (y ..) a

theorem transported_mem {P : Class L} {A} (b : ∀ o k, P (B o k)) (y : ∀ o k, P (Y o k)) (a : P A) : P (transported B Y m w c A) :=
  P.inf (P.sup (P.inf (coded_mem y a) (P.pow (b ..))) (P.pow (diagonal_rel (I := Unit) (X := fun _ => B) (Y := fun _ => B) w c (fun _ X => P X) P.bot P.sup P.inf
    fun _ _ _ => ⟨b .., P.inf (y ..) (y ..)⟩))) (P.pow (y ..))

theorem map_transported {P : Class L} (φ : PHom P L') {A B' Y'} (b : ∀ o k, P (B o k)) (y : ∀ o k, P (Y o k)) (a : P A)
    (e : ∀ o k, (o, 0) ∈ tripod → φ (B o k) = B' o k ∧ φ (Y o k) = Y' o k) : φ (transported B Y m w c A) = transported B' Y' m w c (φ A) := by
  have d := diagonal_rel (I := Unit) (X := fun _ => B) (Y := fun _ => head Y w) (X' := B') (Y' := head Y' w) w c (fun X Z => P (X ()) ∧ φ (X ()) = Z) (by simp)
    (by simp +contextual [Class.sup]) (by simp +contextual [Class.inf]) fun o k t => by simp [head, Class.inf, b, y, e o k t, e none w (.inl rfl)]
  have s (l : Fin m) := P.inf (y none ((l + 1) * w)) (y (some 0) (l * w))
  simp (maxDischargeDepth := 8) [transported, coded, code, d, box_mem s, map_box_of_mem φ s, Class.inf, Class.sup, Class.pow, Class.comap, a, b, y, e none _ (.inl rfl),
    e (some 0) _ (.inr (.inl rfl)), e (some 1) _ (.inr (.inr rfl))]

theorem Ideals.transport [Tensor L] {E} (I : Ideals X Y (m * w) E) (mono : Monotone (X none)) (ind : ∀ o k, Indep (X o k) (Y none c)) (fit : c + 6 ≤ w) (o a) :
    code (fun l : Fin m => X none ((l + 1) * w - (c + 6)) ⊓ X (some 0) (l * w + (c + 6))) (X none (w - (c + 6))) (X (some 1) w) (X o a) ⊓ (Y none c).pow _ ≤
      code (fun l : Fin m => Y none ((l + 1) * w) ⊓ Y (some 0) (l * w)) (Y none w) (Y (some 1) (w - (c + 6))) (Y o (o.elim (a + (c + 6)) fun _ => a - (c + 6))) ⊓
        (X none (c + 6)).pow _ ⊔ (diagonal (head X w) (head Y w) w c).pow _ := by
  rintro g ⟨⟨p, low⟩, thin⟩
  have ind' o k : Apart (Y none c) (X o k) := ind o k
  obtain ⟨f, ⟨⟨s, sum⟩, thin'⟩, j, ⟨one, -⟩, eq⟩ := Lin.Sub.mem_sup.1 ((sup_inf_pow (Q := Y none c)
    (.of_apart (Class.inf _ (box_mem fun _ => Class.inf _ (ind' ..) (ind' ..)) (Class.comap _ (ind' ..)))) (.of_apart (Class.pow _ (ind' ..)))).le ⟨p, thin⟩)
  replace s := mem_box.1 s
  have le (l : Fin m) : w ≤ (l + 1) * w ∧ (l + 1) * w ≤ m * w := ⟨by nlinarith, Nat.mul_le_mul_right _ l.2⟩
  let Γ : L.Sub (Unit ⊕ Unit) := prod (X none (m * w - (c + 4)) ⊓ Y none c) (X none (c + 6)) ⊓ (E (c + 6) (m * w)).comap (.fst - .snd)
  have rel {x y} : Γ.Rel x y ↔ (x ∈ X none (m * w - (c + 4)) ⊓ Y none c ∧ y ∈ X none (c + 6)) ∧ x - y ∈ E (c + 6) (m * w) := by simp [Γ, Lin.Sub.Rel]
  have key {x y o a w'} (r : Γ.Rel x y) (h : x ∈ X o a) (l : w' ≤ m * w) (k : x ∈ X none (w' - (c + 4))) :
      y ∈ Y o (o.elim (a + (c + 6)) fun _ => a - (c + 6)) ∧ x - y ∈ diagonal (head X w') (head Y w') w' c := by
    obtain ⟨y', p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 (I.divide o a c l ⟨h, k, (rel.1 r).1.1.2⟩)
    obtain rfl : y' = y := sub_eq_zero.1 (mem_bot.1 (I.inf_le (c + 6) (mem_inf.2 ⟨sub_mem p.2 (rel.1 r).1.2, by convert sub_mem (rel.1 r).2 q.1 using 1; abel⟩)))
    exact ⟨p.1, by simpa using q.2⟩
  have mark {x y o a} (r : Γ.Rel x y) (h : x ∈ X o a) := (key r h le_rfl (rel.1 r).1.1.1).1
  have ex {x k} (h : x ∈ X none k) (l : k ≤ m * w - (c + 4)) (t : x ∈ Y none c) : ∃ y, Γ.Rel x y := by
    obtain ⟨y, p, z, q, rfl⟩ := Lin.Sub.mem_sup.1 (I.divide _ _ c le_rfl ⟨h, mono l h, t⟩)
    exact ⟨y, rel.2 ⟨⟨⟨mono l h, t⟩, p.2⟩, by simpa using q.1⟩⟩
  choose F hf using fun l => ex (s l).1 (by have := le l; omega) (mem_pow.1 thin' l)
  choose G hg using fun l => ex (mem_pow.1 low l) (by have := le l; omega) (mem_pow.1 thin l)
  refine Lin.Sub.mem_sup.2 ⟨(G · ()), ⟨mem_code.2 ⟨⟨(F · ()), mem_box.2 fun l => mem_inf.2 ⟨?_, ?_⟩, mark ?_ sum, mem_pow.2 fun l => ?_⟩, mem_pow.2 fun l => ?_⟩,
    mem_pow.2 fun l => (rel.1 (hg l)).1.2⟩, g - (G · ()), mem_pow.2 fun l => ?_, by abel⟩
  · simpa [Nat.sub_add_cancel (fit.trans (le l).1)] using mark (hf l) (s l).1
  · simpa using mark (hf l) (s l).2
  · have := sum_mem (S := Γ) (t := Finset.univ) fun l _ => hf l
    unfold Lin.Sub.Rel; convert this; ext (_ | _) <;> simp
  · exact mark (o := some 1) ((hf l).sub (hg l)) (by convert neg_mem (mem_pow.1 one l); ext; simp [← eq])
  · simpa [Nat.sub_add_cancel fit] using mark (hg l) (mem_pow.1 low l)
  exact (key (hg l) (mem_pow.1 low l) ((le l).1.trans (le l).2) (mono (by omega) (mem_pow.1 low l))).2

theorem dist_code [Ranked L] [Nonempty ι] {S S' : ι → L.Sub Unit} {Q Q' J J' A A' : L.Sub Unit} (s : ∀ l, dist (S l) (S' l) ≤ r + r) (q : dist Q Q' ≤ r) (j : dist J J' ≤ r)
    (a : dist A A' ≤ r) : dist (code S Q J A) (code S' Q' J' A') ≤ 5 * Nat.card ι * r := by
  grw [code, code, dist_inf_inf, dist_sup_sup, dist_inf_inf, dist_box_le s, dist_comap_le, dist_pow, dist_pow, q, j, a]
  have : (1 : ℝ) ≤ Nat.card ι := mod_cast Nat.card_pos
  nlinarith [dist_nonneg.trans a]

variable [World L] {W : AllFields τ L} (F G : Frame W M)

theorem rk_grid {n k : ℕ} (l : k ≤ n) : rk (grid (step F.toActs) n none k) = k / n := by
  simp [grid, rk_step, clamp, div_le_one_of_le₀ (Nat.cast_le.2 l : (k : ℝ) ≤ n), div_nonneg]

theorem rk_coded (m0 : 0 < m) (w0 : 0 < w) (A) : rk (coded (grid (step F.toActs) (m * w)) m w A) = rk A := by
  obtain ⟨k, i, -, e⟩ := exists_coded F m0 w0 (smallHeight_zero_iff.2 ⟨F.bdl_frame_kernel, le_rfl⟩)
  rw [← e, k.rk_image_eq _ i]

theorem dist_transported (dis : Disjoint F.sites G.sites) (m0 : 0 < m) (big : 6 ≤ c) (wide : w = c * (c + 6)) (o a) :
    let X := grid (step F.toActs) (m * w); let Y := grid (step G.toActs) (m * w)
    dist (coded X m w (X o a) ⊓ (Y none c).pow _) (transported (head X w) Y m w c (Y o a)) ≤ 36 / (m * w) := by
  intro X Y
  have fit : c + 6 ≤ w := by nlinarith
  have w0 : 0 < w := by omega
  have le : w ≤ m * w := by nlinarith
  have n0 : (0 : ℝ) < (m * w : ℕ) := by positivity
  have := Fin.pos_iff_nonempty.1 m0
  obtain ⟨E, I, -⟩ := exists_ideals F G dis n0
  have mono : Monotone (X none) := fun _ _ l => step_mono F (by gcongr)
  have ind {o k o' k'} : Apart (Y o' k') (X o k) := On.indep (on_step F _) (on_step G _) dis
  have ind' {o k o' k'} : Apart (X o' k') (Y o k) := Indep.symm ind
  have near (F : Frame W M) {o} {k k' : ℕ} (h : k ≤ k' + (c + 6) ∧ k' ≤ k + (c + 6)) :
      dist (grid (step F.toActs) (m * w) o k) (grid (step F.toActs) (m * w) o k') ≤ (c + 6) / (m * w : ℕ) :=
    (dist_step F o).trans (by rw [← sub_div, abs_div, abs_of_pos n0]; gcongr; rify at h; grind)
  have h := le_inf (I.transport mono (fun _ _ => ind) fit o a) inf_le_right
  have e : exc (coded X m w (X o a) ⊓ (Y none c).pow _) (transported (head X w) Y m w c (Y o a)) ≤
      5 * Nat.card (Fin m) * ((c + 6) / (m * w : ℕ)) * (rk (Y none c) + rk (X none (c + 6))) := by
    rw [mul_add]
    refine (excess_triangle₄ ..).trans (add_le_add ((excess_le_dist₂ ..).trans ?_) ((excess_mono₃ h le_rfl).trans ?_))
    · rw [dist_inf_pow (coded_mem (P := Apart _) (fun _ _ => ind) ind) (code_mem (P := Apart _) (fun _ => Class.inf _ ind ind) ind ind ind)]
      exact mul_le_mul_of_nonneg_right (dist_code (fun l => (dist_inf_inf ..).trans (add_le_add (near F (by omega)) (near F (by omega))))
        (near F (by omega)) (near F (by omega)) (near F (by omega))) (rk_nonneg _)
    refine (excess_inf_right_le ..).trans ((excess_sup_right_le ..).trans ((excess_le_dist₂ ..).trans ?_))
    rw [head, inf_eq_left.2 (mono fit), dist_inf_pow (code_mem (P := Apart _) (fun _ => Class.inf _ ind' ind') ind' ind' ind') (coded_mem (P := Apart _) (fun _ _ => ind') ind')]
    exact mul_le_mul_of_nonneg_right (dist_code (fun l => by rw [dist_self]; positivity) (near G (by omega)) (near G (by omega)) (near G (by cases o <;> simp <;> omega))) (rk_nonneg _)
  have zero : Y none c ⊓ diagonal (head X w) (head Y w) w c ≤ ⊥ := (diagonal_step G F dis.symm n0 c).1.trans' <| inf_le_inf_left _ <| by
    rw [diagonal_comm]
    exact (diagonal_rel (I := Unit) (X := fun _ => _) (Y := fun _ => _) (X' := Y) (Y' := X) w c (fun x y => x () ≤ y) le_rfl sup_le_sup inf_le_inf
      fun o k _ => ⟨inf_le_left, inf_le_left⟩).trans (Finset.sup_mono (Finset.range_mono (by omega)))
  have size {C D Q : L.Sub (Fin m)} (z : Q ⊓ D ≤ ⊥) : rk ((C ⊔ D) ⊓ Q) ≤ rk C := by
    have := (excess_mono₃ (inf_le_left (a := C ⊔ D) (b := Q)) (le_refl D)).trans (excess_sup_le₂ ..)
    rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, bot_unique z] at this; simpa using this.trans (add_le_add (excess_le_rk₂ ..) le_rfl)
  have r : rk (transported (head X w) Y m w c (Y o a)) ≤ _ := size fun x h => mem_bot.2 (funext fun l => congrFun (mem_bot.1 (zero ⟨mem_pow.1 h.1 l, mem_pow.1 h.2 l⟩)) ())
  rw [head, inf_eq_left.2 (mono fit), rk_inf_pow (coded_mem (P := Apart _) (fun _ _ => ind') ind'), rk_coded G m0 w0, show rk (Y o a) = rk (X o a) by simp only [X, Y, grid, rk_step]] at r
  grw [dist_eq_two_mul_excess, e, r, rk_inf_pow (coded_mem (P := Apart _) (fun _ _ => ind) ind), rk_coded F m0 w0, rk_grid F (fit.trans le), rk_grid G (k := c) (by omega)]
  have one := rk_le_one (X o a); generalize rk (X o a) = ρ at one
  rw [wide, Nat.card_fin]; push_cast; rify at big; field_simp; nlinarith

theorem dist_transported_le {δ} (b : ∀ o k, (o, 0) ∈ tripod → ∀ o' k', Indep (B o k) (Y o' k') ∧ Indep (B' o k) (Y o' k')) (y : rk (Y none w) = δ) (fit : c + 6 ≤ w)
    (d : ∀ o k, (o, 0) ∈ tripod → dist (B o k) (B' o k) ≤ r) (o a) :
    dist (transported B Y m w c (Y o a)) (transported B' Y m w c (Y o a)) ≤ rk (coded Y m w (Y o a)) * r + m * (w * (3 * ((w + 1) * (r * δ)))) := by
  have r0 := dist_nonneg.trans (d none 0 (.inl rfl)); have d0 := y ▸ rk_nonneg _
  have sup {n n' : ℕ} {f g : ℕ → L.Sub Unit} {e} (l : n ≤ n') (z : 0 ≤ e) (h : ∀ k < n, dist (f k) (g k) ≤ e) : dist ((Finset.range n).sup f) ((Finset.range n).sup g) ≤ n' * e := by
    grw [dist_finsetSup, Finset.sum_le_sum fun k m => h k (Finset.mem_range.1 m), ← l]; simp
  have st o (t : (o, 0) ∈ tripod) {k} (l : k ≤ w) : dist (stair B (head Y w) o o k) (stair B' (head Y w) o o k) ≤ (w + 1) * (r * δ) := mod_cast
    sup (Nat.succ_le_succ l) (by positivity) fun j _ => by
      have := dist_inf_pow ((b o j t o (k - j)).1.inf_right (b o j t none w).1) ((b o j t o (k - j)).2.inf_right (b o j t none w).2)
      simp at this; exact this.trans_le (mul_le_mul (d o j t) (y ▸ rk_mono inf_le_right) (rk_nonneg _) r0)
  have i := b none (c + 6) (.inl rfl)
  grw [transported, transported, dist_inf_inf, dist_self, add_zero, dist_sup_sup, dist_pow, dist_inf_pow_right (coded_mem (P := Apart _) (fun _ _ => (i ..).1.symm) (i ..).1.symm)
    (coded_mem (P := Apart _) (fun _ _ => (i ..).2.symm) (i ..).2.symm)]
  refine add_le_add (mul_le_mul_of_nonneg_left (d _ _ (.inl rfl)) (rk_nonneg _)) (mul_le_mul (by simp) (sup (by omega) (by positivity) fun k l => ?_) dist_nonneg (by simp))
  grw [dist_inf_inf, dist_inf_inf, st none (.inl rfl) (by omega), st (some 0) (.inr (.inl rfl)) (by omega), st (some 1) (.inr (.inr rfl)) (by omega)]; linarith

theorem bijective_diag {u : L.Map Unit Unit} (i : Bijective u) : Bijective (diag fun _ : ι => u) :=
  Lin.Map.isUnit_iff.1 ((Pi.isUnit_iff.2 fun _ => Lin.Map.isUnit_iff.2 i).map diag)

theorem image_diag_pow (u : L.Map Unit Unit) (Q : L.Sub Unit) : (diag fun _ : ι => u).image (Q.pow ι) = (u.image Q).pow ι := by
  ext y; simp only [Lin.Map.mem_image, mem_pow]
  refine ⟨fun ⟨x, m, e⟩ l => ⟨_, m l, e ▸ rfl⟩, fun h => ?_⟩
  choose x m e using h
  exact ⟨(x · ()), m, funext fun l => congrFun (e l) ()⟩

theorem exists_transport (pos : 0 < ε) : ∃ w c : ℕ, 0 < c ∧ c ≤ w ∧ ∃ η ∈ Set.Ioc 0 ε, ∀ m > 0, ∀ {M : Width τ} [M.Linear] (F G : Frame W M) (u : L.Map Unit Unit) B,
    let X := grid (step F.toActs) (m * w); let Y := grid (step G.toActs) (m * w)
    Disjoint F.sites G.sites → Bijective u → On G.sitesᶜ u.graph → (∀ o k, On G.sitesᶜ (B o k)) → (∀ o k, (o, 0) ∈ tripod → dist (u.image (head X w o k)) (B o k) ≤ η / m) →
      ∀ a, dist ((diag fun _ => u).image (coded X m w (step F.toActs a)) ⊓ (Y none c).pow _) (transported B Y m w c (step G.toActs a)) ≤ ε * rk (Y none c) := by
  obtain ⟨c, big, thin⟩ := ((eventually_ge_atTop 6).and ((tendsto_natCast_atTop_atTop.const_mul_atTop pos).eventually_ge_atTop 40)).exists
  obtain ⟨w, wide⟩ : ∃ w, w = c * (c + 6) := ⟨_, rfl⟩
  have fit : c + 6 ≤ w := by nlinarith
  have w0 : 0 < w := by omega
  refine ⟨w, c, by omega, by omega, min ε (1 / (w * (1 + 3 * w * (w + 1)))), ⟨by positivity, min_le_left ..⟩, fun m m0 M _ F G u B => ?_⟩
  intro X Y dis bij ou ob d ⟨o, t⟩
  have le : w ≤ m * w := by nlinarith
  have n0 : (0 : ℝ) < m * w := by positivity
  have ox {a} : On G.sitesᶜ (step F.toActs a) := On.compl (on_step F a) dis.symm
  have oy {a} : On G.sites (coded Y m w (step G.toActs a)) := coded_mem (fun _ _ => on_step G _) (on_step G _)
  have ind {κ μ : Type} [Finite κ] [Finite μ] {A : L.Sub κ} {A' : L.Sub μ} (a : On G.sitesᶜ A) (b : On G.sites A') : Indep A A' := (On.indep_compl b a).symm
  have inj := (bijective_diag (ι := Fin m) bij).1
  have fix {o k} : u.image (Y o k) = Y o k := image_eq_self bij.1 (ind ou (on_step G _))
  obtain ⟨a, near⟩ : ∃ a : ℕ, ∀ F : Frame W M, dist (coded (grid (step F.toActs) (m * w)) m w (step F.toActs (o, t)))
      (coded (grid (step F.toActs) (m * w)) m w (grid (step F.toActs) (m * w) o a)) ≤ 1 / (m * w) := ⟨⌊clamp t * (m * w)⌋₊, fun F => by
    obtain ⟨k, -, -, e⟩ := exists_coded F m0 w0 (smallHeight_zero_iff.2 ⟨F.bdl_frame_kernel, le_rfl⟩)
    grw [← e, ← e, k.dist_image_le, ← step_clamp_eq_step, grid, dist_step, Nat.cast_mul, sub_div' n0.ne', abs_div, abs_of_pos n0, Nat.abs_sub_floor_le (mul_nonneg (clamp_mem t).1 n0.le)]⟩
  have h := ((diag fun _ => u).dist_image_le ..).trans (dist_transported F G dis m0 big wide o a)
  have e : (diag fun _ => u).image (transported (head X w) Y m w c (Y o a)) = transported (fun o k => u.image (head X w o k)) Y m w c (Y o a) := by
    simp only [transported, image_inf inj, Lin.Map.image_sup, image_diag_pow, fix]
    congr 3
    · exact eq_of_le_of_rk_le (Lin.Map.image_le_iff.2 fun _ m => Lin.Map.mem_preimage.2 (diag_mem (ind ou oy) m)) (Lin.Map.rk_image_eq _ _ inj).ge
    exact diagonal_rel (I := Unit) (X := fun _ => _) (Y := fun _ => _) w c (fun x y => u.image (x ()) = y) (by simp) (by simp +contextual [u.image_sup])
      (by simp +contextual [image_inf bij.1]) fun o k _ => ⟨rfl, by simp only [head, image_inf bij.1, fix]⟩
  rw [e, image_inf inj, image_diag_pow, fix] at h
  have k := dist_transported_le (m := m) (Y := Y) (fun o k _ _ _ => ⟨ind (Class.HasMap.image ou (Class.inf _ ox ox)) (on_step G _), ind (ob o k) (on_step G _)⟩) (rk_grid G le) fit
    (fun o k t => (d o k t).trans (div_le_div_of_nonneg_right (min_le_right ..) (by simp))) o a
  grw [rk_coded G m0 w0, rk_le_one] at k
  replace k := k.trans_eq (show _ = (1 / (m * w) : ℝ) by push_cast; field_simp)
  have p := (dist_inf_inf ..).trans (add_le_add (((diag fun _ => u).dist_image_le ..).trans (near F)) (dist_self ((Y none c).pow (Fin m))).le)
  have q : dist (transported B Y m w c (Y o a)) (transported B Y m w c (step G.toActs (o, t))) ≤ 1 / (m * w) := by
    grw [transported, transported, dist_inf_inf, dist_sup_sup, dist_inf_inf, dist_comm, near G]; simp
  refine ((dist_triangle ..).trans (add_le_add p ((dist_triangle4 ..).trans (add_le_add_three h k q)))).trans ?_
  rw [rk_grid G (by omega)]; push_cast; field_simp; linarith

end Arakelov.Places
