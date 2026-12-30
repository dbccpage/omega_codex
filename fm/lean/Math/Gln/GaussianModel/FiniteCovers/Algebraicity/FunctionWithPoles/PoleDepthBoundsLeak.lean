import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.OneVariableLattice

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Poles
open Carrier Model Index Set

variable {I : Index} {X : Primes} {R : Carrier I} {L : MarkedPrimeParameters I X} (D : Poles L) (T : Theory I X) {a e v H H' ξ : I.K}
  {K : T.gen.Noise (int I)} {q : I.P}

def miss (K : T.gen.Noise (int I)) (a : I.K) (γ : Option X.G) (q : I.P) : I.K :=
  (T.marking₂ q γ (D.step a).log).gap (T.deep (T.loc.β (L.w + L.m)) (share a)) (q.ofSize L.m • T.loc.β L.w ⊔ T.hat K)

@[fun_prop] theorem internal_miss (K a γ) : Internal (D.miss T K a γ) := by unfold miss; fun_prop

def Tight (K : T.gen.Noise (int I)) (a e : I.K) : Prop := D.depth a * D.Q.family.mean (D.miss T K a none) ≤ e

def ys (t : I.K) : T.gen.Noise D.Vars := ((T.gen.β (L.w + t)).conj X).map (.inl _ _)

theorem ys_le_gen_box_widths (t) : D.ys T t ≤ T.gen.box D.widths t := by rw [box_eq]; exact le_sup_left

variable (ha : 0 < a) (g : R.Hom D.Res) (w : R.Widths) {Y : T.gen.Noise R} {Z : T.gen.Noise (R.prod D.Vars)}

theorem gap_fits_le {W γ} (hK : K.map ((Hom.inr _ _).comp (D.inK q)) ≤ Z) (hW : (T.gen.β W).map ((Hom.inr _ _).comp (D.inY γ)) ≤ Z)
    (r : T.loc.Rank) (S) :
    r.gap ((T.deep (T.hat Y) (share a)).map (.inl _ _)) (T.fits ((D.total ha g w).mark none γ) q (Y.map (.inl _ _) ⊔ Z) ⊔ T.hat Z) ≤
      r.gap ((T.deep (T.hat Y) (share a)).map ((D.res q).comp g))
        ((q.ofSize L.m • T.loc.β W ⊔ T.hat K) ⊔ q.ofSize L.m • T.deep S (share a)) := by
  refine r.nearly_app_mem.1 ((r.nearly_app_mem.2 le_rfl).mono le_rfl fun x hx h => ?_)
  simp only [Noise.mem_sup, Noise.mem_smul, T.mem_deep, Hom.comp_app] at h hx
  obtain ⟨_, ⟨_, ⟨y, hy, rfl⟩, k, hk, rfl⟩, _, ⟨z, ⟨-, hz⟩, rfl⟩, e⟩ := h
  have m : couple 0 (D.inY γ y + D.inK q k) ∈ T.hat Z := by
    simpa using add_mem (T.hat_map hW (Noise.app_mem_map _ (T.hat_beta W ▸ hy))) (T.hat_map hK (Noise.app_mem_map _ hk))
  refine Noise.mem_sup.2 ⟨couple x (D.inY γ y + D.inK q k), (D.mem_fits_total T ha g w).2 ⟨?_, hx.2, ?_, -y - z, ?_⟩,
    _, neg_mem m, by simp⟩
  · simpa using add_mem (T.hat_map (le_sup_left (b := Z)) (Noise.app_mem_map (.inl _ _) hx.1)) (T.hat_mono le_sup_right m)
  · convert T.app_mem_O (D.inK q) (sub_mem (T.app_mem_O (D.res q) (T.app_mem_O g hx.2)) (T.smul_mem_O (q.ofSize L.m) hz)) using 1
    rw [← e]; simpa using add_comm _ _
  · rw [← e]; simp; module

theorem add_exact (hY : T.Ht ξ Y H) (hZ : T.Ht ξ Z H') (h : ∀ q ∈ D.Q, ∀ r ∈ Y, couple 0 (D.inK q (D.res q (g r))) ∈ Z) :
    ∃ H₂, T.Ht ξ (Y.map (.inl _ _) ⊔ Z) H₂ ∧
      T.gain (D.total ha g w) ξ Z + H₂ ≤ T.gain (D.total ha g w) ξ (Y.map (.inl _ _) ⊔ Z) + H + H' := by
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := (D.block_total ha g w).enter (D.maps_inl ha g w) hY hZ (fun _ => 0) (by fun_prop) fun q hq => by
    refine (Finset.sum_nonpos fun γ _ => ?_).trans (mul_zero _).ge
    refine (D.gap_fits_le T ha g w (K := Y.map ((D.res q).comp g)) (W := 0) ?_ (by simp [β_nonpos]) _ ⊥).trans
      (Rank.gap_of_le _ (le_sup_of_le_left (le_sup_of_le_right ((Noise.map_mono T.deep_le).trans (T.map_hat_le ..))))).le
    simpa [Noise.map_le_iff] using h q hq
  simp only [gain_zero, Family.mean_const] at le
  exact ⟨H₂, h₂, by linarith [h₁.nonneg]⟩

include D ha in
theorem deep_le_sup {W} (h : 0 ≤ W) : T.deep (T.loc.β W) (share a) ≤
    T.deep (T.loc.β (L.w + L.m)) (share a) ⊔ q.ofSize L.m • T.deep (T.loc.β W) (share a) :=
  (T.deep_divide (q.ofSize_ne_zero L.m) (D.block_sub ha).nonneg (D.block_sub ha).lt.le h).trans
    (sup_le_sup_right (T.deep_mono (β_mono (by simp [L.w_pos.le])) le_rfl) _)

theorem add_res (tight : D.Tight T K a e) (hY : T.Ht 0 Y H) (hZ : T.Ht 0 Z H')
    (hK : ∀ q ∈ D.Q, K.map ((Hom.inr _ _).comp (D.inK q)) ≤ Z) (hW : ∀ γ, (T.gen.β L.w).map ((Hom.inr _ _).comp (D.inY γ)) ≤ Z) :
    ∃ H₂, T.Ht 0 (Y.map (.inl _ _) ⊔ Z) H₂ ∧
      T.gain (D.total ha g w) 0 Z + H₂ ≤ T.gain (D.total ha g w) 0 (Y.map (.inl _ _) ⊔ Z) + H + H' + e := by
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := (D.block_total ha g w).enter (D.maps_inl ha g w) hY hZ (D.miss T K a none) (by fun_prop) fun q hq => by
    rw [miss, T.gap_none, zero_add, ← D.log_step ha]
    obtain ⟨W, pos, h⟩ := le_β ((T.hat Y).map ((D.res q).comp g))
    refine Finset.sum_le_sum fun γ _ => (D.gap_fits_le T ha g w (hK q hq) (hW γ) _ (T.loc.β W)).trans ?_
    refine (Rank.gap_mono _ (le_trans ?_ (D.deep_le_sup T ha (q := q) pos)) le_rfl).trans ((Rank.gap_sup_sup ..).trans (by simp))
    exact Noise.map_le_iff.2 fun x m => T.mem_deep.2 ((T.mem_deep.1 m).imp (Noise.map_le_iff.1 h x) (T.app_mem_O _))
  simp only [gain_zero] at le
  exact ⟨H₂, h₂, by unfold Tight at tight; linarith [h₁.nonneg]⟩

theorem height_sup_image_lattice_bound (t v) (hZ : T.Ht ξ Z H) : ∃ H₂, T.Ht ξ ((D.ys T t).map (.inr _ _) ⊔ Z) H₂ ∧
    T.gain (D.total ha g w) ξ Z - H + v * T.rk.dim Z ≤ T.gain (D.total ha g w) ξ ((D.ys T t).map (.inr _ _) ⊔ Z) - H₂ +
      v * T.rk.dim ((D.ys T t).map (.inr _ _) ⊔ Z) + Fintype.card X.G * T.h1 (D.line ha) (L.w + t) v := by
  classical
  rw [ys, Noise.conj_eq_sup, ← Finset.card_univ]
  induction (Finset.univ : Finset X.G) using Finset.induction with
  | empty => exact ⟨H, by simpa⟩
  | insert σ s h ih =>
    obtain ⟨H', hZ, ih⟩ := ih
    have e : (((T.gen.β (L.w + t)).map (Conj.put σ)).map (.inl _ D.Res)).map (.inr R _) =
        (T.gen.β (L.w + t)).map ((Hom.inr _ _).comp (D.inY σ)) := by
      simp only [Noise.map_map]; exact Noise.map_congr (by simp)
    rw [Finset.sup_insert, Noise.map_sup, Noise.map_sup, sup_assoc, e, Finset.card_insert_of_notMem h, Nat.cast_succ]
    have m := (D.maps_inr ha g w).comp (D.maps_base ha.le 0 D.widths (D.inY σ))
    rw [one_mul] at m
    obtain ⟨H₁, H₂, h₁, h₂, le⟩ := (D.block_total ha g w).enter m (.β (L.w + t)) hZ (fun _ => 0) (by fun_prop) fun q hq => by
      refine (Finset.sum_nonpos fun γ _ => (Rank.gap_of_le _ (Noise.map_le_iff.2 fun x m => ?_)).le).trans (mul_zero _).ge
      rw [T.mem_deep] at m
      rw [Hom.comp_app, Hom.inr_app]
      exact Noise.mem_sup_left ((D.mem_fits_total T ha g w).2 ⟨T.hat_map le_sup_left (Noise.mem_map.2 ⟨x, m.1, by simp⟩),
        zero_mem _, by simpa using D.obeys_of_mem T (q := q) (γ := γ) (T.app_mem_O (D.inY σ) m.2) (by simp)⟩)
    have l := T.le_h1 (D.line ha) (t := L.w + t) v (Noise.pull_le.trans (by simp)) h₁
    rw [← T.gain_box _ _ ξ] at l
    simp only [base_width, box_zero, Family.mean_const, ← Rank.gap_map_eq, Rank.gap] at l le
    exact ⟨H₂, h₂, by linarith⟩

theorem add_all (tight : D.Tight T K a e) {t} (ht : 0 ≤ t) (r v) (hZ : T.Ht 0 Z H)
    (hK : ∀ q ∈ D.Q, K.map ((Hom.inr _ _).comp (D.inK q)) ≤ Z) : ∃ H₂, T.Ht 0 ((T.gen.box w r).prod (D.ys T t) ⊔ Z) H₂ ∧
    T.gain (D.total ha g w) 0 Z - H ≤ T.gain (D.total ha g w) 0 ((T.gen.box w r).prod (D.ys T t) ⊔ Z) - H₂ +
      v * T.rk.gap ((D.ys T t).map (.inr _ _)) Z + Fintype.card X.G * T.h1 (D.line ha) (L.w + t) v + e := by
  obtain ⟨H₁, h₁, l₁⟩ := D.height_sup_image_lattice_bound T ha g w t v hZ
  obtain ⟨H₂, h₂, l₂⟩ := D.add_res T ha g w tight (.box w r) h₁ (fun q h => le_sup_of_le_right (hK q h)) fun γ =>
    le_sup_of_le_left (Noise.map_le_iff.2 fun x h => by
      simp [ys, -Conj.get_put, Conj.get_put_mem (β_mono (le_add_of_nonneg_right ht) h)])
  rw [Noise.prod, sup_assoc, Rank.gap]
  exact ⟨H₂, h₂, by linarith⟩

variable {K₁ K' : T.gen.Noise (int I)} {W r : I.K}

include ha in
theorem gap_zeros (one : 1 ≤ a) (hW : L.w ≤ W) (le : K ≤ K₁) (h₁ : K₁ ≤ T.gen.β (W + L.m)) (h' : K' ≤ T.gen.β W)
    (mul : q.ofSize L.m • K' ≤ K₁) (γ) :
    (T.marking₂ q γ (D.step a).log).gap ((T.loc.β W).pull (q.ofSize L.m • .id _) (T.hat K₁)) (T.hat K' ⊔ T.deep (T.loc.β W) (share a)) ≤
      share a * (T.rk.dim K₁ - L.m - T.rk.dim K') + D.miss T K a γ q := by
  have B := D.block_sub ha
  have pos := L.w_pos.le.trans hW
  have pos' := add_nonneg pos L.m_pos.le
  have half : share a ≤ 1 - share a := by unfold share; field_simp; nlinarith
  have box (M : Model I) : q.ofSize L.m • M.β W ≤ M.β (W + L.m) := smul_β_le (by simp)
  have hS := sup_le (box T.loc) (T.hat_le_β h₁)
  have e₁ := T.gap_deep q γ (D.step a).log (box T.gen) h₁ B.nonneg B.lt.le le_rfl
  have e₂ := T.coker_deep q γ (D.step a).log (Y := T.gen.β (W + L.m)) (q.ofSize L.m • T.loc.β W ⊔ T.hat K₁) (by rwa [T.hat_beta])
    (sub_nonneg.2 B.lt.le) (sub_le_self _ B.nonneg)
  have c (r : T.loc.Rank) := r.gap_of_ge hS
  set r := T.marking₂ q γ (D.step a).log
  set S := q.ofSize L.m • T.loc.β W ⊔ T.hat K₁
  have l₁ : r.gap (T.deep (T.loc.β (W + L.m)) (1 - share a)) S ≤ D.miss T K a γ q := by
    refine (r.gap_mono (Y' := T.deep (T.loc.β (L.w + L.m)) (share a) ⊔ S) (Noise.le_iff.2 fun x h => ?_) le_rfl).trans
      ((r.gap_sup_le ..).trans ?_)
    · obtain ⟨y, hy, z, hz, rfl⟩ := Noise.mem_sup.1 (D.deep_le_sup T ha (q := q) pos' (T.deep_mono le_rfl half h))
      obtain ⟨z, -, rfl⟩ := Noise.mem_smul.1 hz
      refine Noise.add_mem_sup hy (Noise.mem_sup_left (Noise.smul_mem_smul _ ?_))
      simpa using cancel (q.ofSize_ne_zero _) ((add_mem_cancel_left (β_mono (by linarith) (T.deep_le hy))).1 (T.deep_le h))
    · rw [r.gap_self, add_zero]
      exact r.gap_mono le_rfl (sup_le_sup (Noise.smul_mono (β_mono hW)) (T.hat_mono le))
  have l₂ := r.gap_triangle (T.loc.β (W + L.m)) (S ⊔ T.deep (T.loc.β (W + L.m)) (1 - share a)) S
  have l₃ := r.gap_sup_le S (T.deep (T.loc.β (W + L.m)) (1 - share a)) S
  have e₃ := r.gap_sup ((T.loc.β W).pull (q.ofSize L.m • .id _) (T.hat K₁)) (T.hat K') (T.deep (T.loc.β W) (share a))
  have i {Z} (h : Z ≤ T.loc.β W) : Z ⊓ T.deep (T.loc.β W) (share a) = T.deep Z (share a) := by
    ext x; have := @h x; simp only [Noise.mem_inf, T.mem_deep]; tauto
  rw [sup_eq_left.2 (Noise.le_pull_iff.2 ⟨T.hat_le_β h', T.smul_hat_le mul⟩), r.gap_eq _ (T.deep ..), r.gap_eq _ (T.deep ..),
    i Noise.pull_le, i (T.hat_le_β h'), T.dim_deep _ _ _ _ B.nonneg B.lt.le, T.dim_hat] at e₃
  rw [T.deep_one, sup_bot_eq, r.gap_map_eq, T.hat_beta, T.dim_deep_β _ _ _ B.nonneg B.lt.le pos, Rank.gap, T.dim_hat,
    show (T.deep (T.loc.β W) (share a)).pull (q.ofSize L.m • .id _) (T.hat K₁) =
      T.deep ((T.loc.β W).pull (q.ofSize L.m • .id _) (T.hat K₁)) (share a) by ext; simp [and_right_comm], ← Noise.smul_def] at e₁
  have e₄ := r.dim_pull (T.loc.β W) (T.hat K₁) (q.ofSize L.m • .id _)
  rw [← Noise.smul_def, r.dim_β pos, T.dim_hat] at e₄
  rw [T.hat_beta, c, Rank.dim_β _ pos'] at e₂
  rw [c, r.dim_β pos'] at l₂
  rw [r.gap_self] at l₃
  linarith

theorem polar (one : 1 ≤ a) (tight : D.Tight T K a e) (hW : L.w ≤ W) (le : K ≤ K₁) (h₁ : K₁ ≤ T.gen.β (W + L.m)) (h' : K' ≤ T.gen.β W)
    (mul : ∀ q : I.P, q.ofSize L.m • K' ≤ K₁) (hr : T.rk.dim K₁ - L.m - T.rk.dim K' ≤ r) (pos : 0 ≤ r) {Y : T.gen.Noise D.Vars} {σ}
    (hy : Y.map (D.y σ) ≤ T.gen.β W) (hk : ∀ q ∈ D.Q, Y.map (D.k q) ≤ K₁) (hY : T.Ht 0 Y H) (hZ : T.Ht 0 K' H') :
    ∃ H₁ H₂, T.Ht 0 (Y.pull (D.y σ) K') H₁ ∧ T.Ht 0 (Y.map (D.y σ) ⊔ K') H₂ ∧
      T.gain (D.sub ha) 0 Y + T.gain (D.line ha) 0 K' + H₁ + H₂ ≤
        T.gain (D.sub ha) 0 (Y.pull (D.y σ) K') + T.gain (D.line ha) 0 (Y.map (D.y σ) ⊔ K') + H + H' + (e + D.depth a * r) := by
  have B := D.block_sub ha
  obtain ⟨H₁, H₂, f, k₁, k₂, hf, l, k⟩ := B.leave (D.maps_base ha.le D.widths 0 (D.y σ)) hY hZ
  suffices D.Q.family.mean f ≤ r + D.Q.family.mean (D.miss T K a none) from
    ⟨H₁, H₂, k₁, k₂, by unfold Tight at tight; linarith [mul_le_mul_of_nonneg_left this B.pos.le]⟩
  refine (Family.mean_mono _ (g := fun q => r + D.miss T K a none q) fun q hq => ?_).trans (by rw [Family.mean_add _]; simp)
  refine le_of_mul_le_mul_left ((k q).trans (le_trans (Finset.sum_le_sum (g := fun γ => r + D.miss T K a (some γ) q) fun γ _ => ?_)
    (by simp [Finset.sum_add_distrib, mul_add, miss, T.gap_none]))) (X.card_pos I)
  rw [zero_add, ← D.log_step ha]
  set F := (T.fits ((D.sub ha).mark none γ) q Y).map (D.y σ)
  have hF : F ≤ T.hat (Y.map (D.y σ) ⊔ K') := (Noise.map_mono fun _ h => (T.mem_fits.1 h).1).trans (T.hat_map le_sup_left)
  have l₀ := D.gap_zeros T ha one hW le h₁ h' (mul q) γ
  have l₁ := T.gap_deep_hat q γ (D.step a).log B.nonneg B.lt.le (Y.map (D.y σ)) K'
  set ρ := T.marking₂ q γ (D.step a).log
  set S := T.hat K' ⊔ T.deep (T.loc.β W) (share a)
  have i₁ : F ⊓ S ≤ T.deep (T.hat (Y.map (D.y σ) ⊔ K')) (share a) ⊔ T.hat K' := Noise.le_iff.2 fun x h => by
    obtain ⟨h, k⟩ := Noise.mem_inf.1 h
    obtain ⟨y, hy, z, hz, rfl⟩ := Noise.mem_sup.1 k
    exact add_comm z y ▸ Noise.add_mem_sup
      (T.mem_deep.2 ⟨(add_mem_cancel_left (T.hat_mono le_sup_right hy)).1 (hF h), (T.mem_deep.1 hz).2⟩) hy
  have i₂ : F ≤ (T.loc.β W).pull (q.ofSize L.m • .id _) (T.hat K₁) ⊔ S := Noise.map_le_iff.2 fun x mem => by
    obtain ⟨h, o, z, e⟩ := (D.mem_fits_sub T ha).1 mem
    have my : D.y σ x ∈ T.loc.β W := T.hat_beta W ▸ T.hat_map hy (Noise.app_mem_map _ h)
    obtain rfl | ne := eq_or_ne σ γ
    · rw [sub_zero] at e
      have mk : q.ofSize L.m • z ∈ T.hat K₁ := e ▸ T.hat_map (hk q (D.Q.mem_family.1 hq)) (Noise.app_mem_map _ h)
      have mz : z ∈ T.loc.β W := by simpa using cancel (q.ofSize_ne_zero _) (T.hat_le_β h₁ mk)
      refine Noise.mem_sup.2 ⟨-z, neg_mem (by simp [mz, mk]), z + D.y σ x, Noise.mem_sup_right
        (T.mem_deep.2 ⟨add_mem mz my, T.mem_O_of_smul (q.ofSize_ne_zero L.m) (add_mem mz my) ?_⟩), by simp⟩
      simpa [← e] using T.app_mem_O (D.k q) o
    · exact Noise.mem_sup_right (Noise.mem_sup_right (T.mem_deep.2 ⟨my, by simpa [ne] using T.app_mem_O (D.y σ) o⟩))
  have l₂ := (ρ.gap_mono i₁ le_rfl).trans (ρ.gap_sup_le _ _ (T.hat K'))
  have l₃ := (ρ.gap_mono i₂ le_rfl).trans (ρ.gap_sup_le _ _ S)
  have l₄ := ρ.gap_inf F S (T.hat K')
  rw [inf_eq_right.2 le_sup_left] at l₄
  rw [ρ.gap_self] at l₂ l₃
  linarith [mul_le_mul_of_nonneg_left hr B.nonneg, mul_le_of_le_one_left pos B.lt.le]

variable {μ t : I.K}

theorem gap_y_le (one : 1 ≤ a) (tight : D.Tight T K a e) (hK : K ≤ T.piece (D.line ha) (L.w + L.m) 0 0) (bd : D.Bounds T ha μ)
    (ht : 0 ≤ t) {J : I.N} (hJ : 0 < J) (wide : t + J.val * L.m ≤ L.w) {g} (hg : D.step a < g) (hv : 0 ≤ v) (σ) :
    g * T.rk.gap ((T.piece (D.sub ha) t 0 v).map (D.y σ)) (T.piece (D.line ha) (L.w + t + J.val * L.m) 0 (v + 2 * g)) ≤
      e + D.depth a * (μ / J.val) := by
  have pJ := N.val_pos.2 hJ; have pg := (D.step_pos ha).trans hg; have pm := L.m_pos
  obtain ⟨d, pd, rfl⟩ : ∃ d, 0 < d ∧ J.val * d = g := ⟨_, div_pos pg pJ, mul_div_cancel₀ _ pJ.ne'⟩
  obtain ⟨j, lt, fall⟩ := J.exists_small_fall
    (fun j => T.corank (D.line ha) (L.w + t + j.val * L.m) 0 (v + J.val * d + j.val * d)) hJ
  simp only [N.val_zero, zero_mul, add_zero, N.val_add, N.val_one, add_one_mul, ← add_assoc] at fall
  have jm := mul_nonneg j.val_nonneg pm.le; have jd := mul_nonneg j.val_nonneg pd.le
  have c₀ := bd.corank_le (w := L.w + t) (v := v + J.val * d) 0 ⟨by linarith, by linarith [mul_pos pJ pm]⟩ (by linarith)
  replace fall := (le_div_iff₀' pJ).2 (fall.trans ((sub_le_self _ (T.corank_nonneg ..)).trans c₀))
  have box w v : T.piece (D.line ha) w 0 v ≤ T.gen.β w := by simpa using T.piece_le (D.line ha) w 0 v
  have hy : (T.piece (D.sub ha) t 0 v).map (D.y σ) ≤ T.gen.β (L.w + t + j.val * L.m) := Noise.map_le_iff.2 fun x h =>
    β_mono (le_add_of_nonneg_right jm) (by have := T.piece_le _ _ _ _ h; simp [box_eq] at this; simpa using this.1 σ)
  obtain ⟨H₁, H₂, h₁, h₂, le⟩ := D.polar T ha one tight (K₁ := T.piece (D.line ha) _ 0 (v + J.val * d + j.val * d + d))
    (by linarith) (hK.trans (T.piece_mono _ 0 (by linarith) (by linarith))) (box ..) (box _ (v + J.val * d + j.val * d))
    (fun q => T.smul_piece_le _ 0 (by simp) (by linarith)) (r := μ / J.val) (by
      simp only [Pretheory.corank, base_width, box_zero] at fall
      rw [T.rk.dim_β (by linarith [L.w_pos]), T.rk.dim_β (by linarith [L.w_pos])] at fall
      linarith) (div_pos bd.pos pJ).le hy
    (fun q hq => Noise.map_le_iff.2 fun x h => T.piece_mono _ 0 (by linarith) (by linarith) (by
      simpa using D.k_le T ha (.id _) 0 hq t 0 (v := v + d / 2) (v' := v + J.val * d + d / 2) (by linarith)
        (Noise.app_mem_map _ (D.sub_le_total T ha _ _ t 0 (by linarith) h)) : _ ∈ T.piece (D.line ha) (L.w + L.m + t) 0 (v + J.val * d + d / 2)))
    (T.ht_piece ..) (T.ht_piece ..)
  have l₁ := T.le_h0 (D.sub ha) v (Noise.pull_le.trans (T.piece_le ..)) h₁
  have l₂ := T.le_h0 (D.line ha) (t := L.w + t + j.val * L.m) (v + J.val * d + j.val * d) (sup_le (by simpa using hy) (T.piece_le ..)) h₂
  grw [← T.piece_mono (D.line ha) 0 (t := L.w + t + j.val * L.m) (t' := L.w + t + J.val * L.m) (u := v + J.val * d + j.val * d)
    (u' := v + 2 * (J.val * d)) (by gcongr) (by nlinarith [N.val_lt.2 lt])]
  simp only [Pretheory.height] at le
  generalize T.piece (D.sub ha) t 0 v = Y at *
  generalize T.piece (D.line ha) (L.w + t + j.val * L.m) 0 (v + J.val * d + j.val * d) = Z at *
  have e₁ := T.rk.gap_map_eq Y Z (D.y σ)
  have e₂ : T.rk.gap (Y.map (D.y σ)) Z = _ - _ := rfl
  linear_combination le + l₁ + l₂ + (v + J.val * d + j.val * d) * e₂ - v * e₁ + mul_nonneg jd (T.rk.gap_nonneg (Y.map (D.y σ)) Z)

def pure (t ξ v : I.K) : T.gen.Noise (Conj I X) := ((T.gen.β (L.w + t)).conj X).pull (.inl _ _) (T.piece (D.sub ha) t ξ v)

theorem gap_ys_piece_eq_dim_sub (t ξ v) : T.rk.gap (D.ys T t) (T.piece (D.sub ha) t ξ v) =
    T.rk.dim ((T.gen.β (L.w + t)).conj X) - T.rk.dim (D.pure T ha t ξ v) := T.rk.gap_map_eq ..

theorem dim_pure (t ξ v) : T.rk.dim (D.pure T ha t ξ v) = T.rk.dim ((T.piece (D.sub ha) t ξ v).pull (.snd _ _) ⊥) := by
  rw [← T.rk.dim_map_of_injective (f := .inl _ D.Res) (by simp)]
  congr 1; ext x
  obtain ⟨y, k, rfl⟩ := exists_couple x
  have this (h : couple y 0 ∈ T.piece (D.sub ha) t ξ v) : ∀ σ, Conj.get σ y ∈ T.gen.β (L.w + t) := by
    simpa [box_eq] using T.piece_le _ _ _ _ h
  obtain rfl | ne := eq_or_ne k 0
  · simpa [pure] using this
  · simp [ne, ne.symm]

structure Rigid (t V η : I.K) (φ : I.K → I.K) : Prop where
  internal : Internal φ
  le {v : I.K} : v ∈ Icc 0 V → φ v ≤ Fintype.card X.G * T.h1 (D.line ha) (L.w + t) v
  ge {v : I.K} : v ∈ Icc 0 V → Fintype.card X.G * (T.h1 (D.line ha) (L.w + t) v - η) ≤ φ v
  sub_le {v v' : I.K} (ξ : I.K) : 0 ≤ v → v ≤ v' → φ v - φ v' ≤ (v' - v) * T.rk.gap (D.ys T t) (T.piece (D.sub ha) t ξ v)

theorem exists_rigid (one : 1 ≤ a) {g V} (tight : D.Tight T K a (g ^ 2)) (hK : K ≤ T.piece (D.line ha) (L.w + L.m) 0 0)
    (bd : D.Bounds T ha μ) (ht : 0 ≤ t) {J : I.N} (hJ : 0 < J) (wide : t + J.val * L.m ≤ L.w) (hg : D.step a < g)
    (many : D.depth a * (μ / J.val) ≤ g ^ 2) (few : μ * (J.val * L.m / L.w) ≤ g) :
    ∃ φ, D.Rigid T ha t V ((3 * μ + 3 * V + 2) * g) φ := by
  have pg := (D.step_pos ha).trans hg; have pn := X.card_pos I
  have pJ := mul_pos (N.val_pos.2 hJ) L.m_pos
  set W := L.w + t + J.val * L.m with hW
  have w₁ : L.w ≤ L.w + t := by linarith
  have w₂ : L.w + t ≤ W := by linarith
  have w₃ : W ≤ 2 * L.w := by linarith
  rw [show J.val * L.m = W - (L.w + t) by linarith] at few
  refine ⟨fun v => Fintype.card X.G * (T.h1 (D.line ha) W (v + 3 * g) - g - 3 * g * (V - v)), by fun_prop,
    fun {v} h => ?_, fun {v} h => ?_, fun {v v'} ξ h le => ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ pn.le
    linarith [(abs_le.1 (bd.h1_sub w₁ w₂ w₃ h.1)).1, T.h1_anti (D.line ha) W (by linarith : v ≤ v + 3 * g),
      mul_nonneg pg.le (sub_nonneg.2 h.2)]
  · refine mul_le_mul_of_nonneg_left ?_ pn.le
    linarith [(abs_le.1 (bd.h1_sub w₁ w₂ w₃ h.1)).2, T.h1_convex (D.line ha) W 0 v (v + 3 * g), mul_nonneg pg.le h.1,
      mul_le_mul_of_nonneg_left (bd.corank_le 0 ⟨w₁.trans w₂, w₃⟩ h.1) pg.le]
  · suffices Fintype.card X.G * (T.corank (D.line ha) W 0 (v + 3 * g) - 3 * g) ≤ T.rk.gap (D.ys T t) (T.piece (D.sub ha) t ξ v) by
      linarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 le),
        mul_le_mul_of_nonneg_left (T.h1_convex (D.line ha) W 0 (v + 3 * g) (v' + 3 * g)) pn.le]
    have l₁ := T.pieces.rk_translate (D.sub ha) (.snd _ _) 1 t ξ 0 (lt_add_of_pos_right v pg)
    rw [Marking.turn_one, ← dim_pure, ← dim_pure] at l₁
    have l₂ := bd.gap_le (v := v + 3 * g) 0 w₁ w₂ w₃ (by linarith)
    rw [gap_ys_piece_eq_dim_sub, T.corank_eq, base_width, box_zero]
    have l₃ : T.rk.gap (D.pure T ha t 0 (v + g)) ((T.piece (D.line ha) W 0 (v + 3 * g)).conj X) ≤ Fintype.card X.G * (2 * g) := by
      refine (T.rk.gap_conj_le _).trans ((Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans (nsmul_eq_mul ..).le)
      have := D.gap_y_le T ha one tight hK bd ht hJ wide hg (v := v + g) (by linarith) σ
      rw [show v + g + 2 * g = v + 3 * g by ring] at this
      refine le_trans (T.rk.gap_mono (Noise.map_le_iff.2 fun y h => ?_) le_rfl) (le_of_mul_le_mul_left (this.trans (by linarith)) pg)
      exact Noise.mem_map.2 ⟨_, (Noise.mem_pull.1 h).2, by simp⟩
    generalize T.piece (D.line ha) W 0 (v + 3 * g) = Z at *
    have l₄ := T.rk.gap_triangle ((T.gen.β (L.w + t)).conj X) (D.pure T ha t 0 (v + g)) (Z.conj X)
    rw [T.rk.gap_conj, T.rk.gap_of_ge (Z := D.pure ..) Noise.pull_le] at l₄
    have l₅ : T.rk.gap (T.gen.β W) Z ≤ g + T.rk.gap (T.gen.β (L.w + t)) Z := by
      linarith [T.rk.gap_triangle (T.gen.β W) (T.gen.β (L.w + t) ⊔ Z) Z, T.rk.gap_sup_le (T.gen.β (L.w + t)) Z Z, T.rk.gap_self Z]
    linarith [mul_le_mul_of_nonneg_left l₅ pn.le]

end FiniteCoverTheory.DivisibilityMarkings.Poles
