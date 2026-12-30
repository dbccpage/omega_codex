import Gln.GaussianModel.FiniteCovers.Algebraicity.NoiseCalculus.Reductions

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Reductions
open Carrier Index Model Model.Noise

variable {I : Index} {X : Primes} {A B C : Carrier I} (T : Reductions I X)

def deep (Z : T.loc.Noise A) (t : I.K) : T.loc.Noise A := (T.exists_O Z t).choose

section
variable {Z Z' : T.loc.Noise A} {t t' : I.K} {x : T.loc.E A}

@[simp] theorem mem_deep : x ∈ T.deep Z t ↔ x ∈ Z ∧ x ∈ T.O t := (T.exists_O Z t).choose_spec x
theorem deep_le : T.deep Z t ≤ Z := fun _ m => (T.mem_deep.1 m).1
@[gcongr] theorem deep_mono (h : Z ≤ Z') (k : t' ≤ t) : T.deep Z t ≤ T.deep Z' t' :=
  fun _ m => T.mem_deep.2 ((T.mem_deep.1 m).imp (h ·) (T.O_anti k ·))
@[simp] theorem deep_zero : T.deep Z 0 = Z := Noise.ext (by simp [T.mem_O_zero])

theorem dim_window (p γ δ) {f : A.Hom B} {Y : T.gen.Noise A} {W} {a b : I.K} (hY : (T.hat Y).map f ≤ W) (h : 0 ≤ a) (le : a ≤ b)
    (k : b ≤ 1) : (T.marking₂ p γ δ).gap ((T.deep (T.hat Y) a).map f) (T.deep W b) =
      (b - a) * (T.marking₂ p γ (δ + (b - a).log)).dim ((T.hat Y).map f) := by
  rw [map_le_iff] at hY
  obtain rfl | lt := le.eq_or_lt
  · rw [Rank.gap_of_le _ (map_le_iff.2 fun x m => T.mem_deep.2 ((T.mem_deep.1 m).imp (hY x) (T.app_mem_O f)))]; simp
  · rw [Rank.gap_map_eq]
    exact T.reductionRank_between_orders p γ δ h lt k (fun _ => T.mem_deep) (by simp +contextual [hY])

theorem exists_le_hat (Z : T.loc.Noise A) : ∃ Y, Z ≤ T.hat Y :=
  let ⟨t, h⟩ := T.loc.le_box Z; ⟨T.gen.box 0 t, by rwa [hat_box, le_iff]⟩

@[simp] theorem deep_one : T.deep Z 1 = ⊥ := by
  obtain ⟨Y, le⟩ := T.exists_le_hat Z
  refine le_bot_iff.1 ((T.deep_mono le le_rfl).trans (T.eq_of_le_of_mrk_dim_le bot_le fun p γ δ => ?_).ge)
  have := T.dim_window p γ δ (Y := Y) map_id.le le_rfl zero_le_one le_rfl
  simp_all [Rank.gap_of_ge _ T.deep_le]
theorem smul_mem_O (N : I.Z) (h : x ∈ T.O t) : N • x ∈ T.O t := T.app_mem_O (N • Hom.id A) h
theorem mem_O_of_smul {N : I.Z} (hN : N ≠ 0) (hx : x ∈ Z) (h : N • x ∈ T.O t) : x ∈ T.O t := by
  rcases le_total t 0 with t0 | t0
  · exact T.O_anti t0 (T.mem_O_zero x)
  rcases le_total 1 t with t1 | t1
  · have := T.mem_deep.2 ⟨smul_mem_smul N hx, T.O_anti t1 h⟩
    rw [deep_one, mem_bot, Model.smul_eq_zero hN] at this
    simp [this]
  obtain ⟨Y, le⟩ := T.exists_le_hat Z
  suffices e : T.deep (T.hat Y) t = (T.hat Y).pull (N • Hom.id A) (T.deep (N • T.hat Y) t) from
    (T.mem_deep.1 (e.ge (Noise.mem_pull.2 ⟨le hx, T.mem_deep.2 ⟨smul_mem_smul N (le hx), h⟩⟩))).2
  refine T.eq_of_le_of_mrk_dim_le (le_pull_iff.2 ⟨T.deep_le, map_le_iff.2 fun x m =>
    T.mem_deep.2 ((T.mem_deep.1 m).imp (smul_mem_smul N) (T.app_mem_O _))⟩) fun p γ δ => ?_
  have a := T.dim_window p γ δ (Y := Y) map_id.le le_rfl t0 t1
  have b := T.dim_window p γ δ (Y := Y) (smul_def (N := N)).ge le_rfl t0 t1
  rw [Rank.gap_map_eq, ← smul_def, Rank.dim_smul _ _ hN, deep_zero] at b
  rw [map_id, map_id, deep_zero, Rank.gap_of_ge _ T.deep_le] at a
  linarith
@[simp] theorem couple_mem_O {y : T.loc.E B} : couple x y ∈ T.O t ↔ x ∈ T.O t ∧ y ∈ T.O t :=
  ⟨fun h => ⟨by simpa using T.app_mem_O (.fst A B) h, by simpa using T.app_mem_O (.snd A B) h⟩,
    fun h => add_mem (T.app_mem_O _ h.1) (T.app_mem_O _ h.2)⟩

end

variable (p : I.P) (γ : Option X.G) (δ : I.K) {a b : I.K}

theorem dim_deep (Y : T.gen.Noise A) (h : 0 ≤ a) (k : a ≤ 1) :
    (T.marking₂ p γ δ).dim (T.deep (T.hat Y) a) = (1 - a) * T.rk.dim Y := by
  have := T.dim_window p γ δ (Y := Y) map_id.le h k le_rfl
  simpa using this

theorem gap_deep {f : A.Hom B} {Y : T.gen.Noise A} {K W : T.gen.Noise B} (hY : Y.map f ≤ W) (hK : K ≤ W) (h : 0 ≤ a)
    (le : a ≤ b) (k : b ≤ 1) : (T.marking₂ p γ δ).gap ((T.deep (T.hat Y) a).map f) (T.hat K ⊔ T.deep (T.hat W) b) =
      (b - a) * (T.marking₂ p γ (δ + (b - a).log)).gap ((T.hat Y).map f) (T.hat K) := by
  have u := T.dim_window p γ δ (Y := K) (map_id.trans_le (T.hat_mono hK)) h le k
  have v := T.dim_window p γ δ (T.hat_map (Y := Y.prod K) (f := f.coprod (.id B)) (Z := W) (by simp [map_coprod, hY, hK])) h le k
  rw [hat_prod, show T.deep ((T.hat Y).prod (T.hat K)) a = (T.deep (T.hat Y) a).prod (T.deep (T.hat K) a) from Noise.ext fun z => by
    obtain ⟨x, y, rfl⟩ := exists_couple z
    simp; tauto, map_coprod, map_coprod, Rank.gap_sup, u, map_id, map_id, ← eq_sub_iff_add_eq, ← mul_sub] at v
  refine .trans ?_ v
  simp only [Rank.gap_eq]
  congr 2
  refine le_antisymm (le_inf inf_le_left fun x m => ?_) (inf_le_inf_left _ (sup_le_sup_right T.deep_le _))
  obtain ⟨y, hy, z, hz, rfl⟩ := Noise.mem_sup.1 (mem_inf.1 m).2
  obtain ⟨x, hx, e⟩ := Noise.mem_map.1 (mem_inf.1 m).1
  exact add_mem_sup (T.mem_deep.2 ⟨hy, (add_mem_cancel_right (T.O_anti le (T.mem_deep.1 hz).2)).1
    (e ▸ T.app_mem_O f (T.mem_deep.1 hx).2)⟩) hz

theorem coker_deep {Y : T.gen.Noise A} (Z : T.loc.Noise A) [T.IsImage Z] (le : Z ≤ T.hat Y) (h : 0 ≤ b) (k : b ≤ 1) :
    (T.marking₂ p γ δ).gap (T.hat Y) (Z ⊔ T.deep (T.hat Y) b) = b * (T.marking₂ p γ (δ + b.log)).gap (T.hat Y) Z := by
  obtain ⟨_, f, W, rfl⟩ := ‹T.IsImage Z›
  have u := T.dim_window p γ δ le le_rfl h k
  have v := T.dim_deep p γ δ Y h k
  rw [deep_zero, sub_zero, Rank.gap] at u
  rw [Rank.gap_of_ge _ (sup_le le T.deep_le), Rank.gap_of_ge _ le, dim_hat, dim_hat]
  linarith

theorem length_mono {Y : T.gen.Noise A} (Z : T.loc.Noise A) [T.IsImage Z] (le : Z ≤ T.hat Y) (h : 0 < a) (k : a ≤ b) :
    a * (T.marking₂ p γ (δ + a.log)).gap (T.hat Y) Z ≤ b * (T.marking₂ p γ (δ + b.log)).gap (T.hat Y) Z := by
  have hb := h.trans_le k
  have := (T.coker_deep p γ (δ + b.log) Z le (div_pos h hb).le ((div_le_one hb).2 k)).ge.trans (Rank.gap_mono _ le_rfl le_sup_left)
  rwa [K.log_div h hb, add_add_sub_cancel, div_mul_eq_mul_div, div_le_iff₀' hb] at this

theorem gap_comp {f : A.Hom B} {g : B.Hom C} {Y : T.gen.Noise A} {K W : T.gen.Noise B} {K'} (hY : Y.map f ≤ W) (hK : K ≤ W)
    (hg : K.map g ≤ K') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (T.marking₂ p γ (δ + (a + b).log)).gap (((T.hat Y).map f).map g) (T.hat K') ≤
      a * (T.marking₂ p γ (δ + a.log)).gap ((T.hat Y).map f) (T.hat K) +
      b * (T.marking₂ p γ (δ + b.log)).gap ((T.hat W).map g) (T.hat K') := by
  obtain z | pos := (add_nonneg ha hb).eq_or_lt
  · simp [show a = 0 by linarith, show b = 0 by linarith]
  have t0 := div_nonneg ha pos.le
  have t1 : a / (a + b) ≤ 1 := (div_le_one pos).2 (by linarith)
  have u := T.gap_deep p γ (δ + (a + b).log) hY hK le_rfl t0 t1
  have v := T.gap_deep p γ (δ + (a + b).log) (f := g) (Y := W) (K := K') le_sup_left le_sup_right t0 t1 le_rfl
  have unit {c} (hc : 0 ≤ c) (φ : I.K → I.K) :
      (a + b) * (c / (a + b) * φ (δ + (a + b).log + (c / (a + b)).log)) = c * φ (δ + c.log) := by
    obtain rfl | hc := hc.eq_or_lt
    · simp
    · rw [Index.K.log_div hc pos, add_add_sub_cancel]; field_simp
  rw [deep_zero, sub_zero] at u
  rw [deep_one, sup_bot_eq, show 1 - a / (a + b) = b / (a + b) by field_simp; ring] at v
  rw [← unit ha fun δ => (T.marking₂ p γ δ).gap _ _, ← unit hb fun δ => (T.marking₂ p γ δ).gap _ _, ← u, ← v, ← mul_add]
  gcongr
  refine (Rank.gap_triangle _ _ ((T.hat K ⊔ T.deep (T.hat W) _).map g) _).trans (add_le_add (Rank.gap_map_le ..) ?_)
  rw [Noise.map_sup]
  exact (Rank.gap_sup_le ..).trans_eq (by rw [Rank.gap_of_le _ (T.hat_map hg), zero_add])

theorem gap_mul {N N' : I.Z} {Y K W K' : T.gen.Noise A} (hY : N • Y ≤ W) (hK : K ≤ W) (hg : N' • K ≤ K') (ha : 0 ≤ a)
    (hb : 0 ≤ b) : (a + b) * (T.marking₂ p γ (δ + (a + b).log)).gap ((N' * N) • T.hat Y) (T.hat K') ≤
      a * (T.marking₂ p γ (δ + a.log)).gap (N • T.hat Y) (T.hat K) +
      b * (T.marking₂ p γ (δ + b.log)).gap (N' • T.hat W) (T.hat K') := by
  rw [mul_smul]; exact T.gap_comp p γ δ (f := N • Hom.id A) (g := N' • Hom.id A) hY hK hg ha hb

theorem gap_product (n : I.N) (N u : I.N → I.Z) (Y K : I.N → T.gen.Noise A)
    (h : ∀ j < n, N (j + 1) = u j * N j ∧ N j • Y 0 ≤ Y j ∧ K j ≤ Y j ∧ u j • K j ≤ K (j + 1))
    (hN : Internal N := by fun_prop) (hu : Internal u := by fun_prop) (hY : Internal Y := by fun_prop)
    (hK : Internal K := by fun_prop) : n * (T.marking₂ p γ (δ + n.val.log)).gap (N n • T.hat (Y 0)) (T.hat (K n)) ≤
      n.sum fun j => (T.marking₂ p γ δ).gap (u j • T.hat (Y j)) (T.hat (K (j + 1))) := by
  refine (n.le_add_sum (fun j => j.val * (T.marking₂ p γ (δ + j.val.log)).gap (N j • T.hat (Y 0)) (T.hat (K j)))
    (g := fun j => (T.marking₂ p γ δ).gap (u j • T.hat (Y j)) (T.hat (K (j + 1)))) fun j lt => ?_).trans_eq (by simp)
  obtain ⟨e, a, b, c⟩ := h j lt
  simpa [e] using T.gap_mul p γ δ a b c j.val_nonneg zero_le_one

end FiniteCoverTheory.DivisibilityMarkings.Reductions
