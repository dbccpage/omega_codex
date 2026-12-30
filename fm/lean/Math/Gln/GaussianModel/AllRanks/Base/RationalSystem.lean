import Gln.GaussianModel.AllRanks.Base.SectionsMinimiser

namespace Grand.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass.Descent.Counting Filter Topology
open Maass hiding Sys Profile
open Maass.Descent (hull degree)
open GaussianFoundations.Integers (constants)

variable {Ω L L' L'' : Lin} [Tensor Ω] [Complete Ω] [World L] [World L'] [World L''] {𝔾 : HaarGroup} {Pt : Type} [MulAction 𝔾 Pt] [Points 𝔾 Pt]
  {𝒞 : Curve Ω 𝔾 Pt} {v : 𝒞.Var} {φ : Flow v} {j : SitedFieldEmbedding L Ω} {ν m w δ ε t s Λ : ℝ}

theorem Keeps.comp {σ : SitedFieldEmbedding L L'} {τ : SitedFieldEmbedding L' L''} (k : Keeps τ 1) (h : Keeps σ t) : Keeps (τ.comp σ) t :=
  ⟨h.pos, fun b => k.bdl (h.bdl b), fun b => by simp [k.ht_eq (h.bdl b), h.ht_eq b], fun w b => le_trans (by simpa using k.sub (t * w) (h.bdl b)) (h.sub w b),
    fun w b => le_trans (by simpa using k.quot (t * w) (h.bdl b)) (h.quot w b), fun m => k.minimiser (h.minimiser m)⟩

variable [IsRich Ω]

section
variable {k : SubField Ω} {Z a C E G P : Ω.Sub Unit} {A : L.Sub Unit} {S : Set Site} (h : Cell k v.const v.field ν m ε Z a C E G P) (le : k ≤ v.const)
  (pr : Presents v j) (e : j A = a ⊔ C ⊔ E) (δε : δ ≤ ε) (ε1 : ε ≤ 1) (c : Cancel S ⊥ P) (n : c.In k.toClass) (cS : S.Countable) (o : On S A)
include h le pr e δε ε1 n cS o

theorem Cell.sharp (full : Full w m δ A) (lower : (1 - ε) * m * (1 - rk A) ≤ hull A m) : Sharp v w m (22 * ε) (c.down (j A)) := fun B b b0 x => by
  wlog oB : On (S ∪ c.new)ᶜ B generalizing B
  · obtain ⟨g, o⟩ := exists_on_compl (cS.union c.countable) B
    simpa using this _ (x.perm g) o
  obtain ⟨B, rfl⟩ := pr.surjective x.1.1
  rw [pr.targetLe_iff] at x
  have m0 := one_pos.trans_le h.mult
  have P0 := h.pos
  have ε0 := full.pos.trans_le δε
  have h₁ := full.le_hull lower b0 x.1 (On.indep_compl (On.inl o) (j.on_iff.1 oB)) x.2
  have h₂ := h.hull_le (A := j A ⊔ j B) (e.ge.trans le_sup_left) (show 0 ≤ 4 * (1 + b) by positivity)
  have ⟨lo, hi⟩ := abs_le.1 h.rank
  have z := div_nonneg (h0_nonneg (subbundle x.1) w) full.width.le
  have one := sub_nonneg.2 (div_le_one_of_le₀ ((h0_bot_le x.1 full.width.le).trans (mul_le_of_le_one_right full.width.le (rk_le_one B))) full.width.le)
  rw [hull_eq, ← pr.rawHull_eq, Hom.map_sup, show j (⊤ : L.Sub Unit) = ⊤ by simp] at h₁
  rw [← e, j.rk_eq] at lo hi
  rw [pairHull_eq (On.indep_compl (c.on_down_of_subset (On.inl (j.on o)) (by simp) (by simp)) oB), ← down_mul c (j.on o) oB, pr.h0_eq x.1,
    rawHull_down v.rich cS c (n.mono le) (le h.neutral.2.2) ((On _).sup (c.off_new (j.on o)) (On.mono oB (by simp))) (by positivity), le_div_iff₀ P0]
  have r0 := sub_nonneg.2 (rk_le_one A)
  linear_combination h₁ + h₂ + 7 * m * (1 - rk A) * δε + (1 - h0 ⊥ B w / w) * lo + 8 * ε * hi + ε * rk P * (z + 8 * ε1 + 18 * b0)

theorem Cell.ample (full : Full 1 m δ A) {V : Ω.Sub Unit} {B : L.Sub Unit} (f : v.field V) (step : j B = v.step V 1)
    (eff : B ≠ ⊤ → ∀ g, Indep A (perm g B) → Efficient 1 m δ (A ⊔ perm g B)) : Ample v m (22 * ε) (c.down (j A)) V := fun Λ p => by
  obtain ⟨g, oV⟩ := exists_on_compl (cS.union c.countable) V
  have m0 := one_pos.trans_le h.mult
  have P0 := h.pos
  have δ0 := full.pos
  have ε0 := δ0.trans_le δε
  have z := mul_nonneg p m0.le
  have b := pr.bdl_iff.1 (step ▸ v.subbundle_step f 1)
  have l : j (A ⊔ perm g B) ≤ j A ⊔ perm g V := by simpa [step] using le_sup_of_le_right (a := j A) ((perm g).mono (v.step_le f 1))
  have i : Indep A (perm g B) := On.indep_compl (On.inl (T := c.new) o) (on_perm.2 (j.on_iff.1 (step ▸ v.on_step f (on_perm.1 oV) 1)))
  rw [← pairHull_perm_right g, pairHull_eq (On.indep_compl (c.on_down_of_subset (On.inl (j.on o)) (by simp) (by simp)) oV), ← down_mul c (j.on o) oV,
    rawHull_down v.rich cS c (n.mono le) (le h.neutral.2.2) ((On _).sup (c.off_new (j.on o)) (On.mono oV (by simp))) z, div_le_iff₀ P0,
    v.h0_eq_step f, ← step, pr.ht_eq, j.rk_eq]
  refine (unnormalisedHull_mono z le_rfl (by simp : P ≤ j ⊤) l).trans ?_
  rw [pr.rawHull_eq]
  obtain rfl | ne := eq_or_ne B ⊤
  · rw [unnormalisedHull_eq_zero (Class.top _) z (by simp)]; simp; positivity
  obtain ⟨Y, y, h₁, h₂⟩ := full.exists_relations (by simpa) i (eff ne g i)
  have hi := le_of_abs_le h.rank
  have r0 := sub_nonneg.2 (rk_le_one A)
  have q0 : 0 ≤ 1 - rk B + ht B := add_nonneg (sub_nonneg.2 (rk_le_one B)) (ht_nonneg b)
  have q1 := v.h0_nonneg V 1
  rw [v.h0_eq_step f, ← step, pr.ht_eq, j.rk_eq] at q1
  rw [← e, j.rk_eq] at hi
  rw [Emb.rk_eq, ht_perm g b] at h₁
  linear_combination rawHull_le (k := constants L) (N := ⊤) (A := A ⊔ perm g B) z y + excess_top_unit₂ Y + h₁ + Λ * m * h₂ + m * (1 - rk A) * (δ * q1 + (5 + 2 * Λ) * δε) +
    (1 - rk B + ht B) * hi + (5 + 2 * Λ) * ε * (hi + rk P * ε1) + ε * rk P * (q1 + 18 * p) + 11 * rk P * ε0.le

end

theorem View.exists_keeps (h : View φ) (pr : Presents v j) (p : 0 < t) : ∃ (L' : Lin) (_ : World L') (j' : SitedFieldEmbedding L' h.field) (τ : SitedFieldEmbedding L L'),
    Presents h.var j' ∧ Keeps τ t ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), j' (τ X) = h.hom.emb (φ.emb t (j X)) := by
  obtain ⟨L', _, j', pr'⟩ := exists_presents h.var
  obtain ⟨σ, k, e⟩ := pr.exists_keeps pr' h.hom
  obtain ⟨ψ, f⟩ := pr.exists_frob φ
  exact ⟨L', _, j', _, pr', k.comp (ψ.keeps p), fun _ _ X => by simp [e, f t p]⟩

theorem exists_system {J : Type*} [Fintype J] (h : J → View φ) {t s μ : J → ℝ} (t0 : ∀ i, 0 < t i) (μ0 : ∀ i, 0 < μ i)
    (dense : ∀ X : Ω.Sub Unit, v.field X → ∀ ε > 0, ∃ Y, v.Subbundle₃ Y ∧ dist Y X ≤ ε ∧ ∀ i, ∃ s, (h i).Tame Y s) {E : Ω.Sub Unit} (b : v.Subbundle₃ E) (pos : 0 < v.ht E)
    (tame : ∀ i, (h i).Tame E (s i)) (p : 0 < ε) (𝒱 : Finset (Ω.Sub Unit)) : ∃ A, v.field A ∧ ∃ m > 0, m * (1 - rk A) ≤ 2 ∧ Sharp v 1 m ε A ∧
      (∀ V ∈ 𝒱, v.field V → Ample v m ε A V) ∧ ∀ i, Sharp (h i).var (t i) m ε ((h i).hom.emb (φ.emb (t i) A)) ∧
        HasBoundedHeightMinimisers (h i).height (μ i) m (t i + 2 * (2 * t i * s i / v.ht E)) ε ((h i).hom.emb (φ.emb (t i) A)) := by
  classical
  obtain ⟨e, e0, e1, small⟩ : ∃ e > 0, e ≤ 1 ∧ 22 * e ≤ ε := ⟨min 1 (ε / 22), by positivity, by simp, by linarith [min_le_right 1 (ε / 22)]⟩
  obtain ⟨L, _, j, pr⟩ := exists_presents v
  obtain ⟨ψ, flow⟩ := pr.exists_frob φ
  obtain ⟨E₀, rfl⟩ := pr.surjective b.1
  rw [pr.bdl_iff] at b
  rw [pr.ht_eq] at pos ⊢
  choose L' _ j' τ pr' keeps comm using fun i => (h i).exists_keeps pr (t0 i)
  let f (i : J) (Λ : ℝ) (A : L.Sub Unit) := (h i).height.gauge Λ (j' i (τ i A))
  have gauge (i) {Λ} (p : 0 < Λ) : IsGauge (constants L) ⊤ (f i Λ) :=
    ((h i).height.isGauge p).comp ((j' i).comp (τ i)) (fun _ => (pr' i).field _) fun m => (pr' i).minimiser_iff.2 ((keeps i).minimiser m)
  have bound {i Y s} (k : (h i).Tame (j Y) s) {Λ} (p : 0 < Λ) {u} (z : 0 < u) : f i Λ (ψ.emb u Y) ≤ t i * u * s := (h i).height.gauge_le p.le (by
    simpa only [comm, flow u z, φ.emb_mul (t0 i) z (pr.field Y), mul_zero, add_zero] using (k.size (mul_pos (t0 i) z)).le Λ p.le)
  let g (Λ : {Λ : ℝ // 0 < Λ}) (A : L.Sub Unit) := ∑ i, (t i)⁻¹ * f i Λ A
  have total {Y} {s : J → ℝ} (k : ∀ i, (h i).Tame (j Y) (s i)) (Λ) (u) (z : 0 < u) : g Λ (ψ.emb u Y) ≤ u * ∑ i, s i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (inv_mul_le_iff₀ (t0 i)).2 (mul_assoc (t i) .. ▸ bound (k i) Λ.2 z)
  have range : φ.neutral ≤ j.range := pr.range_eq ▸ φ.le_const.trans v.const_le
  have rich := φ.rich.preimage range
  have set : Setting ψ (φ.neutral.preimage j) g := ⟨rich, fun _ _ _ x => pr.const_iff.1 (φ.le_const x),
    fun _ _ _ x => (rich.exchangeable_image_iff j).1 (by rw [SubField.image_preimage range]; exact φ.le_old (pr.const_iff.2 x)),
    fun Λ => .sum _ fun i => (gauge i Λ.2).smul (inv_pos.2 (t0 i)).le, fun A ε p => by
      obtain ⟨Y, b, d, k⟩ := dense _ (pr.field A) ε p
      obtain ⟨Y, rfl⟩ := pr.surjective b.1
      choose s k using k
      exact ⟨Y, pr.bdl_iff.1 b, by simpa using d, _, total k⟩⟩
  obtain ⟨N, isN⟩ : ∃ N : Sys L, N.Is E₀ := ⟨_, Sys.is_of (by rintro rfl; simp at pos)⟩
  have r0 := target_pos.2 isN.ne_top
  have d0 : 0 < sdeg N := systemDeg_eq isN b ▸ div_pos pos r0
  have steps (V : Ω.Sub Unit) : ∃ M : Sys L, v.field V → ∃ B, j B = v.step V 1 ∧ (B ≠ ⊤ → M.Is B) := by
    by_cases x : v.field V
    · obtain ⟨B, e⟩ := pr.surjective (v.subbundle_step x 1).1
      by_cases n : B = ⊤
      exacts [⟨1, fun _ => ⟨B, e, (absurd n ·)⟩⟩, ⟨_, fun _ => ⟨B, e, fun _ => Sys.is_of n⟩⟩]
    · exact ⟨1, (absurd · x)⟩
  choose M steps using steps
  obtain ⟨n, n0, δ, δe, ν₀, H⟩ := set.exists_cell (set.tame_of isN b (total tame)) d0 e0 e1 (𝒱.image M)
  obtain ⟨Λ, Λ0, large⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_all.2 fun i => (eventually_ge_atTop (μ i)).and (eventually_ge_atTop (t i * ν₀)))).exists
  obtain ⟨ν, le, m, Z, a, C, E, G, P, cell, isE, light, low, full, lower, eff⟩ := H ⟨Λ, Λ0⟩
  obtain ⟨S, cS, oP, o⟩ : ∃ S : Set Site, S.Countable ∧ On S P ∧ On S Z ∧ On S a ∧ On S C ∧ On S E ∧ On S G :=
    Site.exists_large (by simp [eventually_and, eventually_on])
  have oA : On S (a ⊔ C ⊔ E) := (On S).sup ((On S).sup o.2.1 o.2.2.1) o.2.2.2.1
  obtain ⟨c, nc, -⟩ := rich.exists_cancel (Class.bot _) cell.neutral.2.2 (Ne.bot_lt fun z => by simpa [z] using cell.pos) cS (Class.bot _) oP Set.countable_empty
  have cancel {K : Lin} [Tensor K] {k : SubField K} (σ : SitedFieldEmbedding L K) (m : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, φ.neutral (j X) → k (σ X)) :
      ∃ c' : Cancel S ⊥ (σ P), c'.In k.toClass ∧ c'.down (σ (a ⊔ C ⊔ E)) = σ (c.down (a ⊔ C ⊔ E)) :=
    let ⟨c', n, _, e⟩ := exists_cancel_map c (σ.toPartialFieldEmb ⊤) nc le_top trivial m; ⟨c', n, e _ trivial⟩
  obtain ⟨c₀, n₀, e₀⟩ := cancel (k := φ.neutral) j fun _ _ _ => id
  have cell₀ := cell.map (k' := φ.neutral) j id pr.const_iff.2 pr.field (pr.rawHull_eq ..)
  refine ⟨_, pr.field (c.down (a ⊔ C ⊔ E)), m, one_pos.trans_le cell.mult, ?_, e₀ ▸ (cell₀.sharp φ.le_const pr (by simp) δe e1 c₀ n₀ cS oA full lower).mono small,
    fun V mem x Λ z => ?_, fun i => ?_⟩
  · have m0 := one_pos.trans_le cell.mult
    have P0 := cell.pos
    grw [j.rk_eq, ← excess_top_unit₂, ← c.down_top, c.excess_down_le (Class.top _) (c.off_new oA), rk_bot, sub_zero, excess_top_unit₂, mul_div, div_le_iff₀ P0]
    linear_combination le_of_abs_le cell.rank + rk P * e1
  · obtain ⟨B, step, is⟩ := steps V x
    rw [← e₀]
    linear_combination cell₀.ample φ.le_const pr (by simp) δe e1 c₀ n₀ cS oA full x step
      (fun n g => eff _ (Finset.mem_image_of_mem M mem) _ ((is n).perm g)) Λ z + (1 + Λ) * small
  have neutral ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄ (x : φ.neutral (j X)) : neutralConstants (h i).height (j' i (τ i X)) := by
    rw [comm, φ.emb_neutral (t0 i) x]; exact ⟨(h i).hom.const (φ.le_const x), (h i).neutral x⟩
  obtain ⟨c', n', e'⟩ := cancel ((j' i).comp (τ i)) neutral
  have ν0 := one_pos.trans_le cell.one_le
  have cell' := cell.map ((j' i).comp (τ i)) (neutral ·) (fun {X} x => (comm i _ X).symm ▸ (h i).hom.const (φ.const (t0 i) (pr.const_iff.2 x)) : ∀ {X : L.Sub Unit},
      Neutral X → (h i).var.const (j' i (τ i X))) (fun _ => (pr' i).field _) (by
    have m := isMinimiser_self cell.source ν0.le cell.le_hull
    simpa [m.eq] using ((pr' i).minimiser_iff.2 ((keeps i).minimiser m)).eq)
  have z := t0 i
  have s0 := one_mul (s i) ▸ ((tame i).size one_pos).size_nonneg
  have part : burden (f i Λ) ν Z a ≤ t i * burden (g ⟨Λ, Λ0⟩) ν Z a := by
    rw [← inv_mul_le_iff₀ z, show burden (g ⟨Λ, Λ0⟩) ν Z a = ∑ i, (t i)⁻¹ * burden (f i Λ) ν Z a by
      simp only [burden, g, Finset.mul_sum, ← Finset.sum_sub_distrib]; congr! 1; ring]
    exact Finset.single_le_sum (f := fun i => (t i)⁻¹ * burden (f i Λ) ν Z a) (fun i _ => mul_nonneg (inv_pos.2 (t0 i)).le (by
      unfold burden
      linear_combination (gauge i Λ0).le_of_above cell.source trivial cell.lt.le cell.one_le cell.le_hull + ν⁻¹ * (gauge i Λ0).nonneg Z)) (Finset.mem_univ i)
  rw [← comm, ← SitedFieldEmbedding.comp_apply (j' i), ← e']
  refine ⟨(cell'.sharp (fun _ _ _ x => x.1) (pr' i) (A := τ i (a ⊔ C ⊔ E)) (by simp) δe e1 c' n' cS ((τ i).on oA) (by simpa only [mul_one] using full.map (keeps i))
    (by rwa [Emb.rk_eq, (keeps i).hull_eq (zero_le_one.trans cell.mult)])).mono small, ?_⟩
  have g0 := rk_nonneg G
  rw [Hom.map_sup, Hom.map_sup]
  refine (cell'.hasBoundedHeightMinimisers_down (h i).height (Λ := Λ) e1 z (μ0 i) (by positivity) (large i).1 (by grw [le]; exact (large i).2) (part.trans (by simpa [z] using light))
    (by rw [Emb.rk_eq, Emb.rk_eq]; change _ * (ν * burden (f i Λ) ν Z a) ≤ _; linear_combination rk G * ν * part + t i * low) ?_ c' n' cS (by simpa using o)).mono
      (by positivity) (by linarith)
  have := ψ.size_block (s := t i * s i / (1 - rk E₀)) d0 one_pos (gauge i (μ0 i)) n0 (fun u p => by
    grw [size_eq (ψ.is_flow u isN) (gauge i (μ0 i)), Emb.rk_eq, bound (tame i) (μ0 i) p]; exact le_of_eq (by ring)) one_pos
  rw [ψ.flow_one, size_eq isE (gauge i (μ0 i)), div_le_iff₀ (target_pos.2 isE.ne_top), systemDeg_eq isN b, degree] at this
  exact this.trans_eq (by rw [Emb.rk_eq]; field_simp)

end Grand.Base
