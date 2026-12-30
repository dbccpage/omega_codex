import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.LosTheorem
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ThickPoint
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.LatticeWords

noncomputable section

namespace FormsAsCovers.Summit.Far

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Set Diagonal Diagonal.Seeds Diagonal.Pairing
open Submodule (span)
open scoped ENNReal

variable {P F : Type} [Divisors P] {d : ℕ} {X : Model P d} [OpField F] {S : Pairing X} {C : S.Contacts} {D D' E w : P → ℝ} {T : Set Site} {κ ε δ : ℝ} {p q : S.Rule}

local notation "𝔽" => X.self.Fn
local notation "I" => ℕ × ℕ × ℕ

abbrev lim₃ : (I → F) →+* UltraPower F tripleUltrafilter := UltraPower.mk tripleUltrafilter

def diagonalUltrapowerEmbedding : UltraPower (UltraPower F late) late →ₒ UltraPower (UltraPower (UltraPower F late) late) tripleUltrafilter :=
  (UltraPower.map tripleUltrafilter ((UltraPower.diag late).comp (UltraPower.diag late))).comp raise

theorem diagonalUltrapowerEmbedding_mk (z : ℕ × ℕ → F) : diagonalUltrapowerEmbedding (mk₂ z) = lim₃ fun q => UltraPower.diag late (UltraPower.diag late (z (outer q))) := by simp [diagonalUltrapowerEmbedding, raise_mk]

theorem diagonalUltrapowerEmbedding_twice {G : Type} [OpField G] (φ : F →ₒ G) : ∀ s, diagonalUltrapowerEmbedding (twice φ s) = UltraPower.map tripleUltrafilter (twice φ) (diagonalUltrapowerEmbedding s) :=
  mk₂_surjective.forall.2 fun _ => by rw [twice_mk, diagonalUltrapowerEmbedding_mk, diagonalUltrapowerEmbedding_mk]; simp [twice]

variable (S) in
def total (L : List (𝔽 × 𝔽)) : S.E := (L.map fun p => S.x p.1 * S.y p.2).sum

theorem exists_terms {A B : Set 𝔽} {f} (m : f ∈ AddSubmonoid.closure (image2 (S.x · * S.y ·) A B)) : ∃ L, (∀ p ∈ L, p.1 ∈ A ∧ p.2 ∈ B) ∧ total S L = f :=
  AddSubmonoid.closure_induction (forall_mem_image2.2 fun s m t k => ⟨[(s, t)], by simpa [total] using ⟨m, k⟩⟩) ⟨[], by simp [total]⟩
    (fun _ _ _ _ ⟨L, h, e⟩ ⟨M, k, f⟩ => ⟨L ++ M, List.forall_mem_append.2 ⟨h, k⟩, by simp [← e, ← f, total]⟩) m

variable (X) in
structure Letters where
  sec : (P → ℝ) → AddSubgroup 𝔽
  le (D : P → ℝ) : sec D ≤ secs X D
  mono : Monotone sec
  const (c : X.self.C) : emb _ _ c ∈ sec 0
  mul {D D' : P → ℝ} {s t : 𝔽} : s ∈ sec D → t ∈ sec D' → s * t ∈ sec (D + D')
  copy (γ : 𝔖) {D : P → ℝ} {s : 𝔽} : s ∈ sec D → γ • s ∈ sec D
  degs : Set (P → ℝ)
  convex {D : P → ℝ} : D ∈ degs → IsConvex D
  first {t : ℝ} : 0 ≤ t → t • X.first ∈ degs
  above {D : P → ℝ} : IsConvex D → ∃ E ∈ degs, D ≤ E
  clear {D : P → ℝ} {ε : ℝ} : D ∈ degs → 0 < ε → ∀ᶠ N in X.systems D, ∀ a ∈ N,
    ∃ σ ∈ sec (ε • X.first), ∃ b ∈ sec (D + ε • X.first), 1 - ε ≤ ‖σ‖ ∧ a ⫫ σ ∧ ‖σ * X.self.embed a - b‖ ≤ ε

namespace Letters

variable (X) in
def all : Letters X := ⟨secs X, fun _ => le_rfl, fun _ _ => sections_mono₂, (emb_const_mem_secs · le_rfl), mul_mem_sections₂, (smul_mem_sections₃ ·), {D | IsConvex D}, id, convex_first X,
  fun c => ⟨_, c, le_rfl⟩, fun {D ε} c p => (X.eventually_isSystem D (half_pos p)).mono fun N h a m => by
    have big := X.isBig_first.smul (half_pos p)
    have le := first_mono X (half_le_self p.le)
    obtain ⟨T, k, l⟩ := exists_lies a
    obtain ⟨σ, i, off, w, n, h⟩ := h.2.exists_unit big.1 big.2 (Divisors.add_mem c big.1) (h.1.image _).countable k
    obtain ⟨b, j, d⟩ := h _ ⟨a, m, rfl⟩
    exact ⟨σ, sections_mono₂ le i, b, sections_mono₂ (add_le_add le_rfl le) j, by simp [isUnit_iff_rank.1 σ.isUnit, p.le], ⟨T, l, off⟩, by linarith [norm_le_of_dvd d]⟩⟩

variable (𝒞 : Letters X) {s : X.self.Fn}

theorem one (z : 0 ≤ D) : 1 ∈ 𝒞.sec D := 𝒞.mono z (by simpa using 𝒞.const 1)

theorem exists_units {a : I → 𝔽} (m : ∀ i, a i ∈ 𝒞.sec D) (z : 0 ≤ D) (u : IsUnit (lim₃ a)) (c : T.Countable) (l : ∀ i, Lies Tᶜ (a i)) :
    ∃ σ : I → 𝔽, (∀ i, IsUnit (σ i) ∧ σ i ∈ 𝒞.sec D ∧ Lies Tᶜ (σ i)) ∧ lim₃ σ = lim₃ a ∧ ∃ e : I → X.self.C, σ = a + (emb _ 𝔽 <| e ·) := by
  choose e small unit using fun i => exists_isUnit_add X.self.C (a i)
  choose γ fix off using fun i => (l i).exists_copy c (Nominal.lies (emb X.self.C 𝔽 (e i)))
  refine ⟨fun i => a i + γ i • emb _ _ (e i), fun i => ⟨?_, add_mem (m i) (𝒞.copy _ (𝒞.mono z (𝒞.const _))), (lying 𝔽 Tᶜ).add_mem (l i) (off i)⟩,
    (UltraPower.mk_eq_mk _).2 (squeeze_zero (g := (1 - ‖a ·‖)) (by simp) (by simpa using small) (by simpa [isUnit_iff_rank.1 u] using (UltraPower.tendsto_rank tripleUltrafilter a).const_sub 1)),
    fun i => γ i • e i, by simp only [map_smul]; rfl⟩
  rw [isUnit_iff_rank, ← isUnit_iff_rank.1 (unit i), ← rank_smul (γ i) (_ + emb _ _ _), smul_add, fix]

def Clears (σ : I → 𝔽) (D : P → ℝ) (s : 𝔽) : Prop := ∃ a : I → 𝔽, (∀ i, a i ∈ 𝒞.sec D) ∧ lim₃ a = lim₃ σ * diagonalUltrapowerEmbedding s

theorem exists_clears (k : D ∈ 𝒞.degs) (m : s ∈ secs X D) (pos : 0 < κ) (c : T.Countable) :
    ∃ σ : I → 𝔽, (∀ i, IsUnit (σ i) ∧ σ i ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ (σ i)) ∧ 𝒞.Clears σ (D + κ • X.first) s := by
  obtain ⟨z, rfl⟩ := mk₂_surjective s
  have : Nonempty {σ : 𝔽 // σ ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ σ} := ⟨0, zero_mem _, .of_fixed smul_zero⟩
  obtain ⟨x, h⟩ := exists_diagonal_choice_eventually (p := fun n q (x : {σ : 𝔽 // σ ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ σ} × 𝒞.sec (D + κ • X.first)) =>
      1 - ‖x.1.1‖ ≤ 1 / (n + 1) ∧ ‖x.1 * X.self.embed (z (outer q)) - x.2‖ ≤ 1 / (n + 1)) fun n => by
    filter_upwards [(((mk_mem_secs_iff_tendsto (𝒞.convex k)).1 m).comp tendsto_outer).eventually (𝒞.clear k (lt_min pos (Nat.one_div_pos_of_nat (n := n))))] with q h
    obtain ⟨σ, i, b, j, large, ap, near⟩ := h _ rfl
    obtain ⟨U, cU, off, on⟩ := ap.symm.exists_countable
    obtain ⟨V, sub, cV, l⟩ := off.exists_countable
    obtain ⟨γ, fix, into⟩ := Grand.Transport.exists_perm_into (O := Tᶜ) cU cV fun k => sites_large (by simpa using k.union c)
    have le := first_mono X (min_le_left κ (1 / (n + 1)))
    refine ⟨(⟨γ • σ, 𝒞.copy γ (𝒞.mono le i), (l.image γ).mono (image_subset_iff.2 fun t m => (into ⟨t, ⟨m, sub m⟩, rfl⟩).1)⟩, ⟨γ • b, 𝒞.copy γ (𝒞.mono (add_le_add le_rfl le) j)⟩), fun k l => ?_⟩
    have := (min_le_right κ _).trans (Nat.one_div_le_one_div l)
    rw [← (X.self.embed.lies_iff.2 on).fixed fix]
    simp only [← smul_mul', ← smul_sub, rank_smul]
    exact ⟨by linarith, near.trans this⟩
  obtain ⟨σ, k, e, -⟩ := 𝒞.exists_units (x · |>.1.2.1) (X.isBig_first.smul pos).2 (isUnit_iff_rank.2 ((Laurent.rank_le_one _).antisymm (sub_nonpos.1 <|
    ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun n => le_of_tendsto ((UltraPower.tendsto_rank ..).const_sub 1) ((h n).mono fun _ => And.left)))) c (x · |>.1.2.2)
  refine ⟨σ, k, (x · |>.2), (x · |>.2.2), .symm ?_⟩
  rw [e, diagonalUltrapowerEmbedding_mk, ← map_mul, UltraPower.mk_eq_mk]
  exact Metric.tendsto_nhds.2 fun ε p => let ⟨n, l⟩ := exists_nat_one_div_lt p; (h n).mono fun _ h => by simpa using! h.2.trans_lt l

theorem exists_common {A : Set (𝔽 × (P → ℝ))} (f : A.Finite) (pos : 0 < κ) (c : T.Countable) :
    ∃ σ : I → 𝔽, (∀ i, IsUnit (σ i) ∧ σ i ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ (σ i)) ∧ ∀ p ∈ A, p.2 ∈ 𝒞.degs → p.1 ∈ secs X p.2 → 𝒞.Clears σ (p.2 + κ • X.first) p.1 := by
  induction A, f using Finite.induction_on generalizing κ with
  | empty => exact ⟨1, fun _ => ⟨isUnit_one, 𝒞.one (X.isBig_first.smul pos).2, .of_fixed smul_one⟩, by simp⟩
  | @insert p A _ _ ih =>
    by_cases m : p.2 ∈ 𝒞.degs ∧ p.1 ∈ secs X p.2
    swap; exact (ih pos).imp fun _ h => ⟨h.1, forall_mem_insert.2 ⟨fun a b => (m ⟨a, b⟩).elim, h.2⟩⟩
    obtain ⟨σ, h, old⟩ := ih (half_pos pos)
    obtain ⟨U, cU, l⟩ := exists_lies σ
    obtain ⟨τ, k, new⟩ := 𝒞.exists_clears m.1 m.2 (half_pos pos) (c.union cU)
    have mul {σ τ : I → 𝔽} {D s} (m : ∀ i, σ i ∈ 𝒞.sec ((κ / 2) • X.first)) : 𝒞.Clears τ (D + (κ / 2) • X.first) s → 𝒞.Clears (σ * τ) (D + κ • X.first) s :=
      fun ⟨a, k, e⟩ => ⟨σ * a, fun i => 𝒞.mono (le_of_eq (by module)) (𝒞.mul (m i) (k i)), by rw [map_mul, map_mul, e, mul_assoc]⟩
    refine ⟨σ * τ, fun i => ⟨(h i).1.mul (k i).1, 𝒞.mono (le_of_eq (by module)) (𝒞.mul (h i).2.1 (k i).2.1), (lying 𝔽 Tᶜ).mul_mem (h i).2.2 ((k i).2.2.mono (by simp))⟩,
      forall_mem_insert.2 ⟨fun _ _ => mul (h · |>.2.1) new, fun p a b c => ?_⟩⟩
    rw [show σ * τ = τ * σ from funext fun i => commute_of_lies (l.apply i) ((k i).2.2.mono (by simp))]
    exact mul (k · |>.2.1) (old p a b c)

theorem exists_pair {A : Set 𝔽} (f : A.Finite) (sub : A ⊆ secs X D) (a : w ∈ 𝒞.degs) (b : D ∈ 𝒞.degs) (le : w ≤ D) (pos : 0 < κ) (c : T.Countable) :
    ∃ (σ : I → 𝔽) (α : 𝔽 → I → 𝔽), (∀ i, IsUnit (σ i) ∧ σ i ∈ 𝒞.sec (κ • X.first) ∧ Lies Tᶜ (σ i)) ∧ (∀ s ∈ A, lim₃ (α s) = lim₃ σ * diagonalUltrapowerEmbedding s) ∧
      ∀ s ∈ A, ∀ i, α s i ∈ 𝒞.sec (D + κ • X.first) ∧ (s ∈ secs X w → α s i ∈ 𝒞.sec (w + κ • X.first)) := by
  obtain ⟨σ, h, k⟩ := 𝒞.exists_common (f.prod (toFinite {w, D})) pos c
  have this (s) (m : s ∈ A) : ∃ α : I → 𝔽, lim₃ α = lim₃ σ * diagonalUltrapowerEmbedding s ∧ ∀ i, α i ∈ 𝒞.sec (D + κ • X.first) ∧ (s ∈ secs X w → α i ∈ 𝒞.sec (w + κ • X.first)) := by
    by_cases n : s ∈ secs X w
    · exact (k (s, w) ⟨m, .inl rfl⟩ a n).imp fun _ h => ⟨h.2, fun i => ⟨𝒞.mono (add_le_add_left le _) (h.1 i), fun _ => h.1 i⟩⟩
    · exact (k (s, D) ⟨m, .inr rfl⟩ b (sub m)).imp fun _ h => ⟨h.2, fun i => ⟨h.1 i, (absurd · n)⟩⟩
  choose! α e m using this
  exact ⟨σ, α, h, e, m⟩

end Letters

variable (C) in
structure Thaws where
  hom : S.E →ₒ UltraPower S.E tripleUltrafilter
  x (s : 𝔽) : hom (S.x s) = UltraPower.map tripleUltrafilter S.x (diagonalUltrapowerEmbedding s)
  y (s : 𝔽) : hom (S.y s) = UltraPower.map tripleUltrafilter S.y (diagonalUltrapowerEmbedding s)
  modulus {D : P → ℝ} {ε : ℝ≥0∞} : IsConvex D → 0 < ε → ∃ δ > 0, ∀ v : S.E, ‖v‖ ≤ δ → Rk (S.gen D ⊓ (S.act v).range) ⊥ ≤ ε
  copy (γ : 𝔖) (f : S.E) {N : Set S.E} (D D' : P → ℝ) : N.Finite →
    Rk ((S.gen D).map (S.act (γ • f))) (S.image ((γ • ·) '' N) (S.gen D')) ≤ Rk ((S.gen D).map (S.act f)) (S.image N (S.gen D'))
  rank {ι : Type} [Finite ι] {D E : P → ℝ} {f : S.E} {g : ι → S.E} {Λ F : I → S.E} {G : ι → I → S.E} {r : ℝ≥0∞} : IsConvex D → IsConvex E →
    lim₃ F = lim₃ Λ * hom f → (∀ j, lim₃ (G j) = lim₃ Λ * hom (g j)) → (∀ i, (S.gen D).map (S.act (F i)) ≤ S.gen E) → (∀ i j, ∀ u ∈ S.gen 0, G j i • u ∈ S.gen E) →
    Rk ((S.gen D).map (S.act f)) (⨆ j, (span _ S.seed).map (S.act (g j))) < r → ∀ᶠ i in tripleUltrafilter, Rk ((S.gen D).map (S.act (F i))) (S.image (range (G · i)) (span _ S.seed)) < r
  slight {ι : Type} [Finite ι] {ε δ : ℝ} {L : ι → List (𝔽 × 𝔽)} {σ τ : I → 𝔽} {a b : ι → 𝔽 × 𝔽 → I → 𝔽} : C.Slight ε (range (total S <| L ·)) → ε < δ →
    (∀ j, ∀ p ∈ L j, lim₃ (a j p) = lim₃ σ * diagonalUltrapowerEmbedding p.1 ∧ lim₃ (b j p) = diagonalUltrapowerEmbedding p.2 * lim₃ τ) →
    ∀ᶠ i in tripleUltrafilter, C.Slight δ (range fun j => ((L j).map fun p => S.x (a j p i) * S.y (b j p i)).sum)

structure Thaws.Terms (Θ : Thaws C) (𝒞 : Letters X) (p : S.Rule) (b : Set S.E) (M : Set 𝔽) (κ : ℝ) (w D' E : P → ℝ) where
  q : I → S.Rule
  σ : I → 𝔽
  (f Λ : I → S.E)
  α : 𝔽 → I → 𝔽
  F : S.E → I → S.E
  den (i : I) : (q i).den.1 = f i * S.x (σ i)
  rel (i : I) : (q i).B = (F · i) '' p.B
  unit (i : I) : IsUnit (σ i) ∧ σ i ∈ secs X (κ • X.first)
  f_mem (i : I) : f i ∈ S.poly E E
  α_mem : ∀ s ∈ M, ∀ i, α s i ∈ secs X E ∧ (s ∈ secs X w → α s i ∈ 𝒞.sec (w + κ • X.first))
  F_mem : ∀ g ∈ b ∪ p.B, ∀ i, F g i ∈ S.poly E E ∧ (g ∈ b → F g i ∈ S.poly (w + κ • X.first) (D' + κ • X.first))
  lim_α : ∀ s ∈ M, lim₃ (S.x <| α s ·) = lim₃ (S.x <| σ ·) * Θ.hom (S.x s)
  lim_den : lim₃ (q · |>.den.1) = lim₃ Λ * Θ.hom p.den
  lim_f : ∀ s ∈ M, lim₃ (fun i => f i * S.x (α s i)) = lim₃ Λ * Θ.hom (p.den * S.x s)
  lim_F : ∀ g ∈ b ∪ p.B, ∀ s ∈ M, lim₃ (fun i => F g i * S.x (α s i)) = lim₃ Λ * Θ.hom (g * S.x s)
  slight {ε δ : ℝ} : C.Slight ε p.B → ε < δ → ∀ᶠ i in tripleUltrafilter, C.Slight δ (q i).B

end FormsAsCovers.Summit.Far
