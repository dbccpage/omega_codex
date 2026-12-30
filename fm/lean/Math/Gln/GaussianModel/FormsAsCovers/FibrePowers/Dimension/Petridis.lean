import Gln.GaussianModel.AllRanks.CountingFunctions.RuzsaInequalityFieldExtensions

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Filter Topology

variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {Λ a b t u v : ℝ} {m : Sys F → ℝ → ℝ} {U U' : Set Site}

theorem petridis_raw_mul_le_sub [Complete Ω] {S : Sys Ω} {N A B Y : Ω.Sub Unit} (r : k.Rich) (s : S.Over k ⊤) (a0 : 0 < a) (zb : 0 ≤ b) (n : k N) (y : k Y) (le : Y ≤ N)
    (c : U.Countable) (c' : U'.Countable) (d : Disjoint U U') (on : On U N) (oa : On U A) (ob : On U' B) : exc N A * (sys ⊤ B * S).raw k b ≤
      (sys Y (A ⊔ B) * S).raw k b + (sys N A * S).raw k a - (sys Y A * S).raw k a + b * exc ⊤ B * ((sys N A * S).raw k a / a) := by
  have h₁ := Sys.unnormalizedHull_le_mul (X := sys ⊤ B * S) (Y := sys N A) r (Sys.source_mem_mul (Sys.source_mem_sys.2 k.top) s.source) (Sys.source_mem_sys.2 n) zb
  rw [mul_comm _ (sys N A), ← mul_assoc, sys_mul_of_disjoint d on oa (On U').top ob, inf_top_eq, Sys.rank_sys, mul_comm] at h₁
  refine h₁.trans ?_
  obtain ⟨V, cv, oy, -⟩ := Sys.exists_sites Y N
  obtain ⟨P, D, T, -, dt, op, od, rfl⟩ := S.exists_off ((c.union c').union cv)
  have oab : On (U ∪ U' ∪ V) (A ⊔ B) := On.inl (Class.sup _ (On.inl oa) (On.inr ob))
  have kp := (Sys.over_sys.1 s).1
  rw [sys_mul_of_disjoint dt (On.inl (On.inl on)) oab op od, sys_mul_of_disjoint dt (On.inl (On.inl on)) (On.inl (On.inl oa)) op od,
    sys_mul_of_disjoint dt (On.inr oy) (On.inl (On.inl oa)) op od, sys_mul_of_disjoint dt (On.inr oy) oab op od]
  simp only [Sys.raw_sys_eq_unnormalisedHull]
  have ok : On (U ∪ T) (A ⊔ D) := Class.sup _ (On.inl oa) (On.inr od)
  obtain ⟨R, i, o⟩ : ∃ R, IsMinimiser k a (N ⊓ P) (A ⊔ D) R ∧ On (U ∪ T) R :=
    ⟨_, isMinimiser (k.inf n kp) a0.le _, on_minimiser a0.le (Class.inf _ (On.inl on) (On.inr op)) ok⟩
  have e := excess_inf_sup_of_on_compl₂ o ok (Class.top _) (On.mono ob (d.union_left (dt.symm.mono_right (Set.subset_union_right.trans Set.subset_union_left))).subset_compl_left)
  rw [inf_top_eq, sup_right_comm] at e
  have := exc_nonneg ⊤ B
  linear_combination rawHull_le_add_excess (k := k) zb (N ⊓ P) (R ⊔ Y ⊓ P) (A ⊔ B ⊔ D) + unnormalisedHull_sup_le (k := k) zb R (Y ⊓ P) (A ⊔ B ⊔ D) +
    unnormalisedHull_le_mul (A := A ⊔ B ⊔ D) i.mem zb + exc_sup_eq_sub_of_le (inf_le_inf_right P le) R + b * e - i.eq +
    rawHull_le (N := Y ⊓ P) (A := A ⊔ D) a0.le i.mem + b * exc ⊤ B * (le_div_iff₀' a0).2 i.mul_share_le

variable (k₀) in
structure IsReadingFunction (m : Sys F → ℝ → ℝ) : Prop extends RawMeter k₀ fun Λ N A => exc N A * m (sys N A) Λ where
  rich : k₀.Rich
  sub {a b : ℝ} {N A B Y : F.Sub Unit} {U U' : Set Site} : 0 < a → 0 ≤ b → k₀ N → k₀ Y → Y ≤ N → U.Countable → U'.Countable → Disjoint U U' →
    On U N → On U A → On U' B → exc N A * (exc ⊤ B * m (sys ⊤ B) b) ≤
      exc Y (A ⊔ B) * m (sys Y (A ⊔ B)) b + exc N A * m (sys N A) a - exc Y A * m (sys Y A) a + b * exc ⊤ B * (exc N A * m (sys N A) a / a)

theorem isReadingFunction_hull [Complete Ω] (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (r₀ : k₀.Rich) (r : k.Rich) {S : Sys Ω} (s : S.Over k ⊤) :
    IsReadingFunction k₀ fun N => (sysMap σ N * S).hull k := by
  have h := RawMeter.single r s one_pos
  simp only [mul_one, div_one] at h
  have ex (N A : F.Sub Unit) : exc (σ N) (σ A) = exc N A := σ.toEmb.excess_hom_eq ..
  have e {N Λ} (n : k₀ N) (l : 0 ≤ Λ) (A) : exc N A * (sysMap σ (sys N A) * S).hull k Λ = (sys (σ N) (σ A) * S).raw k Λ / S.rank := by
    rw [← Sys.excess_mul_hull_mul (c n) s l, sysMap_sys, ex]
  refine ⟨⟨fun A l n => ?_, fun A B l n o => ?_, fun A l n o => ?_, fun {a b N A B M U U'} a0 b0 n o u u' d on oa ob => ?_⟩, r₀,
    fun {a b N A B M U U'} a0 b0 n o l u u' d on oa ob => ?_⟩
  · simpa only [e n l, ex] using h.mem (σ A) l (c n)
  · rw [e n l, e o l, ← ex, ← ex]; simpa using h.le (σ A) (σ B) l (c n) (c o)
  · rw [e n l, e o l, e (k₀.sup n o) l, e (k₀.inf n o) l]; simpa using h.submodular (σ A) l (c n) (c o)
  · rw [e k₀.top b0, e n a0.le, e (k₀.inf o n) a0.le, ← ex, ← ex, ← ex]
    simpa using h.petridis a0 b0 (c n) (c o) u u' d (σ.on on) (σ.on oa) (σ.on ob)
  · rw [e k₀.top b0, e n a0.le, e o a0.le, e o b0, ← ex, ← ex, show σ (A ⊔ B) = σ A ⊔ σ B by simp, show σ (⊤ : F.Sub Unit) = ⊤ by simp]
    have := s.pos
    linear_combination (petridis_raw_mul_le_sub r s a0 b0 (c n) (c o) (σ.toLax.mono l) u u' d (σ.on on) (σ.on oa) (σ.on ob)) / S.rank

variable (k₀ m) in
structure IsBest (a t : ℝ) (U : Set Site) (N A K : F.Sub Unit) : Prop where
  «over» : (sys N A).Over k₀ ⊤
  countable : U.Countable
  source : On U N
  kernel : On U A
  sites : On U K
  mem : k₀ K
  le : K ≤ N
  min {Y : F.Sub Unit} : k₀ Y → Y ≤ N → exc K A * m (sys K A) a + t * exc N K ≤ exc Y A * m (sys Y A) a + t * exc N Y

variable {N A K : F.Sub Unit} {V : Sys F}

theorem IsBest.le_whole (i : IsBest k₀ m a t U N A K) : exc K A * m (sys K A) a + t * exc N K ≤ exc N A * m (sys N A) a := by
  simpa using i.min (Sys.over_sys.1 i.over).1 le_rfl

theorem exists_top_off (B : F.Sub Unit) (c : U.Countable) : ∃ (C : _) (U' : Set Site), U'.Countable ∧ Disjoint U U' ∧ On U' C ∧ sys ⊤ B = sys ⊤ C := by
  obtain ⟨T, t, o, -⟩ := Sys.exists_sites B B
  obtain ⟨g, d⟩ := Site.exists_disjoint t c
  exact ⟨_, _, t.image g, d, On.image o g, by simpa using (sys_perm g ⊤ B).symm⟩

namespace IsReadingFunction
variable [Complete F] (h : IsReadingFunction k₀ m)
include h

theorem exists_best (x : (sys N A).Over k₀ ⊤) (cu : U.Countable) (on : On U N) (oa : On U A) (a0 : 0 ≤ a) (t0 : 0 ≤ t) : ∃ K, IsBest k₀ m a t U N A K := by
  have n := (Sys.over_sys.1 x).1
  have cont : ContinuousOn (fun K => exc K A * m (sys K A) a) {K | k₀ K ∧ K ≤ N} := (LipschitzOnWith.of_le_add_mul' a fun K i K' i' => by
    have le := h.le A A a0 i.1 i'.1
    rw [excess_eq_zero₂.2 inf_le_right, mul_zero, add_zero] at le
    exact le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (excess_le_dist₂ K K') a0))).continuousOn
  have sup : Supermodular (fun K => k₀ K ∧ K ≤ N) fun K => -(exc K A * m (sys K A) a + t * exc N K) := by
    refine ⟨⟨N, n, le_rfl⟩, fun i j => ⟨k₀.sup i.1 j.1, sup_le i.2 j.2⟩, fun i j => ⟨k₀.inf i.1 j.1, inf_le_left.trans i.2⟩, fun {K K'} i j => ?_,
      fun y => (cont.add (by fun_prop)).neg.preimage_isClosed_of_isClosed ((k₀.closed Unit).inter isClosed_Iic) isClosed_Ici,
      0, fun K i => neg_nonpos.2 (add_nonneg (h.mem A a0 i.1).1 (mul_nonneg t0 (by simp)))⟩
    have := excess_submodular₄ N K N K'
    rw [sup_idem, inf_idem] at this
    linear_combination h.submodular A a0 i.1 j.1 + t * this
  refine ⟨_, x, cu, on, oa, sup.on_greatestMax cu fun g fix K i => ?_, sup.greatest.mem.1, sup.greatest.mem.2, fun y l => neg_le_neg_iff.1 (sup.greatest.le ⟨y, l⟩)⟩
  have e₁ : perm g N = N := On.fixed on fix
  have e₂ : perm g A = A := On.fixed oa fix
  refine ⟨⟨k₀.perm_mem g i.1, ((perm g).le_iff.2 i.2).trans_eq e₁⟩, le_of_eq ?_⟩
  conv_rhs => rw [← e₁, ← e₂]
  simp

theorem mul_sub_le (max : IsBest k₀ m a t U N A K) (y : V.Over k₀ ⊤) (a0 : 0 < a) (t0 : 0 ≤ t) (v0 : 0 ≤ v) (l : v ≤ Λ) :
    exc K A / exc N A * (m V (t * Λ) - t * v) ≤ t * ((sys N A * V).hull k₀ Λ - (sys N A * V).hull k₀ v) + t * Λ * (m (sys N A) a / a) := by
  have z := v0.trans l
  have zb := mul_nonneg t0 z
  obtain ⟨n, -, pa⟩ := Sys.over_sys.1 max.over
  obtain ⟨B, pb, le, e⟩ : ∃ B, 0 < (sys ⊤ B).rank ∧ m V (t * Λ) ≤ m (sys ⊤ B) (t * Λ) ∧ ∀ Λ ≥ 0, (sys N A * V).hull k₀ Λ = (sys N A * sys ⊤ B).hull k₀ Λ := by
    obtain ⟨M, B, rfl⟩ := V.exists_rep
    obtain ⟨n, -, p⟩ := Sys.over_sys.1 y
    obtain ⟨f, -, i, e⟩ := exists_source_top h.rich n
    refine ⟨f B, by rwa [Sys.rank_sys, (e B).1], le_of_mul_le_mul_left ?_ p, fun Λ l => by simp only [mul_comm (sys N A), (e B).2 _ max.over Λ l]⟩
    simpa [i, (e B).1, excess_eq_zero₂.2 (le_top (a := M)), excess_eq_zero₂.2 (inf_le_right (a := M) (b := B))] using h.le B (f B) zb n k₀.top
  obtain ⟨B, U', c', d, ob, eq⟩ := exists_top_off B max.countable
  simp only [eq, Sys.rank_sys] at pb le e
  obtain ⟨Y, i⟩ : ∃ Y, IsMinimiser k₀ Λ K (A ⊔ B) Y := ⟨_, isMinimiser max.mem z _⟩
  have h₁ := h.petridis a0 zb max.mem i.mem max.countable c' d max.sites max.kernel ob
  have h₄ := unnormalisedHull_sub_le_of_le max.mem n v0 l max.le (A ⊔ B)
  have h₅ := unnormalisedHull_le_mul (A := A ⊔ B) max.mem v0
  have rank {K} (o : On U K) : exc K (A ⊔ B) = exc K A * exc ⊤ B := by simpa using excess_inf_sup_of_on_compl₂ o max.kernel (Class.top _) (On.compl ob d)
  rw [inf_eq_left.2 i.le] at h₁
  rw [rank max.sites] at h₅
  have small : exc K A * m (sys K A) a ≤ exc N A * m (sys N A) a := by linarith [max.le_whole, mul_nonneg t0 (exc_nonneg N K)]
  have := exc_nonneg K A
  grw [div_le_div_of_nonneg_right small a0.le] at h₁
  rw [mul_div_assoc] at h₁
  grw [le, e Λ z, e v v0, sys_mul_of_disjoint d max.source max.kernel (On U').top ob, inf_top_eq, Sys.hull_sys, Sys.hull_sys, rank max.source]
  generalize m (sys N A) a / a = w at h₁ ⊢
  field_simp
  linear_combination h₁ + max.min i.mem (i.le.trans max.le) + t * (h₄ + h₅ - i.eq + excess_triangle₄ N K Y)

theorem exists_share {X : Sys F} (x : X.Over k₀ ⊤) (y : V.Over k₀ ⊤) (a0 : 0 < a) (t0 : 0 < t) (v0 : 0 ≤ v) (l : v ≤ Λ) : ∃ s : ℝ,
    (∀ u ≥ 0, X.hull k₀ u ≤ m X a / t + u * s) ∧ s * (m V (t * Λ) - t * v) ≤ t * ((X * V).hull k₀ Λ - (X * V).hull k₀ v) + t * Λ * (m X a / a) := by
  obtain ⟨N, A, U, c, -, on, oa, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨K, i⟩ := h.exists_best x c on oa a0.le t0.le
  have := (Sys.over_sys.1 x).2.2
  refine ⟨_, fun u u0 => ?_, h.mul_sub_le i y a0 t0.le v0 l⟩
  grw [Sys.hull_sys, rawHull_le u0 i.mem]
  field_simp; linarith [(h.mem A a0.le i.mem).1, i.le_whole]

end IsReadingFunction
end FormsAsCovers.Powers
