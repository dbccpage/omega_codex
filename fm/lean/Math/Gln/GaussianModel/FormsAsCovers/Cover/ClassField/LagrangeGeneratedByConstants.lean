import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.WeilGroupAction
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Rosenlicht
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ShadowSubspace
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.JointHeights.Main
import Gln.GaussianModel.MaassForms.TwoLegs.FixedLeg.FibreRestriction

noncomputable section
namespace FormsAsCovers.Cover.ClassField
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology Powers Powers.Cover Finset
open GaussianFoundations.Laurent (Products)
open Grand.Far (Const)
open Shtuka (Kbar)

variable {L Ω E : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] {F : CoverField L} {k : SubField Ω} {φ : Scaling k} {ε : ℝ}

variable (φ) in
structure Flows (a : SitedFieldEmbedding F.lin Ω) : Prop where
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : k (a (F.const C))
  flow (t) (X : F.lin.Sub Unit) : φ.emb t (a X) = a (F.flow t.log X)

structure IsThin (m : ℕ) (K : F.lin.Sub Unit) : Prop where
  corank : m * (1 - rk K) = 1
  inf_eq : (range m).inf (fun j : ℕ => F.flow j K) = ⊥

theorem IsThin.thin_field_property {m K} (h : IsThin (F := F) m K) (a : SitedFieldEmbedding F.lin Ω) (σ : ℕ → SitedFieldEmbedding Ω Ω) (e : ∀ j, σ j (a K) = a (F.flow j K)) {S} (fix : ∀ j, σ j S = S) :
    rk S ≤ m * exc S (a K) := by
  simpa using exc_le_mul_of_conjugates_inf_bot (n := m) (B := ⊥) (K := a K) σ (by simp) (by simp) fix (by simpa [e] using congr(a $h.inf_eq))

theorem IsThin.map {G : CoverField L} {m K} (h : IsThin (F := F) m K) (σ : Emb F.lin G.lin) (e : ∀ t, G.flow t (σ K) = σ (F.flow t K)) : IsThin m (σ K) :=
  ⟨by simpa using h.corank, by simpa [e] using congr(σ $h.inf_eq)⟩

theorem mem_of_near {ι : Type} [Finite ι] {X : Ω.Sub ι} (h : ∀ ε > 0, ∃ Y, k Y ∧ dist X Y < ε) : k X := (k.closed ι).closure_subset (Metric.mem_closure_iff.2 h)

theorem exists_of_rawHull_lt {Λ c : ℝ} {B : Ω.Sub Unit} (h : rawHull k Λ ⊤ B < c) : ∃ S, k S ∧ 1 - rk S + Λ * exc S B < c := by
  have : Nonempty {K : Ω.Sub Unit // k K} := ⟨⊤, k.top⟩
  simpa [excess_top_eq_one_sub_rk] using exists_lt_of_ciInf_lt h

theorem Flows.exists_thin {a : SitedFieldEmbedding F.lin Ω} (h : Flows φ a) (rich : k.Rich) (𝓜 : F.Moderate) {X : Ω.Sub Unit} (mem : (k ⊔ a.range) X) (pos : 0 < ε) :
    ∃ A m K, dist X A < ε ∧ IsThin m K ∧ (1 - rk A) * ((sys ⊤ A * sys ⊤ (a K)).hull k (2 * m) - m) ≤ ε * m := by
  choose K eq bot using 𝓜.kernel
  have thin (q w : ℕ+) : IsThin ((4 * q) ^ 𝓜.e * w) (K q w) := ⟨by simpa [eq, excess_top_eq_one_sub_rk] using (𝓜.isCell q w).size.symm, bot q w⟩
  let 𝒞 : Cells k 1 := ⟨rich, 𝓜.e, fun q w => sys ⊤ (a (K q w)), fun q w => isCell_top (by simpa using (thin q w).corank) fun S m => by
    simpa using (thin q w).thin_field_property a (φ.emb <| Real.exp ·) (by simp [h.flow]) fun _ => φ.emb_const _ m⟩
  have low : k ≤ 𝒞.field φ ∅ := fun _ _ _ m => Cells.mem_field (Cells.tame_const m)
  have cost (A : F.lin.Sub Unit) (q w) : 𝒞.cost q w (a A) ≤ 𝓜.cost q w A := by
    obtain rfl | ne := eq_or_ne A ⊤
    · rw [(𝒞.cost q w).const (by simp), (𝓜.cost q w).const (Class.top _)]
    have := sub_nonneg.2 (rk_le_one A)
    rw [Cells.eq_corank_mul_hull_sub_for_cost _ ne, Cells.eq_corank_mul_hull_sub_for_cost _ (by simpa using a.isometry.injective.ne ne), Emb.rk_eq]
    gcongr _ * (?_ - _)
    simpa [eq] using hull_map_le (k := F.consts) (k' := k) (Λ := 2 * 𝓜.n q w) a (by rintro _ ⟨C, -, rfl⟩; exact h.const C) (sys ⊤ A * 𝓜.E q w) (by positivity)
  have all : ⊤ ≤ (𝒞.field φ ∅).preimage a := Tuples.Sum.le_of_unit 𝓜.rich.packings le_top ((SitedFieldEmbedding.range_le _).2 fun _ _ C => low (h.const C)) fun A _ =>
    map_mem_closure a.continuous (Cells.dense_tame 𝓜.dense A) fun A ⟨⟨C, C0, l⟩, _⟩ => ⟨⟨C, C0, fun q w t z => h.flow t A ▸ (cost ..).trans (l q w t z)⟩, by simp⟩
  obtain ⟨A, ⟨⟨C, C0, l⟩, -⟩, near⟩ := Metric.mem_closure_iff.1 (sup_le low ((SubField.gc a _ _).2 all) mem) ε pos
  obtain ⟨q, big⟩ := exists_nat_gt (3 * C / ε)
  lift q to ℕ+ using Nat.cast_pos.1 (big.trans_le' (by positivity))
  refine ⟨A, _, _, near, thin q q, ?_⟩
  obtain rfl | ne := eq_or_ne A ⊤
  · simp; positivity
  specialize l q q 1 one_pos
  rw [φ.emb_one, Cells.eq_corank_mul_hull_sub_for_cost _ ne] at l
  refine le_trans (by simp [𝒞, Cells.n]) (l.trans ?_)
  grw [← (div_le_iff₀' (by positivity)).2 ((div_lt_iff₀ pos).1 big).le]
  exact le_of_eq (by simp [𝒞, Cells.n]; ring)

variable (L) in
abbrev LieCover := {N : Σ Z, Integers.Cover (thetaCode L) Z // N.1.Lie}

theorem exists_lie (a : SitedFieldEmbedding (Kbar L).lin Ω) {X : Ω.Sub Unit} (mem : (k ⊔ a.range) X) (pos : 0 < ε) :
    ∃ (N : LieCover L) (Y : _), (k ⊔ (a.comp (toBar (.of N.1.2))).range) Y ∧ dist X Y < ε := by
  have dense {ι : Type} [Finite ι] (X : (Kbar L).lin.Sub ι) {ε} (pos : 0 < ε) :
      ∃ (N : LieCover L) (Y : _), dist X (toBar (.of N.1.2) Y) < ε := by
    obtain ⟨_, N, m⟩ := exists_cover_of_mem ((Kbar L).closure_incl X)
    obtain ⟨_, _, M, lie, -, -, Y, m, near⟩ := N.exists_lie m pos
    obtain ⟨Y, rfl⟩ := (CoverField.of M).field.exists_incl m
    exact ⟨⟨⟨_, M⟩, lie⟩, Y, by rwa [← (Kbar L).incl.dist_eq, SubField.incl_inclusion]⟩
  have : Nonempty (LieCover L) := (dense (ι := Unit) ⊤ pos).nonempty
  refine (SubField.iSup_directed (F := fun N : LieCover L => k ⊔ (a.comp (toBar (.of N.1.2))).range) fun N P => ?_).1
    (SubField.mono (sup_le (le_iSup_of_le this.some le_sup_left) ((SitedFieldEmbedding.range_le _).2 fun ι _ X => ?_)) mem) ε pos
  · obtain ⟨_, M, _, _, lie, n, p, -⟩ := Motives.GaloisCurveConstruction.exists_sup N.1.2 P.1.2 N.2 P.2
    have mono {F : CoverField L} (le : F.field ≤ (CoverField.of M).field) : (a.comp (toBar F)).range ≤ (a.comp (toBar (.of M))).range :=
      (SitedFieldEmbedding.range_le _).2 fun _ _ X => ⟨SubField.inclusion le X, trivial, congrArg (a ·) ((Kbar L).incl.eq_iff.1 (by simp only [SubField.incl_inclusion]))⟩
    exact ⟨⟨⟨_, M⟩, lie⟩, sup_le_sup_left (mono n.le) _, sup_le_sup_left (mono p.le) _⟩
  refine mem_of_near fun ε pos => ?_
  obtain ⟨N, Y, near⟩ := dense X pos
  exact ⟨_, SubField.mem_iSup N (SubField.sup_right (SitedFieldEmbedding.range_self _ Y)), (a.dist_eq ..).trans_lt near⟩

theorem Flows.exists_section {a : SitedFieldEmbedding (Kbar L).lin Ω} (h : Flows φ a) (rich : k.Rich) {X : Ω.Sub Unit} (mem : (k ⊔ a.range) X) (pos : 0 < ε) :
    ∃ m K S, IsThin m K ∧ Indep X (a K) ∧ k S ∧ rk X + 2 * m * exc S (X ⊔ a K) < rk S + 8 * ε := by
  obtain ⟨N, Y, mem, near⟩ := exists_lie a mem pos
  obtain ⟨𝓜⟩ := CoverField.moderate_of_lie N.1.2 N.2
  obtain ⟨A, m, K, near', thin, hull⟩ := Flows.exists_thin (φ := φ) ⟨fun C => by simpa only [SitedFieldEmbedding.comp_apply, CoverField.inclusion_const] using h.const C,
    fun t X => by simp only [SitedFieldEmbedding.comp_apply, CoverField.inclusion_flow, h.flow]⟩ rich 𝓜 mem pos
  replace thin := thin.map (toBar (.of N.1.2)).toEmb fun t => (CoverField.inclusion_flow ..).symm
  rw [SitedFieldEmbedding.comp_apply] at hull
  generalize toBar _ K = K at thin hull
  obtain ⟨T, c, x, o⟩ := Site.exists_large ((eventually_on X).and (eventually_on A))
  obtain ⟨g, -, off⟩ := Legs.Frozen.exists_off c K K
  replace thin := thin.map (perm g) (by simp)
  rw [← sys_perm g _ (a K), ← a.map_perm, Lax.map_top] at hull
  generalize perm g K = K at thin hull off
  have i {X : Ω.Sub Unit} (x : On T X) : Indep X (a K) := ⟨T, x, a.on off⟩
  have co := thin.corank
  have m0 : (0 : ℝ) < m := m.cast_nonneg.lt_of_ne' (left_ne_zero_of_mul_eq_one co)
  obtain ⟨S, const, lt⟩ := exists_of_rawHull_lt (k := k) (Λ := 2 * m) (B := A ⊔ a K) (c := 1 - rk A + 2 * ε) <| by
    obtain rfl | ne := eq_or_ne A ⊤
    · exact (rawHull_le (by positivity) k.top).trans_lt (by simpa)
    have : 0 < 1 - rk A := by simpa [excess_top_eq_one_sub_rk] using (over_top (k := k).2 ne).pos
    rw [sys_mul (by simp) o (by simp) (a.on off), Sys.hull_sys] at hull
    simp only [top_inf_eq, inf_top_eq, excess_top_eq_one_sub_rk, (i o).rk_sup, sub_sub_cancel, Emb.rk_eq, eq_inv_of_mul_eq_one_right co] at hull
    field_simp at hull; linarith
  refine ⟨m, K, S, thin, i x, const, ?_⟩
  have e : m * exc (A ⊔ a K) (X ⊔ a K) = exc A X := by
    rw [show exc (A ⊔ a K) (X ⊔ a K) = exc A X * (1 - rk K) by simpa using excess_sup_pow₂ (i o) (i x), mul_left_comm, co, mul_one]
  grw [excess_triangle₄ S (A ⊔ a K)]
  linarith [dist_eq_two_mul_excess A X, dist_triangle X Y A, dist_comm A X]

theorem Flows.sup_fixed [Products Ω] [Products E] {a : SitedFieldEmbedding (Kbar L).lin E} {j : SitedFieldEmbedding E Ω} (h : Flows φ (j.comp a)) (rich : k.Rich)
    (le : j.range ≤ k ⊔ (j.comp a).range) (𝒜 : Blur.Dense.Action E (Multiplicative ℝ)) (flow : ∀ t (X : E.Sub Unit), j (𝒜.σ t X) = φ.emb t.toAdd.exp (j X)) :
    𝒜.field ⊔ a.range = ⊤ := by
  refine top_unique (Tuples.Sum.le_of_unit (((Volume.Exact.packings (k := (Kbar L).consts)).mono le_top).image a) le_top le_sup_right fun X _ =>
    mem_of_near fun ε pos => ?_)
  obtain ⟨m, K, S, thin, ⟨T, x, off⟩, const, lt⟩ := h.exists_section rich (le (j.range_self X)) (ε := ε / 16) (by positivity)
  rw [SitedFieldEmbedding.on_iff] at x; rw [SitedFieldEmbedding.comp_apply, SitedFieldEmbedding.on_iff] at off
  obtain ⟨R, c, s, b⟩ := Site.exists_large ((eventually_on S).and (eventually_on (X ⊔ a K)))
  obtain ⟨Y, -, dom⟩ := Tuples.exists_dominates (W := Rᶜ) (((Volume.Exact.packings (k := (Kbar L).consts)).image a).mono le_top) j s c
    (fun f => Set.not_countable_univ (Set.union_compl_self R ▸ c.union f.countable)) disjoint_compl_right
  have orbit (t) : exc Y (𝒜.σ t (X ⊔ a K)) ≤ exc S (j (X ⊔ a K)) := by
    rw [← (φ.emb t.toAdd.exp).excess_hom_eq S, φ.emb_const _ const, ← flow, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, dom.rk_eq]
    exact sub_le_sub_left (dom.le (by rwa [compl_compl, SitedFieldEmbedding.on_iff])) _
  obtain ⟨S, fix, lt⟩ := exists_of_rawHull_lt (c := 1 - rk X + ε / 2) <| (𝒜.rawHull_le (Λ := 2 * m) (Class.top _) (by positivity) orbit).trans_lt <| by
    simp only [Emb.rk_eq, SitedFieldEmbedding.comp_apply] at lt; simp only [excess_top_eq_one_sub_rk, dom.rk_eq, Hom.map_sup, Nat.card_unique, Nat.cast_one]; linarith
  have fair := thin.thin_field_property a (𝒜.σ <| .ofAdd ·) (fun i => j.eq_iff.1 ((flow ..).trans ((h.flow ..).trans (by simp)))) fun _ => 𝒜.field_iff.1 fix _
  obtain ⟨Z, mem, near⟩ := Legs.Frozen.exists_cancelled (Ω' := E) (F := 𝒜.field ⊔ a.range) (Class.sup _ (SubField.sup_left fix) (SubField.sup_right (a.range_self K))) T (rk K)
  replace near := mul_le_mul_of_nonneg_left (near (.refl _) X (a K) x off (by simp)) m.cast_nonneg
  have sup := Indep.rk_sup ⟨T, x, off⟩
  rw [PartialFieldEmb.refl_apply, PartialFieldEmb.refl_apply, mul_left_comm, thin.corank, dist_comm, dist_eq_two_mul_excess (S ⊔ _)] at near
  refine ⟨Z, mem, ?_⟩
  simp only [exc, sup_assoc, sup_of_le_right (le_sup_right (a := X) (b := a K)), Emb.rk_eq, Nat.card_unique, Nat.cast_one] at near fair lt sup
  linear_combination near + fair * 2 + lt * 2 + 2 * m * sup + 2 * rk X * thin.corank

end FormsAsCovers.Cover.ClassField
