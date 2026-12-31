import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Layers.FlagProduct
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.AlmostInvariantSets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ProductThickPoint

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Layers

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Filter Topology
open Submodule (span subset_span span_le span_mono)
open FormsAsCovers.Summit.Diagonal.True (tensAll finite_tensAll IsWide)
open FormsAsCovers.Powers (Generated drift)
open scoped Pointwise

variable {k K G Ω : Type} [OpField k] [OpField K] [OpField G] [Consts k K] [Consts K G] {x : K →ₒ G}

namespace GradedSmallSetSystem

variable {S : GradedSmallSetSystem x} {l : Ultrafilter Ω} {κ : Ω → ℝ} {V V' : Ω → Set G} {E E' : Set G} {δ r m C η : ℝ}

theorem RankLeModuloRow.lmul {A B : Set G} (a : K) : S.RankLeModuloRow δ r (tens E A) (tens E' B) → S.RankLeModuloRow δ r (tens ((x a * ·) '' E) A) (tens ((x a * ·) '' E') B)
  | ⟨p, N, row, h, k⟩ => by
    have e (E A : Set G) : tens ((x a * ·) '' E) A = (x (ev a) * ·) '' tens E A := by simp [tens_eq, image_image2, image2_image_left, mul_assoc]
    refine ⟨p, (x (ev a) * ·) '' N, ⟨row.1.image _, image_subset_iff.2 fun _ m => span_mono (by rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨_, map_mul ..⟩) (Seeds.mul_mem_span (x (ev a)) (row.2 m))⟩,
      S.mul (ev a) h, ?_⟩
    rw [e, e, ← image_union, Seeds.span_lmul, Seeds.span_lmul]; exact (Rk.map_le ..).trans k

theorem Lim.lmul (h : S.Lim l κ r (tens E <| V ·) (tens E' <| V' ·)) (a : K) : S.Lim l κ r (tens ((x a * ·) '' E) <| V ·) (tens ((x a * ·) '' E') <| V' ·) :=
  fun δ p => (h δ p).mono fun _ => .lmul a

theorem Lim.corner (h : S.Lim l κ m (tens 1 <| V ·) (tens 1 <| V' ·)) (pos : ∀ ω, 0 < κ ω) (row : ∀ ω, IsRow x (V ω)) (f : ∀ ω, (V' ω).Finite) (w : K) :
    S.Lim l κ (‖w‖ * m) (tens {emb K G w} <| V ·) (tens 1 <| V' ·) := by
  have mem : {emb K G w} ⊆ (span Kᵐᵒᵖ (1 : Set G) : Set G) := singleton_subset_iff.2 (one_mul (emb K G w) ▸ Submodule.smul_mem _ (MulOpposite.op w) (subset_span rfl))
  obtain ⟨c, e, -, n⟩ := exists_gcd_left w 0
  have one : S.RankLeModuloRow 0 ‖w‖ {emb K G w} ∅ := ⟨norm_nonneg _, ∅, .empty, S.empty, (Rk_span_le_norm (a := c) (by simp [← map_mul, e])).trans (ENNReal.ofReal_le_ofReal (by simpa using n))⟩
  refine fun δ p => (h δ p).mono fun ω h => ?_
  obtain ⟨γ, e⟩ := exists_move_on TestsBoundedBy.odd ((row ω).1.union (f ω)).countable
  have back (A) (s : A ⊆ V ω ∪ V' ω) : (γ⁻¹ • ·) '' tens 1 A = A := by rw [one_tens, image_image]; exact EqOn.image_eq_self fun a m => inv_smul_eq_iff.2 (e a (s m))
  refine ((one.tens ⟨finite_singleton _, mem.trans (span_le.2 IsRow.one.2)⟩ (row ω) ((h.copy γ⁻¹).mono (back _ (by simp)).ge (back _ (by simp)).le)).trans
    (.of_span (by simpa using tens_subset_span mem subset_span))).weaken (by simp) (by nlinarith [mul_pos p (pos ω), Laurent.rank_le_one w])

variable (S l κ V) in
def Keeps (a : K) : Prop := S.Lim l κ 0 (tens {x a} <| V ·) (tens 1 <| V ·)

variable (same : ∀ c, x (emb k K c) = emb K G (emb k K c)) (pos : ∀ ω, 0 < κ ω) (row : ∀ ω, IsRow x (V ω))

include pos in
theorem Keeps.inv {a b : K} (total : S.Lim l κ C (tens 1 <| V ·) fun _ => ∅) (h : S.Keeps l κ V a) (e : b * a = 1) : S.Keeps l κ V b := fun δ p => by_contra fun no => by
  replace e := map_mul_eq_one x e
  have (j : ℕ) : S.Lim l κ (C - j * δ) (tens 1 <| V ·) fun _ => ∅ := by
    induction j with
    | zero => simpa
    | succ j ih =>
      intro η q
      filter_upwards [(h.mono (fun _ => le_rfl) fun _ => subset_union_left).join ih _ (lt_min p q), Ultrafilter.eventually_not.2 no] with ω ⟨z, N, row, thin, le⟩ no
      have := pos ω
      have big : .ofReal ((0 + δ) * κ ω) ≤ Rk (span Kᵐᵒᵖ (tens 1 (V ω))) (span Kᵐᵒᵖ (N ∪ tens {x a} (V ω))) := le_of_not_ge fun k =>
        no (by simpa [e, singleton_one] using RankLeModuloRow.lmul b ⟨by positivity, N, row, S.mono inf_le_left thin, k⟩)
      rw [union_empty, Submodule.span_union, Rk.sup_left, ← Submodule.span_union, union_comm] at le
      grw [← big] at le
      have rest := (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top le).trans (ENNReal.ofReal_sub _ (by positivity)).ge
      simpa [e, singleton_one] using (RankLeModuloRow.lmul (E' := ∅) (B := ∅) b ⟨sub_nonneg.2 ((ENNReal.ofReal_le_ofReal_iff z).1 (le_add_self.trans le)), N, row, thin,
        rest.trans' (Rk.anti_right (span_mono subset_union_left))⟩).weaken inf_le_right (r' := (C - ↑(j + 1) * δ + η) * κ ω) (by grw [min_le_right]; push_cast; linarith)
  obtain ⟨j, big⟩ := exists_lt_nsmul p (C + 1)
  obtain ⟨ω, h, -⟩ := (this j 1 one_pos).exists
  rw [nsmul_eq_mul] at big; nlinarith [pos ω]

include same pos row

theorem keeps_of_generated {T : Set K} {a} (total : S.Lim l κ C (tens 1 <| V ·) fun _ => ∅) (h : ∀ a ∈ T, S.Keeps l κ V a) (gen : Generated k T a) : S.Keeps l κ V a := by
  have add (a b ω) : tens {x (a + b)} (V ω) ⊆ span Kᵐᵒᵖ (tens {x a} (V ω) ∪ tens {x b} (V ω)) := tens_subset.2 <| by
    rintro _ rfl v m
    simpa only [map_add, add_mul] using! add_mem (subset_span (R := Kᵐᵒᵖ) (mem_union_left _ (mul_mem_tens (mem_singleton (x a)) m)))
      (subset_span (.inr (mul_mem_tens (mem_singleton (x b)) m)))
  induction gen with
  | mem m => exact h _ m
  | const c => exact .of_span pos fun _ => tens_subset_span (singleton_subset_iff.2 (mem_of_eq_of_mem ((same c).trans (one_mul _).symm)
      (Submodule.smul_mem _ (MulOpposite.op (emb k K c)) (subset_span rfl)))) subset_span
  | copy g _ ih =>
    obtain ⟨γ, e⟩ := Seeds.exists_halves (F := G) g 1
    exact Lim.map ih γ (fun _ => subset_span.trans' (le_of_eq (by simp [tens_eq, image_image, smul_mul', e]))) fun _ => le_of_eq (by simp [one_tens, image_image, e])
  | add _ _ a b => exact .left (.of_span pos (add _ _)) (by simpa using Lim.union a b)
  | @mul s t _ _ a b => exact .left (by simpa using Lim.lmul b s) a
  | inv _ e ih => exact ih.inv pos total e
  | @lim u s _ tend ih =>
    intro δ p
    obtain ⟨j, near⟩ := (Metric.tendsto_nhds.1 tend _ (half_pos p)).exists
    refine (ih j _ (half_pos p)).mono fun ω h => ?_
    have one : IsRow x {x (s - u j)} := image_singleton ▸ .image (finite_singleton _)
    rw [← sub_add_cancel s (u j)]
    exact ((RankLeModuloRow.of_span (add ..)).trans ((RankLeModuloRow.of_slight (one.tens (row ω)) (S.times one.1 (row ω) (S.small _))).union h)).weaken (by linarith [dist_eq_norm' (u j) s]) (by nlinarith [pos ω])

theorem Lim.fractions {φ : K →ₒ K} {s t : Set K} (fix : ∀ c, φ (emb k K c) = emb k K c) (f : ∀ ω, (V' ω).Finite) (keeps : ∀ a, S.Keeps l κ V a ∧ S.Keeps l κ V' a)
    (step : S.Lim l κ m (tens 1 <| V ·) (tens 1 <| V' ·)) (h : S.Lim l κ r (tens ((fun a => x a - emb K G (φ a)) '' t) <| V ·) (tens 1 <| V' ·)) (fin : s.Finite) :
    True.Under k η (insert 1 s) t → ∃ w ∈ Icc 0 η, S.Lim l κ (r + (w * m + w * m)) (tens ((fun a => x a - emb K G (φ a)) '' s) <| V ·) (tens 1 <| V' ·)
  | ⟨d, w, unit, small, near⟩ => by
    choose! b mem c eq using near
    obtain ⟨d', inv⟩ := unit.exists_left_inv
    obtain ⟨e, -, rank⟩ := exists_idempotent (R := k) (norm_nonneg w) (Laurent.rank_le_one w)
    obtain ⟨u, v, factor⟩ := exists_factor (rank.ge.trans ((emb k K).rank_map e).ge)
    have left {E r} (a) (h : S.Lim l κ r (tens E <| V ·) (tens 1 <| V' ·)) : S.Lim l κ r (tens ((x a * ·) '' E) <| V ·) (tens 1 <| V' ·) := by
      simpa using (h.lmul a).trans (r' := 0) (B := (tens 1 <| V' ·)) (by simpa using! (keeps a).2)
    have share := left u (((Lim.of_singles pos ((fin.insert 1).image fun a => x (v * c a)) (forall_mem_image.2 fun _ _ => (keeps _).1)).lmul (emb k K e)).left (r := ‖w‖ * m)
      (by simpa [same, rank] using step.corner pos row f (emb k K e)))
    have all := h.union (share.union (step.corner pos row f (φ w)))
    simp only [← union_tens, φ.rank_map] at all
    refine ⟨_, ⟨norm_nonneg w, small⟩, .left (.of_span pos fun _ => tens_subset_span (image_subset_iff.2 fun a i => ?_) subset_span) (left d' all)⟩
    generalize def' : _ '' t ∪ _ = Y
    have one (a) (i : a ∈ insert 1 s) : x (d * a) - emb K G (φ (d * a)) ∈ span Kᵐᵒᵖ Y := by
      subst def'
      rw [sub_eq_iff_eq_add'.1 (eq a i), map_add, map_add, map_add, add_sub_add_comm, map_mul φ, map_mul (emb K G)]
      exact add_mem (span_mono subset_union_left (map_mem_span (emb k K).toRingHom (x.toAddMonoidHom - ((emb K G).comp φ).toAddMonoidHom) (by simp [same, fix, sub_mul]) (mem a i)))
        (sub_mem (subset_span (.inr (.inl ⟨_, ⟨_, ⟨a, i, rfl⟩, rfl⟩, by simp only [← factor, map_mul, mul_assoc]⟩)))
          (Submodule.smul_mem _ (MulOpposite.op (φ (c a))) (subset_span (.inr (.inr rfl)))))
    refine mem_of_eq_of_mem (x := x a - emb K G (φ a)) ?_ (Seeds.mul_mem_span (x d') (sub_mem (one a (.inr i)) (Submodule.smul_mem _ (MulOpposite.op (φ a)) (one 1 (.inl rfl)))))
    simp [sub_mul, mul_sub, ← mul_assoc, map_mul_eq_one x inv]

end GradedSmallSetSystem

variable {k₀ F ι : Type} [OpField k₀] [OpField F] [Consts k₀ F] {f : ι → F →ₒ K}

theorem generated_map {T : Set F} {S : Set K} {f : F →ₒ K} (const : ∀ c, f (emb k₀ F c) ∈ range (emb k K)) (h : ∀ a ∈ T, Generated k S (f a)) {a} (gen : Generated k₀ T a) :
    Generated k S (f a) := by
  induction gen with
  | mem m => exact h _ m
  | const c => exact (const c).elim fun _ e => e ▸ .const _
  | copy g _ ih => exact map_smul f g _ ▸ ih.copy g
  | add _ _ a b => exact map_add f .. ▸ a.add b
  | mul _ _ a b => exact map_mul f .. ▸ a.mul b
  | inv _ e ih => exact ih.inv (map_mul_eq_one f e)
  | lim _ tend ih => exact .lim ih (((map_continuous f).tendsto _).comp tend)

theorem exists_copy_mem {T : ι → Set K} (one : ∀ i, 1 ∈ T i) : ∀ l : List ι, 1 ∈ tensAll T l ∧ ∀ i ∈ l, ∀ a ∈ T i, ∃ γ : 𝔖, γ • a ∈ tensAll T l
  | [] => ⟨rfl, nofun⟩
  | j :: l => let ⟨o, h⟩ := exists_copy_mem one l
    ⟨mem_tens.2 ⟨1, o, 1, one j, by simp⟩, List.forall_mem_cons.2 ⟨fun a m => (exists_move_eq TestsBoundedBy.odd a).imp fun _ e => mem_tens.2 ⟨1, o, a, m, by simpa⟩, fun i k a m =>
      let ⟨γ, h⟩ := h i k a m; let ⟨g, e⟩ := exists_move_eq TestsBoundedBy.even (γ • a); ⟨g * γ, mem_tens.2 ⟨_, h, 1, one j, by rw [map_one, mul_one, mul_smul]; exact e⟩⟩⟩⟩

theorem drift_tens {Λ δ r} {P Q : Set K} {a} (p : 0 < Λ) : Seeds.HasFewFunctions k δ r Q → drift k (Λ * r) (tens P Q) a ≤ drift k Λ P a + δ
  | ⟨z, w, n, few⟩ => sub_le_iff_le_add.1 <| le_excess fun y s q h => by
    rw [drift, ← one_tens, ← excess_assoc, one_tens]
    obtain ⟨v, i, j, l⟩ := exists_ideal_sup k (ev y) (od w)
    refine sub_le_iff_le_add.2 ((excess_le (y := v) q ((Rk_tens_le (fun g m b k => ?_) (fun g _ d => Submodule.mem_sup_right (j ?_)) few).trans
      ((mul_le_mul_right h _).trans (by rw [← ENNReal.ofReal_mul z, mul_left_comm, mul_assoc])))).trans (by simp only [norm_hom] at l; linarith))
    · obtain ⟨c, x, d⟩ := Seeds.mem_share.1 m
      exact Seeds.mem_share.2 ⟨ev c * od b, ev_mul_mem (fun _ m => subset_span (mul_mem_tens m k)) x, i (by simpa [sub_mul] using (map_dvd ev d).mul_right (od b))⟩
    · exact (commute_evenEmbedding_oddEmbedding g _).eq ▸ (map_dvd od d).mul_right _

theorem drift_comm {Λ} {P Q : Set K} (p : P.Finite) (q : Q.Finite) (a) : drift k Λ (tens P Q) a = drift k Λ (tens Q P) a := by
  obtain ⟨γ, e⟩ := exists_comm p q
  obtain ⟨g, half⟩ := Seeds.exists_halves (F := K) 1 γ
  rw [← e, drift, ← excess_copy g]
  simp only [drift, tens_eq {a}, image2_singleton_left, image_image, smul_mul', half, one_smul]

variable (k₀) in
def IsCofinal (T : Set F) : Prop := ∀ ⦃k K ι : Type⦄ [OpField k] [OpField K] [Consts k K] [Serves k K] ⦃f : ι → F →ₒ K⦄, (∀ i, ∃ ψ : k₀ →+* k, ∀ c, f i (emb k₀ F c) = emb k K (ψ c)) →
  ∀ l : List ι, Powers.Generates k (⋃ i ∈ l, range (f i)) → (∀ {A : ℕ → Set F} {μ : ℕ → ℝ}, (∀ m, (A m).Finite ∧ 0 < μ m) →
    Tendsto (fun m => excess k₀ (μ m) (A m) ∅) atTop (𝓝 1) → Tendsto (fun m => excess k ((μ m / 2) ^ l.length) (tensAll (f · '' A m) l) ∅) atTop (𝓝 1)) →
      Powers.Generates k (tensAll (f · '' T) l) ∧ ∀ s : Set K, s.Finite → ∀ η > 0, ∃ t : Finset F, ↑t ⊆ T ∧ True.Under k η s (tensAll (f · '' t) l)

set_option maxHeartbeats 400000 in
theorem exists_words (wide : ∀ S : Finset F, ∀ ε > 0, ∃ μ A, IsWide k₀ ε μ (S : Set F) A) {T₀ : Set F} (count : T₀.Countable) (gen₀ : Powers.Generates k₀ T₀) :
    ∃ T : Set F, T.Countable ∧ IsCofinal k₀ T := by
  obtain ⟨u, sub⟩ := countable_iff_exists_subset_range.1 count
  choose μ A h using fun m : ℕ => wide ((finite_lt_nat m).image u).toFinset _ (Nat.one_div_pos_of_nat (n := m))
  refine ⟨insert 1 T₀ ∪ ⋃ m, A m, (count.insert 1).union (countable_iUnion (h · |>.finite.countable)), fun k K ι _ _ _ _ f const l gen rich => ?_⟩
  choose ψ const using const
  have small {ε : ℝ} (q : 0 < ε) (c : ℝ) := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).eventually_le_const (u := ε) (by simpa)
  have fin (m l) := finite_tensAll (fun i => (h m).finite.image (f i)) l
  replace gen (a) : Generated k (⋃ i ∈ l, f i '' T₀) a := generated_map (f := .id K) mem_range_self (fun _ m => by
    obtain ⟨i, mem, b, rfl⟩ := mem_iUnion₂.1 m
    exact generated_map (S := ⋃ i ∈ l, f i '' T₀) (f := f i) (fun c => by exact ⟨_, (const i c).symm⟩) (fun a k => .mem (mem_biUnion mem (mem_image_of_mem _ k))) (gen₀ b)) (gen a)
  refine ⟨fun a => generated_map (f := .id K) mem_range_self (fun a m => ?_) (gen a), fun s fs η p => ?_⟩
  · obtain ⟨i, m, k⟩ := mem_iUnion₂.1 m
    obtain ⟨γ, k⟩ := (exists_copy_mem (T := (f · '' (insert 1 T₀ ∪ ⋃ m, A m))) (fun _ => by exact ⟨1, by simp⟩) l).2 i m a (image_mono (by grind) k)
    simpa using! (Generated.mem k).copy γ⁻¹
  have one (m : ℕ) (i) : Seeds.HasFewFunctions k (1 / (m + 1 : ℝ)) (2 * μ (m : ℕ)) (f i '' A m) := (Seeds.HasFewFunctions.map (ψ i) (f i).toRingHom (const i)
    (by simpa only [Blur.True.Close, Submodule.span_empty, bot_sup_eq] using! (h m).few)).weaken le_rfl (by nlinarith [(h m).pos, show 1 / (m + 1 : ℝ) ≤ 1 by bound])
  have few (m : ℕ) (l : List ι) : Seeds.HasFewFunctions k (l.length * (1 / (m + 1))) ((2 * μ m) ^ l.length) (tensAll (f · '' A m) l) := by
    induction l with
    | nil => exact ⟨by simp, 0, by simp, (Rk_span_le_norm (a := 1) (by simp)).trans (by simp)⟩
    | cons i l ih => exact (ih.tens (one m i)).weaken (by simp [add_mul]) (pow_succ ..).ge
  have pos (m) := (h m).pos
  have moves {m j} (lt : j < m) (l : List ι) : ∀ i ∈ l, drift k ((2 * μ m) ^ l.length) (tensAll (f · '' A m) l) (f i (u j)) ≤ 2 * l.length * (1 / (m + 1)) := by
    induction l with
    | nil => nofun
    | cons i l ih =>
      have := pos m; have : 0 ≤ l.length * (1 / (m + 1 : ℝ)) := by positivity
      have := Nat.one_div_pos_of_nat (α := ℝ) (n := m)
      rw [List.forall_mem_cons, List.length_cons, Nat.cast_succ]
      refine ⟨?_, fun i' k => (drift_tens (Λ := (2 * μ m) ^ l.length) (P := tensAll (f · '' A m) l) (by positivity) (one m i)).trans (by linarith [ih i' k])⟩
      rw [pow_succ']
      refine (drift_comm (fin m l) ((h m).finite.image _) _).trans_le ((drift_tens (by positivity) (few m l)).trans ?_)
      have : drift k (2 * μ m) (f i '' A m) (f i (u j)) ≤ _ := le_trans (by simp [drift, image_tens, image_image]) ((excess_image_le (ψ i) (f i).toRingHom (const i) _ _).trans
        ((Powers.drift_le_of_mem (s := u j) (subset_span (by simpa using ⟨j, lt, rfl⟩))).trans ((excess_le_of_span subset_span subset_span (show _ ≤ 2 * μ m by linarith)).trans (h m).keeps.le)))
      linarith
  obtain ⟨θ, q, under⟩ := True.exists_under k K p
  have scale (m) : (2 * μ m) ^ l.length = (μ m / 2) ^ l.length * 4 ^ l.length := by rw [← mul_pow]; ring
  refine ((Powers.Generates.eventually_le (P := fun m => tensAll (f · '' A m) l) (Λ := fun m => (μ m / 2) ^ l.length) (l := atTop)
    (.of_forall fun m => ⟨fin m l, pow_pos (half_pos (pos m)) _⟩) (fun ε q => ?_) gen (.id K) (fun _ => rfl) (fun a m ε q => ?_) fs q).and
      ((rich (fun m => ⟨(h m).finite, pos m⟩) (tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub (1 : ℝ)) tendsto_const_nhds
        (h · |>.many) fun _ => excess_le_one)).eventually_const_le (sub_lt_self 1 q))).exists.elim fun m k =>
          ⟨(h m).finite.toFinset, by simpa using subset_union_of_subset_right (subset_iUnion A m) _,
            by simpa using under fs (fin m l) (fin m l) (pow_pos (half_pos (pos m)) _) k.2 (image_id s ▸ k.1)⟩
  · refine ⟨max 1 (4 ^ l.length / (ε / 2)), le_sup_left, (small (half_pos q) l.length).mono fun m le => ?_⟩
    have := pos m
    grw [(few m l).excess_le (by positivity), le, scale, ← le_max_right]; exact le_of_eq (by field_simp; ring)
  obtain ⟨i, k, b, mem, rfl⟩ := mem_iUnion₂.1 m
  obtain ⟨j, rfl⟩ := sub mem
  filter_upwards [small q (4 ^ l.length * (2 * l.length)), eventually_gt_atTop j] with m le lt
  refine (excess_le_mul (one_le_pow₀ (n := l.length) (show (1 : ℝ) ≤ 4 by simp))).trans (le.trans' ?_)
  rw [← scale, mul_assoc]; gcongr; exact moves lt l i k

end FormsAsCovers.Summit.Diagonal.Layers
