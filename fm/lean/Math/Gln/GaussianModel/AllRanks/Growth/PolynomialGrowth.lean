import Gln.GaussianModel.AllRanks.Growth.FarPointCount

noncomputable section

namespace Grand.Growth

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Finset Real _root_.Grand.Count

variable {L : Lin} [World L] [Arith L] {n c d : ℕ} [HasField n] [NeZero n] (H : FarHeight (matrices L) n) [IsSmall H] {Y : FarRule L n Unit} {A : (Sht (matrices L) n).Sub Unit}
  {σ : SitedFieldEmbedding (Sht (matrices L) n) (Sht (matrices L) n)}

theorem eventually_zeros : ∀ᶠ M : ℝ in atTop, ∃ l : ℕ, l ≤ M ^ 18 ∧ ∀ {ζ : ℕ → ℝ} {C : ℕ → L.Sub Unit} {B a ε}, (Pairwise fun b c => 1 ≤ |ζ b - ζ c|) → HasSize B (M * a) 0 →
    (∀ b, exc (red (window H (M ^ 8)⁻¹ (ζ b)) (H.diag (C b))) (red _ B) ≤ ε) → exc (H.diag ((range l).inf C)) B ≤ ε + a := by
  have := H.excess_pos 0
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (4 * H.excess 0)] with M two big
  have one : 1 ≤ M ^ 18 := one_le_pow₀ (by linarith)
  refine ⟨⌊M ^ 18⌋₊, Nat.floor_le (by positivity), fun {ζ C B a ε} far size small => ?_⟩
  have a0 := nonneg_of_mul_nonneg_right size.size_nonneg (by positivity)
  refine (windows H (by positivity) (by grw [← two]; norm_num) far).excess_le_of_zeros_gt_poles (H.neutral_diag _) (hasSize_zero.1 size).1 (Nat.floor_pos.2 one)
    ((hasSize_zero.1 size).2.trans (mul_le_mul_of_nonneg_right ?_ a0)) fun b m =>
      (excess_mono₃ ((red _).mono (H.diag.mono (Finset.inf_le (mem_range.2 m)))) le_rfl).trans (small b)
  grw [← Nat.div_two_lt_floor one]; field_simp; linarith

variable (h : IsCounted Y A c d) (gives : Y.Gives A) (ne : A ≠ ⊤) (swap : SwapsLegs σ) (b : Bdl (H.emb A)) (b' : Bdl (H.emb (σ A)))
include h gives ne swap b b'

theorem IsCounted.hasRelations : ∀ᶠ m : ℝ in atTop, ∀ {I : Type} [Fintype I] [Nonempty I] (ξ : I → ℝ), Fintype.card I ≤ m → (∀ i, exp (ξ i) ∈ Set.Icc 1 m) →
    HasRelations (Sht.consts _ n) (∏ i, sys ⊤ (Sht.flow _ n (ξ i) A)) (2 * (m ^ (5 + (c + d))) ^ 379) (2 * (7 / m)) := by
  have ρ0 := corank_pos ne
  filter_upwards [h.relations H gives ne, eventually_forall_ge_atTop.2 (eventually_zeros H), eventually_ge_atTop 1, eventually_ge_atTop (ht (H.emb A) / (1 - rk A)),
    eventually_ge_atTop (ht (H.emb (σ A)) / (1 - rk A))] with m rel zeros m1 tall tall' I _ _ ξ card range
  obtain ⟨F⟩ := Factors.nonempty I Y.countable
  have on (i) := (Sht.flow _ n (ξ i)).on gives.on
  have rank : (1 - rk A) ^ Fintype.card I = 1 - rk (F.join fun i => Sht.flow _ n (ξ i) A) := by
    simp [Factors.join, rk_finsetSup_indep fun a _ b _ n => On.indep (On.image (on a) _) (On.image (on b) _) (F.disjoint n)]
  obtain ⟨ζ, far, rel⟩ := exists_separated (rel F ξ m (m ^ (5 + (c + d))) _ card (log_le_self (by positivity)) range (by ring) rank)
  have big : m ^ 4 ≤ m ^ (5 + (c + d)) := pow_le_pow_right₀ m1 (by omega)
  generalize m ^ (5 + (c + d)) = M at *
  have le := (le_self_pow₀ m1 four_ne_zero).trans big
  have M1 := m1.trans le
  have size {A'} (o : On Y.sites A') (r : rk A' = rk A) (b : Bdl (H.emb A')) (tall : ht (H.emb A') / (1 - rk A) ≤ m) :
      HasSize (H.emb (F.join fun i => Sht.flow _ n (ξ i) A')) (M * ((1 - rk A) ^ Fintype.card I / m)) 0 := by
    rw [F.map_join]
    refine (hasSize_zero.2 (F.ht_le (fun _ => SitedFieldEmbedding.on _ (SitedFieldEmbedding.on _ o)) (by simp [r]) ρ0 (fun _ => (ht_flow_le H b _).1) fun i =>
      (ht_flow_le H b _).2.trans (mul_le_mul (range i).2 ((div_le_iff₀ ρ0).1 tall) (Degrees.ht_nonneg b) (by positivity)))).mono ?_ le_rfl
    grw [unit, card, ← big]; exact le_of_eq (by field_simp)
  have ⟨size, size'⟩ := And.intro (size gives.on rfl b tall) (size (σ.on gives.on) (σ.rk_eq A) b' tall')
  choose Z thick co sh using fun b => rel b 0 le_rfl
  simp only [← swap.flow, zero_add, rank, ← F.map_join σ, ← F.map_join H.emb] at size size' sh
  have R0 := (pow_pos ρ0 _).trans_eq rank
  rw [← F.sys_join on]
  clear rel rank
  generalize (F.join fun i => Sht.flow _ n (ξ i) A) = B at *
  have more : M ≤ M ^ 20 := le_self_pow₀ M1 (by norm_num)
  obtain ⟨⟨l, few, first⟩, l', few', second⟩ := And.intro (zeros M le) (zeros _ (le.trans more))
  replace first := first far size sh
  rw [← Hom.map_finsetInf] at first
  replace thick := (Thick.finsetInf (s := Finset.range l) fun b => thick b _ more).mono (ε' := (1 - rk B) / m) (by grw [card_range, few, le]; exact le_of_eq (by field_simp)) le_rfl
  replace co := (corank_finsetInf (Finset.range l) Z).trans (sum_le_sum fun b _ => co b)
  generalize (Finset.range l).inf Z = Z at *
  choose C r e using fun k : ℕ => exists_frobOn Z (-k)
  refine swap.hasRelations (H := H) (Z := (Finset.range l').inf C) (by positivity) (by positivity) R0 ((corank_finsetInf ..).trans ?_) fun x => ?_
  · simp only [r, sum_const, card_range, nsmul_eq_mul] at co ⊢
    grw [co, few, few']; linarith only
  rw [Hom.map_finsetInf]
  refine (second (ε := 6 * ((1 - rk B) / m)) (separated_sub x) (size'.mono (mul_le_mul_of_nonneg_right more (by positivity)) le_rfl) fun k =>
    le_trans (le_of_eq ?_) ((swap.excess_le_add_excess_diag thick (by positivity) le_rfl (x - k) B).trans
    (by linarith only [first]))).trans_eq (by ring)
  rw [show x - k + 0 = x + -k by ring, ← e, Sht.flow_zero]

theorem IsCounted.grows : (Sht.scaling _ n).Grows (758 * (5 + (c + d))) (sys ⊤ A) := by
  obtain ⟨m, rel, m1⟩ := ((eventually_forall_ge_atTop.2 (h.hasRelations H gives ne swap b b')).and (eventually_ge_atTop 1)).exists
  have x : (sys ⊤ A).Over (Sht.consts _ n) ⊤ := over_top.2 ne
  have ⟨R, lm⟩ := And.intro (log_nonneg ((one_le_div x.pos).2 (sys ⊤ A).rank_le_size)) (log_nonneg m1)
  refine ⟨max (ent (Sht.consts (matrices L) n) 1) (1 + log 2 + 379 * (5 + (c + d)) * log m + 14 * log ((sys ⊤ A).size / (sys ⊤ A).rank)), fun s t D D1 card range => ?_⟩
  obtain rfl | some := s.eq_empty_or_nonempty
  · exact le_add_of_nonneg_of_le (by have := log_nonneg D1; positivity) (le_max_left ..)
  have := some.to_subtype
  have pos (i) (k : i ∈ s) : 0 < t i := (range i k).1.trans_lt' (by positivity)
  have le : D * D ≤ m * (D * D) := le_mul_of_one_le_left (by positivity) m1
  replace card := card.trans ((le_mul_of_one_le_left (by positivity) D1).trans le)
  replace rel := rel (m * (D * D)) (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le D1 D1)) (fun i : s => log (D * t i)) (by simpa) fun i => by
    rw [exp_log (by have := pos i i.2; positivity)]; exact ⟨(inv_le_iff_one_le_mul₀' (by positivity)).1 (range i i.2).1, by grw [(range i i.2).2]; exact le⟩
  rw [show ∏ i : s, sys ⊤ (Sht.flow _ n (log (D * t i)) A) = (Sht.scaling _ n).flow D (∏ i ∈ s, (Sht.scaling _ n).flow (t i) (sys ⊤ A)) by
    rw [map_prod, ← s.prod_coe_sort]; congr! 1 with i; rw [Scaling.flow_flow _ (by positivity) (pos i i.2)]; simp] at rel
  have o : (∏ i ∈ s, (Sht.scaling _ n).flow (t i) (sys ⊤ A)).Over _ ⊤ := .prod fun _ _ => Scaling.over_flow _ _ x
  have := rel.ent_le (Scaling.over_flow _ _ o) (one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ (one_le_pow₀ (by nlinarith))))
  rw [Scaling.ent_flow _ _ o, Scaling.rank_flow, Scaling.size_flow, Scaling.rank_prod_flow, Scaling.size_prod_flow, ← div_pow, log_mul two_ne_zero (by positivity)] at this
  simp (disch := positivity) only [log_pow, log_mul] at this
  grw [this, ← le_max_right, card]; push_cast; exact le_of_eq (by field_simp; ring)

end Grand.Growth
