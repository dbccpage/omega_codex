import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DegreeBounds.ReesRings

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.T
open P
variable {A κ v : Type} [CommRing A] [Fintype κ] {n g : ℕ} {X : Dat A n g κ} {γ : v → A} {O : Set A}
variable {q : ℕ} [Fact q.Prime] {Y : Amb q n g κ} {π : A →+* Y.A}

def LevelElementCondition₂ (m : ℕ) (x : Y.A) : Prop := ‖x‖ ≤ 1 ∧ ∃ k : ℤ, ‖k * x - 1‖ ≤ qi q ^ m
theorem completed_norm_intCast_le_one (h : Y.Ok) (k : ℤ) : ‖(k : Y.A)‖ ≤ 1 := intCast_mem (ub h.odd.2.1) k
theorem LevelElementCondition₂.mul (h : Y.Ok) {m} {x y : Y.A} (a : LevelElementCondition₂ m x) (b : LevelElementCondition₂ m y) : LevelElementCondition₂ m (x * y) := by
  obtain ⟨a, k, c⟩ := a
  obtain ⟨b, l, d⟩ := b
  refine ⟨nml a b, k * l, ?_⟩
  convert norm_mul_sub_mul_le_of_norm_le_one c d h.odd.2.1.le (nml (completed_norm_intCast_le_one h l) b) using 2
  push_cast
  ring
theorem LevelElementCondition₂.nat (h : Y.Ok) (m) {N : ℕ} (a : q.Coprime N) : LevelElementCondition₂ m (N : Y.A) := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (a.pow_left m)
  refine ⟨natCast_mem (ub h.odd.2.1) N, w, ?_⟩
  have := congrArg (Int.cast : ℤ → Y.A) e
  push_cast at this
  rw [show (w : Y.A) * N - 1 = q ^ m * (-u : ℤ) by push_cast; linear_combination this]
  exact norm_prime_pow_mul_le m (completed_norm_intCast_le_one h _)
theorem cop {N : ℕ} (h0 : N ≠ 0) (h : N < q) : q.Coprime N :=
  ((Fact.out : q.Prime).coprime_iff_not_dvd).2 (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h0) h)

def Ker (X : Dat A n g κ) (O : Set A) (Y : Amb q n g κ) (π : A →+* Y.A) : Prop := ∀ m (s : Set κ) z, s.Nonempty → z ∈ X.B s →
  ‖π z‖ ≤ qi q ^ m → ∃ c ∈ Subring.closure O, LevelElementCondition₂ m (π c) ∧ ∃ b ∈ X.B s, c * z = q ^ m • b
def DatumCohomologyCondition (X : Dat A n g κ) : Prop := (∀ x, (∀ i, x ∈ X.B {i}) → ∃ N : ℕ, N ≠ 0 ∧ N * x ∈ X.L) ∧ ∀ w : κ → A, (∀ i j, w i - w j ∈ X.B {i, j}) →
  ∃ N : ℕ, N ≠ 0 ∧ ∃ (a : Fin g → A) (e : A), (∀ k, a k ∈ X.L) ∧ ∀ i, N * w i - e - ∑ k, a k * X.ph i k ∈ X.B {i}

theorem CompletionMapConditions.map_mem_degreeFiltration_of_mem_chartFiltration (h : CompletionMapConditions X γ O Y π) (m) {s D x} (hx : x ∈ ChartFiltration X γ O s D) : π x ∈ (h.lv m s).S D := by
  rw [← mul_one D]
  refine Lev.map π (by rintro _ ⟨t, rfl⟩; exact CompletionMapConditions.ofγ t) ?_ hx
  rintro _ (a | ⟨i, hi, j, rfl⟩)
  · exact CompletionMapConditions.ofO (RingHom.id _) (fun _ => le_rfl) a
  · exact h.u i j ▸ CompletionMapConditions.chartCoordinate_mem_degreeFiltration hi j
omit [Fintype κ] in
theorem mem_chartFiltration_of_mem_baseFiltration {s D x} (hx : x ∈ GeneratorDegreeSubgroup (Set.range γ) O D) : x ∈ ChartFiltration X γ O s D := GeneratorDegreeSubgroup.mono hx le_rfl Set.subset_union_left le_rfl

variable [LinearOrder κ]
theorem lift (fx : FilteredDatumConditions X γ O) (r : ℕ) : ∃ M ≠ 0, ∃ T : Set (Finset κ → A), T.Finite ∧ (∀ z ∈ T, P.dd z = 0 ∧ ∃ e, FilteredCochainCondition X γ O (r + 1) e z) ∧
    ∀ q [Fact q.Prime] (Y : Amb q n g κ) π (h : CompletionMapConditions X γ O Y π), Ker X O Y π → M < q → ∀ N : ℕ, q.Coprime N → ∀ m D (G : Finset κ → Y.A), P.dd G = 0 →
      (∀ s : Finset κ, G s ∈ (h.lv m s).S D ∧ (s.card ≠ r + 1 → G s = 0)) → ∃ w ∈ CombinationSubgroup γ O T D, ∃ f1, FilteredCochainCondition X γ O r D f1 ∧
        ∃ k : ℤ, ∀ s, ‖G s - k * π (N * (w s + P.dd f1 s))‖ ≤ qi q ^ m := by
  obtain ⟨M, M0, hM⟩ := fx.core1 (r + 1)
  obtain ⟨T, T0, T1, hT⟩ := fx.core2 r
  refine ⟨M, M0, T, T0, T1, fun q _ Y π h hK hq N hN m D G G0 hG => ?_⟩
  have h1 : ∀ s : Finset κ, ∃ f, (f ∈ ChartFiltration X γ O s D ∧ (s.card ≠ r + 1 ∨ s = ∅ → f = 0)) ∧ ‖G s - π f‖ ≤ qi q ^ m := by
    intro s
    by_cases e : s.card = r + 1
    · obtain ⟨p, a, b⟩ := (hG s).1
      obtain ⟨f, c, rfl⟩ := GeneratorDegreeSubgroup.lift (Γ := Set.range γ) (U := O ∪ us X s) π (Set.range_comp _ _).le
        (by rintro _ ⟨i, hi, j, rfl⟩; exact ⟨_, .inr ⟨i, hi, j, rfl⟩, h.u i j⟩) a
      exact ⟨f, ⟨c, fun d => d.elim (absurd e) fun d => by simp [d] at e⟩, b⟩
    · exact ⟨0, ⟨zero_mem _, fun _ => rfl⟩, by simpa [(hG s).2 e] using qp0 m⟩
  choose f hf hn using h1
  have h2 : ∀ s : Finset κ, ∃ c ∈ Subring.closure O, LevelElementCondition₂ m (π c) ∧ ∃ b ∈ X.B s, c * P.dd f s = q ^ m • b := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨1, one_mem _, by simpa using LevelElementCondition₂.nat h.ok m q.coprime_one_right, 0, zero_mem _, by simp [P.dd]⟩
    refine hK m s _ hs (fx.mem_chartRing_of_mem_chartFiltration (FilteredCochainCondition.dd hf s).1) ?_
    have : ‖P.dd (G - fun s => π (f s)) s‖ ≤ qi q ^ m := ultrametric_norm_sum_le₉ _ _ (qp0 m) fun j _ => (bl _ _ (qp0 m)).zsmul_mem (hn _) _
    rw [coboundary_sub₃, G0, zero_sub, Pi.neg_apply, norm_neg] at this
    convert this using 2
    simp [P.dd]
  choose c c1 c2 b b1 b2 using h2
  have c3 : LevelElementCondition₂ m (π (∏ s, c s)) := by
    rw [map_prod]
    exact Finset.prod_induction _ _ (fun _ _ => LevelElementCondition₂.mul h.ok) (by simpa using LevelElementCondition₂.nat h.ok m q.coprime_one_right) fun s _ => c2 s
  have c4 : ∀ s : Finset κ, ∃ b ∈ X.B s, P.dd ((∏ s, c s) • f) s = q ^ m • b := fun s =>
    ⟨_, mul_mem (fx.mem_chartRing_of_mem_chartFiltration (D := 0) (mem_chartFiltration_of_mem_baseFiltration (GeneratorDegreeSubgroup.cl (prod_mem fun t (_ : t ∈ Finset.univ.erase s) => c1 t)))) (b1 s), by
      rw [← mul_smul_comm, ← b2, ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ s)]
      exact congrFun (map_smul (dL A) _ f) s⟩
  have c5 : FilteredCochainCondition X γ O (r + 1) D ((∏ s, c s) • f) := fun s =>
    ⟨by simpa using GeneratorDegreeSubgroup.mul (mem_chartFiltration_of_mem_baseFiltration (D := 0) (GeneratorDegreeSubgroup.cl (prod_mem fun t _ => c1 t))) (hf s).1, fun e => by simp [(hf s).2 e]⟩
  generalize ∏ s, c s = c0 at c3 c4 c5
  obtain ⟨f2, a1, a2⟩ := hM (q ^ m) (pow_ne_zero _ (by omega)) ((cop M0 hq).pow_left m) D _ c5 c4
  obtain ⟨w, hw, f1, a3, a4⟩ := hT D (c0 • f - q ^ m • f2) (fun s => ⟨sub_mem (c5 s).1 (nsmul_mem (a1 s).1 _), fun e => by
    rw [Pi.sub_apply, (c5 s).2 e, Pi.smul_apply, (a1 s).2 e]; simp⟩) a2
  obtain ⟨-, k, hk⟩ := LevelElementCondition₂.mul h.ok (LevelElementCondition₂.nat h.ok m hN) c3
  refine ⟨w, hw, f1, a3, k, fun s => ?_⟩
  rw [← Pi.add_apply w, ← a4]
  convert ultrametric_norm_add_le₁₁ (ultrametric_norm_sub_le₁₀ (hn s) (norm_mul_le_of_right_le_one hk (Lev.nrm (h.map_mem_degreeFiltration_of_mem_chartFiltration m (hf s).1))))
    (norm_prime_pow_mul_le m (nml (nml (completed_norm_intCast_le_one h.ok k) (LevelElementCondition₂.nat h.ok m hN).1) (Lev.nrm (h.map_mem_degreeFiltration_of_mem_chartFiltration m (a1 s).1)))) using 2
  simp
  ring

omit [Fintype κ] in
theorem coboundary_singleton_addCommGroup {W : Type} [AddCommGroup W] (F : Finset κ → W) (i) : P.dd F {i} = F ∅ := by simp [P.dd, ep, pairSign_self]
omit [Fintype κ] in
theorem coboundary_pair_addCommGroup {W : Type} [AddCommGroup W] (F : Finset κ → W) {i j} (h : i < j) : P.dd F {i, j} = F {j} - F {i} := by
  have : ({i, j} : Finset κ).erase j = {i} := by rw [Finset.pair_comm, Finset.erase_insert (by simpa using h.ne')]
  simp [P.dd, ep, sg, h, h.ne, h.le, this, Finset.erase_insert_eq_erase, sub_eq_add_neg]
omit [Fintype κ] in
theorem pairs (Q : κ → κ → Prop) (h0 : ∀ i, Q i i) (h1 : ∀ i j, Q i j → Q j i) (h2 : ∀ i j, i < j → Q j i) (i j) : Q i j := by
  rcases lt_trichotomy i j with h | rfl | h
  exacts [h1 _ _ (h2 _ _ h), h0 _, h2 _ _ h]

theorem star1 (fx : FilteredDatumConditions X γ O) (hH : DatumCohomologyCondition X) : ∃ C, ∀ q [Fact q.Prime] (Y : Amb q n g κ) π (h : CompletionMapConditions X γ O Y π), Ker X O Y π → C ≤ q →
    ∀ m D x, (∀ i, x ∈ (h.lv m {i}).S D) → x ∈ (h.lv m ∅).S (D + C) := by
  obtain ⟨M, M0, T, T0, T1, hT⟩ := lift fx 0
  obtain ⟨o⟩ := fx.rules.coc.1
  haveI := T0.to_subtype
  obtain ⟨N, N0, hN⟩ := exists_common_multiple_forall (fun (z : T) N => N * z.1 {o} ∈ X.L) (fun z N K a => by
    rw [Nat.cast_mul, mul_assoc]; exact mul_mem (natCast_mem _ _) a) fun z => hH.1 _ fun i => by
      obtain ⟨a, e, b⟩ := T1 _ z.2
      rw [← coboundary_contraction o a, coboundary_singleton_addCommGroup, ← coboundary_singleton_addCommGroup (ct o z.1) i, coboundary_contraction o a, ← Finset.coe_singleton]
      exact fx.mem_chartRing_of_mem_chartFiltration (b _).1
  obtain ⟨c, hc⟩ := bound (fun (z : T) c => N * z.1 {o} ∈ GeneratorDegreeSubgroup (Set.range γ) O c) (fun _ _ _ a b => GeneratorDegreeSubgroup.up b a) fun z => GeneratorDegreeSubgroup.ex (fx.L ▸ hN z)
  refine ⟨M + N + c + 1, fun q _ Y π h hK hq m D x hx => ?_⟩
  obtain ⟨w, hw, f1, a, k, hk⟩ := hT q Y π h hK (by omega) N (cop N0 (by omega)) m D (P.dd fun s => if s = ∅ then x else 0) (coboundary_coboundary_eq_zero _) fun s => by
    have := coboundary_eq_zero_of_card_ne (r := 0) (F := fun s => if s = ∅ then x else 0) (fun s e => if_neg (by simpa using e)) s
    refine ⟨?_, this⟩
    by_cases e : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 e
      simpa [coboundary_singleton_addCommGroup] using hx i
    · rw [this e]; exact zero_mem _
  have h1 := hk {o}
  rw [coboundary_singleton_addCommGroup, coboundary_singleton_addCommGroup, if_pos rfl, (a ∅).2 (.inr rfl), add_zero] at h1
  refine Lev.near (Lev.ml (Lev.int k) (h.map_mem_degreeFiltration_of_mem_chartFiltration m (mem_chartFiltration_of_mem_baseFiltration (GeneratorDegreeSubgroup.up (D := D + c) ?_ (by omega))))) h1
  clear hk h1
  induction hw using AddSubgroup.closure_induction with
  | mem _ b =>
    obtain ⟨b, b1, z, b2, rfl⟩ := b
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    exact GeneratorDegreeSubgroup.mul b1 (hc ⟨z, b2⟩)
  | zero => simp
  | add _ _ _ _ b c => rw [Pi.add_apply, mul_add]; exact add_mem b c
  | neg _ _ b => rw [Pi.neg_apply, mul_neg]; exact neg_mem b

def Dec (X : Dat A n g κ) (γ : v → A) (O : Set A) (D : ℕ) : AddSubgroup (Finset κ → A) := AddSubgroup.ofSub
  {w | ∃ (a : Fin g → A) (β : κ → A), (∀ k, a k ∈ GeneratorDegreeSubgroup (Set.range γ) O D) ∧ (∀ i, β i ∈ ChartFiltration X γ O {i} D) ∧
    ∀ i j, i < j → w {i, j} = (∑ k, a k * X.ph j k + β j) - (∑ k, a k * X.ph i k + β i)} ⟨0, 0, 0, by simp⟩ (by
    rintro w ⟨a, β, h1, h2, h3⟩ w' ⟨a', β', h4, h5, h6⟩
    refine ⟨a - a', β - β', fun k => sub_mem (h1 k) (h4 k), fun i => sub_mem (h2 i) (h5 i), fun i j e => ?_⟩
    simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, h3 i j e, h6 i j e, sub_mul, Finset.sum_sub_distrib]
    ring)
omit [Fintype κ] in
theorem Dec.smul {D E F c w} (hc : c ∈ GeneratorDegreeSubgroup (Set.range γ) O E) (h : w ∈ Dec X γ O D) (e : E + D ≤ F) : c • w ∈ Dec X γ O F := by
  obtain ⟨a, β, h1, h2, h3⟩ := h
  refine ⟨c • a, c • β, fun k => GeneratorDegreeSubgroup.up (GeneratorDegreeSubgroup.mul hc (h1 k)) e, fun i => GeneratorDegreeSubgroup.up (GeneratorDegreeSubgroup.mul (mem_chartFiltration_of_mem_baseFiltration hc) (h2 i)) e, fun i j e => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, h3 i j e, mul_assoc, ← Finset.mul_sum]
  ring

theorem star3 (fx : FilteredDatumConditions X γ O) (hH : DatumCohomologyCondition X) : ∃ C, ∀ q [Fact q.Prime] (Y : Amb q n g κ) π (h : CompletionMapConditions X γ O Y π), Ker X O Y π → C ≤ q →
    ∀ m D (x : κ → Y.A), (∀ i j, x i - x j ∈ (h.lv m {i, j}).S D) → ∃ (a : Fin g → Y.A) (e : Y.A), (∀ k, a k ∈ (h.lv m ∅).S (D + C)) ∧
      ∀ i, x i - e - ∑ k, a k * Y.X.ph i k ∈ (h.lv m {i}).S (D + C) := by
  obtain ⟨M, M0, T, T0, T1, hT⟩ := lift fx 1
  obtain ⟨o⟩ := fx.rules.coc.1
  haveI := T0.to_subtype
  obtain ⟨N, N0, hN⟩ := exists_common_multiple_forall (fun (z : T) N => ∃ c, N • z.1 ∈ Dec X γ O c) (fun z N K a => a.imp fun c a => by
    rw [mul_smul]; exact nsmul_mem a _) fun z => by
      obtain ⟨a, e, b⟩ := T1 _ z.2
      have h1 : ∀ i j, i < j → z.1 {i, j} = ct o z.1 {j} - ct o z.1 {i} := fun i j e => by rw [← coboundary_pair_addCommGroup _ e, coboundary_contraction o a]
      obtain ⟨N, N0, a, e, h2, h3⟩ := hH.2 (fun i => ct o z.1 {i}) (pairs _ (by simp)
        (fun i j e => by rw [Set.pair_comm, ← neg_sub]; exact neg_mem e)
        fun i j e => by rw [← h1 i j e, Set.pair_comm, ← Finset.coe_pair]; exact fx.mem_chartRing_of_mem_chartFiltration (b _).1)
      obtain ⟨c1, h4⟩ := bound (fun k c => a k ∈ GeneratorDegreeSubgroup (Set.range γ) O c) (fun _ _ _ a b => GeneratorDegreeSubgroup.up b a) fun k => GeneratorDegreeSubgroup.ex (fx.L ▸ h2 k)
      obtain ⟨c2, h5⟩ := bound (fun i c => N * ct o z.1 {i} - e - ∑ k, a k * X.ph i k ∈ ChartFiltration X γ O {i} c) (fun _ _ _ a b => GeneratorDegreeSubgroup.up b a) fun i => GeneratorDegreeSubgroup.ex (fx.B' _ ▸ h3 i)
      refine ⟨N, N0, c1 + c2, a, _, fun k => GeneratorDegreeSubgroup.up (h4 k) (by omega), fun i => GeneratorDegreeSubgroup.up (h5 i) (by omega), fun i j e => ?_⟩
      rw [Pi.smul_apply, h1 i j e, nsmul_eq_mul]
      ring
  obtain ⟨c, hc⟩ := bound (fun (z : T) c => N • z.1 ∈ Dec X γ O c) (fun z _ _ a b => one_smul A (N • z.1) ▸ Dec.smul (GeneratorDegreeSubgroup.one (D := 0)) b (by omega)) hN
  refine ⟨M + N + c + 1, fun q _ Y π h hK hq m D x hx => ?_⟩
  obtain ⟨V, V1, V2⟩ : ∃ V : Finset κ → Y.A, (∀ i, V {i} = x i) ∧ ∀ s, s.card ≠ 1 → V s = 0 :=
    ⟨fun s => if s.card = 1 then ∑ i ∈ s, x i else 0, by simp, fun s e => if_neg e⟩
  obtain ⟨w, hw, f1, a, k, hk⟩ := hT q Y π h hK (by omega) N (cop N0 (by omega)) m D (P.dd V) (coboundary_coboundary_eq_zero _) fun s => by
    refine ⟨?_, coboundary_eq_zero_of_card_ne V2 s⟩
    by_cases e : s.card = 2
    · obtain ⟨i, j, e', rfl⟩ := Finset.card_eq_two.1 e
      rcases lt_or_gt_of_ne e' with e | e
      · rw [coboundary_pair_addCommGroup _ e, V1, V1, Finset.coe_pair, Set.pair_comm]; exact hx j i
      · rw [Finset.coe_pair, Finset.pair_comm, coboundary_pair_addCommGroup _ e, V1, V1]; exact hx i j
    · rw [coboundary_eq_zero_of_card_ne V2 s e]; exact zero_mem _
  have h1 : N • w ∈ Dec X γ O (D + (M + N + c + 1)) := by
    clear hk
    induction hw using AddSubgroup.closure_induction with
    | mem _ b =>
      obtain ⟨b, b1, z, b2, rfl⟩ := b
      rw [smul_comm]
      exact Dec.smul b1 (hc ⟨z, b2⟩) (by omega)
    | zero => simp
    | add _ _ _ _ b c => rw [smul_add]; exact add_mem b c
    | neg _ _ b => rw [smul_neg]; exact neg_mem b
  have h2 : P.dd f1 ∈ Dec X γ O (D + (M + N + c + 1)) := ⟨0, fun i => f1 {i}, fun _ => zero_mem _,
    fun i => GeneratorDegreeSubgroup.up (Finset.coe_singleton i ▸ (a {i}).1) (by omega), fun i j e => by simp [coboundary_pair_addCommGroup _ e]⟩
  obtain ⟨α, β, h3, h4, h5⟩ := add_mem h1 (nsmul_mem h2 N)
  have h6 := pairs (fun i j => ‖x i - k * π (∑ l, α l * X.ph i l + β i) - (x j - k * π (∑ l, α l * X.ph j l + β j))‖ ≤ qi q ^ m)
    (by simpa using fun _ => qp0 m) (fun i j e => by rwa [norm_sub_rev]) fun i j e => by
      convert hk {i, j} using 2
      rw [coboundary_pair_addCommGroup V e, V1, V1, ← nsmul_eq_mul, smul_add, sub_sub_sub_comm, ← mul_sub, ← map_sub, ← h5 i j e]
      rfl
  refine ⟨fun l => k * π (α l), x o - k * π (∑ l, α l * X.ph o l + β o), fun l => Lev.ml (Lev.int k) (h.map_mem_degreeFiltration_of_mem_chartFiltration m (mem_chartFiltration_of_mem_baseFiltration (h3 l))),
    fun i => Lev.near (Lev.ml (Lev.int k) (h.map_mem_degreeFiltration_of_mem_chartFiltration m (h4 i))) ?_⟩
  refine le_trans (le_of_eq (congrArg _ ?_)) (h6 i o)
  simp only [map_add, map_sum, map_mul, h.ph, mul_assoc, ← Finset.mul_sum]
  ring

end MumfordTateTateForms.LG.LevelRing.T
