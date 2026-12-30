import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagReduction

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Submodule
variable {n k : ℕ} {x y : Fin n → 𝔸} {i j : Fin n} {t l v : Fin n → Fin n → 𝔸} {O O' : Set (Fin n → 𝔸)} {H : Submodule ℚ (Fin n → 𝔸)} {S : Setup O O'}

theorem exists_integral (ti : ∀ i < j, t i ∈ integralVectors₃ n) (li : ∀ i ≥ j, l i ∈ integralVectors₃ n) (p : Prim j t) (q : CoPrim j l) (orth : ∀ i < j, ∀ m ≥ j, l m ⬝ᵥ t i = 0)
    (e : ∀ m ≥ j, l m ⬝ᵥ x = if m = j then 1 else 0) : ∃ a : Fin n → ℚ, x - ∑ i ∈ .Iio j, a i • t i ∈ integralVectors₃ n := by
  obtain ⟨s, hs⟩ := exists_dual (· < j) ti fun a z => p a fun i le => z i (not_lt.2 le)
  obtain ⟨r, hr⟩ := exists_dual (j ≤ ·) li q
  have fin (x y : Fin n → 𝔸) : finite x ⬝ᵥ finite y = (x ⬝ᵥ y).2 := by rw [𝔸.dotProduct_eq]
  let X := (Matrix.of fun i => if i < j then s i else finite (l i)).mulVecLin
  have val (w i) : X w i = if i < j then s i ⬝ᵥ w else finite (l i) ⬝ᵥ w := apply_ite (· ⬝ᵥ w) ..
  have flag (c : Fin n → 𝔸f) (i) : X (∑ m ∈ .Iio j, c m • finite (t m)) i = if i < j then c i else 0 := by
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl (g := fun m => if i = m then c m else 0) fun m h => ?_]
    · simp
    rw [Finset.mem_Iio] at h
    rw [map_smul, Pi.smul_apply, val]
    obtain lt | le := lt_or_ge i j
    · simp [lt, (hs i lt).2 m h]
    · simp [le.not_gt, fin, orth m h i le, (h.trans_le le).ne']
  have inj := OrzechProperty.injective_of_surjective_endomorphism X fun b =>
    ⟨∑ m ∈ .Ici j, b m • r m + ∑ i ∈ .Iio j, (b i - X (∑ m ∈ .Ici j, b m • r m) i) • finite (t i), funext fun i => by
      rw [map_add, Pi.add_apply, flag]
      split_ifs with lt
      · exact add_sub_cancel ..
      rw [add_zero, val, ite_eq_right lt, dotProduct_comm, sum_dotProduct,
        Finset.sum_congr rfl fun m h => by rw [smul_dotProduct, (hr m (Finset.mem_Ici.1 h)).2 i (not_lt.1 lt)]]
      simp [not_lt.1 lt]⟩
  obtain ⟨c, eq⟩ : ∃ c : Fin n → 𝔸f, finite x - r j = ∑ i ∈ .Iio j, c i • finite (t i) := ⟨X (finite x - r j), inj <| funext fun i => by
    rw [flag]; split_ifs with lt
    · rfl
    rw [val, ite_eq_right lt, dotProduct_sub, fin, e i (not_lt.1 lt), dotProduct_comm, (hr j le_rfl).2 i (not_lt.1 lt)]
    simp [apply_ite Prod.snd, eq_comm]⟩
  choose a m using fun i => exists_sub_mem_Zhat (c i)
  refine ⟨a, mem_integers_iff₂.2 ?_⟩
  convert add_mem (hr j le_rfl).1 (sum_mem (t := .Iio j) fun i h => (mem_lattice_one (y := (c i - algebraMap ℚ 𝔸f (a i)) • finite (t i))).2 fun b =>
    mul_mem (m i) (mem_lattice_one.1 (ti i (Finset.mem_Iio.1 h)) b)) using 1
  simp only [map_sub, map_sum, map_smul, sub_smul, Finset.sum_sub_distrib, ← eq, algebraMap_smul]; abel

theorem Setup.Close.exists_std (h : S.Close j l) (q : CoPrim j l) (std : ∀ i < j, Std S.ε S.N i (t i)) (p : Prim j t) (mt : ∀ i < j, t i ∈ H)
    (orth : ∀ i < j, ∀ m ≥ j, l m ⬝ᵥ t i = 0) (mx : x ∈ H) (e : ∀ m ≥ j, l m ⬝ᵥ x = if m = j then 1 else 0) : ∃ y ∈ H, Std S.ε S.N j y := by
  let G := H ⊓ ⨅ m ≥ j, (dotProductBilin ℚ ℚ (l m)).ker
  have mem {y} : y ∈ G ↔ y ∈ H ∧ ∀ m ≥ j, l m ⬝ᵥ y = 0 := by simp [G]
  have tG (i) (lt : i < j) : t i ∈ G := mem.2 ⟨mt i lt, orth i lt⟩
  obtain ⟨a, int⟩ := exists_integral (std · · |>.int) (fun _ => h.int) p q orth e
  obtain ⟨u, int, mu⟩ : ∃ u ∈ integralVectors₃ n, u - x ∈ G := ⟨_, int, by simpa using sum_mem fun i h => G.smul_mem (a i) (tG i (Finset.mem_Iio.1 h))⟩
  let F : Flag n j := .of fun i lt => (std i lt).mono S.le_slack S.two
  obtain ⟨b, red⟩ := F.exists_reduce u
  obtain ⟨w, mw, low⟩ := S.low (k := j) (G := G.toAddSubgroup ⊓ integralVectors₃ n) (fun i lt => ⟨std i lt, tG i lt, (std i lt).int⟩) (u + F.comb b) fun m lt => by
    grw [F.real_eq, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_]
    · simp [mul_comm]
    obtain lt' | le := lt_or_ge i.1 j
    · grw [abs_mul, F.mat_le, map_add, Pi.add_apply]; have := red i lt'; grind
    · simp [Flag.mat, -Fin.val_fin_lt, le.not_gt, show m ≠ i by omega]
  obtain ⟨y, int, my, low⟩ : ∃ y ∈ integralVectors₃ n, y - x ∈ G ∧ ∀ m < j, |real y m| < 1 := ⟨_, add_mem (add_mem int (F.comb_int b)) mw.2,
    by convert G.add_mem (G.add_mem mu (F.comb_mem (G := G.toAddSubgroup) tG b)) mw.1 using 1; abel, low⟩
  replace e (m) (le : m ≥ j) : l m ⬝ᵥ y = if m = j then 1 else 0 := by rw [← e m le, ← sub_eq_zero, ← dotProduct_sub, (mem.1 my).2 m le]
  have : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, max⟩ := Finite.exists_max fun i => |real y i|
  have near (m) (le : m ≥ j) : |real y m - if m = j then 1 else 0| ≤ n * S.δ * |real y i| := by
    simpa only [e m le, apply_ite Prod.fst, abs_sub_comm, Prod.fst_one, Prod.fst_zero] using h.dot_real le max
  have le : |real y i| ≤ 2 := (lt_or_ge i j).elim (fun lt => by linarith [low i lt]) fun le => by have := near i le; grw [S.small] at this; grind
  have := S.pos
  exact ⟨y, by simpa using add_mem (mem.1 my).1 mx, int, low, fun m ge => by grw [near m ge, le]; exact S.lt_ε, fun m ge => by
    simpa [e m ge, apply_ite Prod.snd] using neg_mem (h.dot_finite ge int)⟩

theorem eventually_span {s : Set (Fin n)} {U} (m : x ∈ span ℚ (v '' s)) (o : U ∈ 𝓝 x) : ∀ᶠ v' in 𝓝 v, ∃ y ∈ span ℚ (v' '' s), y ∈ U := by
  obtain ⟨a, supp, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1 m
  have c : Continuous fun v : Fin n → Fin n → 𝔸 => Finsupp.linearCombination ℚ v a := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum]; fun_prop
  exact (c.continuousAt.eventually_mem o).mono fun _ h => ⟨_, (Finsupp.mem_span_image_iff_linearCombination _).2 ⟨a, supp, rfl⟩, h⟩

theorem exists_open_pi {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [Zero X] {K : Fin n → Set X} (c : ∀ j, IsCompact (K j))
    {Q : Fin n → Set (Fin n → X)} (o : ∀ i, IsOpen (Q i)) (dep : ∀ i v v', (∀ j ≤ i, v j = v' j) → v ∈ Q i → v' ∈ Q i)
    (h : ∀ i v, (∀ j ≤ i, v j ∈ K j) → v ∈ Q i) : ∃ W : Fin n → Set X, (∀ j, IsOpen (W j) ∧ K j ⊆ W j) ∧ ∀ i v, (∀ j ≤ i, v j ∈ W j) → v ∈ Q i := by
  let := TopologicalSpace.metrizableSpaceMetric X
  choose δ p sub using fun i => (isCompact_univ_pi (s := fun j => if j ≤ i then K j else {0}) fun j => by split_ifs <;> simp [c]).exists_thickening_subset_open
    (o i) fun v m => h i v fun j l => by simpa [l] using m j
  obtain ⟨r, r0, le⟩ := Pi.exists_forall_pos_add_lt (x := 0) p
  refine ⟨fun j => Metric.thickening r (K j), fun j => ⟨Metric.isOpen_thickening, Metric.self_subset_thickening r0 _⟩, fun i v m => ?_⟩
  choose! u mu near using fun j l => Metric.mem_thickening_iff.1 (m j l)
  refine dep i (fun j => if j ≤ i then v j else 0) v (by simp +contextual) <| sub i <| Metric.mem_thickening_iff.2
    ⟨fun j => if j ≤ i then u j else 0, fun j _ => by dsimp only; split_ifs with l; exacts [mu j l, rfl], (dist_pi_lt_iff (p i)).2 fun j => ?_⟩
  split_ifs with l
  exacts [(near j l).trans (by simpa using le i), by simpa using p i]

namespace Setup
variable (S)

def Yields (i : Fin n) (v : Fin n → Fin n → 𝔸) : Prop := (∀ j < i, Fine O j (span ℚ (v '' Iic j))) → ∃ t ∈ span ℚ (v '' Iic i), Std S.ε S.N i t

def Forces (k : ℕ) (K : Fin n → Set (Fin n → 𝔸)) : Prop := ∀ (i : Fin n) v, (∀ j ≤ i, v j ∈ K j) → i < k → S.Yields i v

theorem isOpen_yields (i) : IsOpen {v | S.Yields i v} := by
  have c {U} (o : IsOpen U) (j : Fin n) : IsClosed {v : Fin n → Fin n → 𝔸 | Disjoint (span ℚ (v '' Iic j) : Set _) U} :=
    ⟨isOpen_iff_eventually.2 fun v no => have ⟨_, a, b⟩ := not_disjoint_iff.1 no; (eventually_span a (o.mem_nhds b)).mono fun _ => not_disjoint_iff.2⟩
  simp only [Yields, imp_iff_not_or (b := ∃ _, _)]
  refine .union (IsClosed.not ?_) (isOpen_iff_eventually.2 fun v ⟨_, a, b⟩ => eventually_span a (b.eventually S.ne))
  simp only [Fine, ofPred_forall, ofPred_or]
  exact isClosed_biInter fun j _ => (c (S.isOpen.sdiff isClosed_singleton) j).union (isClosed_biInter fun _ _ => c isOpen_triangularExceptionalSet j)

variable {S}

theorem exists_flag (y : ∀ i : Fin n, i < k → S.Yields i v) (f : ∀ j : Fin n, j < k → Fine O j (span ℚ (v '' Iic j))) :
    ∃ t, Prim k t ∧ ∀ i : Fin n, i < k → t i ∈ span ℚ (v '' Iic i) ∧ Std S.ε S.N i (t i) := by
  choose! t h using fun i lt => y i lt fun j _ => f j (by omega)
  exact ⟨t, prim_of_fine S.early S.ne S.two (fun i lt => (h i lt).2.mono S.le_slack dvd_rfl) fun j lt =>
    ⟨_, f j lt, fun i le => span_mono (image_mono (Iic_subset_Iic.2 le)) (h i (by omega)).1⟩, h⟩

theorem Close.yields (h : S.Close j l) (q : CoPrim j l) (y : ∀ i < j, S.Yields i v) (e : ∀ i ≤ j, ∀ m ≥ j, l m ⬝ᵥ v i = if m = i then 1 else 0) :
    S.Yields j v := fun f => by
  obtain ⟨t, p, m⟩ := exists_flag (k := j) y f
  refine h.exists_std q (m · · |>.2) p (fun i lt => span_mono (image_mono (Iic_subset_Iic.2 lt.le)) (m i lt).1) (fun i lt a ge => ?_)
    (subset_span ⟨j, self_mem_Iic, rfl⟩) (e j le_rfl)
  exact (span_le (p := (dotProductBilin ℚ ℚ (l a)).ker)).2 (image_subset_iff.2 fun b le => (e b (by grind) a ge).trans (ite_eq_right (by grind))) (m i lt).1

theorem Forces.extend {K} (f : S.Forces k K) (c : ∀ i : Fin n, i < k → IsCompact (K i)) (h : S.Close k l) (q : CoPrim k l) {k' : ℕ}
    (e : ∀ i : Fin n, k ≤ i → i < k' → ∀ m ≥ i, l m ⬝ᵥ v i = if m = i then 1 else 0) :
    ∃ W, S.Forces k' W ∧ ∀ i : Fin n, IsOpen (W i) ∧ (if i < k then K i ∩ {x | ∀ m : Fin n, k ≤ m → l m ⬝ᵥ x = 0} else {v i}) ⊆ W i := by
  refine (exists_open_pi (Q := fun i => {v | i < k' → S.Yields i v}) (fun i => ?_) (fun i => ?_) (fun i u u' e => ?_) fun i u => ?_).imp fun _ => And.symm
  · split_ifs with lt
    exacts [(c i lt).inter_right (by simp only [ofPred_forall]; exact isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) continuous_const), isCompact_singleton]
  · by_cases lt : i < k' <;> simp [lt, S.isOpen_yields]
  · have eq {j} (le : j ≤ i) : u '' Iic j = u' '' Iic j := image_congr fun m l => e m (l.trans le)
    exact fun h lt f => eq le_rfl ▸ h lt fun j lt => eq lt.le ▸ f j lt
  induction i using WellFoundedLT.induction with | _ i ih
  intro m lt
  obtain old | new := lt_or_ge i.1 k
  · exact f i u (fun j le => (ite_eq_left (show j < k by omega) ▸ m j le : u j ∈ K j ∩ _).1) old
  refine (h.mono new).yields (q.mono new) (fun j l => ih j l (fun a _ => m a (by omega)) (by omega)) fun j le a ge => ?_
  have m := m j le
  split_ifs at m with old
  · rw [m.2 a (by omega), ite_eq_right (by omega)]
  · rw [m]; exact e j (by omega) (by omega) a (by omega)

theorem notMem_dirty (std : ∀ i, Std S.ε S.N i (t i)) (no : Disjoint (H : Set _) (O \ {0})) (mt : ∀ m < i, t m ∈ H) (mx : x ∈ H)
    (f : ∀ j ≥ i, ∃ G, Fine O j G ∧ x ∈ G ∧ ∀ m ≤ j, t m ∈ G) : x ∉ dirty n i := fun ⟨c, b, j, le, bad⟩ => by
  let F : Flag n n := .of fun i _ => (std i).mono S.le_slack S.two
  have mat (i j) : F.mat i j = real (t i) j := ite_eq_left i.2
  have sum {I : Finset (Fin n)} (z : ∀ m ∉ I, F.co x m = 0) : real x = ∑ m ∈ I, F.co x m • real (t m) := by
    rw [Finset.sum_subset I.subset_univ fun m _ no => by simp [z m no]]; ext j; rw [F.real_eq]; simp [mat]
  have near {j} (z : ∀ m > j, F.co x m = 0) : |real x j - F.co x j| ≤ 0.03 := by
    have := S.ε_pos
    grw [F.real_eq, F.sum_sub, Finset.abs_sum_le_sum_abs, Finset.sum_le_card_nsmul _ _ (3 * (4 * (n + 1)) ^ n * slack n) fun m _ => ?_]
    · have := slack_pos n
      rw [Finset.card_fin, nsmul_eq_mul]; linarith [slack_mul n, show 0 ≤ (4 * (n + 1)) ^ n * slack n by positivity]
    grw [← S.ε_le]
    obtain lt | le := lt_or_ge j m
    · rw [z m lt, zero_mul, abs_zero]; positivity
    · grw [abs_mul, F.coef_le fun j => F.real_eq x j ▸ c.2 j, mat, (std m).high j le]; linarith
  have zero (j) : i ≤ j → F.co x j = 0 := by
    induction j using WellFoundedGT.induction with | _ j ih
    intro le
    obtain ⟨G, f, mx, mt⟩ := f j le
    obtain ⟨m, e⟩ := f.exact S.early S.ne S.two (fun i _ => (std i).mono S.le_slack dvd_rfl) mt mx c.1 (sum fun m _ => ih m (by grind) (by grind))
    have : |(m : ℝ)| < 1 := by have := near fun m lt => ih m lt (by omega); have := b j le; grind
    rw [← e, Int.abs_lt_one_iff.1 (show |m| < 1 from mod_cast this), Int.cast_zero]
  refine bad.elim (fun _ => by have := near (j := j) fun m _ => zero m (by omega); rw [zero j le, sub_zero] at this; linarith) (· ?_)
  obtain ⟨m, rfl⟩ := S.early.eq_sum S.ne no (I := .Iio i) (fun m h => ⟨mt m (by grind), (std m).cube (by linarith [S.le_slack, slack_le' n])⟩) (·.1)
    (fun m _ j _ => (std m).residue j (by omega)) mx c.1 (sum fun m _ => zero m (by grind))
  simp only [map_sum, map_zsmul, Finset.sum_apply]
  exact sum_mem fun m h => zsmul_mem (by simpa [show j ≠ m by grind] using multiples_le_of_dvd S.two ((std m).residue j (by grind))) _

end Setup

theorem Flag.eq_zero (F : Flag n n) (p : Prim n F.t) (z : ∀ i, x ⬝ᵥ F.t i = 0) : x = 0 := by
  obtain ⟨s, hs⟩ := exists_dual (t := F.t) (fun _ => True) (fun i _ => F.int i.2) fun a _ => p a fun i _ => by omega
  have inv : Matrix.of (fun i => finite (F.t i)) * (Matrix.of s).transpose = 1 :=
    Matrix.ext fun i j => (dotProduct_comm ..).trans (((hs j trivial).2 i trivial).trans (by simp [Matrix.one_apply, eq_comm]))
  refine ext_parts (inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_) ?_
  · conv_lhs => arg 3; rw [show real x = ∑ m, F.co x m • real (F.t m) by ext j; rw [F.real_eq]; simp [mat]]
    exact (inner_sum ..).trans (Finset.sum_eq_zero fun i _ => by
      rw [inner_smul_right, show inner ℝ (real x) (real (F.t i)) = 0 from congrArg Prod.fst ((𝔸.dotProduct_eq ..).symm.trans (z i)), mul_zero])
  rw [← Matrix.one_mulVec (finite x), ← mul_eq_one_comm.1 inv, ← Matrix.mulVec_mulVec,
    show (Matrix.of fun i => finite (F.t i)).mulVec (finite x) = 0 from funext fun i => (dotProduct_comm ..).trans (congrArg Prod.snd ((𝔸.dotProduct_eq ..).symm.trans (z i)))]
  simp

end FormsAsCovers.Boundary.Bars
