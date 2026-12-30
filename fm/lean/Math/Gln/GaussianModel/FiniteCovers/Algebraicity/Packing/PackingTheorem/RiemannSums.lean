import Gln.GaussianModel.FiniteCovers.Algebraicity.Packing.PackingTheorem.Defs

noncomputable section
namespace FiniteCoverTheory.Pack
open GaussianFoundations GaussianFoundations.Flag MeasureTheory Set Filter Real
export GaussianFoundations (Flag)

structure Falls (f : ℝ → ℝ) : Prop where
  anti : Antitone f
  nonneg (t) : 0 ≤ f t
  zero : f 4 = 0

structure Mesh (η : ℝ) (n : ℕ) : Prop where
  pos : 0 < η
  le : η ≤ 1
  eq : η * n = 4

theorem Mesh.sum_const {η n} (m : Mesh η n) (c : ℝ) : ∑ _a ∈ .range n, η * c = 4 * c := by
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; linear_combination c * m.eq

theorem Mesh.sum_le {η n} (m : Mesh η n) {f g : ℕ → ℝ} (h : ∀ a < n, f a ≤ g a) : ∑ a ∈ .range n, η * f a ≤ ∑ a ∈ .range n, η * g a :=
  Finset.sum_le_sum fun a l => mul_le_mul_of_nonneg_left (h a (Finset.mem_range.1 l)) m.pos.le

theorem Mesh.mem {η n} (m : Mesh η n) {a : ℕ} (l : a < n) : η * (a + 1) ∈ Icc 0 4 :=
  ⟨mul_nonneg m.pos.le (by positivity), m.eq ▸ mul_le_mul_of_nonneg_left (mod_cast l) m.pos.le⟩

namespace Falls
variable {f : ℝ → ℝ} (h : Falls f)
include h

theorem eq_zero {t} (l : 4 ≤ t) : f t = 0 := le_antisymm (h.zero ▸ h.anti l) (h.nonneg t)

theorem integrableOn (c : ℝ) : IntegrableOn f (Ioi c) :=
  (((h.anti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := c) (b := 4))).union
    ((integrableOn_zero (s := Ici 4)).congr_fun (fun _ l => (h.eq_zero l).symm) measurableSet_Ici)).mono_set (by grind)

theorem step {a b : ℝ} (l : a ≤ b) : (∫ t in Ioi a, f t) - ∫ t in Ioi b, f t ∈ Icc ((b - a) * f b) ((b - a) * f a) := by
  rw [intervalIntegral.integral_Ioi_sub_Ioi (h.integrableOn a) l]
  constructor
  · simpa using intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const h.anti.intervalIntegrable fun t k => h.anti k.2
  · simpa using intervalIntegral.integral_mono_on (μ := volume) l h.anti.intervalIntegrable intervalIntegrable_const fun t k => h.anti k.1

theorem riemann {η n} (m : Mesh η n) : (∫ t in Ioi 0, f t) - ∑ a ∈ .range n, η * f (η * (a + 1)) ∈ Icc 0 (η * f 0) := by
  have key (k : ℕ) : (∫ t in Ioi 0, f t) - (∫ t in Ioi (η * k), f t) - ∑ a ∈ .range k, η * f (η * (a + 1)) ∈
      Icc 0 (η * (f 0 - f (η * k))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have s := h.step (a := η * k) (b := η * (k + 1)) (by linarith [m.pos])
      rw [Finset.sum_range_succ, Nat.cast_succ]
      constructor <;> linarith [ih.1, ih.2, s.1, s.2]
  simpa [m.eq, h.zero, setIntegral_eq_zero_of_forall_eq_zero (t := Ioi (4 : ℝ)) (f := f) fun _ l => h.eq_zero (le_of_lt l)] using key n

end Falls

variable {E L : Type*} [Lattice E] [BoundedOrder E] [RankLattice E] [Lattice L] [BoundedOrder L] [RankLattice L] {F G : Flag E} {m m' c : ℝ}

structure Within (m : ℝ) (F : Flag E) : Prop where
  pos : 0 ≤ m
  nonneg : 0 ≤ F
  le : F ≤ const m

theorem const_mono {a b : ℝ} (l : a ≤ b) : (const a : Flag E) ≤ const b := comp_le_comp _ _ _ fun _ => l

theorem lawSupportedIn_Icc_iff₂ {a b : ℝ} : F.LawSupportedIn (Icc a b) ↔ const a ≤ F ∧ F ≤ const b := by
  simp only [lawSupportedIn_Icc_iff, Flag.le_def, Flag.const_apply]
  refine and_congr ⟨fun h t => ?_, fun h => by simpa using h a⟩ (forall_congr' fun t => ?_) <;> split_ifs with l
  exacts [h ▸ F.antitone l, bot_le, by simp [l.not_gt], by simp [not_le.1 l]]

theorem smul_const (h : 0 ≤ c) (m : ℝ) : c • (const m : Flag E) = const (c * m) := by rw [smul_eq _ h, Flag.const_comp]

def tail (F : Flag E) (s : ℝ) : ℝ := ∫ t in Ioi s, rk (F t)

theorem tail_nonneg (F : Flag E) (s) : 0 ≤ tail F s := integral_nonneg fun _ => rk_nonneg _

theorem mean_sup_const (F : Flag E) (s) : (F ⊔ const s).mean = rk (⊤ : E) * s + tail F s := by
  rw [mean_sup, mean_const, integral_joint_const _ _ _, tail, (integral_above F s).2]

theorem meanOn_self (F : Flag E) (s) : F.meanOn (F s) = s * rk (F s) + tail F s := by
  have := (((integrates_meanOn F (F s)).sub (integrates_meanOn (const s) (F s))).on (g := fun t => rk (F t)) (measurableSet_Ioi (a := s))
    fun t => by
      rcases le_or_gt t s with l | l
      · simp [Flag.const_apply, l, F.antitone l]
      · simp [Flag.const_apply, l, l.not_ge, F.antitone l.le]).2
  simp [tail, this]

namespace Within

theorem within_of_lawSupportedIn (p : 0 ≤ m) (h : F.LawSupportedIn (Icc 0 m)) : Within m F := ⟨p, (lawSupportedIn_Icc_iff₂.1 h).1, (lawSupportedIn_Icc_iff₂.1 h).2⟩
protected theorem const (p : 0 ≤ m) : Within m (const m : Flag E) := ⟨p, const_mono p, le_rfl⟩

variable (h : Within m F)
include h

theorem lawSupportedIn_Icc_zero : F.LawSupportedIn (Icc 0 m) := lawSupportedIn_Icc_iff₂.2 ⟨h.nonneg, h.le⟩
theorem bdd : Bdd F := ⟨_, _, h.lawSupportedIn_Icc_zero⟩
theorem mono (l : m ≤ m') : Within m' F := ⟨h.pos.trans l, h.nonneg, h.le.trans (const_mono l)⟩
theorem top {t} (l : t ≤ 0) : F t = ⊤ := top_unique ((lawSupportedIn_Icc_iff.1 h.lawSupportedIn_Icc_zero).1 ▸ F.antitone l)
theorem bot {t} (l : m < t) : F t = ⊥ := (lawSupportedIn_Icc_iff.1 h.lawSupportedIn_Icc_zero).2 t l
theorem map (f : Map E L) : Within m (F.map f) := .within_of_lawSupportedIn h.pos (h.lawSupportedIn_Icc_zero.map f)
theorem sup (k : Within m G) : Within m (F ⊔ G) := ⟨h.pos, le_sup_of_le_left h.nonneg, sup_le h.le k.le⟩

theorem smul (p : 0 ≤ c) : Within (c * m) (c • F) :=
  ⟨mul_nonneg p h.pos, (Flag.smul_zero c).ge.trans (comp_mono _ h.nonneg), (comp_mono _ h.le).trans (smul_const p m).le⟩

theorem add [CompleteSpace E] (k : Within m' G) : Within (m + m') (F + G) :=
  ⟨add_nonneg h.pos k.pos, by simpa using add_le_add h.nonneg k.nonneg, by simpa using add_le_add h.le k.le⟩

theorem mean_le (one : rk (⊤ : E) = 1) : F.mean ≤ m := by simpa [one] using mean_mono h.le

theorem norm_sq_le (one : rk (⊤ : E) = 1) : ‖F‖ ^ 2 ≤ m ^ 2 := by
  simpa [norm_sq, one] using integral_mono_ae F.integrable_sq (integrable_const (m ^ 2)) (Eventually.mono h.lawSupportedIn_Icc_zero fun x k => pow_le_pow_left₀ k.1 k.2 2)

theorem meanOn_eq (e : E) : F.meanOn e = ∫ t in Ioi 0, rk (e ⊓ F t) :=
  ((integrates_meanOn F e).on measurableSet_Ioi fun t => by
    rcases le_or_gt t 0 with l | l
    · simp [l, h.top l]
    · simp [l, l.not_ge, inf_comm]).2.symm

theorem falls (l : m < 4) (e : E) : Falls fun t => rk (e ⊓ F t) := ⟨fun _ _ _ => by gcongr, by simp, by simp [h.bot l]⟩

theorem meanOn_mono (l : m < 4) : Monotone F.meanOn := fun a b k => by
  rw [h.meanOn_eq, h.meanOn_eq]
  exact integral_mono ((h.falls l a).integrableOn 0) ((h.falls l b).integrableOn 0) fun t => by dsimp; gcongr

end Within

namespace Within
variable (h : Within 3 F) (one : rk (⊤ : E) = 1) {η : ℝ} {n : ℕ} (mesh : Mesh η n)
include h one mesh

theorem riemann_pair (k : Within 3 G) : pair F G - ∑ a ∈ .range n, η * F.meanOn (G (η * (a + 1))) ∈ Icc 0 (3 * η) := by
  have mono := h.meanOn_mono (by norm_num)
  have f : Falls fun t => F.meanOn (G t) :=
    ⟨mono.comp_antitone G.antitone, fun t => by simpa using mono (bot_le (a := G t)), by simp [k.bot (t := 4) (by norm_num)]⟩
  have r := f.riemann mesh
  rw [((integrates_pair F G).on (g := fun t => F.meanOn (G t)) (measurableSet_Ioi (a := 0)) fun t => by
    rcases le_or_gt t 0 with l | l
    · simp [l, k.top l]
    · simp [l, l.not_ge]).2, k.top le_rfl, meanOn_top] at r
  exact ⟨r.1, by nlinarith [r.2, h.mean_le one, mesh.pos]⟩

theorem riemann_tail : ‖F‖ ^ 2 / 2 - ∑ a ∈ .range n, η * tail F (η * (a + 1)) ∈ Icc 0 (3 * η) := by
  have g : Falls fun t => rk (F t) := by simpa using h.falls (by norm_num) ⊤
  have f : Falls (tail F) := ⟨fun a b l => sub_nonneg.1 ((mul_nonneg (sub_nonneg.2 l) (rk_nonneg _)).trans (g.step l).1), tail_nonneg F,
    setIntegral_eq_zero_of_forall_eq_zero fun _ l => g.eq_zero (le_of_lt l)⟩
  have r := f.riemann mesh
  have a : tail F 0 = F.mean := by simpa using! (h.meanOn_eq ⊤).symm
  have b : ∫ t in Ioi 0, tail F t = ‖F‖ ^ 2 / 2 := by
    simp only [tail, (integral_above F _).2]
    rw [(integral_posPart_sq (X := fun x => x) measurable_id F.memLp).2, norm_sq]
    congr 1
    exact integral_congr_ae (Eventually.mono h.lawSupportedIn_Icc_zero fun x k => by simp [k.1])
  rw [a, b] at r
  exact ⟨r.1, by nlinarith [r.2, h.mean_le one, mesh.pos]⟩

end Within
end FiniteCoverTheory.Pack
