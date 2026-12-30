import Gln.GaussianModel.FiniteCovers.ApproximateModules.Defs
import Gln.GaussianModel.FiniteCovers.ApproximateModules.Submodules
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.Foundations.Nullstellensatz.Hensel.Main

noncomputable section
namespace FiniteCoverTheory.ApproximateModules
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Flag Set Equiv Filter Topology MeasureTheory
open Maass (FieldUltrapower ulim udiag tendsto_rk_ultralimit exists_ultralimit_eq exists_ultralimit_on on_ultralimit)

theorem riemann {f : ℝ → ℝ} {a v η : ℝ} (h : Integrates (fun s => f s - if s ≤ 0 then a else 0) v) (anti : Antitone f) (nn : ∀ s, 0 ≤ f s)
    (top : ∀ s ≤ 0, f s = a) (e0 : 0 < η) (n : ℕ) :
    η * ∑ k ∈ .range n, f ((k + 1) * η) ≤ v ∧ ((∀ s > n * η, f s = 0) → v ≤ η * ∑ k ∈ .range n, f (k * η)) := by
  have box (g : ℕ → ℝ) : Integrates (fun s => ∑ k ∈ .range n, (Ioc ((k : ℕ) * η) ((k + 1) * η)).indicator (fun _ => g k) s) (η * ∑ k ∈ .range n, g k) := by
    rw [Finset.mul_sum]
    exact .sum _ fun k => ⟨(integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp)), by simp [add_mul, e0.le]⟩
  have k (s : ℝ) (n : ℕ) : ∑ k ∈ .range n, (Ioc ((k : ℕ) * η) ((k + 1) * η)).indicator f s = (Ioc 0 (n * η)).indicator f s := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : 0 ≤ n * η := by positivity
      rw [Finset.sum_range_succ, ih]; push_cast; simp only [indicator_apply, mem_Ioc, add_mul, one_mul]; grind
  refine ⟨(box _).le h fun s => le_trans (Finset.sum_le_sum fun _ _ => indicator_le_indicator' fun m => anti m.2) ((k s n).le.trans ?_),
    fun z => h.le (box _) fun s => le_trans (le_trans ?_ (k s n).ge) (Finset.sum_le_sum fun _ _ => indicator_le_indicator' fun m => anti m.1.le)⟩
  · have := nn s; have := top s; simp only [indicator_apply, mem_Ioc]; grind
  · have := z s; have := top s; simp only [indicator_apply, mem_Ioc]; grind

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {y z : GaussianFoundations.Flag α}

theorem riemann_meanOn (top : y 0 = ⊤) (Z : α) {η : ℝ} (e0 : 0 < η) (n : ℕ) : η * ∑ k ∈ .range n, rk (y ((k + 1) * η) ⊓ Z) ≤ y.meanOn Z :=
  (riemann (y.integrates_meanOn Z) (fun _ _ l => by gcongr) (fun _ => rk_nonneg _)
    (fun s l => by simp [top_unique (top.ge.trans (y.antitone l))]) e0 n).1

theorem lawSupportedIn_add [CompleteSpace α] {A B C : Set ℝ} (h : y.LawSupportedIn A) (k : z.LawSupportedIn B) (m : MeasurableSet C)
    (e : ∀ a ∈ A, ∀ b ∈ B, a + b ∈ C) : (y + z).LawSupportedIn C := by
  unfold LawSupportedIn at *
  rw [law_add, ae_map_iff (p := (· ∈ C)) (by fun_prop) m]
  rw [← joint_fst y z] at h; rw [← joint_snd y z] at k
  filter_upwards [ae_of_ae_map (by fun_prop) h, ae_of_ae_map (by fun_prop) k] with p a b using e _ a _ b

theorem pairing_indicator_lawSupportedIn_zero_one (X : α) : (ind X).LawSupportedIn {0, 1} := by
  have : (ind X).comp _ .floor = ind X := by
    ext t
    rw [comp_apply _ _ (a := ⌈t⌉) fun x => by rw [← Int.ceil_le, Int.le_floor], ind_apply, ind_apply]
    norm_cast; simp [Int.ceil_le]
  have k := lawSupportedIn_comp (ind X) .floor (countable_range (Int.cast : ℤ → ℝ)).measurableSet fun _ => mem_range_self _
  rw [this] at k
  filter_upwards [k, Shadow.lawSupportedIn_ind X]
  rintro _ ⟨n, rfl⟩ ⟨a, b⟩
  simp only [mem_insert_iff, mem_singleton_iff]; norm_cast at *; omega
end

variable {K F : Lin} [Tensor K] [Tensor F] {κ : Type} [Fintype κ] {S T : Set Site} {j : SitedFieldEmbedding K F} {M : κ → F.Sub Unit} {t ε : ℝ}

def gain (M : κ → F.Sub Unit) (Y X' X : F.Sub Unit) : ℝ := ∑ k, (rk (Y ⊓ ((M k ⊔ X') ⊓ X)) - rk Y * rk X')

variable [Complete K] [Complete F]

structure IsBlindHiddenFromClosedField (j : SitedFieldEmbedding K F) (T : Set Site) (M : κ → F.Sub Unit) (t ε : ℝ) : Prop extends Closed K where
  spin : T.Countable
  lies (k) : On T (M k)
  le {Y : K.Sub Unit} {X : ℕ → F.Sub Unit} {n : ℕ} {s : ℝ} : Monotone X → X 0 = ⊥ → X n = ⊤ → (∀ a, On Tᶜ (X a)) →
    (∀ Z, On Tᶜ Z → rk (Y ⊓ Z) ≤ rk Y * rk Z + s) → ∑ a ∈ .range n, gain M (j Y) (X a) (X (a + 1)) ≤ ε + t * rk Y + n * Fintype.card κ * s

theorem exists_flag_chain {X : ℕ → F.Sub Unit} (mono : Monotone X) (o : ∀ a, On S (X a)) {w : ℝ} (w0 : 0 < w) (n : ℕ) :
    ∃ ν : RankOneConstantFlag F, (∀ s, On S (ν s)) ∧ ν.LawSupportedIn ((Finset.range (n + 1)).image fun k : ℕ => k * w) ∧ ν.mean = w * ∑ a ∈ .range n, rk (X a) ∧
      ∀ a ≤ n, X a ≤ ν ((n - a) * w) := by
  have lat : IsLat (On S · : F.Sub Unit → Prop) := ⟨Class.bot _, Class.top _, Class.inf _, Class.sup _⟩
  induction n with
  | zero =>
    refine ⟨0, lat.zero, ?_, by simp, by simp [Flag.zero_apply]⟩
    simpa using lawSupportedIn_comp (0 : RankOneConstantFlag F) (.const 0) (measurableSet_singleton 0) (by simp)
  | succ n ih =>
    obtain ⟨ν, on, sc, mean, le⟩ := ih
    have s : (w • ind (X n)).LawSupportedIn {0, w} := by
      rw [smul_eq _ w0.le]; exact (pairing_indicator_lawSupportedIn_zero_one _).comp _ (by simp) (by simp [MapsTo])
    have sc' : (ν + w • ind (X n)).LawSupportedIn ((Finset.range (n + 1 + 1)).image fun k : ℕ => k * w) :=
      lawSupportedIn_add sc s (Finset.measurableSet _) <| by
        intro a x b y
        obtain ⟨k, l, rfl⟩ := Finset.mem_image.1 x
        rcases y with rfl | rfl <;> apply Finset.mem_image.2
        exacts [⟨k, by grind, by simp⟩, ⟨k + 1, by grind, by simp [add_mul]⟩]
    refine ⟨_, In.add on ((lat.ind (o n)).smul lat w) lat (On.closed S Unit), sc',
      by simp [mean, mean_smul _ w0.le, Finset.sum_range_succ, mul_add], fun a l => ?_⟩
    rcases l.eq_or_lt with rfl | l
    · rw [sub_self, zero_mul, lawSupportedIn_Ici_iff.1 (sc'.mono (T := Ici 0) ?_)]; exact le_top
      simp only [Finset.coe_image]; rintro _ ⟨k, -, rfl⟩; exact mem_Ici.2 (by positivity)
    · refine le_trans (le_inf (le a (by omega)) ?_) (inf_le_add (b := w) _ _ (by push_cast; linarith))
      simpa [Flag.smul_apply _ w0, w0.ne', ind_apply, zero_lt_one.not_ge] using mono (Nat.le_of_lt_succ l)

theorem Hidden.isBlindHiddenFromClosedField_shift {m : RankOneConstantFlag F} (h : Hidden j ε m) (cl : Closed K) (c : T.Countable) (o : ∀ s, On T (m s)) (top : m (-t) = ⊤) {η : ℝ} (e0 : 0 < η)
    {p : ℕ} (p0 : 0 < p) : IsBlindHiddenFromClosedField j T (fun k : Fin p => m.shift t (k * η)) (t / η + 1) (ε / η) := by
  refine ⟨cl, c, fun _ => by simpa using o _, fun {Y X n s} mono bot _ oX thin => ?_⟩
  obtain ⟨S, l, cS, oS⟩ := On.exists_countable_family oX
  have w0 : 0 < p * η := by positivity
  obtain ⟨ν, on, sc, mean, le⟩ := exists_flag_chain mono oS w0 n
  have sc' : ν.LawSupportedIn (Icc 0 (n * (p * η))) := sc.mono <| by
    simp only [Finset.coe_image, Finset.coe_range]; rintro _ ⟨k, l, rfl⟩
    exact ⟨by positivity, by dsimp only; gcongr; grind⟩
  have H := h S Y ν _ s cS (fun s => On.mono (o s) (subset_compl_comm.1 l)) on ⟨_, sc⟩ sc' fun Z o => bound_ext j thin (On.mono o l)
  have R := riemann_meanOn (y := (ν + m).shift (t + η)) (top_unique <| by
    simpa [top, (lawSupportedIn_Icc_iff.1 sc').1] using inf_le_add ν m (a := 0) (b := -t) (c := 0 - (t + η)) (by linarith)) (j Y) e0 (n * p)
  rw [← pair_ind, pair_shift_left, pair_ind, mean_ind, j.rk_eq, Finset.sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at R
  have G : ∑ a ∈ .range n, ∑ k : Fin p, rk (j Y ⊓ ((m.shift t (k * η) ⊔ X a) ⊓ X (a + 1))) ≤ ((ν + m).meanOn (j Y) + (t + η) * rk Y) / η := by
    refine le_trans ?_ ((le_div_iff₀' e0).2 R)
    rw [← Finset.sum_range_reflect, Finset.sum_range]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun k _ => rk_mono ?_
    obtain ⟨b, e⟩ := Nat.exists_eq_add_of_lt a.2
    have e' : (n : ℝ) = a + b + 1 := mod_cast e
    have : (k : ℝ) * η ≤ p * η := by gcongr; exact k.2.le
    rw [show n - 1 - a = b by omega, inf_comm, sup_comm, sup_inf_assoc_of_le _ (mono b.le_succ), (ν + m).shift_apply]
    refine inf_le_inf_right _ (sup_le ((le_inf (le b (by omega)) (le_top.trans top.ge)).trans (inf_le_add _ _ ?_))
      ((le_inf (inf_le_of_right_le (le (b + 1) (by omega))) (inf_le_of_left_le (shift_apply ..).le)).trans (inf_le_add _ _ ?_))) <;>
      simp only [finProdFinEquiv_apply_val, e'] <;> push_cast <;> linarith
  simp only [gain, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, j.rk_eq]
  grw [G, H, mean]
  apply le_of_eq; field_simp; ring

theorem Closed.upow (h : Closed K) : Closed (FieldUltrapower (hyperfilter ℕ) K) :=
  ⟨(Maass.FieldUltraproduct.ultra _ _).rich fun _ => h.rich, theorem89Closed (hyperfilter ℕ) _ (fun _ => h.rich) _ (Maass.FieldUltraproduct.ultra _ _) fun _ => h.closed⟩

theorem IsBlindHiddenFromClosedField.upow (h : IsBlindHiddenFromClosedField j T M t ε) : IsBlindHiddenFromClosedField (j.upow (hyperfilter ℕ)) T (fun k => udiag _ F (M k)) t ε := by
  refine ⟨h.toClosed.upow, h.spin, fun k => SitedFieldEmbedding.on _ (h.lies k), fun {Y X n s} mono bot top o thin => ?_⟩
  obtain ⟨Y, -, rfl⟩ := exists_ultralimit_eq Y
  choose A _ oA e using fun a => exists_ultralimit_on (o a)
  have n0 : ¬n ≤ 0 := fun l => by simpa [Nat.le_zero.1 l, bot, rk_bot] using congrArg rk top
  let B (a i) := if n ≤ a then ⊤ else (Finset.Ioc 0 a).sup (A · i)
  have eB (a) : ulim (hyperfilter ℕ) (B a) = X a := by
    simp only [B]; split_ifs with l
    · simpa using (top_unique (top.ge.trans (mono l))).symm
    rw [Maass.ultralimit_finsetSup _ fun i a => A a i]; simp only [e]
    refine le_antisymm (Finset.sup_le fun b m => mono (Finset.mem_Ioc.1 m).2) ?_
    rcases a with _ | a
    exacts [by simp [bot], Finset.le_sup (by simp)]
  have k {s'} (l : s < s') : ∀ᶠ i in hyperfilter ℕ, ∀ Z, On Tᶜ Z → rk (Y i ⊓ Z) ≤ rk (Y i) * rk Z + s' := by
    by_contra! k
    obtain ⟨Z, z⟩ := k.choice
    have := le_of_tendsto_of_tendsto (((tendsto_rk_ultralimit _ Y).mul (tendsto_rk_ultralimit _ Z)).add_const s') (tendsto_rk_ultralimit _ fun i => Y i ⊓ Z i)
      (z.mono fun _ h => h.2.le)
    rw [Maass.ultralimit_inf] at this
    linarith [thin _ (on_ultralimit (z.mono fun _ h => h.1))]
  refine ge_of_tendsto (x := 𝓝[>] s) (f := fun s => ε + t * rk (ulim (hyperfilter ℕ) Y) + n * Fintype.card κ * s)
    (Continuous.continuousWithinAt (by fun_prop)) (eventually_nhdsWithin_of_forall fun s' l => ?_)
  refine le_of_tendsto_of_tendsto (f := fun i => ∑ a ∈ .range n, gain M (j (Y i)) (B a i) (B (a + 1) i))
    (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun k _ => ?_) ((((tendsto_rk_ultralimit _ Y).const_mul t).const_add ε).add_const _)
    ((k l).mono fun i => h.le (X := (B · i)) (fun a b l => ?_) (by simp only [B, n0]; simp) (by simp [B]) fun a => ?_)
  · simpa [eB, SitedFieldEmbedding.uprod_ultralimit] using (tendsto_rk_ultralimit (hyperfilter ℕ) fun i => j (Y i) ⊓ ((M k ⊔ B a i) ⊓ B (a + 1) i)).sub
      ((tendsto_rk_ultralimit _ fun i => j (Y i)).mul (tendsto_rk_ultralimit _ (B a)))
  · simp only [B]; split_ifs <;> first | omega | exact le_top | exact Finset.sup_mono (Finset.Ioc_subset_Ioc_right l)
  · simp only [B]; split <;> in_class

end FiniteCoverTheory.ApproximateModules
