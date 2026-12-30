import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CechCohomology.FibresToFamily

noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Finset
variable {ι τ R : Type} [Fintype ι] [LinearOrder ι] [Fintype τ] [CommRing R] (L : Subring R) (x : ι → Rˣ)

def ChartSubmodule (s : Finset ι) : Submodule L R := TwistedGeneratorSubmodule L x (fun _ : Unit => (1 : R)) 0 s
omit [LinearOrder ι] in
lemma chartSections_monotone : Monotone (ChartSubmodule L x) := fun _ _ h => Submodule.span_mono fun _ ⟨a, α, c, e⟩ => ⟨a, α, c.mono h, e⟩
variable {L x}
omit [LinearOrder ι] in
lemma mem_chartSections_empty_iff {v : R} : v ∈ ChartSubmodule L x ∅ ↔ v = 0 := by
  rw [show ChartSubmodule L x ∅ = ⊥ from Submodule.span_eq_bot.2 fun _ ⟨_, _, c, _⟩ => (not_nonempty_empty c.1).elim, Submodule.mem_bot]
omit [LinearOrder ι] in
lemma mem_chartSubmodule_iff {s : Finset ι} (hs : s.Nonempty) {v : R} : v ∈ ChartSubmodule L x s ↔ v ∈ chB L (uu x) s := by
  constructor <;> intro hv
  · induction hv using Submodule.span_induction with
    | mem _ h => obtain ⟨a, α, h, rfl⟩ := h; rw [smul_eq_mul, mul_one]; exact laurentMonomial_mem_chartRing₂ L x h
    | zero => exact zero_mem _
    | add _ _ _ _ a c => exact add_mem a c
    | smul c _ _ a => exact mul_mem (le_chartRing L _ _ c.2) a
  · have := chartRing_smul_mem_twistedModule L x (fun _ : Unit => (1 : R)) 0 s hv 1
      (Submodule.subset_span ⟨(), 0, ⟨hs, by simp, fun _ _ => le_rfl⟩, by rw [unitMonomial_zero, one_smul]⟩)
    rwa [smul_eq_mul, mul_one] at this
lemma hf_smul [IsNoetherianRing L] (J : Ideal L) (r : ℕ) : HasFiniteCechGroup (fun s => J • ChartSubmodule L x s) r := by
  obtain ⟨k, w, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian J)
  convert twistedGenerators_hasFiniteCechGroup (L := L) x (fun a => (w a : R)) 0 r using 2 with s
  refine (Submodule.span_smul_span _ _).trans ?_
  unfold TwistedGeneratorSubmodule
  congr 1
  ext v
  simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, _, ⟨_, α, h, rfl⟩, rfl⟩
    exact ⟨a, α, h, by simp [Subring.smul_def, mul_comm]⟩
  · rintro ⟨a, α, h, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, _, ⟨(), α, h, rfl⟩, by simp [Subring.smul_def, mul_comm]⟩

section
omit [Fintype ι]
def trc (r : ℕ) (F : Finset ι → R) (s : Finset ι) : R := if s.card = r then F s else 0
def LowDegreeCochainOperator (r : ℕ) (F : Finset ι → R) : Finset ι → R := dd (trc r F)
lemma coboundary_congr_of_card {r : ℕ} {F G : Finset ι → R} (h : ∀ t, t.card = r → F t = G t) {s : Finset ι} (hs : s.card = r + 1) : dd F s = dd G s :=
  sum_congr rfl fun j hj => by rw [h _ (by have := card_erase_add_one hj; omega)]
lemma degreeCoboundary_eq_of_card_eq {r : ℕ} (F : Finset ι → R) {s : Finset ι} (hs : s.card = r + 1) : LowDegreeCochainOperator r F s = dd F s := coboundary_congr_of_card (fun _ h => if_pos h) hs
lemma degreeCoboundary_eq_zero_of_card_ne {r : ℕ} (F : Finset ι → R) {s : Finset ι} (hs : s.card ≠ r + 1) : LowDegreeCochainOperator r F s = 0 := coboundary_eq_zero_of_card_ne (fun _ h => if_neg h) s hs
lemma coboundary_sum_mul (a : τ → R) (η : τ → Finset ι → R) (s : Finset ι) : dd (fun t => ∑ k, a k * η k t) s = ∑ k, a k * dd (η k) s := by
  simp only [dd, smul_sum, mul_sum, mul_smul_comm]; exact sum_comm
lemma coboundary_singleton (F : Finset ι → R) (i : ι) : dd F {i} = F ∅ := by simp [dd, ep, sg]
lemma coboundary_pair (F : Finset ι → R) {i j : ι} (h : i < j) : dd F {i, j} = F {j} - F {i} := by
  rw [dd, sum_pair h.ne, ep, ep, prod_pair h.ne, prod_pair h.ne, erase_insert (by simp [h.ne]), erase_insert_of_ne h.ne]
  simp [sg, h, h.not_gt, sub_eq_add_neg]
lemma cechCoboundary_triple (F : Finset ι → R) {i j k : ι} (h : i < j) (h' : j < k) : dd F {i, j, k} = F {j, k} - F {i, k} + F {i, j} := by
  have h'' := h.trans h'
  have hi : i ∉ ({j, k} : Finset ι) := by simp [h.ne, h''.ne]
  have e : ∀ m, ep m {i, j, k} = sg i m * (sg j m * sg k m) := fun m => by rw [ep, prod_insert hi, prod_pair h'.ne]
  rw [dd, sum_insert hi, sum_pair h'.ne, e, e, e, erase_insert hi, erase_insert_of_ne h.ne, erase_insert (by simp [h'.ne]),
    erase_insert_of_ne h''.ne, erase_insert_of_ne h'.ne]
  simp [sg, h, h', h'', h.not_gt, h'.not_gt, h''.not_gt, sub_eq_add_neg, add_assoc]
lemma card_two {s : Finset ι} (h : s.card = 2) : ∃ i j, i < j ∧ s = {i, j} := by
  obtain ⟨i, j, a, rfl⟩ := card_eq_two.1 h
  exact (lt_or_gt_of_ne a).elim (fun c => ⟨i, j, c, rfl⟩) fun c => ⟨j, i, c, pair_comm _ _⟩
lemma card_three {s : Finset ι} (h : s.card = 3) : ∃ i j k, i < j ∧ j < k ∧ s = {i, j, k} := by
  let t := s.orderEmbOfFin h
  refine ⟨t 0, t 1, t 2, t.strictMono (by decide), t.strictMono (by decide), coe_injective ?_⟩
  rw [show (s : Set ι) = Set.range t from (range_orderEmbOfFin s h).symm]
  clear_value t
  ext y
  simp [Fin.exists_fin_succ, eq_comm]
def c1 (v : ι → R) (s : Finset ι) : R := ∑ i ∈ s, v i
def c2 (y : ι → ι → R) (s : Finset ι) : R := ∑ i ∈ s, ∑ j ∈ s, if i < j then y i j else 0
omit [LinearOrder ι] in
lemma c1_one (v : ι → R) (i : ι) : c1 v {i} = v i := sum_singleton _ _
lemma c2_two (y : ι → ι → R) {i j : ι} (h : i < j) : c2 y {i, j} = y i j := by
  rw [c2, sum_pair h.ne, sum_pair h.ne, sum_pair h.ne]; simp [h, h.not_gt]
end

variable (L x) (r : ℕ) (η : τ → Finset ι → R)
def LowDegreeSpanSubmodule : Submodule L (Finset ι → R) := Submodule.span L (Set.range fun k => LowDegreeCochainOperator r (η k)) ⊔ (Co (ChartSubmodule L x) r).map (dL L)
def Up (F : Finset ι → R) : Prop := ∀ s, s.card = r + 1 → dd F s ∈ ChartSubmodule L x s
def Lo (F : Finset ι → R) : Prop := ∃ (a : τ → L) (G : Finset ι → R), ∀ s, s.card = r → F s - ∑ k, a k * η k s - dd G s ∈ ChartSubmodule L x s
def Sp : Prop := ∀ F, Up L x r F → Lo L x r η F
variable {L x r η}
lemma up_iff {F} : Up L x r F ↔ LowDegreeCochainOperator r F ∈ Co (ChartSubmodule L x) (r + 1) := by
  rw [mem_Co]
  refine forall_congr' fun s => ⟨fun h => ⟨?_, degreeCoboundary_eq_zero_of_card_ne F⟩, fun h c => degreeCoboundary_eq_of_card_eq F c ▸ h.1⟩
  by_cases c : s.card = r + 1
  · rw [degreeCoboundary_eq_of_card_eq F c]; exact h c
  · rw [degreeCoboundary_eq_zero_of_card_ne F c]; exact zero_mem _
lemma mem_span_add_coboundary_iff {f} : f ∈ LowDegreeSpanSubmodule L x r η ↔ ∃ (a : τ → L) (h : _), h ∈ Co (ChartSubmodule L x) r ∧ ∀ s, f s = ∑ k, a k * LowDegreeCochainOperator r (η k) s + dd h s := by
  constructor
  · intro hf
    obtain ⟨y, hy, _, ⟨h, hh, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hy
    exact ⟨a, h, hh, fun s => by rw [Pi.add_apply, Finset.sum_apply]; rfl⟩
  · rintro ⟨a, h, hh, e⟩
    refine Submodule.mem_sup.2 ⟨_, (Submodule.mem_span_range_iff_exists_fun L).2 ⟨a, rfl⟩, _, ⟨h, hh, rfl⟩, funext fun s => ?_⟩
    rw [e, Pi.add_apply, Finset.sum_apply]; rfl
lemma lo_iff [Nonempty ι] {F} : Lo L x r η F ↔ LowDegreeCochainOperator r F ∈ LowDegreeSpanSubmodule L x r η := by
  rw [mem_span_add_coboundary_iff]
  refine exists_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨G, h⟩
    refine ⟨trc r (F - (fun t => ∑ k, a k * η k t) - dd G), mem_Co.2 fun s => ⟨?_, fun c => if_neg c⟩, fun s => ?_⟩
    · unfold trc
      split_ifs with c
      exacts [h s c, zero_mem _]
    · show _ = _ + LowDegreeCochainOperator r _ s
      by_cases c : s.card = r + 1
      · simp only [degreeCoboundary_eq_of_card_eq _ c, coboundary_sub₃, coboundary_coboundary_eq_zero, Pi.sub_apply, coboundary_sum_mul]; simp
      · simp [degreeCoboundary_eq_zero_of_card_ne _ c]
  · rintro ⟨h, hh, e⟩
    have : dd (trc r F - (fun t => ∑ k, a k * trc r (η k) t) - h) = 0 := funext fun s => by
      simp only [coboundary_sub₃, Pi.sub_apply, coboundary_sum_mul]
      rw [sub_sub]; exact sub_eq_zero.2 (e s)
    obtain ⟨G, hG⟩ : ∃ G, dd G = _ := ⟨_, coboundary_contraction (Classical.arbitrary ι) this⟩
    refine ⟨G, fun s c => ?_⟩
    rw [hG]
    simpa [trc, c] using (mem_Co.1 hh s).1
lemma spans_iff_cocycles_le [Nonempty ι] : Sp L x r η ↔ Co (ChartSubmodule L x) (r + 1) ⊓ LinearMap.ker (dL L) ≤ LowDegreeSpanSubmodule L x r η := by
  refine ⟨fun h f hf => ?_, fun h F hF => lo_iff.2 (h ⟨up_iff.1 hF, coboundary_coboundary_eq_zero _⟩)⟩
  have e : LowDegreeCochainOperator r (ct (Classical.arbitrary ι) f) = f := funext fun s => by
    by_cases c : s.card = r + 1
    · rw [degreeCoboundary_eq_of_card_eq _ c, coboundary_contraction _ hf.2]
    · rw [degreeCoboundary_eq_zero_of_card_ne _ c, (mem_Co.1 hf.1 s).2 c]
  rw [← e]
  exact lo_iff.1 (h _ (up_iff.2 (e.symm ▸ hf.1)))
omit [Fintype τ] in
lemma span_add_coboundary_le_ker : LowDegreeSpanSubmodule L x r η ≤ LinearMap.ker (dL L) :=
  sup_le (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact coboundary_coboundary_eq_zero _)) (by rintro _ ⟨k, -, rfl⟩; exact coboundary_coboundary_eq_zero _)

omit [LinearOrder ι] in
lemma mem1 {i : ι} {v : R} : v ∈ ChartSubmodule L x {i} ↔ v ∈ chB L (uu x) {i} := by rw [mem_chartSubmodule_iff (singleton_nonempty i), coe_singleton]
lemma mem2 {i j : ι} {v : R} : v ∈ ChartSubmodule L x {i, j} ↔ v ∈ chB L (uu x) {i, j} := by rw [mem_chartSubmodule_iff (insert_nonempty _ _), coe_pair]
lemma mem3 {i j k : ι} {v : R} : v ∈ ChartSubmodule L x {i, j, k} ↔ v ∈ chB L (uu x) {i, j, k} := by
  rw [mem_chartSubmodule_iff (insert_nonempty _ _), coe_insert, coe_pair]

lemma sp0 : Sp L x 0 (fun (_ : Unit) _ => 1) ↔ H0 L (chB L (uu x)) := by
  constructor
  · intro h y hy
    obtain ⟨a, G, e⟩ := h (fun _ => y) fun s c => by
      obtain ⟨i, rfl⟩ := card_eq_one.1 c
      rw [coboundary_singleton]; exact mem1.2 (hy i)
    have := mem_chartSections_empty_iff.1 (e ∅ rfl)
    simp only [dd, sum_empty, sub_zero, mul_one, sub_eq_zero] at this
    exact this ▸ sum_mem fun k _ => (a k).2
  · intro h F hF
    refine ⟨fun _ => ⟨F ∅, h _ fun i => mem1.1 (coboundary_singleton F i ▸ hF {i} rfl)⟩, 0, fun s c => ?_⟩
    rw [card_eq_zero.1 c]
    simp [dd]
lemma sp1 {g : ℕ} (ph : ι → Fin g → R) : Sp L x 1 (fun k => c1 fun i => ph i k) ↔ H1 L (chB L (uu x)) ph := by
  constructor
  · intro h v hv
    obtain ⟨a, G, e⟩ := h (c1 v) fun s c => by
      obtain ⟨i, j, h, rfl⟩ := card_two c
      rw [coboundary_pair _ h, c1_one, c1_one, ← neg_sub]; exact neg_mem (mem2.2 (hv i j))
    refine ⟨a, G ∅, fun i => ?_⟩
    have := mem1.1 (e {i} rfl)
    simp only [c1_one, coboundary_singleton] at this
    rwa [sub_right_comm]
  · intro h F hF
    have : ∀ i j, i < j → F {j} - F {i} ∈ chB L (uu x) {i, j} := fun i j c => mem2.1 (coboundary_pair F c ▸ hF _ (card_pair c.ne))
    obtain ⟨a, e, k⟩ := h (fun i => F {i}) fun i j => by
      rcases lt_trichotomy i j with c | rfl | c
      · rw [← neg_sub]; exact neg_mem (this i j c)
      · rw [sub_self]; exact zero_mem _
      · rw [Set.pair_comm]; exact this j i c
    refine ⟨a, fun _ => e, fun s c => ?_⟩
    obtain ⟨i, rfl⟩ := card_eq_one.1 c
    simp only [c1_one, coboundary_singleton]
    rw [sub_right_comm]; exact mem1.2 (k i)

end MumfordTateTateForms.LG.LevelRing.P
