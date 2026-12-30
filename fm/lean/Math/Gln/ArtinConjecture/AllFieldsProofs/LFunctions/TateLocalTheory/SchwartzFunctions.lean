import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateLocalTheory.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.AdditiveCharacter
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology WithZero
open scoped Classical
namespace ArtinAllFieldsLemmas.TateLocalFunctionalEquation

variable {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K}


def B (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (n : ℤ) : AddSubgroup (w.adicCompletion K) where
  carrier := {x | Valued.v x ≤ exp (-n)}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    exact Valuation.map_add_le _ ha hb
  neg_mem' := fun ha => by simpa using ha

theorem mem_B {n : ℤ} {x : (w.adicCompletion K)} : x ∈ B w n ↔ Valued.v x ≤ exp (-n) := Iff.rfl

theorem B_zero : B w 0 = (w.adicCompletionIntegers K).toAddSubgroup := by
  ext x; simp [mem_B, HeightOneSpectrum.mem_adicCompletionIntegers]

theorem B_mono {m n : ℤ} (h : m ≤ n) : B w n ≤ B w m :=
  fun _ hx => mem_B.2 (le_trans (mem_B.1 hx) (exp_le_exp.2 (neg_le_neg h)))

theorem B_mul {m n : ℤ} {x y : (w.adicCompletion K)} (hx : x ∈ B w m) (hy : y ∈ B w n) : x * y ∈ B w (m + n) := by
  rw [mem_B, map_mul, neg_add, exp_add]
  exact mul_le_mul' hx hy

def pw (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (n : ℤ) : w.adicCompletion K :=
  algebraMap K (w.adicCompletion K) (w.valuation_exists_uniformizer K).choose ^ n

theorem valued_uniformiser_zpow (n : ℤ) : Valued.v (pw w n) = exp (-n) := by
  rw [pw, map_zpow₀, ArtinSoluble.Z.K.Ad.v_alg, (w.valuation_exists_uniformizer K).choose_spec, ← exp_zsmul]
  simp

theorem uniformiser_zpow_ne_zero (n : ℤ) : pw w n ≠ 0 := fun h => by simpa [h] using (valued_uniformiser_zpow (w := w) n).symm

theorem exists_v {x : (w.adicCompletion K)} (hx : x ≠ 0) : ∃ n : ℤ, Valued.v x = exp (-n) :=
  ⟨-log (Valued.v x), by rw [neg_neg, exp_log (by simpa using hx)]⟩

theorem mem_B_iff_mul {n v : ℤ} {a x : (w.adicCompletion K)} (ha : Valued.v a = exp (-v)) : a * x ∈ B w n ↔ x ∈ B w (n - v) := by
  rw [mem_B, mem_B, map_mul, ha, show exp (-n) = exp (-v) * exp (-(n - v)) by rw [← exp_add]; congr 1; ring]
  exact mul_le_mul_iff_right₀ (zero_lt_iff.2 exp_ne_zero)

theorem isOpen_B (n : ℤ) : IsOpen (B w n : Set (w.adicCompletion K)) := by
  have h : (B w n : Set (w.adicCompletion K)) = (fun x : (w.adicCompletion K) => pw w (-n) * x) ⁻¹' (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := by
    ext x
    have := mem_B_iff_mul (n := 0) (x := x) (valued_uniformiser_zpow (w := w) (-n))
    rw [B_zero, zero_sub, neg_neg] at this
    exact this.symm
  rw [h]
  exact (Valued.isOpen_valuationSubring (w.adicCompletion K)).preimage (continuous_const_mul _)

theorem isCompact_B (n : ℤ) : IsCompact (B w n : Set (w.adicCompletion K)) := by
  have hc : IsCompact (w.adicCompletionIntegers K : Set (w.adicCompletion K)) := isCompact_iff_compactSpace.2 inferInstance
  refine (hc.image (continuous_const_mul (pw w n))).of_isClosed_subset
    ((B w n).isClosed_of_isOpen (isOpen_B n)) fun x hx => ⟨(pw w n)⁻¹ * x, ?_, by simp [uniformiser_zpow_ne_zero]⟩
  have h := (mem_B_iff_mul (n := n) (x := (pw w n)⁻¹ * x) (valued_uniformiser_zpow (w := w) n)).1 (by rwa [mul_inv_cancel_left₀ (uniformiser_zpow_ne_zero n)])
  rw [sub_self, B_zero] at h
  exact h

theorem B_mem_nhds (n : ℤ) (x : (w.adicCompletion K)) : {y | y - x ∈ B w n} ∈ 𝓝 x :=
  ((isOpen_B n).preimage (continuous_sub_right x)).mem_nhds (by simp)

theorem exists_B_subset {U : Set (w.adicCompletion K)} (hU : U ∈ 𝓝 0) : ∃ n : ℤ, (B w n : Set (w.adicCompletion K)) ⊆ U := by
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨a, a0, ha⟩ := ArtinSoluble.Z.K.Ad.exists_small w hr
  have a0' : algebraMap K (w.adicCompletion K) (a : K) ≠ 0 := by simpa using a0
  obtain ⟨n, hn⟩ := exists_v a0'
  refine ⟨n, fun x hx => hrU (mem_ball_zero_iff.2 (lt_of_le_of_lt ?_ ha))⟩
  exact Valued.toNormedField.norm_le_iff.2 ((mem_B.1 hx).trans hn.ge)

theorem exists_mem_B (x : (w.adicCompletion K)) : ∃ n : ℤ, x ∈ B w n := by
  rcases eq_or_ne x 0 with rfl | h
  · exact ⟨0, zero_mem _⟩
  · obtain ⟨n, hn⟩ := exists_v h; exact ⟨n, hn.le⟩

def Inv (n : ℤ) (h : (w.adicCompletion K) → ℂ) : Prop := ∀ x, ∀ y ∈ B w n, h (x + y) = h x

theorem Inv.mono {m n : ℤ} {h : (w.adicCompletion K) → ℂ} (hh : Inv m h) (le : m ≤ n) : Inv n h := fun x y hy => hh x y (B_mono le hy)

def IsSchwartzWithLevels (h : (w.adicCompletion K) → ℂ) : Prop := (∃ n, Inv n h) ∧ ∃ L : ℤ, ∀ x, h x ≠ 0 → x ∈ B w L

theorem IsSchwartzWithLevels.isSchwartz_of_isSchwartzWithLevels {h : (w.adicCompletion K) → ℂ} (hh : IsSchwartzWithLevels h) : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h := by
  obtain ⟨⟨n, hn⟩, L, hL⟩ := hh
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, .intro (isCompact_B L) fun x hx => not_not.1 (mt (hL x) hx)⟩
  filter_upwards [B_mem_nhds n x] with y hy
  have := hn x _ hy
  rwa [add_sub_cancel] at this

theorem IsSchwartzWithLevels.isSchwartzWithLevels_of_schwartz {h : (w.adicCompletion K) → ℂ} (hh : ArtinAllFieldsProofs.Z.IsLocalSchwartz w h) : IsSchwartzWithLevels h := by
  obtain ⟨hc, hs⟩ := hh
  constructor
  · have e : ∀ᶠ y in 𝓝 (0 : (w.adicCompletion K)), ∀ x ∈ tsupport h, h (x + y) = h x :=
      hs.isCompact.eventually_forall_of_forall_eventually fun x _ => by
        have o : ∀ᶠ z in 𝓝 x, h z = h x := (IsLocallyConstant.iff_eventually_eq _).1 hc x
        have t1 : Tendsto (fun z : (w.adicCompletion K) × (w.adicCompletion K) => z.2 + z.1) (𝓝 (0, x)) (𝓝 x) :=
          (continuous_snd.add continuous_fst).tendsto' _ _ (by simp)
        filter_upwards [t1.eventually o, (continuous_snd.tendsto ((0 : (w.adicCompletion K)), x)).eventually o] with z a b
        exact a.trans b.symm
    obtain ⟨n, hn⟩ := exists_B_subset e
    refine ⟨n, fun x y hy => ?_⟩
    by_cases hx : x ∈ tsupport h
    · exact hn hy x hx
    · by_cases hxy : x + y ∈ tsupport h
      · simpa using (hn (neg_mem hy) (x + y) hxy).symm
      · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hxy]
  · obtain ⟨i, hi⟩ := hs.isCompact.elim_directed_cover (fun n : ℤ => (B w n : Set (w.adicCompletion K))) (fun n => isOpen_B n)
      (fun x _ => Set.mem_iUnion.2 (exists_mem_B x))
      fun a b => ⟨min a b, B_mono (min_le_left a b), B_mono (min_le_right a b)⟩
    exact ⟨i, fun x hx => hi (subset_tsupport h hx)⟩

theorem IsSchwartzWithLevels.add {f g : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) (hg : IsSchwartzWithLevels g) : IsSchwartzWithLevels (f + g) := by
  obtain ⟨⟨n, hn⟩, L, hL⟩ := hf
  obtain ⟨⟨m, hm⟩, M, hM⟩ := hg
  refine ⟨⟨max n m, fun x y hy => ?_⟩, min L M, fun x hx => ?_⟩
  · simp only [Pi.add_apply, (hn.mono (le_max_left _ _)) x y hy, (hm.mono (le_max_right _ _)) x y hy]
  · by_cases h : f x = 0
    · exact B_mono (min_le_right _ _) (hM x fun e => hx (by simp [h, e]))
    · exact B_mono (min_le_left _ _) (hL x h)

theorem IsSchwartzWithLevels.smul {f : (w.adicCompletion K) → ℂ} (a : ℂ) (hf : IsSchwartzWithLevels f) : IsSchwartzWithLevels (a • f) := by
  obtain ⟨⟨n, hn⟩, L, hL⟩ := hf
  exact ⟨⟨n, fun x y hy => by simp [hn x y hy]⟩, L, fun x hx => hL x fun e => hx (by simp [e])⟩

theorem IsSchwartzWithLevels.mul_inv_fun {f g : (w.adicCompletion K) → ℂ} (hf : IsSchwartzWithLevels f) {n : ℤ} (hg : Inv n g) : IsSchwartzWithLevels (fun x => f x * g x) := by
  obtain ⟨⟨m, hm⟩, L, hL⟩ := hf
  exact ⟨⟨max m n, fun x y hy => by simp only [(hm.mono (le_max_left _ _)) x y hy, (hg.mono (le_max_right _ _)) x y hy]⟩,
    L, fun x hx => hL x (left_ne_zero_of_mul hx)⟩

def e (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) (a : w.adicCompletion K) (n : ℤ) (x : w.adicCompletion K) : ℂ := if x - a ∈ B w n then 1 else 0

theorem inv_e (a : (w.adicCompletion K)) (n : ℤ) : Inv n (e w a n) := fun x y hy => by
  simp only [e, show x + y - a = (x - a) + y by abel, (B w n).add_mem_cancel_right hy]

theorem sc_e (a : (w.adicCompletion K)) (n : ℤ) : IsSchwartzWithLevels (e w a n) := by
  obtain ⟨L, hL⟩ := exists_mem_B a
  refine ⟨⟨n, inv_e a n⟩, min n L, fun x hx => ?_⟩
  have hx' : x - a ∈ B w n := by
    by_contra h
    exact hx (if_neg h)
  simpa using add_mem (B_mono (min_le_left n L) hx') (B_mono (min_le_right n L) hL)

end ArtinAllFieldsLemmas.TateLocalFunctionalEquation
