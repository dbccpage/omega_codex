import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.KroneckerQuadraticForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.A6Kern

section loc
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] {E : ℕ → Submodule ℂ (G → ℂ)} {L d : ℕ} {e : Fin d → G → ℂ} {j : Fin d → ℕ}

structure IsGradedOrthonormalBasis (μ : Measure G) (E : ℕ → Submodule ℂ (G → ℂ)) (L d : ℕ) (e : Fin d → G → ℂ) (j : Fin d → ℕ) : Prop where
  deg : ∀ a, j a ≤ L ∧ e a ∈ E (j a)
  orth : ∀ a b, ∫ x, e a x * conj (e b x) ∂μ = if a = b then 1 else 0
  span : ∀ k ≤ L, E k = Submodule.span ℂ (e '' {a | j a ≤ k})
  sq : ∀ k x, ∑ a ∈ Finset.univ.filter (j · = k), ‖e a x‖ ^ 2 = ((Finset.univ.filter (j · = k)).card : ℝ)
  cont : ∀ k, ∀ f ∈ E k, Continuous f

lemma IsGradedOrthonormalBasis.econt (h : IsGradedOrthonormalBasis μ E L d e j) (a : Fin d) : Continuous (e a) := h.cont _ _ (h.deg a).2

lemma IsGradedOrthonormalBasis.sum_weight_mul_norm_sq_basis (h : IsGradedOrthonormalBasis μ E L d e j) (f : ℕ → ℝ) (x : G) : ∑ a, f (j a) * ‖e a x‖ ^ 2 = ∑ a, f (j a) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := j) (t := Finset.univ.image j) (fun a _ => Finset.mem_image_of_mem j (Finset.mem_univ a)),
    ← Finset.sum_fiberwise_of_maps_to (g := j) (t := Finset.univ.image j) (fun a _ => Finset.mem_image_of_mem j (Finset.mem_univ a))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : ∑ a ∈ Finset.univ.filter (fun a => j a = k), f (j a) * ‖e a x‖ ^ 2 =
      ∑ a ∈ Finset.univ.filter (fun a => j a = k), f k * ‖e a x‖ ^ 2 :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  have e2 : ∑ a ∈ Finset.univ.filter (fun a => j a = k), f (j a) =
      ∑ a ∈ Finset.univ.filter (fun a => j a = k), f k :=
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  rw [e1, e2, ← Finset.mul_sum, h.sq k x, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma IsGradedOrthonormalBasis.nsq (h : IsGradedOrthonormalBasis μ E L d e j) (a : Fin d) (x : G) : ‖e a x‖ ^ 2 ≤ d := by
  have h1 := h.sq (j a) x
  have h2 : ‖e a x‖ ^ 2 ≤ ∑ b ∈ Finset.univ.filter (j · = j a), ‖e b x‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖e b x‖ ^ 2) (fun b _ => by positivity) (by simp)
  have h3 : ((Finset.univ.filter (j · = j a)).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin d)) (j · = j a)
    rw [Finset.card_univ, Fintype.card_fin] at this; exact_mod_cast this
  linarith

lemma IsGradedOrthonormalBasis.coef (h : IsGradedOrthonormalBasis μ E L d e j) (c : Fin d → ℂ) (b : Fin d) :
    ∫ x, (∑ a, c a • e a) x * conj (e b x) ∂μ = c b := by
  have : ∀ x, (∑ a, c a • e a) x * conj (e b x) = ∑ a, c a * (e a x * conj (e b x)) := by
    intro x; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
  simp_rw [this]
  rw [integral_finsetSum _ (fun a _ => integrable_of_continuous_compact₃ (show Continuous fun x => c a * (e a x * conj (e b x)) from
    continuous_const.mul ((h.econt a).mul (Complex.continuous_conj.comp (h.econt b)))))]
  simp_rw [integral_const_mul, h.orth]
  simp

lemma IsGradedOrthonormalBasis.cont_sum (h : IsGradedOrthonormalBasis μ E L d e j) (c : Fin d → ℂ) : Continuous (∑ a, c a • e a) := by
  have : (∑ a, c a • e a) = fun x => ∑ a, c a * e a x := by ext x; simp [Finset.sum_apply]
  rw [this]; exact continuous_finsetSum _ fun a _ => continuous_const.mul (h.econt a)

lemma IsGradedOrthonormalBasis.expand (h : IsGradedOrthonormalBasis μ E L d e j) {k : ℕ} (hk : k ≤ L) {φ : G → ℂ} (hφ : φ ∈ E k) :
    φ = ∑ a, (∫ y, φ y * conj (e a y) ∂μ) • e a ∧ ∀ a, k < j a → ∫ y, φ y * conj (e a y) ∂μ = 0 := by
  rw [h.span k hk] at hφ
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    simp_rw [h.orth]
    refine ⟨by simp [Finset.sum_ite_eq], fun a ha => ?_⟩
    have : b ≠ a := by rintro rfl; simp at hb; omega
    simp [this]
  | zero => simp
  | add x y hx hy ihx ihy =>
    have hxc : Continuous x := by rw [ihx.1]; exact h.cont_sum _
    have hyc : Continuous y := by rw [ihy.1]; exact h.cont_sum _
    have hi : ∀ a, ∫ t, (x + y) t * conj (e a t) ∂μ = ∫ t, x t * conj (e a t) ∂μ + ∫ t, y t * conj (e a t) ∂μ := by
      intro a; simp only [Pi.add_apply, add_mul]
      exact integral_add (integrable_of_continuous_compact₃ (hxc.mul (Complex.continuous_conj.comp (h.econt a)))) (integrable_of_continuous_compact₃ (hyc.mul (Complex.continuous_conj.comp (h.econt a))))
    simp_rw [hi, add_smul, Finset.sum_add_distrib, ← ihx.1, ← ihy.1]
    exact ⟨trivial, fun a ha => by rw [ihx.2 a ha, ihy.2 a ha, add_zero]⟩
  | smul r x hx ihx =>
    have hi : ∀ a, ∫ t, (r • x) t * conj (e a t) ∂μ = r * ∫ t, x t * conj (e a t) ∂μ := by
      intro a; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; exact integral_const_mul _ _
    simp_rw [hi, mul_smul, ← Finset.smul_sum, ← ihx.1]
    exact ⟨trivial, fun a ha => by rw [ihx.2 a ha, mul_zero]⟩

end loc

section loc2
variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  {μ : Measure G} [IsProbabilityMeasure μ] {E : ℕ → Submodule ℂ (G → ℂ)} {L d : ℕ} {e : Fin d → G → ℂ} {j : Fin d → ℕ}

lemma IsGradedOrthonormalBasis.card_eq (h : IsGradedOrthonormalBasis μ E L d e j) {k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter (j · ≤ k)).card = Module.finrank ℂ (E k) := by
  rw [h.span k hk, Set.image_eq_range, finrank_span_eq_card]
  · rw [Fintype.card_subtype]; rfl
  · rw [linearIndependent_iff']
    intro s g hg i hi
    have hx := congrArg (fun φ => ∫ x, φ x * conj (e i x) ∂μ) hg
    simp only [Pi.zero_apply, zero_mul, integral_zero] at hx
    have : ∀ x, (∑ i' ∈ s, g i' • e i') x * conj (e i x) = ∑ i' ∈ s, g i' * (e i' x * conj (e i x)) := by
      intro x; simp [Finset.sum_apply, Finset.sum_mul, mul_assoc]
    simp_rw [this] at hx
    rw [integral_finsetSum _ (fun a _ => integrable_of_continuous_compact₃ (show Continuous fun x => g a * (e a x * conj (e i x)) from
      continuous_const.mul ((h.econt a).mul (Complex.continuous_conj.comp (h.econt i)))))] at hx
    simp_rw [integral_const_mul, h.orth] at hx
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Subtype.coe_ne_coe.mpr hb]) (fun hn => absurd hi hn)] at hx
    simpa using hx

lemma IsGradedOrthonormalBasis.card_fib (h : IsGradedOrthonormalBasis μ E L d e j) {k : ℕ} (hk : k ≤ L) :
    ((Finset.univ.filter (j · = k)).card : ℤ) =
      Module.finrank ℂ (E k) - (if k = 0 then 0 else (Module.finrank ℂ (E (k - 1)) : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [← h.card_eq hk]; simp
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hu : Finset.univ.filter (j · ≤ m + 1) = Finset.univ.filter (j · = m + 1) ∪ Finset.univ.filter (j · ≤ m) := by
      ext a; simp; omega
    have hd : Disjoint (Finset.univ.filter (j · = m + 1)) (Finset.univ.filter (j · ≤ m)) := by
      rw [Finset.disjoint_filter]; intro a _ h1; omega
    have := Finset.card_union_of_disjoint hd
    rw [← hu, h.card_eq hk, h.card_eq (by omega : m ≤ L)] at this
    simp; omega

lemma IsGradedOrthonormalBasis.fib_eq (h : IsGradedOrthonormalBasis μ E L d e j) {L' d' : ℕ} {e' : Fin d' → G → ℂ} {j' : Fin d' → ℕ} (h' : IsGradedOrthonormalBasis μ E L' d' e' j')
    {k : ℕ} (hk : k ≤ L) (hk' : k ≤ L') :
    (Finset.univ.filter (j · = k)).card = (Finset.univ.filter (j' · = k)).card := by
  have := (h.card_fib hk).trans (h'.card_fib hk').symm
  exact_mod_cast this

lemma IsGradedOrthonormalBasis.fib_le (h : IsGradedOrthonormalBasis μ E L d e j) {k : ℕ} (hk : k ≤ L) :
    (Finset.univ.filter (j · = k)).card ≤ Module.finrank ℂ (E k) := by
  rw [← h.card_eq hk]; exact Finset.card_le_card fun a => by simp; omega

lemma IsGradedOrthonormalBasis.exists0 (h : IsGradedOrthonormalBasis μ E L d e j) (h1 : E 0 = Submodule.span ℂ {1}) (x₀ : G) : ∃ a, j a = 0 := by
  by_contra hc; push Not at hc
  have hs : {a | j a ≤ 0} = (∅ : Set (Fin d)) := by ext a; simp [hc a]
  have := h.span 0 (Nat.zero_le _)
  rw [hs, Set.image_empty, Submodule.span_empty, h1] at this
  have h2 : (1 : G → ℂ) ∈ (⊥ : Submodule ℂ (G → ℂ)) := this ▸ Submodule.subset_span rfl
  have := congrFun ((Submodule.mem_bot ℂ).mp h2) x₀
  simp at this

end loc2

end ArtinGaloisProofs.A6Kern
