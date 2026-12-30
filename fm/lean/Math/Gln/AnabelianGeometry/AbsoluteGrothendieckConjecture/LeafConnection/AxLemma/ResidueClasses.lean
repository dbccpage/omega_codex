import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.AxLemma.Basic

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm MvPowerSeries
noncomputable section
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {g m : ℕ} {G : GaussField₂ p g} (B : LatticeWithFormBasis G m)

def axs {h : ℕ} (k : ℕ) (a : Fin h → ℤ_[p]) : Fin h → ℤ_[p] :=
  (QuotientAddGroup.mk a : (Fin h → ℤ_[p]) ⧸ axA p h k).out

theorem ax_s_eq {h k : ℕ} {a b : Fin h → ℤ_[p]} : axs k a = axs k b ↔ a - b ∈ pA p h k := by
  rw [axs, axs, Quotient.out_injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
  rfl

theorem ax_s_s {h k : ℕ} (a : Fin h → ℤ_[p]) : axs k (axs k a) = axs k a := by
  rw [axs, axs, QuotientAddGroup.out_eq']

theorem ax_s_sub {h k : ℕ} (a : Fin h → ℤ_[p]) : a - axs k a ∈ pA p h k := ax_s_eq.1 (ax_s_s a).symm

theorem ax_fiber {ι : Type} (k : ℕ) (I : Finset ι) (a : ι → Fin B.h → ℤ_[p]) (f : ι → PS m G.CC)
    (T : Finset (Fin B.h → ℤ_[p])) (hT : ∀ i ∈ I, axs k (a i) ∈ T) :
    ∑ i ∈ I, br B.β (a i) * f i = ∑ c ∈ T, br B.β c * ∑ i ∈ I with axs k (a i) = c, br B.β (a i - c) * f i := by
  rw [← Finset.sum_fiberwise_of_maps_to hT]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← leafCharacter_add, add_sub_cancel]

theorem ax_fiber_mem {ι : Type} {F : Set G.CC} {k : ℕ} (I : Finset ι) (a : ι → Fin B.h → ℤ_[p])
    {f : ι → PS m G.CC} (hf : ∀ i ∈ I, f i ∈ GroupRingImage₂ B.β F (pA p B.h k)) (c : Fin B.h → ℤ_[p]) :
    ∑ i ∈ I with axs k (a i) = c, br B.β (a i - c) * f i ∈ GroupRingImage₂ B.β F (pA p B.h k) := by
  refine sum_mem fun i hi => ?_
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hi
  exact mul_mem (leafCharacter_mem_groupRing B (ax_s_sub _)) (hf i h1)

theorem ax_split {F : Set G.CC} (k : ℕ) {u : PS m G.CC} (hu : u ∈ GroupRingImage₂ B.β F Set.univ) :
    ∃ (T : Finset (Fin B.h → ℤ_[p])) (U : (Fin B.h → ℤ_[p]) → PS m G.CC),
      (∀ a ∈ T, axs k a = a) ∧ (∀ a, U a ∈ GroupRingImage₂ B.β F (pA p B.h k)) ∧ u = ∑ a ∈ T, br B.β a * U a := by
  have h1 : (1 : PS m G.CC) ∈ Submodule.span (GroupRingImage₂ B.β F (pA p B.h k)) (Set.range (br B.β)) :=
    Submodule.subset_span ⟨0, leafCharacter_zero B⟩
  have h : u ∈ Submodule.span (GroupRingImage₂ B.β F (pA p B.h k)) (Set.range (br B.β)) := by
    induction hu using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩
      · simpa [Subring.smul_def] using
          Submodule.smul_mem _ (⟨C c, ax_C_mem B hc⟩ : GroupRingImage₂ B.β F (pA p B.h k)) h1
      · exact Submodule.subset_span ⟨a, rfl⟩
    | zero => exact zero_mem _
    | one => exact h1
    | add x y _ _ ihx ihy => exact add_mem ihx ihy
    | neg x _ ihx => exact neg_mem ihx
    | mul x y _ _ ihx ihy =>
      have := Submodule.mul_mem_mul ihx ihy
      rw [Submodule.span_mul_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨a + b, leafCharacter_add B a b⟩
  obtain ⟨w, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  refine ⟨w.support.image (axs k), fun c => ∑ i ∈ w.support with axs k i = c, br B.β (i - c) * w i, ?_,
    fun c => ax_fiber_mem B w.support (fun i => i) (fun i _ => (w i).2) c, ?_⟩
  · intro a ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    exact ax_s_s b
  · rw [← ax_fiber B k w.support (fun i => i) (fun i => (w i : PS m G.CC)) _
      fun i hi => Finset.mem_image_of_mem _ hi]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem ax_den {F : Set G.CC} (k : ℕ) {v : PS m G.CC} (hv : v ∈ GroupRingImage₂ B.β F Set.univ) (hv0 : v ≠ 0) :
    ∃ w ∈ GroupRingImage₂ B.β F Set.univ, v * w ≠ 0 ∧ v * w ∈ GroupRingImage₂ B.β F (pA p B.h k) := by
  have hi : IsIntegral (GroupRingImage₂ B.β F (pA p B.h k)) v := by
    clear hv0
    induction hv using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨a, -, rfl⟩
      · exact isIntegral_algebraMap (x := (⟨C c, ax_C_mem B hc⟩ : GroupRingImage₂ B.β F (pA p B.h k)))
      · refine IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos k) ?_
        rw [← leafCharacter_nsmul]
        exact isIntegral_algebraMap (x := (⟨_, leafCharacter_mem_groupRing B (mem_primePowerMultiples_iff.2 ⟨a, by rw [Nat.cast_pow]⟩)⟩ :
          GroupRingImage₂ B.β F (pA p B.h k)))
    | zero => exact isIntegral_zero
    | one => exact isIntegral_one
    | add x y _ _ ihx ihy => exact ihx.add ihy
    | neg x _ ihx => exact ihx.neg
    | mul x y _ _ ihx ihy => exact ihx.mul ihy
  obtain ⟨t, ht, s, hs, e⟩ := hi.isAlgebraic.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hv0)
  refine ⟨t, ?_, fun h => hs (Subtype.ext (e.symm.trans h)), e ▸ s.2⟩
  clear e
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hv
  | algebraMap c => exact groupRing_mono B subset_rfl (Set.subset_univ _) c.2
  | add x y _ _ ihx ihy => exact add_mem ihx ihy
  | mul x y _ _ ihx ihy => exact mul_mem ihx ihy

def componentNormBound (F : Set G.CC) (k : ℕ) (ν : PS m G.CC → ℝ) (CF : ℝ) : Prop :=
  ∀ (T : Finset (Fin B.h → ℤ_[p])) (u : (Fin B.h → ℤ_[p]) → PS m G.CC),
    (∀ a ∈ T, u a ∈ GroupRingImage₂ B.β F (pA p B.h k)) → (∀ a ∈ T, ∀ a' ∈ T, a - a' ∈ pA p B.h k → a = a') →
    ∀ a ∈ T, ν (u a) ≤ CF * ν (∑ a' ∈ T, br B.β a' * u a')

theorem ax_comp {F : Set G.CC} {k : ℕ} {ν : PS m G.CC → ℝ} {CF : ℝ} (hD : componentNormBound B F k ν CF) {ι : Type}
    (I : Finset ι) (a : ι → Fin B.h → ℤ_[p]) {f : ι → PS m G.CC} (hf : ∀ i ∈ I, f i ∈ GroupRingImage₂ B.β F (pA p B.h k))
    {b : Fin B.h → ℤ_[p]} (hb : axs k b = b) :
    ν (∑ i ∈ I with axs k (a i) = b, br B.β (a i - b) * f i) ≤ CF * ν (∑ i ∈ I, br B.β (a i) * f i) := by
  have hs : ∀ c ∈ insert b (I.image fun i => axs k (a i)), axs k c = c := fun c hc => by
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hb
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
      exact ax_s_s _
  rw [ax_fiber B k I a f (insert b (I.image fun i => axs k (a i)))
    fun i hi => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi)]
  exact hD _ (fun c => ∑ i ∈ I with axs k (a i) = c, br B.β (a i - c) * f i)
    (fun c _ => ax_fiber_mem B I a hf c)
    (fun c hc c' hc' h => (hs c hc).symm.trans ((ax_s_eq.2 h).trans (hs c' hc'))) b (Finset.mem_insert_self _ _)

theorem ax_comp_move (Y : Gal G B.H0) {H : Subgroup Y.Γ} {k : ℕ} {ν : PS m G.CC → ℝ} {CF : ℝ}
    (hD : componentNormBound B (Y.RestrictionKernelFixedSet H) k ν CF) {T : Finset (Fin B.h → ℤ_[p])} {U : (Fin B.h → ℤ_[p]) → PS m G.CC}
    (hT : ∀ a ∈ T, axs k a = a) (hU : ∀ a, U a ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)) {v : PS m G.CC}
    (hv : v ∈ GroupRingImage₂ B.β (Y.RestrictionKernelFixedSet H) (pA p B.h k)) {σ : Y.Γ} (hσ : σ ∈ H) {b : Fin B.h → ℤ_[p]} (hb : b ∈ T)
    (hσb : B.ac Y σ b - b ∈ pA p B.h k) :
    ν (axT B Y σ (U b) * br B.β (B.ac Y σ b - b) * v - U b * axT B Y σ v) ≤
      CF * ν (axT B Y σ (∑ a ∈ T, br B.β a * U a) * v - (∑ a ∈ T, br B.β a * U a) * axT B Y σ v) := by
  have h := ax_comp B hD (T.disjSum T) (Sum.elim (B.ac Y σ) fun a => a)
    (f := Sum.elim (fun a => axT B Y σ (U a) * v) fun a => -(U a * axT B Y σ v))
    (by
      rintro (a | a) -
      · exact mul_mem (ax_T_mem B Y hσ (hU a)) hv
      · exact neg_mem (mul_mem (hU a) (ax_T_mem B Y hσ hv))) (hT b hb)
  rw [Finset.sum_filter, Finset.sum_disjSum, Finset.sum_disjSum,
    Finset.sum_eq_single_of_mem b hb, Finset.sum_eq_single_of_mem b hb] at h
  · have h1 : axs k (B.ac Y σ b) = b := (ax_s_eq.2 hσb).trans (hT b hb)
    simp only [Sum.elim_inl, Sum.elim_inr, h1, hT b hb, if_true, sub_self, leafCharacter_zero] at h
    convert h using 2
    · ring
    · congr 1
      rw [map_sum, Finset.sum_mul, Finset.sum_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
      · rw [map_mul, galois_leafCharacter, mul_assoc]
      · ring
  · intro a ha hab
    exact if_neg fun h => hab ((hT a ha).symm.trans h)
  · intro a ha hab
    refine if_neg fun h => hab ?_
    have h1 : B.ac Y σ a - b ∈ pA p B.h k := ax_s_eq.1 (h.trans (hT b hb).symm)
    have h2 : B.ac Y σ (a - b) ∈ pA p B.h k := by
      rw [ax_ac_sub, ← sub_sub_sub_cancel_right _ _ b]
      exact (axA p B.h k).sub_mem h1 hσb
    exact (hT a ha).symm.trans ((ax_s_eq.2 ((act_mem_primePowerMultiples_iff B Y σ).1 h2)).trans (hT b hb))

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.AxLemma₃
