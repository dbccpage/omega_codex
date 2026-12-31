import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CauchySchwarzBound.LocalFactorization
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.hCS
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

theorem prod_span {ι : Type} [Fintype ι] {G : ι → Type} {I : ι → Type} (e : ∀ v, I v → G v → ℂ)
    (S : ∀ v, Set (I v)) (φ : ∀ v, G v → ℂ) (hφ : ∀ v, φ v ∈ Submodule.span ℂ (e v '' S v)) :
    (fun y : (∀ v, G v) => ∏ v, φ v (y v)) ∈ Submodule.span ℂ (E e '' {k | ∀ v, k v ∈ S v}) := by
  choose c hc hce using fun v => (Finsupp.mem_span_image_iff_linearCombination ℂ).mp (hφ v)
  have e1 : (fun y : (∀ v, G v) => ∏ v, φ v (y v)) =
      ∑ k ∈ Fintype.piFinset (fun v => (c v).support), (∏ v, c v (k v)) • E e k := by
    funext y
    simp only [← hce, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [E, Finset.prod_mul_distrib]
  rw [e1]
  refine Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, fun v => ?_, rfl⟩)
  exact hc v (Fintype.mem_piFinset.mp hk v)

variable {B : Base} (W : TowerWithFamilies B)

theorem mono_split (i : W.Fam) (Vs : Finset B.V) (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∈ Vs) (g : W.K) :
    mono (fun p => W.x i p g) μ = ∏ v : Vs, localMonomial₂ W i v.1 (μ.filter fun p => pl p = v.1) (g v.1) := by
  rw [Finset.prod_coe_sort Vs (fun v => localMonomial₂ W i v (μ.filter fun p => pl p = v) (g v))]
  unfold mono localMonomial₂
  simp only [Finsupp.prod, Finsupp.support_filter, Finsupp.filter_apply]
  rw [← Finset.prod_fiberwise_of_maps_to hμ]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p hp => ?_
  have hpv := (Finset.mem_filter.mp hp).2
  simp only [x_gpt_eq_of_pl_eq W i v p hpv g]
  rw [Finsupp.filter_apply_pos (fun p => pl p = v) μ hpv]

theorem len_split (Vs : Finset B.V) (μ : B.P →₀ ℕ) (hμ : ∀ p ∈ μ.support, pl p ∈ Vs) :
    len μ = ∏ v : Vs, len (μ.filter fun p => pl p = v.1) := by
  rw [Finset.prod_coe_sort Vs (fun v => len (μ.filter fun p => pl p = v))]
  unfold len
  simp only [Finsupp.prod, Finsupp.support_filter, Finsupp.filter_apply]
  rw [← Finset.prod_fiberwise_of_maps_to hμ]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun p hp => ?_
  rw [if_pos (Finset.mem_filter.mp hp).2]

theorem nm_le_len_of_mem_support (hq : ∀ v, 2 ≤ B.q v) {μ : B.P →₀ ℕ} {p : B.P} (hp : p ∈ μ.support) : nm p ≤ len μ := by
  have h1 : ∀ p, 1 ≤ nm p := fun p => Nat.one_le_pow _ _ (by have := hq (pl p); omega)
  unfold len Finsupp.prod
  exact (Nat.le_self_pow (Finsupp.mem_support_iff.mp hp) _).trans
    (Finset.single_le_prod' (f := fun p => nm p ^ μ p) (fun x _ => Nat.one_le_pow _ _ (h1 x)) hp)

theorem residueCard_le_primeNorm (p : B.P) : B.q (pl p) ≤ nm p := by
  unfold nm deg
  rcases Nat.eq_zero_or_pos (B.q (pl p)) with h | h
  · rw [h]; exact Nat.zero_le _
  · exact Nat.le_self_pow (p.1.2.2).ne_zero _


theorem exists_mem_span_of_bounded_length (hq : ∀ v, 2 ≤ B.q v) {I : W.Fam → B.V → Type} (e : ∀ i v, I i v → grp W.n (B.split v) → ℂ)
    (s : ∀ i v, I i v → ℕ)
    (hsp : ∀ i v (μ : B.P →₀ ℕ), (∀ p ∈ μ.support, pl p = v) →
      localMonomial₂ W i v μ ∈ Submodule.span ℂ (e i v '' {k | ((B.q v ^ s i v k : ℕ) : ℝ) ≤ len μ}))
    (i : W.Fam) (l : ℝ) (Vs : Finset B.V) (hVs : ∀ v, (B.q v : ℝ) ≤ l → v ∈ Vs) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    ∃ F ∈ Submodule.span ℂ (E (fun v : Vs => e i v.1) '' {k | ∏ v : Vs, (B.q v.1 : ℝ) ^ s i v.1 (k v) ≤ l}),
      f = fun g => F (fun v => g v.1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, _, hl, rfl⟩ := hx
    have hμ : ∀ p ∈ μ.support, pl p ∈ Vs := by
      intro p hp
      apply hVs
      have h1 : B.q (pl p) ≤ len μ := (residueCard_le_primeNorm p).trans (nm_le_len_of_mem_support hq hp)
      exact le_trans (by exact_mod_cast h1) hl
    refine ⟨fun y => ∏ v : Vs, localMonomial₂ W i v.1 (μ.filter fun p => pl p = v.1) (y v), ?_, ?_⟩
    · have h := prod_span (fun v : Vs => e i v.1)
        (fun v => {k | ((B.q v.1 ^ s i v.1 k : ℕ) : ℝ) ≤ len (μ.filter fun p => pl p = v.1)})
        (fun v => localMonomial₂ W i v.1 (μ.filter fun p => pl p = v.1))
        (fun v => hsp i v.1 _ (fun p hp => by
          rw [Finsupp.support_filter, Finset.mem_filter] at hp; exact hp.2))
      refine Submodule.span_mono (Set.image_mono fun k hk => ?_) h
      simp only [Set.mem_setOf_eq] at hk ⊢
      refine le_trans ?_ hl
      rw [len_split Vs μ hμ]
      push_cast
      refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
      have := hk v; push_cast at this; exact this
    · funext g; exact mono_split W i Vs μ hμ g
  | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨F₁, h₁, rfl⟩ := hx
    obtain ⟨F₂, h₂, rfl⟩ := hy
    exact ⟨F₁ + F₂, Submodule.add_mem _ h₁ h₂, rfl⟩
  | smul a x _ hx =>
    obtain ⟨F, h, rfl⟩ := hx
    exact ⟨a • F, Submodule.smul_mem _ a h, rfl⟩
end ArtinGaloisProofs.hCS
