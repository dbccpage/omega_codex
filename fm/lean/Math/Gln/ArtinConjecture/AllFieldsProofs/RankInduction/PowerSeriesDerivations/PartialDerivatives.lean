import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ForMathlib.Compatibility.Lemmas
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PowerSeriesDerivation.SeriesPartialDeriv
open ArtinAllFields ArtinAllFields.EF ArtinSoluble ArtinSoluble.CA

variable {O τ : Type} [CommRing O]

section
open MvPowerSeries

theorem pderiv_fin {s : Finset τ} {f : MvPowerSeries τ O} (hf : ∀ d, coeff d f ≠ 0 → d.support ⊆ s) (b : τ) :
    (∀ d, coeff d (CompatibilityTheory.MvPowerSeries.pderiv O b f) ≠ 0 → d.support ⊆ s) ∧ (b ∉ s → CompatibilityTheory.MvPowerSeries.pderiv O b f = 0) := by
  classical
  refine ⟨fun d h => ?_, fun hb => ?_⟩
  · rw [coeff_pderiv] at h
    exact (Finsupp.support_mono le_self_add).trans (hf _ (left_ne_zero_of_mul h))
  · ext d
    rw [coeff_pderiv, map_zero]
    by_contra h
    exact hb (hf _ (left_ne_zero_of_mul h) (by simp))

theorem mem (b : τ) {f : MvPowerSeries τ O} (hf : f ∈ serAlg O τ) : CompatibilityTheory.MvPowerSeries.pderiv O b f ∈ serAlg O τ := by
  induction hf using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨s, hs⟩ := h
    exact Algebra.subset_adjoin ⟨s, (pderiv_fin hs b).1⟩
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem fin {f : MvPowerSeries τ O} (hf : f ∈ serAlg O τ) : ∃ s : Finset τ, ∀ b ∉ s, CompatibilityTheory.MvPowerSeries.pderiv O b f = 0 := by
  classical
  induction hf using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨s, hs⟩ := h
    exact ⟨s, fun b hb => (pderiv_fin hs b).2 hb⟩
  | algebraMap c => exact ⟨∅, fun b _ => Derivation.map_algebraMap _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun b hb => ?_⟩
    rw [Finset.mem_union, not_or] at hb
    rw [map_add, hs b hb.1, ht b hb.2, add_zero]
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun b hb => ?_⟩
    rw [Finset.mem_union, not_or] at hb
    rw [Derivation.leibniz, hs b hb.1, ht b hb.2, smul_zero, smul_zero, add_zero]
end

section
unseal ArtinAllFields.EF.Ser ArtinAllFields.EF.Ser.X

def pd (b : τ) : Derivation O (Ser O τ) (Ser O τ) where
  toFun r := ⟨CompatibilityTheory.MvPowerSeries.pderiv O b r.1, mem b r.2⟩
  map_add' x y := Subtype.ext (map_add (CompatibilityTheory.MvPowerSeries.pderiv O b) x.1 y.1)
  map_smul' c x := Subtype.ext (Derivation.map_smul (CompatibilityTheory.MvPowerSeries.pderiv O b) c x.1)
  map_one_eq_zero' := Subtype.ext (Derivation.map_one_eq_zero (CompatibilityTheory.MvPowerSeries.pderiv O b))
  leibniz' x y := Subtype.ext (Derivation.leibniz (CompatibilityTheory.MvPowerSeries.pderiv O b) x.1 y.1)

theorem partialDeriv_X_self (b : τ) : pd (O := O) b (Ser.X O b) = 1 := Subtype.ext (MvPowerSeries.pderiv_X_self (R := O))
theorem partialDeriv_X_of_ne {a b : τ} (h : a ≠ b) : pd (O := O) b (Ser.X O a) = 0 := Subtype.ext (MvPowerSeries.pderiv_X_of_ne h)
theorem exists_finset_partialDeriv_eq_zero (r : Ser O τ) : ∃ s : Finset τ, ∀ b ∉ s, pd b r = 0 := (fin r.2).imp fun _ h b hb => Subtype.ext (h b hb)
end

theorem partialDeriv_rename_eq_zero [IsCNL O] {κ : Type} (e : κ → τ) (φ : Ser O κ →ₐ[O] Ser O τ) (hφ : ∀ a, φ (Ser.X O a) = Ser.X O (e a))
    (b : τ) (hb : ∀ a, e a ≠ b) (r : Ser O κ) : pd b (φ r) = 0 := by
  have T : (pd (O := O) b).toLinearMap ∘ₗ φ.toLinearMap ∈ Tan φ ∅ :=
    ⟨fun x y => by simp [Derivation.leibniz, smul_eq_mul], by simp⟩
  have := Ser.tan_mem φ T (I := ⊥) (fun a => by simp [hφ, partialDeriv_X_of_ne (hb a)]) r
  simpa using this

theorem exists_der [IsCNL O] {M : Type} [AddCommGroup M] [Module (Ser O τ) M] [Module O M] [IsScalarTower O (Ser O τ) M] (m : τ → M) :
    ∃ d : Derivation O (Ser O τ) M, (∀ b, d (Ser.X O b) = m b) ∧
      ∀ {κ : Type} (e : κ → τ) (φ : Ser O κ →ₐ[O] Ser O τ), (∀ a, φ (Ser.X O a) = Ser.X O (e a)) → (∀ a, m (e a) = 0) →
        ∀ r, d (φ r) = 0 := by
  classical
  choose S hS using fun r : Ser O τ => exists_finset_partialDeriv_eq_zero (O := O) r
  have key (r : Ser O τ) (t : Finset τ) (h : S r ⊆ t) : ∑ᶠ b, pd b r • m b = ∑ b ∈ t, pd b r • m b :=
    finsum_eq_sum_of_support_subset _ fun b hb => by_contra fun hn =>
      Function.mem_support.1 hb (by rw [hS r b fun h' => hn (Finset.mem_coe.2 (h h')), zero_smul])
  refine ⟨Derivation.mk' ⟨⟨fun r => ∑ᶠ b, pd b r • m b, fun x y => ?_⟩, fun c x => ?_⟩ fun x y => ?_, fun b => ?_,
    fun e φ hφ hm r => ?_⟩
  · rw [key (x + y) (S x ∪ S y ∪ S (x + y)) (by intro z hz; simp [hz]), key x (S x ∪ S y ∪ S (x + y)) (by intro z hz; simp [hz]),
      key y (S x ∪ S y ∪ S (x + y)) (by intro z hz; simp [hz])]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  · simp only [RingHom.id_apply]
    rw [key (c • x) (S x ∪ S (c • x)) (by intro z hz; simp [hz]), key x (S x ∪ S (c • x)) (by intro z hz; simp [hz])]
    simp only [Derivation.map_smul, smul_assoc, Finset.smul_sum]
  · change ∑ᶠ b, pd b (x * y) • m b = x • ∑ᶠ b, pd b y • m b + y • ∑ᶠ b, pd b x • m b
    rw [key (x * y) (S x ∪ S y ∪ S (x * y)) (by intro z hz; simp [hz]), key x (S x ∪ S y ∪ S (x * y)) (by intro z hz; simp [hz]),
      key y (S x ∪ S y ∪ S (x * y)) (by intro z hz; simp [hz])]
    simp only [Derivation.leibniz, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  · change ∑ᶠ c, pd c (Ser.X O b) • m c = m b
    rw [key _ (insert b (S (Ser.X O b))) (Finset.subset_insert _ _),
      Finset.sum_eq_single b (fun c _ hc => by rw [partialDeriv_X_of_ne (Ne.symm hc), zero_smul])
        (fun h => absurd (Finset.mem_insert_self _ _) h), partialDeriv_X_self, one_smul]
  · change ∑ᶠ b, pd b (φ r) • m b = 0
    refine (finsum_congr fun b => ?_).trans finsum_zero
    by_cases h : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := h
      rw [hm a, smul_zero]
    · rw [partialDeriv_rename_eq_zero e φ hφ b (fun a h' => h ⟨a, h'⟩) r, zero_smul]

end ArtinAllFieldsProofs.PowerSeriesDerivation.SeriesPartialDeriv
