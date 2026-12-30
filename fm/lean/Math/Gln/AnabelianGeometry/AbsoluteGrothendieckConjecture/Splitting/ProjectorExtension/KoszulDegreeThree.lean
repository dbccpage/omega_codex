import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulLowDegrees

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open MvPowerSeries
noncomputable section
variable {K : Type} [CommRing K] [IsDomain K] {h : ℕ}

local notation "Λ" => MvPowerSeries (Fin h) K

def FreeCoeffsVanish (S : Finset (Fin h)) (f : Λ) : Prop := ∀ m : Fin h →₀ ℕ, (∀ i ∈ S, m i = 0) → coeff m f = 0

theorem freeCoeffsVanish_add {S : Finset (Fin h)} {f g : Λ} (hf : FreeCoeffsVanish S f) (hg : FreeCoeffsVanish S g) : FreeCoeffsVanish S (f + g) :=
  fun m hm => by simp [hf m hm, hg m hm]

theorem freeCoeffsVanish_sub {S : Finset (Fin h)} {f g : Λ} (hf : FreeCoeffsVanish S f) (hg : FreeCoeffsVanish S g) : FreeCoeffsVanish S (f - g) :=
  fun m hm => by simp [hf m hm, hg m hm]

theorem freeCoeffsVanish_mul_left {S : Finset (Fin h)} (g : Λ) {f : Λ} (hf : FreeCoeffsVanish S f) : FreeCoeffsVanish S (g * f) := by
  intro m hm
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun uv huv => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at huv
  rw [hf uv.2 (fun i hi => ?_), mul_zero]
  have e := congrArg (fun x => x i) huv
  simp only [Finsupp.add_apply] at e
  have := hm i hi
  omega

theorem freeCoeffsVanish_X {S : Finset (Fin h)} {a : Fin h} (ha : a ∈ S) : FreeCoeffsVanish S (X a : Λ) := by
  intro m hm
  rw [coeff_X, if_neg]
  rintro rfl
  simpa using hm a ha

theorem ZS_X_mul {S : Finset (Fin h)} {a : Fin h} (ha : a ∈ S) (f : Λ) : FreeCoeffsVanish S (X a * f) := by
  rw [mul_comm]; exact freeCoeffsVanish_mul_left f (freeCoeffsVanish_X ha)

theorem freeCoeffsVanish_of_X_mul {S : Finset (Fin h)} {c : Fin h} (hc : c ∉ S) (f : Λ) (hz : FreeCoeffsVanish S (X c * f)) :
    FreeCoeffsVanish S f := by
  intro m hm
  have := hz (m + Finsupp.single c 1) (fun i hi => by
    have hic : i ≠ c := fun e => hc (e ▸ hi)
    simp [hm i hi, Finsupp.single_apply, hic, Ne.symm hic])
  rwa [coeff_add_single_X_mul] at this

theorem freeCoeffsVanish_mono {S S' : Finset (Fin h)} (hS : S ⊆ S') {f : Λ} (hf : FreeCoeffsVanish S f) : FreeCoeffsVanish S' f :=
  fun m hm => hf m fun i hi => hm i (hS hi)

theorem exists_freeCoeffsVanish_sub_X_mul {S : Finset (Fin h)} {a : Fin h} {f : Λ} (hf : FreeCoeffsVanish (insert a S) f) :
    ∃ q : Λ, FreeCoeffsVanish S (f - X a * q) := by
  classical
  let g : Λ := fun m => if m a = 0 then coeff m f else 0
  have hg : ∀ m, coeff m g = if m a = 0 then coeff m f else 0 := fun m => rfl
  obtain ⟨q, e⟩ : X a ∣ f - g := by
    rw [X_dvd_iff]; intro m hm; simp [hg, hm]
  refine ⟨q, ?_⟩
  rw [← e, sub_sub_cancel]
  intro m hm
  rw [hg]
  split_ifs with h1
  · exact hf m (fun i hi => by
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact h1
      · exact hm i hi)
  · rfl

theorem eq_zero_of_freeCoeffsVanish_empty {f : Λ} (hf : FreeCoeffsVanish ∅ f) : f = 0 := by
  ext m; simpa using hf m (by simp)

theorem coeffs_vanish_of_freeCoeffsVanish_pair {a b : Fin h} {f : Λ} (hf : FreeCoeffsVanish {a, b} f) : ex_Z a b f :=
  fun m ha hb => hf m (fun i hi => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact ha
    · exact hb)

theorem ex_mem_span_X (f : Λ) (hf : constantCoeff f = 0) : f ∈ Ideal.span (Set.range (X : Fin h → Λ)) := by
  have key : ∀ S : Finset (Fin h), ∀ f : Λ, FreeCoeffsVanish S f → f ∈ Ideal.span (Set.range (X : Fin h → Λ)) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro f hf; rw [eq_zero_of_freeCoeffsVanish_empty hf]; exact Ideal.zero_mem _
    · intro a S _ ih f hf
      obtain ⟨q, hq⟩ := exists_freeCoeffsVanish_sub_X_mul hf
      have e : f = (f - X a * q) + X a * q := by ring
      rw [e]
      exact Ideal.add_mem _ (ih _ hq) (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨a, rfl⟩))
  apply key Finset.univ
  intro m hm
  have : m = 0 := Finsupp.ext fun i => hm i (Finset.mem_univ i)
  rw [this, coeff_zero_eq_constantCoeff]; exact hf

theorem exists_sum_mul_X_eq_X (k : Fin h) : ∃ g : Fin h → Λ, ∑ r, g r * X r = X k :=
  ⟨Pi.single k 1, by simp [Pi.single_apply]⟩

theorem koszul_exact_degree_three_variables {a b c d : Fin h} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b)
    (hdc : d ≠ c) (w : Fin h → Fin h → Fin h → Λ)
    (hw : ∀ i j k l, X i * w j k l - X j * w i k l + X k * w i j l - X l * w i j k = 0) :
    ∃ s : Fin h → Fin h → Λ, ∀ j k l, w j k l = X j * s k l - X k * s j l + X l * s j k := by
  have hza : ∀ j k l, X a * w j k l = X j * w a k l - X k * w a j l + X l * w a j k :=
    fun j k l => by linear_combination hw a j k l
  have hzb : ∀ j k l, X b * w j k l = X j * w b k l - X k * w b j l + X l * w b j k :=
    fun j k l => by linear_combination hw b j k l
  obtain ⟨y, hy⟩ := koszul_exact_degree_two (fun r => (X r : Λ)) hab hca hcb exists_sum_mul_X_eq_X
    (fun k l => X b * w a k l - X a * w b k l) (fun i j l => by
      linear_combination -(X b) * hza i j l + (X a) * hzb i j l)
  have hZ : ∀ k l, FreeCoeffsVanish {a, b} (X k * y l - X l * y k) := by
    intro k l
    rw [← hy k l]
    exact freeCoeffsVanish_sub (ZS_X_mul (by simp) _) (ZS_X_mul (by simp) _)
  have h1 : FreeCoeffsVanish (insert c {a, b}) (y c) := by
    apply freeCoeffsVanish_of_X_mul (c := d) (by simp [hda, hdb, hdc])
    have e1 := freeCoeffsVanish_mono (Finset.subset_insert c _) (hZ d c)
    have e2 : FreeCoeffsVanish (insert c {a, b}) (X c * y d) := ZS_X_mul (Finset.mem_insert_self _ _) _
    convert freeCoeffsVanish_add e1 e2 using 1
    ring
  obtain ⟨t, ht⟩ := exists_freeCoeffsVanish_sub_X_mul h1
  have h3 : ∀ l, FreeCoeffsVanish {a, b} (y l - X l * t) := by
    intro l
    apply freeCoeffsVanish_of_X_mul (c := c) (by simp [hca, hcb])
    convert freeCoeffsVanish_add (hZ c l) (freeCoeffsVanish_mul_left (X l) ht) using 1
    ring
  choose u v huv using fun l => ex_Z_of a b _ (coeffs_vanish_of_freeCoeffsVanish_pair (h3 l))
  have h4 : ∀ k l, X a ∣ w a k l - (X k * v l - X l * v k) := by
    intro k l
    apply ex_dvd_cancel hab
    refine ⟨w b k l + (X k * u l - X l * u k), ?_⟩
    linear_combination hy k l + (X k) * huv l - (X l) * huv k
  choose s hs using h4
  refine ⟨s, fun j k l => ?_⟩
  apply mul_left_cancel₀ (ex_X_ne (K := K) a)
  linear_combination hza j k l + (X j) * hs k l - (X k) * hs j l + (X l) * hs j k

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
