import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.TowerRestriction

noncomputable section

namespace PadicSections
namespace G

open B

section Int

variable {K M : Type} [Field K] [Field M] [Algebra K M]

theorem mem_valuationSubring_of_isIntegral_base₂ (W : ValuationSubring M) (hK : ∀ c : K, algebraMap K M c ∈ W) (x : M)
    (hx : IsIntegral K x) : x ∈ W := by
  rw [← W.valuation_le_one_iff]
  obtain ⟨f, hm, hf⟩ := hx
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by simpa [Polynomial.Monic, Polynomial.leadingCoeff_C] using hm
    subst hc
    simp at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
    one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun W.valuation at hf
  simp only [Valuation.map_neg, map_pow] at hf
  contrapose! hf
  refine ne_of_lt (W.valuation.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' (zero_lt_one)).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt ((W.valuation_le_one_iff _).2 (hK _)) <| pow_lt_pow_right₀ hf hi

theorem valuationSubring_comap_ne_top_of_isAlgebraic₃ [Algebra.IsAlgebraic K M] (W : ValuationSubring M) (hW : W ≠ ⊤) :
    W.comap (algebraMap K M) ≠ ⊤ := by
  intro h
  apply hW
  refine eq_top_iff.2 fun x _ => mem_valuationSubring_of_isIntegral_base₂ W (fun c => ?_) x
    (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral
  have : c ∈ W.comap (algebraMap K M) := by rw [h]; trivial
  exact this

end Int

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem isAlgebraic_twT (hA : Algebra.IsAlgebraic L A) (S : Set (HPlace k L)) :
    Algebra.IsAlgebraic L (twT k L A l S) :=
  ⟨fun x => IntermediateField.isAlgebraic_iff.2 (hA.isAlgebraic _)⟩

theorem valuationSubring_comap_eq_top_of_comp {T T₁ : Type} [Field T] [Field T₁] (V : ValuationSubring T₁)
    (i : T →+* T₁) (a : L →+* T) (a₁ : L →+* T₁) (hi : i.comp a = a₁) (h : V.comap i = ⊤) :
    V.comap a₁ = ⊤ := by
  rw [← hi, ← ValuationSubring.comap_comap, h]
  exact eq_top_iff.2 fun _ _ => trivial

theorem twT_inclusion_comp {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁) :
    (IntermediateField.inclusion (twT_mono₄ (A := A) (l := l) h)).toRingHom.comp
      (algebraMap L (twT k L A l S)) = algebraMap L (twT k L A l S₁) :=
  RingHom.ext fun r => (IntermediateField.inclusion (twT_mono₄ h)).commutes r

def towerPlaceBelow (hA : Algebra.IsAlgebraic L A) {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁)
    (W : towerPlace k L A l S₁) : towerPlace k L A l S :=
  ⟨W.1.comap (IntermediateField.inclusion (twT_mono₄ h)).toRingHom, by
    intro e
    have := isAlgebraic_twT (k := k) (l := l) hA S₁
    exact valuationSubring_comap_ne_top_of_isAlgebraic₃ (K := L) W.1 W.2.1
      (valuationSubring_comap_eq_top_of_comp W.1 _ _ _ (twT_inclusion_comp h) e), fun c => by
    rw [ValuationSubring.mem_comap]
    have e : (IntermediateField.inclusion (twT_mono₄ (A := A) (l := l) h)).toRingHom
        (algebraMap L (twT k L A l S) (algebraMap k L c)) =
        algebraMap L (twT k L A l S₁) (algebraMap k L c) :=
      (IntermediateField.inclusion (twT_mono₄ h)).commutes _
    rw [e]
    exact W.2.2 c⟩

theorem towerPlaceBelow_mem (hA : Algebra.IsAlgebraic L A) {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁)
    (W : towerPlace k L A l S₁) (y : A) (hy : y ∈ twT k L A l S) (hy₁ : y ∈ twT k L A l S₁) :
    (⟨y, hy⟩ : twT k L A l S) ∈ (towerPlaceBelow hA h W).1 ↔ (⟨y, hy₁⟩ : twT k L A l S₁) ∈ W.1 := by
  show _ ∈ W.1.comap (IntermediateField.inclusion (twT_mono₄ h)).toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  have e : (IntermediateField.inclusion (twT_mono₄ (A := A) (l := l) h)).toRingHom ⟨y, hy⟩ =
      ⟨y, hy₁⟩ := Subtype.ext (IntermediateField.coe_inclusion _ _)
  rw [e]

theorem towerPlaceBelow_below (hA : Algebra.IsAlgebraic L A) {S S₁ : Set (HPlace k L)} (h : S ⊆ S₁)
    (W : towerPlace k L A l S₁) :
    (towerPlaceBelow hA h W).1.comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S₁)) := by
  show (W.1.comap _).comap _ = _
  rw [ValuationSubring.comap_comap, twT_inclusion_comp h]

theorem mem_twStab_of_agree {S S₁ : Set (HPlace k L)} (hT : twT k L A l S ≤ twT k L A l S₁)
    (W : towerPlace k L A l S) (W₁ : towerPlace k L A l S₁) (σ : towerGaloisGroup₂ k L A l S) (σ₁ : towerGaloisGroup₂ k L A l S₁)
    (hW : ∀ (y : A) (h : y ∈ twT k L A l S) (h₁ : y ∈ twT k L A l S₁),
      ((⟨y, h⟩ : twT k L A l S) ∈ W.1 ↔ (⟨y, h₁⟩ : twT k L A l S₁) ∈ W₁.1))
    (hσ : ∀ (y : A) (h : y ∈ twT k L A l S) (h₁ : y ∈ twT k L A l S₁),
      ((σ ⟨y, h⟩ : twT k L A l S) : A) = σ₁ ⟨y, h₁⟩)
    (h1 : σ₁ ∈ twStab W₁) : σ ∈ twStab W := by
  intro a
  have ha : (a : A) ∈ twT k L A l S₁ := hT a.2
  have hb : ((σ a : twT k L A l S) : A) ∈ twT k L A l S₁ := hT (σ a).2
  have e : σ₁ ⟨a, ha⟩ = ⟨(σ a : A), hb⟩ := Subtype.ext (hσ a a.2 ha).symm
  have h2 := h1 ⟨a, ha⟩
  rw [e] at h2
  have k1 := hW (σ a : A) (σ a).2 hb
  have k2 := hW (a : A) a.2 ha
  rw [Subtype.coe_eta] at k1 k2
  exact k1.trans (h2.trans k2.symm)

section Union

variable {L A : Type} [Field L] [Field A] [Algebra L A] (T : ℕ → IntermediateField L A)
  (Ti : IntermediateField L A) (U : ∀ n, ValuationSubring (T n))

def valuationChainUnionSet : Set Ti := {a | ∃ n, ∃ h : (a : A) ∈ T n, (⟨a, h⟩ : T n) ∈ U n}

variable {T Ti U}

theorem U_iff (hmono : ∀ m n, m ≤ n → T m ≤ T n)
    (hU : ∀ m n, m ≤ n → ∀ (y : A) (hm : y ∈ T m) (hn : y ∈ T n),
      ((⟨y, hm⟩ : T m) ∈ U m ↔ (⟨y, hn⟩ : T n) ∈ U n))
    (i j : ℕ) (y : A) (hi : y ∈ T i) (hj : y ∈ T j) :
    (⟨y, hi⟩ : T i) ∈ U i ↔ (⟨y, hj⟩ : T j) ∈ U j := by
  have hm : y ∈ T (max i j) := hmono i _ (le_max_left _ _) hi
  exact (hU i _ (le_max_left _ _) y hi hm).trans (hU j _ (le_max_right _ _) y hj hm).symm

theorem valuationChainUnionSet_iff (hmono : ∀ m n, m ≤ n → T m ≤ T n)
    (hU : ∀ m n, m ≤ n → ∀ (y : A) (hm : y ∈ T m) (hn : y ∈ T n),
      ((⟨y, hm⟩ : T m) ∈ U m ↔ (⟨y, hn⟩ : T n) ∈ U n))
    (a : Ti) (n : ℕ) (h : (a : A) ∈ T n) :
    a ∈ valuationChainUnionSet T Ti U ↔ (⟨a, h⟩ : T n) ∈ U n :=
  ⟨fun ⟨m, hm, hmu⟩ => (U_iff hmono hU m n a hm h).1 hmu, fun hu => ⟨n, h, hu⟩⟩

variable (T Ti U)

def valuationChainUnion (hmono : ∀ m n, m ≤ n → T m ≤ T n)
    (hcov : ∀ y : A, y ∈ Ti → ∃ n, y ∈ T n)
    (hU : ∀ m n, m ≤ n → ∀ (y : A) (hm : y ∈ T m) (hn : y ∈ T n),
      ((⟨y, hm⟩ : T m) ∈ U m ↔ (⟨y, hn⟩ : T n) ∈ U n)) :
    ValuationSubring Ti where
  carrier := valuationChainUnionSet T Ti U
  mul_mem' {a b} ha hb := by
    obtain ⟨m, hm⟩ := hcov a a.2
    obtain ⟨m', hm'⟩ := hcov b b.2
    have h1 : (a : A) ∈ T (max m m') := hmono _ _ (le_max_left _ _) hm
    have h2 : (b : A) ∈ T (max m m') := hmono _ _ (le_max_right _ _) hm'
    have h3 : ((a * b : Ti) : A) ∈ T (max m m') := by simpa using mul_mem h1 h2
    rw [valuationChainUnionSet_iff hmono hU _ _ h1] at ha
    rw [valuationChainUnionSet_iff hmono hU _ _ h2] at hb
    rw [valuationChainUnionSet_iff hmono hU _ _ h3]
    have e : (⟨((a * b : Ti) : A), h3⟩ : T (max m m')) = ⟨a, h1⟩ * ⟨b, h2⟩ :=
      Subtype.ext (by simp)
    rw [e]
    exact mul_mem ha hb
  one_mem' := by
    obtain ⟨m, hm⟩ := hcov _ (1 : Ti).2
    show (1 : Ti) ∈ valuationChainUnionSet T Ti U
    rw [valuationChainUnionSet_iff hmono hU _ _ hm]
    have e : (⟨((1 : Ti) : A), hm⟩ : T m) = 1 := Subtype.ext (by simp)
    rw [e]
    exact one_mem _
  add_mem' {a b} ha hb := by
    obtain ⟨m, hm⟩ := hcov a a.2
    obtain ⟨m', hm'⟩ := hcov b b.2
    have h1 : (a : A) ∈ T (max m m') := hmono _ _ (le_max_left _ _) hm
    have h2 : (b : A) ∈ T (max m m') := hmono _ _ (le_max_right _ _) hm'
    have h3 : ((a + b : Ti) : A) ∈ T (max m m') := by simpa using add_mem h1 h2
    rw [valuationChainUnionSet_iff hmono hU _ _ h1] at ha
    rw [valuationChainUnionSet_iff hmono hU _ _ h2] at hb
    rw [valuationChainUnionSet_iff hmono hU _ _ h3]
    have e : (⟨((a + b : Ti) : A), h3⟩ : T (max m m')) = ⟨a, h1⟩ + ⟨b, h2⟩ :=
      Subtype.ext (by simp)
    rw [e]
    exact add_mem ha hb
  zero_mem' := by
    obtain ⟨m, hm⟩ := hcov _ (0 : Ti).2
    show (0 : Ti) ∈ valuationChainUnionSet T Ti U
    rw [valuationChainUnionSet_iff hmono hU _ _ hm]
    have e : (⟨((0 : Ti) : A), hm⟩ : T m) = 0 := Subtype.ext (by simp)
    rw [e]
    exact zero_mem _
  neg_mem' {a} ha := by
    obtain ⟨m, hm⟩ := hcov a a.2
    have h3 : ((-a : Ti) : A) ∈ T m := by simpa using neg_mem hm
    rw [valuationChainUnionSet_iff hmono hU _ _ hm] at ha
    show -a ∈ valuationChainUnionSet T Ti U
    rw [valuationChainUnionSet_iff hmono hU _ _ h3]
    have e : (⟨((-a : Ti) : A), h3⟩ : T m) = -⟨a, hm⟩ := Subtype.ext (by simp)
    rw [e]
    exact neg_mem ha
  mem_or_inv_mem' a := by
    obtain ⟨m, hm⟩ := hcov a a.2
    have h3 : ((a⁻¹ : Ti) : A) ∈ T m := by simpa using inv_mem hm
    show a ∈ valuationChainUnionSet T Ti U ∨ a⁻¹ ∈ valuationChainUnionSet T Ti U
    rw [valuationChainUnionSet_iff hmono hU _ _ hm, valuationChainUnionSet_iff hmono hU _ _ h3]
    have e : (⟨((a⁻¹ : Ti) : A), h3⟩ : T m) = (⟨a, hm⟩ : T m)⁻¹ := Subtype.ext (by simp)
    rw [e]
    exact (U m).mem_or_inv_mem _

theorem valuationChainUnion_iff (hmono : ∀ m n, m ≤ n → T m ≤ T n)
    (hcov : ∀ y : A, y ∈ Ti → ∃ n, y ∈ T n)
    (hU : ∀ m n, m ≤ n → ∀ (y : A) (hm : y ∈ T m) (hn : y ∈ T n),
      ((⟨y, hm⟩ : T m) ∈ U m ↔ (⟨y, hn⟩ : T n) ∈ U n))
    (a : Ti) (n : ℕ) (h : (a : A) ∈ T n) :
    a ∈ valuationChainUnion T Ti U hmono hcov hU ↔ (⟨a, h⟩ : T n) ∈ U n :=
  valuationChainUnionSet_iff hmono hU a n h

end Union

end G
end PadicSections

end
