import Gln.AnabelianGeometry.Foundations.LFunctions.CharacteristicPolynomial.Reversed
import Gln.AnabelianGeometry.Foundations.Curves.GeometricFunctionField.Frobenius

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem order_ge_of_order_ge_of_le {k L : Type} [Field k] [Field L] [Algebra k L] {x : B.HPlace k L} {f : L}
    {a b : ℤ} (h : Og x f a) (hba : b ≤ a) : Og x f b := by
  intro t ht
  have h0 : 0 < x.1.valuation t := by
    rw [zero_lt_iff, ne_eq, map_eq_zero]; exact uniformizer_ne_zero₅ _ t ht
  exact (h t ht).trans (zpow_le_zpow_right_of_le_one₀ h0 ht.1.le hba)

theorem inRiemannRoch_of_mem_riemannRochSpace {k L : Type} [Field k] [Field L] [Algebra k L] {D : B.HDiv k L} {f : L}
    (hf : f ∈ B.LSp D) : B.InL D f := by
  induction hf using Submodule.span_induction with
  | mem g hg => exact hg
  | zero => intro V t _; simp
  | add g g' _ _ hg hg' =>
    intro V t ht
    exact (V.1.valuation.map_add g g').trans (max_le (hg V t ht) (hg' V t ht))
  | smul c g _ hg =>
    intro V t ht
    rw [Algebra.smul_def, map_mul]
    have h1 : V.1.valuation (algebraMap k L c) ≤ 1 :=
      (ValuationSubring.valuation_le_one_iff _ _).2 (V.2.1 c)
    calc V.1.valuation (algebraMap k L c) * V.1.valuation g ≤ 1 * V.1.valuation g :=
          mul_le_mul_left h1 _
      _ = _ := one_mul _
      _ ≤ _ := hg V t ht

theorem pow_mem_valuationSubring_iff_of_pos {L : Type} [Field L] (V : ValuationSubring L) (a : L) {q : ℕ} (hq : 0 < q) :
    a ^ q ∈ V ↔ a ∈ V := by
  rw [← ValuationSubring.valuation_le_one_iff, ← ValuationSubring.valuation_le_one_iff, map_pow]
  constructor
  · intro h
    by_contra h1
    push Not at h1
    exact absurd h (not_le.2 (one_lt_pow₀ h1 hq.ne'))
  · intro h; exact pow_le_one₀ zero_le h

theorem below_frobenius_eq_below_of_pow_card {ka K k L : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k]
    [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L)
    (h1 : ∀ x, (c.fr x).1 = x.1.comap (c.φ : L →+* L))
    (h2 : ∀ x, (c.bl x).1 = x.1.comap (algebraMap K L))
    (hφ : ∀ f, c.φ (algebraMap K L f) = algebraMap K L f ^ Nat.card ka) (x : B.HPlace k L) :
    c.bl (c.fr x) = c.bl x := by
  apply Subtype.ext
  rw [h2 (c.fr x), h2 x, h1 x]
  ext f
  simp only [ValuationSubring.mem_comap]
  show c.φ (algebraMap K L f) ∈ x.1 ↔ algebraMap K L f ∈ x.1
  rw [hφ]
  exact pow_mem_valuationSubring_iff_of_pos _ _ Nat.card_pos

theorem finite_places_above₃ {ka K k L : Type} [Field ka] [Field K] [Algebra ka K] [Field k]
    [Field L] [Algebra ka k] [Algebra k L] [Algebra K L] (c : GeometricCurveData ka K k L) {g : ℤ}
    (hWL : WeilDifferentialData k L g c.K0 c.om) (h2 : ∀ x, (c.bl x).1 = x.1.comap (algebraMap K L))
    (v : B.HPlace ka K) (π : K) (hπ : B.IsUnif v π) (hπ0 : π ≠ 0) :
    {x : B.HPlace k L | c.bl x = v}.Finite := by
  obtain ⟨-, -, hU, hdiv, -⟩ := hWL
  obtain ⟨Dπ, hD⟩ := hdiv (algebraMap K L π) ((map_ne_zero _).2 hπ0)
  refine Set.Finite.subset (Dπ.support.finite_toSet) (fun x hx => ?_)
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  intro h0
  obtain ⟨t, ht⟩ := hU x
  have hv := hD x t ht
  rw [h0, zpow_zero] at hv
  have hinv : algebraMap K L π⁻¹ ∈ x.1 := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, hv, inv_one]
  have hinv' : π⁻¹ ∈ v.1 := by
    have : π⁻¹ ∈ (c.bl x).1 := by rw [h2 x]; exact hinv
    rwa [show c.bl x = v from hx] at this
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at hinv'
  have hlt := hπ.1
  have hpos : 0 < v.1.valuation π := by
    rw [zero_lt_iff, ne_eq, map_eq_zero]; exact hπ0
  exact absurd ((inv_le_one₀ hpos).1 hinv') (not_le.2 hlt)

theorem charpolyExistence_holds : AndEx := by
  classical
  intro ka K k L _ _ _ _ _ _ _ _ _ _ _ c g K0 om pi hK hW hpi hOK
  intro Bd S E D J _ h n b M hV hBS
  have hCzL := geometricFunctionField_frobenius_holds ka K k L c g K0 om pi hK hW hpi hOK
  obtain ⟨hLf, -, hcl, hφ, hfr, hbij, hWL, -, hadj⟩ := id hOK
  have hbf : ∀ x, c.bl (c.fr x) = c.bl x := fun x =>
    below_frobenius_eq_below_of_pow_card c (fun x => (hfr x).1) (fun x => (hfr x).2.1) hφ x
  have exists_place_above₆ : ∀ v, {x : B.HPlace k L | c.bl x = v}.Finite := fun v =>
    finite_places_above₃ c hWL (fun x => (hfr x).2.1) v (pi v) (hpi v) (Units.ne_zero _)
  let F : Finset (B.HPlace k L) := (S \ Bd).biUnion (fun v => (exists_place_above₆ v).toFinset)
  have hF : ∀ x, x ∈ F ↔ c.bl x ∈ S \ Bd := by
    intro x; simp [F]
  let P : B.HDiv k L := ∑ x ∈ F, Finsupp.single x 1
  have hP : ∀ x, P x = if c.bl x ∈ S \ Bd then 1 else 0 := by
    intro x
    simp only [P, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [hF]
  let D' : B.HDiv k L := D + P
  have hD' : ∀ x, D' x = D x + if c.bl x ∈ S \ Bd then 1 else 0 := by
    intro x; simp only [D', Finsupp.add_apply, hP]
  obtain ⟨hne, hoff, hon, hdeg, hM⟩ := hV
  have hq2 : (2 : ℤ) ≤ Nat.card ka := by
    have := Finite.one_lt_card (α := ka); omega
  have hoff' : ∀ x, c.bl x ∉ S → D' x = -E x ∧ ∀ j, Og x (h j) (Nat.card ka * E (c.fr x) - E x) := by
    intro x hx
    have hxB : c.bl x ∉ Bd := fun hb => hx (hBS hb)
    refine ⟨?_, (hoff x hxB).2⟩
    rw [hD', if_neg (fun h' => hx (Finset.mem_sdiff.1 h').1), add_zero]
    exact (hoff x hxB).1
  have hon' : ∀ x, c.bl x ∈ S → ∀ j, Og x (h j) (D' x + 1 - Nat.card ka * D' (c.fr x)) := by
    intro x hx j
    by_cases hxB : c.bl x ∈ Bd
    · have hn : c.bl x ∉ S \ Bd := fun h' => (Finset.mem_sdiff.1 h').2 hxB
      have hn' : c.bl (c.fr x) ∉ S \ Bd := by rw [hbf]; exact hn
      rw [hD', hD', if_neg hn, if_neg hn', add_zero, add_zero]
      exact hon x hxB j
    · have hy : c.bl x ∈ S \ Bd := Finset.mem_sdiff.2 ⟨hx, hxB⟩
      have hy' : c.bl (c.fr x) ∈ S \ Bd := by rw [hbf]; exact hy
      have hfrB : c.bl (c.fr x) ∉ Bd := by rw [hbf]; exact hxB
      rw [hD', hD', if_pos hy, if_pos hy', (hoff x hxB).1, (hoff (c.fr x) hfrB).1]
      refine order_ge_of_order_ge_of_le ((hoff x hxB).2 j) ?_
      linarith
  have hdeg' : 0 < D'.deg := by
    have hadd : D'.deg = D.deg + P.deg := by
      simp only [D', B.HDiv.deg]
      rw [Finsupp.sum_add_index']
      · intro _; ring
      · intro _ _ _; ring
    have hP0 : 0 ≤ P.deg := by
      rw [B.HDiv.deg, Finsupp.sum]
      refine Finset.sum_nonneg (fun x _ => mul_nonneg ?_ (Nat.cast_nonneg _))
      rw [hP]; split_ifs <;> norm_num
    linarith
  have hq0 : ∀ x j, Og x (h j) (D' x - Nat.card ka * D' (c.fr x)) := by
    intro x j
    by_cases hx : c.bl x ∈ S
    · exact order_ge_of_order_ge_of_le (hon' x hx j) (by linarith)
    · obtain ⟨h1, h2⟩ := hoff' x hx
      have hfx : c.bl (c.fr x) ∉ S := by rw [hbf]; exact hx
      rw [h1, (hoff' (c.fr x) hfx).1]
      exact order_ge_of_order_ge_of_le (h2 j) (le_of_eq (by ring))
  have hmap : ∀ j, ∀ f ∈ B.LSp (c.K0 + D'), c.C (h j * f) ∈ B.LSp (c.K0 + D') := by
    intro j f hf
    apply Submodule.subset_span
    intro y t ht
    obtain ⟨x, rfl⟩ := hbij.2 y
    have hfx := inRiemannRoch_of_mem_riemannRochSpace hf
    have hog : Og x (h j * f) (-c.K0 x - Nat.card ka * D' (c.fr x)) := by
      intro s hs
      have hs0 : 0 < x.1.valuation s := by
        rw [zero_lt_iff, ne_eq, map_eq_zero]; exact uniformizer_ne_zero₅ _ s hs
      rw [map_mul]
      calc x.1.valuation (h j) * x.1.valuation f
          ≤ x.1.valuation s ^ (D' x - Nat.card ka * D' (c.fr x)) *
            x.1.valuation s ^ (-((c.K0 + D') x)) := mul_le_mul' (hq0 x j s hs) (hfx x s hs)
        _ = x.1.valuation s ^ (-c.K0 x - Nat.card ka * D' (c.fr x)) := by
            rw [← zpow_add₀ hs0.ne']; congr 1; simp only [Finsupp.add_apply]; ring
    have := (hCzL.2 x (h j * f) (D' (c.fr x)) hog) t ht
    rwa [show -c.K0 (c.fr x) - D' (c.fr x) = -((c.K0 + D') (c.fr x)) by
      simp only [Finsupp.add_apply]; ring] at this
  have : FiniteDimensional k (B.LSp (c.K0 + D')) := (hWL.1.1 _).1
  let b' := Module.finBasis k (B.LSp (c.K0 + D'))
  refine ⟨D', _, b', fun j => Matrix.of fun a i => b'.repr ⟨c.C (h j * b' i), hmap j _ (b' i).2⟩ a,
    ⟨hne.mono hBS, hoff', hon', hdeg', fun j i => ?_⟩⟩
  have h2 := congrArg Subtype.val (b'.sum_repr ⟨c.C (h j * b' i), hmap j _ (b' i).2⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  simp only [Matrix.of_apply]
  exact h2.symm

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
