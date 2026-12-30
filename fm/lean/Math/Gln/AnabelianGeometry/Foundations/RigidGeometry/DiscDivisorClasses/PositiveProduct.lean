import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.OneUnitNormalForm
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PositiveProductStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.ConstantNormalization
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.AlgebraicityValuation
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace PoleOrderProducts
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K]
theorem poleOrder_mul (L : Lr r S K) (j : Fin (r + 1)) (u v : K) (a b : ℕ) (hu : ∀ n : ℤ, n < -(a : ℤ) → L.co u j n = 0)
    (hv : ∀ n : ℤ, n < -(b : ℤ) → L.co v j n = 0) : ∀ n : ℤ, n < -((a + b : ℕ) : ℤ) → L.co (u * v) j n = 0 := by
  intro n hn
  have h1 := L.mu u v j n
  have h0 : (fun i => L.co u j i * L.co v j (n - i)) = fun _ => 0 := by
    funext i
    by_cases hi : i < -(a : ℤ)
    · rw [hu i hi, zero_mul]
    · rw [hv (n - i) (by push_cast at hn; omega), mul_zero]
  rw [h0] at h1
  exact h1.unique hasSum_zero
theorem poleOrder_pow (L : Lr r S K) (j : Fin (r + 1)) (f : K) (hf : ∀ n : ℤ, n < -1 → L.co f j n = 0) (e : ℕ) :
    ∀ n : ℤ, n < -(e : ℤ) → L.co (f ^ e) j n = 0 := by
  induction e with
  | zero => intro n hn; rw [pow_zero, OneUnitCoefficients.co1]; simp only; rw [if_neg (by omega)]
  | succ e ih =>
    intro n hn
    rw [pow_succ]
    exact poleOrder_mul L j _ _ e 1 ih (fun n hn => hf n (by push_cast at hn; omega)) n (by push_cast at hn ⊢; omega)
theorem poleOrder_prod_pow {ι : Type} (L : Lr r S K) (j : Fin (r + 1)) (s : Finset ι) (f : ι → K) (e : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ n : ℤ, n < -1 → L.co (f i) j n = 0) :
    ∀ n : ℤ, n < -((∑ i ∈ s, e i : ℕ) : ℤ) → L.co (∏ i ∈ s, f i ^ e i) j n = 0 := by
  induction s using Finset.induction_on with
  | empty => intro n hn; rw [Finset.prod_empty, OneUnitCoefficients.co1]; simp only; rw [if_neg (by simp at hn; omega)]
  | insert i s hi ih =>
    intro n hn
    rw [Finset.prod_insert hi]
    rw [Finset.sum_insert hi] at hn
    exact poleOrder_mul L j _ _ (e i) _ (poleOrder_pow L j _ (hf i (Finset.mem_insert_self i s)) _)
      (ih fun i' hi' => hf i' (Finset.mem_insert_of_mem hi')) n hn
theorem oneUnit_pow (C : Ce K) (f : K) (hf : U1 f) (e : ℕ) : U1 (f ^ e) := by
  induction e with
  | zero => simp [U1]
  | succ e ih => rw [pow_succ]; exact OneUnitCoefficients.isOneUnit_mul C ih hf
theorem oneUnit_prod_pow {ι : Type} (C : Ce K) (s : Finset ι) (f : ι → K) (e : ι → ℕ) (h : ∀ i ∈ s, U1 (f i)) :
    U1 (∏ i ∈ s, f i ^ e i) := by
  induction s using Finset.induction_on with
  | empty => simp [U1]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact OneUnitCoefficients.isOneUnit_mul C (oneUnit_pow C _ (h i (Finset.mem_insert_self i s)) _) (ih fun i' hi' => h i' (Finset.mem_insert_of_mem hi'))
theorem poleOrder_pt (L : Lr r S K) (j j' : Fin (r + 1)) (z : S) : ∀ n : ℤ, n < -1 → L.co (L.pt j' z) j n = 0 := by
  intro n hn
  rw [OneUnitCoefficients.coeff_pt]
  simp only
  rw [if_neg (by omega)]
  by_cases h1 : j = j'
  · subst h1; simp [show n ≠ -1 by omega]
  · simp [h1]
theorem one_norm {O : Type} [NormedCommRing O] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) (h : ‖(1 : S)‖ = 1) : ¬ U1 (0 : K) := by
  intro h0
  unfold U1 at h0
  rw [zero_sub, norm_neg] at h0
  have := (C.nr 1 ‖(1 : K)‖ (norm_nonneg _)).1 le_rfl 0 0
  rw [OneUnitCoefficients.co1] at this
  dsimp only at this
  rw [if_pos rfl, h] at this
  linarith
end PoleOrderProducts
theorem positiveProductDecomposition_isAwayFromConstantTerms : N1 → PositiveProductDecomposition := by
  intro hN l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X Q hQ D fn hD K _ C hC ex hex n x y hxA hyB hx1 hy1 heq => ?_⟩
  obtain ⟨k'', hk'', hs⟩ := CoefficientFieldDescent.exists_field_ge_of_isAlgebraic k' (n.support.image fun p => b.j p.1.2) (by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    exact (b.ok.2.2.2 _).1 ⟨_, rfl⟩)
  have hT := isClosed_baseFieldSubring k''
  have hι : ∀ o, C.ι o ∈ BaseFieldSubring k'' := fun o => by rw [hC]; exact CoefficientFieldDescent.integerSubring_mem_baseFieldSubring_of_le k' k'' hk'' o
  have hptT : ∀ p ∈ n.support, C.pt p.1.1 (b.j p.1.2) ∈ CoeffSubringSeries C _ hT := fun p hp =>
    CoefficientFieldDescent.ptT C _ hT _ _ (hs _ (Finset.mem_image_of_mem _ hp))
  have hwT : (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) ∈ CoeffSubringSeries C _ hT :=
    Subring.prod_mem _ fun p hp => Subring.pow_mem _ (hptT p hp) _
  have hw1 : U1 (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) :=
    PoleOrderProducts.oneUnit_prod_pow C.toCe _ _ _ fun p _ => OneUnitPointFactor.isOneUnit_discPoint C p.1.1 (b.j p.1.2) p.2
  obtain ⟨x1, y1, hx1T, -, hx1A, hy1B, hx11, hy11, hwe⟩ :=
    CoefficientFieldDescent.exists_oneUnit_factors_coeff_mem C _ hT hι hN _ hwT hw1 x y hxA hyB hx1 hy1 heq
  obtain ⟨v1, -, hv1, -, hv1B⟩ := (hN K C.toCe).1 y1 hy11
  have hx1e : x1 = (n.prod fun p e => C.pt p.1.1 (b.j p.1.2) ^ e) * v1 := by
    calc x1 = x1 * (y1 * v1) := by rw [hv1, mul_one]
    _ = _ := by rw [hwe]; ring
  let N := ∑ p ∈ n.support, n p
  have hlowCoeffZero : ∀ j (m' : ℤ), m' < -(N : ℤ) → C.co x1 j m' = 0 := by
    intro j m' hm
    rw [hx1e]
    have := PoleOrderProducts.poleOrder_mul C.toLr j (∏ p ∈ n.support, C.pt p.1.1 (b.j p.1.2) ^ n p) v1 N 0
      (PoleOrderProducts.poleOrder_prod_pow C.toLr j n.support (fun p => C.pt p.1.1 (b.j p.1.2)) n
        fun p _ => PoleOrderProducts.poleOrder_pt C.toLr j p.1.1 (b.j p.1.2))
      (fun n' hn' => PolarCoeffVanishing.coeff_neg_eq_zero_of_mem C v1 (hv1B hy1B) j n' (by simpa using hn')) m' (by simpa using hm)
    exact this
  let Sx : Finset (PolarIndex r) := Finset.univ ×ˢ Finset.range N
  have hpo : ∀ p ∉ Sx, po (C.co x1) p = 0 := by
    intro p hp
    have : N ≤ p.2 := by
      simp only [Sx, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_range, not_lt] at hp
      exact hp
    exact hlowCoeffZero p.1 _ (by omega)
  have hxs : ∀ j (m' : ℤ), C.co x1 j m' = (if m' = 0 then C.co x1 0 0 else 0) +
      ∑ p ∈ Sx, po (C.co x1) p * (D.a p j m' : ℂ_[l]) := by
    intro j m'
    have h1 := ((C.ft x1).1.1 hx1A) j m'
    have h2 : HasSum (fun p => po (C.co x1) p * C.ι (D.a p j m')) (∑ p ∈ Sx, po (C.co x1) p * C.ι (D.a p j m')) :=
      hasSum_sum_of_ne_finset_zero (fun p hp => by simp [hpo p hp])
    have h3 := h1.unique h2
    rw [hC] at h3
    exact eq_add_of_sub_eq' h3
  have halg : ∀ j (m' : ℤ), ∃ c : Ω, b.j c = C.co x1 j m' := by
    intro j m'
    have hin : C.co x1 j m' ∈ k''.1 := hx1T j m'
    have : FiniteDimensional ℚ_[l] k''.1 := k''.2
    have hi := IsIntegral.of_finite ℚ_[l] (⟨_, hin⟩ : k''.1)
    have hi' := IsIntegral.map (IsScalarTower.toAlgHom ℚ_[l] k''.1 ℂ_[l]) hi
    obtain ⟨c, hc⟩ := RingHom.mem_range.1 ((b.ok.2.2.2 _).2 hi'.isAlgebraic)
    exact ⟨c, hc⟩
  choose cf hcf using halg
  let a : F := algebraMap Ω F (cf 0 0) + ∑ p ∈ Sx, algebraMap Ω F (cf p.1 (-(p.2 + 1 : ℕ))) * fn p
  have hea : ex a = x1 := by
    apply laurent_ext_coeff (L := C.toLr)
    intro j m'
    rw [hex, hxs j m']
    have hadd : ∀ u v : F, X.e (u + v) = X.e u + X.e v := fun u v => by rw [← hex, ← hex, ← hex, map_add, map_add]
    have hsum : ∀ (s : Finset (PolarIndex r)) (g : PolarIndex r → F), X.e (∑ p ∈ s, g p) = ∑ p ∈ s, X.e (g p) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, ← hex, map_zero, map_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, ih]
    simp only [a, hadd, hsum, Pi.add_apply, Finset.sum_apply]
    rw [congrFun (congrFun (X.xp.1 (cf 0 0)) j) m', hcf]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [OneUnitOfValuation.expansion_const_mul X C ex hex, congrFun (congrFun (hD.1 p) j) m', hcf]
    rfl
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hea
    exact PoleOrderProducts.one_norm C norm_one (hea ▸ hx11)
  refine ⟨a, ha0, y1, hea ▸ hx1A, hy1B, hea ▸ hx11, hy11, ?_⟩
  rw [hea]
  exact hwe
end PadicSections.G.LocalCurveModels
