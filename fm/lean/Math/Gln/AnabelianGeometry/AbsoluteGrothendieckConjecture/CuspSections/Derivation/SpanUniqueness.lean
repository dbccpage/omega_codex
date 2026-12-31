import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.TruncatedSeries.MagnusTruncation
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
noncomputable section

section ring
variable {K : Type} [CommRing K] {R n : ℕ}

theorem der_single_mul (a c w : W0 R n) :
    truncMul (Pi.single a (1 : K)) (Pi.single c 1) w = if a.1 ++ c.1 = w.1 then 1 else 0 := by
  simp only [truncMul]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single c]
  · simp
  · intro v _ hv; simp [Pi.single_eq_of_ne hv]
  · simp
  · intro u _ hu; simp [Pi.single_eq_of_ne hu]
  · simp

theorem der_single_cons (i : Fin R) (u : List (Fin R)) (h : (i :: u).length ≤ n) :
    truncMul (Pi.single (⟨[i], by simp at h ⊢; omega⟩ : W0 R n) (1 : K))
      (Pi.single (⟨u, by simp at h; omega⟩ : W0 R n) 1) = Pi.single (⟨i :: u, h⟩ : W0 R n) 1 := by
  funext w
  rw [der_single_mul, Pi.single_apply]
  simp only [List.cons_append, List.nil_append]
  by_cases hw : w = ⟨i :: u, h⟩
  · rw [if_pos hw, if_pos (by rw [hw])]
  · rw [if_neg hw, if_neg (fun h0 => hw (Subtype.ext h0.symm))]

theorem truncOne_eq_single_emptyWord : (truncOne : W0 R n → K) = Pi.single emptyWord 1 := by
  funext w
  rw [Pi.single_apply]
  simp only [truncOne]
  by_cases hw : w = emptyWord
  · rw [if_pos hw, if_pos (by rw [hw])]
  · rw [if_neg hw, if_neg (fun h0 => hw (Subtype.ext h0))]

theorem der_span_mul (S : Set (W0 R n → K)) (hS : ∀ x ∈ S, ∀ y ∈ S, truncMul x y ∈ S)
    {x y : W0 R n → K} (hx : x ∈ Submodule.span K S) (hy : y ∈ Submodule.span K S) :
    truncMul x y ∈ Submodule.span K S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span (hS x hx y hy)
    | zero => rw [truncMul_zero]; exact Submodule.zero_mem _
    | add y z _ _ h1 h2 => rw [truncMul_add]; exact Submodule.add_mem _ h1 h2
    | smul a y _ h1 => rw [truncMul_smul]; exact Submodule.smul_mem _ _ h1
  | zero => rw [zero_truncMul]; exact Submodule.zero_mem _
  | add x z _ _ h1 h2 => rw [add_truncMul]; exact Submodule.add_mem _ h1 h2
  | smul a x _ h1 => rw [smul_truncMul]; exact Submodule.smul_mem _ _ h1

theorem der_top_of_single (S : Submodule K (W0 R n → K)) (h : ∀ w, Pi.single w (1 : K) ∈ S) :
    S = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have : x = ∑ w, x w • (Pi.single w (1 : K) : W0 R n → K) := by
    funext v
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun w _ => Submodule.smul_mem _ _ (h w)

end ring

variable (p : ℕ) [Fact p.Prime]

def der_m {K : Type} [CommRing K] (φ : ℤ_[p] →+* K) {V : Type} {R : ℕ}
    (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) (v : V) : W0 R n → K := fun w => φ (μ v w.1)

variable {K : Type} [CommRing K] (φ : ℤ_[p] →+* K)
  {V : Type} [Group V] [TopologicalSpace V] {R : ℕ} {b : Fin R → (⊤ : Subgroup V)}
  {μ : V → List (Fin R) → ℤ_[p]}

theorem der_m_mul (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (u v : V) :
    der_m p φ μ n (u * v) = truncMul (der_m p φ μ n u) (der_m p φ μ n v) := by
  funext w
  rw [truncMul_apply]
  simp only [der_m, hμ.2.2.1 u v, wordSeriesMul, map_sum, map_mul]

theorem der_m_nil (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (v : V) : der_m p φ μ n v emptyWord = 1 := by
  simp only [der_m, hμ.2.1 v, map_one]

theorem der_m_one (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) : der_m p φ μ n (1 : V) = truncOne := by
  obtain ⟨u', _, h2, _⟩ := exists_truncMul_inverse (der_m p φ μ n (1 : V)) (der_m_nil p φ hμ n 1)
  have h := der_m_mul p φ hμ n 1 1
  rw [one_mul] at h
  rw [← truncMul_truncOne (der_m p φ μ n (1 : V)), ← h2, ← truncMul_assoc, ← h]

theorem der_m_gen (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (i : Fin R) (h : [i].length ≤ n) :
    der_m p φ μ n (b i : V) - truncOne = Pi.single (⟨[i], h⟩ : W0 R n) 1 := by
  funext w
  simp only [der_m, hμ.2.2.2 i, wordSeriesOnePlusX, truncOne, Pi.sub_apply, Pi.single_apply]
  by_cases h1 : w.1 = []
  · have : w ≠ ⟨[i], h⟩ := fun h0 => by rw [h0] at h1; simp at h1
    simp [h1, this]
  · by_cases h2 : w.1 = [i]
    · have : w = ⟨[i], h⟩ := Subtype.ext h2
      simp [this]
    · have : w ≠ ⟨[i], h⟩ := fun h0 => h2 (by rw [h0])
      simp [h1, h2, this]

theorem der_single_mem (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) : ∀ (w : List (Fin R)) (h : w.length ≤ n),
    Pi.single (⟨w, h⟩ : W0 R n) (1 : K) ∈ Submodule.span K (Set.range (der_m p φ μ n))
  | [], h => by
    have : (Pi.single (⟨[], h⟩ : W0 R n) (1 : K) : W0 R n → K) = der_m p φ μ n (1 : V) := by
      rw [der_m_one p φ hμ, truncOne_eq_single_emptyWord]
    rw [this]
    exact Submodule.subset_span ⟨1, rfl⟩
  | i :: u, h => by
    rw [← der_single_cons i u h]
    refine der_span_mul _ ?_ ?_ (der_single_mem hμ n u _)
    · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact ⟨x * y, der_m_mul p φ hμ n x y⟩
    · rw [← der_m_gen p φ hμ, ← der_m_one p φ hμ]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)

theorem der_span_m (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) :
    Submodule.span K (Set.range (der_m p φ μ n)) = ⊤ :=
  der_top_of_single _ fun w => der_single_mem p φ hμ n w.1 w.2

theorem der_row_m (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (c : W0 R n → K)
    (hc : ∀ v, ∑ w, c w * der_m p φ μ n v w = 0) : c = 0 := by
  let L : (W0 R n → K) →ₗ[K] K :=
    { toFun := fun x => ∑ w, c w * x w
      map_add' := fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring }
  have h1 : Submodule.span K (Set.range (der_m p φ μ n)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact hc v
  rw [der_span_m p φ hμ] at h1
  funext w
  have : L (Pi.single w 1) = 0 := h1 Submodule.mem_top
  simpa [L, Pi.single_apply] using this

theorem magnusTruncation_eq_baseChange {V : Type} {R : ℕ} (μ : V → List (Fin R) → ℤ_[p]) (n : ℕ) :
    mu0 p μ n = der_m p (rankOneBaseCp p).ι μ n := by
  funext v w
  simp only [mu0, der_m]

theorem der_span : SpanningStatement p := by
  intro V _ _ R b μ hμ n
  rw [magnusTruncation_eq_baseChange]
  exact der_span_m p _ hμ n

theorem der_row_C (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (c : W0 R n → ℂ_[p])
    (hc : ∀ v, ∑ w, c w * mu0 p μ n v w = 0) : c = 0 := by
  rw [magnusTruncation_eq_baseChange] at hc
  exact der_row_m p _ hμ n c hc

theorem der_row_Z (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (c : W0 R n → ℤ_[p])
    (hc : ∀ v, ∑ w : W0 R n, c w * μ v w.1 = 0) : c = 0 :=
  der_row_m p (RingHom.id _) hμ n c hc

theorem der_mat_Z {J : Type} (hμ : IsMagnusSeries₂ p b μ) (n : ℕ) (M N : J → W0 R n → ℤ_[p])
    (h : ∀ v j, ∑ w : W0 R n, M j w * μ v w.1 = ∑ w : W0 R n, N j w * μ v w.1) : M = N := by
  funext j
  rw [← sub_eq_zero]
  refine der_row_Z p hμ n _ fun v => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h v j, sub_self]

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation
