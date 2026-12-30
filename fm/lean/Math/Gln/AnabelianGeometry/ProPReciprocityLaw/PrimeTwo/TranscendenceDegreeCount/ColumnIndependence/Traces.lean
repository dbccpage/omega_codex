import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Edges.Traces
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.ApproximateRank
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnIndependence.IsotropicStiefelVarieties
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.ColumnsAndPeriodBound

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
open Filter Matrix Submodule ProP.Family ProP.Count
open ProP.Count.Edges hiding tensor
open ProP.Count.Periods (tensor)

variable {l g n r δ d t : ℕ} [Fact l.Prime] {Ω : Mat g ℂ} {E B k : Type} [Fintype B] [Field k]

variable (g k) in
abbrev ColumnMap := Mat (g + g) k →ₗ[k] Matrix (Fin (g + g) ⊕ Fin (g + g)) (Fin (g + g)) k

def column (P F Q G : Mat (g + g) k) : ColumnMap g k where
  toFun X := fromRows (P * X * F) (Q * X * G)
  map_add' X Y := by ext (a | a) b <;> simp [mul_add, add_mul]
  map_smul' z X := by ext (a | a) b <;> simp

lemma column_apply (P F Q G X : Mat (g + g) k) : column P F Q G X = fromRows (P * X * F) (Q * X * G) := rfl

def tateColumn (source target : E → Fin (n + 1)) (γ : SymplecticTuple g E × Tuple l g n) (e : E) :
    ColumnMap g ℂ_[l] :=
  column ((γ.1.1 e).map (Int.cast : ℤ → ℂ_[l])) 1 (frame γ.2 (target e)) (frame γ.2 (source e))⁻¹

def deRhamColumn (f : ℕ → Mat (g + g) ℂ) (source : E → Fin (n + 1)) (P Q : E → Mat (g + g) ℂ) (e : E) :
    ColumnMap g ℂ :=
  column (P e) (f (source e))⁻¹ (Q e) (f (source e))⁻¹

def columnProduct (Λ : Fin δ → ColumnMap g k) (X : Fin δ → Mat (g + g) k)
    (s : Fin δ → (Fin (g + g) ⊕ Fin (g + g)) × Fin (g + g)) : k :=
  ∏ a, Λ a (X a) (s a).1 (s a).2

def columnTensor (Λ : Fin δ → ColumnMap g k) (q : B → k) (φ : B → Fin δ → Mat (g + g) ℤ)
    (s : Fin δ → (Fin (g + g) ⊕ Fin (g + g)) × Fin (g + g)) : k :=
  ∑ b, q b * columnProduct Λ (fun a => (φ b a).map (Int.cast : ℤ → k)) s

lemma columnTensor_sum {ι : Type} [Fintype ι] (Λ : Fin δ → ColumnMap g k) (z : ι → k) (q : ι → B → k)
    (φ : B → Fin δ → Mat (g + g) ℤ) (s) :
    columnTensor Λ (fun b => ∑ x, z x * q x b) φ s = ∑ x, z x * columnTensor Λ (q x) φ s := by
  simp only [columnTensor, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma exists_integral_tensor (q : B → ℚ) {φ : B → Fin δ → Mat (g + g) ℤ} (hδ : 0 < δ)
    (hφ : ∀ b a, IsHom Ω Ω (φ b a)) :
    ∃ (t : ℕ) (ψ : Fin t → Fin δ → Mat (g + g) ℤ) (D : ℤ), D ≠ 0 ∧ (∀ b a, IsHom Ω Ω (ψ b a)) ∧
      ∀ (k : Type) [Field k] [CharZero k] (Λ : Fin δ → ColumnMap g k) s,
        tensor (fun b a => Λ a ((ψ b a).map (Int.cast : ℤ → k))) s =
          D * columnTensor Λ (fun b => (q b : k)) φ s := by
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose z hz using hD
  let e := (Fintype.equivFin B).symm
  refine ⟨_, fun b a => (if a = ⟨0, hδ⟩ then z (e b) else 1) • φ (e b) a, D,
    nonZeroDivisors.coe_ne_zero D, fun b a => ?_, fun k _ _ Λ s => ?_⟩
  · obtain ⟨L, hL⟩ := hφ (e b) a
    exact ⟨_, by rw [Edges.map_intCast_smul, Matrix.mul_smul, hL, ← Matrix.smul_mul]⟩
  rw [columnTensor, Finset.mul_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Edges.map_intCast_smul, LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
  rw [← mul_assoc]
  congr 1
  simpa using congrArg (Rat.cast : ℚ → k) (hz (e b))

lemma exists_columnTensor {L : IntermediateField ℚ ℂ} (R : Fin δ → Summand Ω r)
    (h : ∀ a x y, ((R a).incl * (R a).proj) x y ∈ L) :
    ∃ (B : Type) (_ : Fintype B) (φ : B → Fin δ → Mat (g + g) ℤ) (w : B → L),
      (∀ b a, IsHom Ω Ω (φ b a)) ∧ ∀ (k : Type) [Field k] (c : ℂ ≃+* k) (Λ : Fin δ → ColumnMap g k) s,
        columnProduct Λ (fun a => ((R a).incl * (R a).proj).map c) s = columnTensor Λ (fun b => c (w b)) φ s := by
  choose U w hU hw using fun a => exists_coefficients (R a) (h a)
  refine ⟨∀ a, U a, inferInstance, fun b a => (b a).val, fun b => ∏ a, w a (b a), fun b a => hU a _,
    fun k _ c Λ s => ?_⟩
  have (a : Fin δ) : ((R a).incl * (R a).proj).map c = ∑ φ, c (w a φ) • φ.val.map (Int.cast : ℤ → k) := by
    ext x y
    rw [map_apply, hw]
    simp [Matrix.sum_apply]
  simp only [columnProduct, columnTensor, this, map_sum, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Fintype.prod_sum, Finset.prod_mul_distrib, IntermediateField.coe_prod, map_prod]

variable {M : Monodromy l Ω n} {f : ℕ → Mat (g + g) ℂ} {source target : E → Fin (n + 1)} {P Q : E → Mat (g + g) ℂ}

theorem hasRank_columnTensor (hM : BoundsColumns M f d source target P Q) (Θ : ℕ) :
    ∃ C : ℕ, ∀ (δ : ℕ) (e : Fin δ → E) (B : Type) [Fintype B] (q : B → ℚ) (φ : B → Fin δ → Mat (g + g) ℤ)
      (T : Finset ℂ), 0 < δ → (∀ b a, IsHom Ω Ω (φ b a)) →
      (∀ s, columnTensor (deRhamColumn f source P Q ∘ e) (fun b => (q b : ℂ)) φ s ∈ span ℚ (T : Set ℂ)) →
      HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ d * T.card)
        fun s γ => columnTensor (tateColumn source target γ ∘ e) (fun b => (q b : ℂ_[l])) φ s := by
  obtain ⟨C, hC⟩ := hM Θ
  refine ⟨C, fun δ e B _ q φ T hδ hφ hT => ?_⟩
  obtain ⟨t, ψ, D, hD, hψ, he⟩ := exists_integral_tensor q hδ hφ
  obtain ⟨m, hm, h⟩ := hC δ t e ψ hψ
  refine (hasRank_of_minors (U := SymplecticTuple g E) (fun γ => tensor fun b a =>
    fromRows ((γ.1.1 (e a) * ψ b a).map (Int.cast : ℤ → ℤ_[l]))
      ((γ.2 (target (e a))).val * (ψ b a).map (Int.cast : ℤ → ℤ_[l]) * (γ.2 (source (e a))).val⁻¹)) hm
    fun s hs => ?_).of_mem_span fun s => ?_
  · have := h _ s (hs.mono fun j hj => hj.of_subset_span fun w ⟨γ, hγ, hw⟩ =>
      subset_span ⟨γ.2, hγ, γ.1.1, γ.1.2, hw⟩)
    refine Nat.not_succ_le_self _ (this.trans (Nat.mul_le_mul_left _ ((finrank_mono (t := span ℚ (T : Set ℂ))
      (span_le.2 (Set.range_subset_iff.2 fun s => ?_))).trans (finrank_span_finset_le_card T))))
    have := zsmul_mem (hT s) D
    rw [zsmul_eq_mul, ← he] at this
    simp only [fromRows_mul]
    exact this
  · refine (smul_mem_iff _ (Int.cast_ne_zero (α := ℂ_[l]) |>.2 hD)).1 (subset_span ⟨s, funext fun γ => ?_⟩)
    rw [Pi.smul_apply, smul_eq_mul, ← he]
    simp only [tensor, map_sum, map_prod, Function.comp_apply, tateColumn, column_apply, inv_frame, mul_one,
      map_intCast_mul]
    simp only [frame, ← map_inclusion_intCast, ← Matrix.map_mul, ← fromRows_map, map_apply]

variable [Finite E]

lemma exists_growth_of_columns {I J : Type} [Finite I] [Finite J] (X : E → Matrix I J ℂ)
    (h : ∃ T : Finset ℂ, T.card ≤ t ∧ ∀ e, ∃ z : ℂ, z ≠ 0 ∧ ∀ x y, z * X e x y ∈ algebraicOver T) :
    ∃ C, ∀ (δ : ℕ) (e : Fin δ → E) (z : ℂ), ∃ B : Finset ℂ, B.card ≤ C * (δ + 1) ^ t ∧
      ∀ s : Fin δ → I × J, z * ∏ a, X (e a) (s a).1 (s a).2 ∈ span ℚ (B : Set ℂ) := by
  obtain ⟨T, hT, h⟩ := h
  choose y hy h using h
  obtain ⟨C, hC⟩ := exists_growth (fun w : E × I × J => y w.1 * X w.1 w.2.1 w.2.2) fun w => h ..
  refine ⟨C, fun δ e z => ?_⟩
  obtain ⟨B, hB, h⟩ := hC δ (z / ∏ a, y (e a))
  refine ⟨B, hB.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right δ.succ_pos hT)), fun s => ?_⟩
  have := h fun a => (e a, s a)
  rwa [Finset.prod_mul_distrib, ← mul_assoc,
    div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hy (e a))] at this

theorem hasRank_columnProduct (hM : BoundsColumns M f d source target P Q) (κ : ℂ ≃+* ℂ_[l]) (R : E → Summand Ω r)
    (h : ∀ c : ℂ ≃+* ℂ, ∃ T : Finset ℂ, T.card ≤ t ∧ ∀ e, ∃ z : ℂ, z ≠ 0 ∧ ∀ x y,
      z * deRhamColumn f source P Q e (((R e).incl * (R e).proj).map c) x y ∈ algebraicOver T)
    (Θ : ℕ) : ∃ C, ∀ (δ : ℕ) (e : Fin δ → E), 0 < δ → HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ (t + d))
      fun s γ => columnProduct (tateColumn source target γ ∘ e)
        (fun a => ((R (e a)).incl * (R (e a)).proj).map κ) s := by
  classical
  obtain ⟨L, _, hL⟩ := exists_numberField R
  obtain ⟨ι, _, c, hc⟩ := exists_conjugations L
  obtain ⟨C, hC⟩ := hasRank_columnTensor hM Θ
  choose D hD using fun σ => exists_growth_of_columns _ (h (c σ))
  refine ⟨Module.finrank ℚ L * (C * ∑ σ, D σ), fun δ e hδ => ?_⟩
  obtain ⟨B, _, φ, w, hφ, hw⟩ := exists_columnTensor (fun a => R (e a)) fun a => hL _
  have key (θ : L →ₗ[ℚ] ℚ) : HasRank M (Θ * (δ + 1)) (C * (δ + 1) ^ d * ∑ σ, D σ * (δ + 1) ^ t)
      fun s γ => columnTensor (tateColumn source target γ ∘ e) (fun b => (θ (w b) : ℂ_[l])) φ s := by
    obtain ⟨z, hz⟩ := hc θ
    choose T hT hmem using fun σ => hD σ δ e (z σ)
    refine (hC δ e B _ φ (Finset.univ.biUnion T) hδ hφ fun s => ?_).mono
      (Nat.mul_le_mul_left _ (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun σ _ => hT σ)))
    simp only [hz, columnTensor_sum, ← hw]
    exact sum_mem fun σ hσ => span_mono (Finset.subset_biUnion_of_mem T hσ) (hmem σ s)
  have β := Module.finBasis ℚ L
  have hβ (b) : κ (w b) = ∑ x, κ (β x) * (β.coord x (w b) : ℂ_[l]) := by
    conv_lhs => rw [← β.sum_repr (w b)]
    simp [-Module.Basis.sum_repr, Rat.smul_def, mul_comm]
  convert HasRank.sum (fun x => key (β.coord x)) fun x => κ (β x) using 1
  · rw [Fintype.card_fin, ← Finset.sum_mul]
    ring
  · ext s γ
    simp only [hw, hβ, columnTensor_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end MainClauses.AnabelianReciprocity.ProP.Two.Count.Columns
