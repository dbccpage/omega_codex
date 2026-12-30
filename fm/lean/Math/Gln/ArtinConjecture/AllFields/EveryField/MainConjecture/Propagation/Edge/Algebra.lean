import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.MeasureRelations
noncomputable section
namespace ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
open ArtinSoluble ArtinSoluble.CA IsLocalRing RankInduction₂.Purity₃.FaceLemmas.MeasureRelations
variable {p : ℕ} [Fact p.Prime] {B R K G : Type} [CommRing B] [IsCNL B] [IsDomain B] [PComplete p B] [CommRing R] [IsCNL R] [IsDomain R] [PComplete p R] [Field K]
  [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {σ : B →+* R} [IsLocalHom σ] {φ : B →+* K}

theorem co_mul (b : B) (μ : 𝔸 B G) (U g k) : co (algebraMap B _ b * μ) U g k = b * co μ U g k := by
  simpa only [Finset.univ_unique, Finset.sum_singleton, algebraMap_smul, ← Algebra.smul_def] using co_comb (fun _ : Unit => b) (fun _ => μ) U g k

variable (φ σ) in
def Takes (a : K) (r : R) : Prop := ∃ x c, σ c ≠ 0 ∧ φ c * a = φ x ∧ σ c * r = σ x

theorem clear (fr : ∀ a, ∃ x c, c ≠ 0 ∧ φ c * a = φ x) {m : ℕ} (a : Fin m → K) : ∃ (b : Fin m → B) (e : B), e ≠ 0 ∧ ∀ i, φ (b i) = φ e * a i := by
  choose x c ne e using fun i => fr (a i)
  choose d k using fun i => Finset.dvd_prod_of_mem c (Finset.mem_univ i)
  exact ⟨fun i => x i * d i, ∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => ne i, fun i => by rw [k i, map_mul, map_mul, ← e]; ring⟩

variable (p)
include p

theorem ext_co {a b : 𝔸 B G} (h : ∀ U g k, co a U g k = co b U g k) : a = b := by
  have := (mem_map_iff (p := p) (J := ⊥) (θ := ∑ i, algebraMap B (𝕆 B) (![1, -1] i) • ![a, b] i)).2 fun U g k => by rw [co_comb]; simp [h]
  simpa [add_neg_eq_zero] using this

theorem cancel {c : B} (ne : c ≠ 0) {a b : 𝔸 B G} (h : algebraMap B _ c * a = algebraMap B _ c * b) : a = b :=
  ext_co p fun U g k => mul_left_cancel₀ ne (by rw [← co_mul, h, co_mul])

theorem divide (inj : Function.Injective φ) {ι : Type} [Fintype ι] {a : ι → K} {μ : ι → 𝔸 B G} {b : ι → B} {e : B} (ne : e ≠ 0) (hb : ∀ i, φ (b i) = φ e * a i) {Θ : 𝔸 R G}
    (h : ∀ U g k, Takes σ φ (∑ i, a i * φ (co (μ i) U g k)) (co Θ U g k)) :
    ∃ d ν, σ d ≠ 0 ∧ algebraMap B _ d * ∑ i, algebraMap B (𝕆 B) (b i) • μ i = algebraMap B _ e * ν ∧ measureRingMap σ ν = algebraMap R _ (σ d) * Θ := by
  replace h (U g k) : ∃ x c, σ c ≠ 0 ∧ c * co (∑ i, algebraMap B (𝕆 B) (b i) • μ i) U g k = e * x ∧ σ c * co Θ U g k = σ x := by
    obtain ⟨x, c, c0, u, v⟩ := h U g k
    exact ⟨x, c, c0, inj (by simp only [co_comb, map_mul, map_sum, hb, mul_assoc, ← Finset.mul_sum, ← u]; ring), v⟩
  generalize ∑ i, algebraMap B (𝕆 B) (b i) • μ i = m at h ⊢
  obtain ⟨d, d0, max⟩ := exists_maximalFor_of_wellFoundedGT (σ · ≠ 0) (fun d => Submodule.comap (LinearMap.mulLeft B d) (Ideal.span {e})) ⟨1, by simp⟩
  have := (mem_map_iff (p := p) (J := .span {e}) (θ := algebraMap B _ d * m)).2 fun U g k => by
    obtain ⟨x, c, c0, u, -⟩ := h U g k
    rw [co_mul]
    exact @max (c * d) (by simpa using ⟨c0, d0⟩) (fun r k => by simpa [mul_assoc] using (Ideal.span {e}).mul_mem_left c k) (co m U g k)
      (Ideal.mem_span_singleton.2 ⟨d * x, by rw [LinearMap.mulLeft_apply]; linear_combination d * u⟩)
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at this
  obtain ⟨ν, q⟩ := this
  refine ⟨d, ν, d0, q, ext_co p fun U g k => ?_⟩
  obtain ⟨x, c, c0, u, v⟩ := h U g k
  have q := congrArg (co · U g k) q
  simp only [co_mul, coeff_measureMap_apply] at q ⊢
  refine mul_left_cancel₀ c0 ?_
  rw [mul_left_comm, v, ← map_mul, ← map_mul]
  exact congrArg σ (mul_left_cancel₀ ne (by linear_combination d * u - c * q))

theorem special (inj : Function.Injective φ) (fr : ∀ a, ∃ x c, c ≠ 0 ∧ φ c * a = φ x) {m : ℕ} {x x' : Fin m → K} {μ μ' : Fin m → 𝔸 B G} {u : 𝔸 B G} {Θ Θ₁ Θ₂ : 𝔸 R G}
    (h₁ : ∀ U g k, Takes σ φ (∑ i, x i * φ (co (μ i) U g k)) (co Θ₁ U g k)) (h₂ : ∀ U g k, Takes σ φ (∑ i, x' i * φ (co (μ' i) U g k)) (co Θ₂ U g k))
    (h : ∀ U g k, Takes σ φ (∑ i : Fin m × Fin m, x i.1 * x' i.2 * φ (co (u * μ i.1 * μ' i.2) U g k)) (co Θ U g k)) : Θ = measureRingMap σ u * Θ₁ * Θ₂ := by
  obtain ⟨b, e, ne, hb⟩ := clear fr x
  obtain ⟨b', e', ne', hb'⟩ := clear fr x'
  obtain ⟨d₁, ν₁, n₁, a₁, k₁⟩ := divide p inj ne hb h₁
  obtain ⟨d₂, ν₂, n₂, a₂, k₂⟩ := divide p inj ne' hb' h₂
  obtain ⟨d, ν, n, a, k⟩ := divide p inj (b := fun i : Fin m × Fin m => b i.1 * b' i.2) (mul_ne_zero ne ne') (fun i => by simp only [map_mul, hb, hb']; ring) h
  rw [show ∑ i : Fin m × Fin m, algebraMap B (𝕆 B) (b i.1 * b' i.2) • (u * μ i.1 * μ' i.2) =
      u * ((∑ i, algebraMap B (𝕆 B) (b i) • μ i) * ∑ i, algebraMap B (𝕆 B) (b' i) • μ' i) by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by simp only [Algebra.smul_def, map_mul]; ring, map_mul] at a
  have q : algebraMap B _ (d₁ * d₂) * ν = algebraMap B _ d * (u * ν₁ * ν₂) := cancel p (mul_ne_zero ne ne') <| by
    rw [map_mul, map_mul]
    linear_combination algebraMap B (𝔸 B G) d * u * congr($a₁ * $a₂) - algebraMap B (𝔸 B G) d₁ * algebraMap B (𝔸 B G) d₂ * a
  have sm (c) (μ : 𝔸 B G) : measureRingMap σ (algebraMap B _ c * μ) = algebraMap R _ (σ c) * measureRingMap σ μ := ext_co p fun _ _ _ => by rw [coeff_measureMap_apply, co_mul, co_mul, coeff_measureMap_apply, map_mul]
  replace q := congrArg (measureRingMap σ) q
  rw [sm, sm] at q
  refine cancel p (mul_ne_zero n (mul_ne_zero n₁ n₂)) ?_
  simp only [map_mul, k, k₁, k₂] at q ⊢
  linear_combination q

end ArtinAllFields.EF.MC.MainConjecturePropagation.EdgeProductFormula
