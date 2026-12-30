import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.ProductSpan
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.LayerCake
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

lemma lin_iso_of_unitary {n : ℕ} (Mx : Fin n → Fin n → ℂ)
    (h : ∀ a b, ∑ i, conj (Mx i a) * Mx i b = if a = b then 1 else 0) :
    ∃ U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), ∀ z i, U z i = ∑ i', Mx i i' * z i' := by
  let Lm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun z => WithLp.toLp 2 fun i => ∑ i', Mx i i' * z i'
      map_add' := by intro u v; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c u; ext i; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring }
  have hnorm : ∀ z, ‖Lm z‖ = ‖z‖ := by
    intro z
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    have key : ∑ i, conj (∑ i', Mx i i' * z i') * (∑ i', Mx i i' * z i') = ∑ a, conj (z a) * z a := by
      simp_rw [map_sum, map_mul, Finset.sum_mul_sum]
      calc _ = ∑ a, ∑ b, conj (z a) * z b * ∑ i, conj (Mx i a) * Mx i b := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
            simp_rw [h]; simp [Finset.sum_ite_eq]
    have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = (conj w * w).re := fun w => by rw [Complex.conj_mul']; norm_cast
    have := congrArg Complex.re key
    simp only [Complex.re_sum] at this
    simp_rw [h1]
    exact this
  let Li : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) := { Lm with norm_map' := hnorm }
  exact ⟨Li.toLinearIsometryEquiv rfl, fun z i => rfl⟩

lemma kron_unitary {V : Type} [Fintype V] {n : V → ℕ} (U : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (hU : ∀ v, U v ∈ Matrix.unitaryGroup (Fin (n v)) ℂ) (α β : ∀ v, Fin (n v)) :
    ∑ γ : ∀ v, Fin (n v), conj (∏ v, U v (γ v) (α v)) * ∏ v, U v (γ v) (β v) = if α = β then 1 else 0 := by
  have h1 : ∀ v a b, ∑ c, conj (U v c a) * U v c b = if a = b then 1 else 0 := by
    intro v a b
    have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (hU v)) a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp_rw [map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v c => conj (U v c (α v)) * U v c (β v))]
  simp_rw [h1]
  by_cases hab : α = β
  · subst hab; simp
  · obtain ⟨v, hv⟩ : ∃ v, α v ≠ β v := by
      by_contra hc; push Not at hc; exact hab (funext hc)
    rw [if_neg hab]; exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

lemma len_rpow {V : Type} [Fintype V] {d : V → ℕ} (q : V → ℕ) (j : ∀ v, Fin (d v) → ℕ) (ς : ℝ)
    (α : ∀ v, Fin (d v)) :
    ∏ v, (q v : ℝ) ^ (-(j v (α v) : ℝ) * ς) = ((len q j α : ℕ) : ℝ) ^ (-ς) := by
  unfold len; push_cast
  rw [← Real.finset_prod_rpow _ _ (fun v _ => by positivity)]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf

lemma rpow_neg_anti {a b ς : ℝ} (ha : 0 < a) (hab : a ≤ b) (hς : 0 ≤ ς) : b ^ (-ς) ≤ a ^ (-ς) := by
  rw [Real.rpow_neg (by linarith), Real.rpow_neg ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab hς)

section tr
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, SecondCountableTopology (G v)]
  {μ : ∀ v, Measure (G v)} [∀ v, IsProbabilityMeasure (μ v)] {q : V → ℕ} {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)}
  {L L₂ : ℕ} {d d₂ : V → ℕ} {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ}
  {ε : ∀ v, Fin (d₂ v) → G v → ℂ} {ι : ∀ v, Fin (d₂ v) → ℕ}

lemma len_pos (hq : ∀ v, 2 ≤ q v) {n : V → ℕ} (m : ∀ v, Fin (n v) → ℕ) (β : ∀ v, Fin (n v)) : (0 : ℝ) < len q m β := by
  unfold len; exact_mod_cast Finset.prod_pos fun v _ => pow_pos (by have := hq v; omega) _

lemma trace_part (hq : ∀ v, 2 ≤ q v) (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v))
    (hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d₂ v) (ε v) (ι v))
    (hmul : ∀ v k k', ∀ f ∈ E v k, ∀ f' ∈ E v k', f * f' ∈ E v (k + k')) (hcj : ∀ v k, ∀ f ∈ E v k, star f ∈ E v k)
    (Y : ℝ) (hY : 1 ≤ Y) (hL : L + ⌈Y⌉₊ ≤ L₂) (ς : ℝ) (hς : 0 < ς) (S : ℝ) (hS : 0 < S)
    (hS₂ : ∑ β, ((len q ι β : ℕ) : ℝ) ^ (-ς) ≤ 2 * S)
    {dK : ℕ} (σ : (∀ v, Fin (d v)) ≃ Fin dK) (k : (∀ v, G v) → EuclideanSpace ℂ (Fin dK))
    (hk : ∀ x i, k x i = ((Real.sqrt (((len q j (σ.symm i) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) * conj (tb e (σ.symm i) x))
    (htr : ∀ (J : Type) [Fintype J] (S' : Submodule ℂ (EuclideanSpace ℂ (Fin dK × J))) (n : ℝ → ℝ),
      (∀ y > (0 : ℝ), (Module.finrank ℂ (Submodule.map S'.starProjection.toLinearMap (Submodule.span ℂ
        {v | ∃ a t, y ≤ ((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) / S ∧ v = EuclideanSpace.single (a, t) 1})) : ℝ) ≤ n y) →
      IntegrableOn n (Set.Ioc 0 1) →
      ∫ x, ∑ t, ‖S'.starProjection (tens (k x) (Pi.single t 1))‖ ^ 2 ∂Measure.pi μ ≤ ∫ y in Set.Ioc (0 : ℝ) 1, n y)
    (I : Type) [Fintype I] (𝒲 : Submodule ℂ (I → (∀ v, G v) → ℂ)) [Module.Finite ℂ 𝒲]
    (h𝒲 : ∀ w ∈ 𝒲, ∀ t, w t ∈ BoundedLengthSpan q E Y) :
    ∫ x, ∑ t, ‖(Submodule.span ℂ {y | ∃ x', ∃ w ∈ 𝒲, y = tens (k x') fun s => w s x'}).starProjection
        (tens (k x) (Pi.single t 1))‖ ^ 2 ∂Measure.pi μ ≤ 2 * Module.finrank ℂ 𝒲 * Y ^ ς := by
  set r : (∀ v, Fin (d₂ v)) → ℝ := fun β => Y ^ ς * ((len q ι β : ℕ) : ℝ) ^ (-ς) / S with hr
  have hr0 : ∀ β, 0 ≤ r β := fun β => by
    have := len_pos hq ι β; simp only [hr]; positivity
  obtain ⟨hint, hle⟩ := layer_cake (Module.finrank ℂ 𝒲) r hr0
  refine (htr I _ _ ?_ hint).trans (hle.trans ?_)
  · intro y hy
    set T := Submodule.span ℂ (Set.range fun β : {β // y ≤ r β} => tb ε β.1) with hTd
    have : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hT : ∀ a, y ≤ ((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) / S → ∀ w ∈ 𝒲, ∀ t,
        (fun x => conj (k x a * w t x)) ∈ T := by
      intro a ha w hw t
      have hfun : (fun x => conj (k x a * w t x)) =
          ((Real.sqrt (((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) / S) : ℝ) : ℂ) • (fun x => tb e (σ.symm a) x * conj (w t x)) := by
        funext x; rw [hk]; simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Pi.smul_apply, smul_eq_mul]; ring
      rw [hfun]; refine T.smul_mem _ ?_
      have hm := tensorBasis_mul_conj_mem_span q hq hgb hgb₂ hmul hcj Y hL (σ.symm a) (w t) (h𝒲 w hw t)
      refine Submodule.span_mono ?_ hm
      rintro _ ⟨β, hβ, rfl⟩
      refine ⟨⟨β, ?_⟩, rfl⟩
      have hβ' : ((len q ι β : ℕ) : ℝ) ≤ ((len q j (σ.symm a) : ℕ) : ℝ) * Y := hβ
      have hla := len_pos hq j (σ.symm a)
      have hlb := len_pos hq ι β
      have h1 : (((len q j (σ.symm a) : ℕ) : ℝ) * Y) ^ (-ς) ≤ ((len q ι β : ℕ) : ℝ) ^ (-ς) :=
        rpow_neg_anti hlb hβ' hς.le
      rw [Real.mul_rpow hla.le (by linarith)] at h1
      have h2 : Y ^ ς * Y ^ (-ς) = 1 := by rw [← Real.rpow_add (by linarith)]; simp
      show y ≤ Y ^ ς * ((len q ι β : ℕ) : ℝ) ^ (-ς) / S
      refine ha.trans ?_
      rw [div_le_div_iff_of_pos_right hS]
      have hYp : 0 ≤ Y ^ ς := by positivity
      calc ((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) = Y ^ ς * (((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) * Y ^ (-ς)) := by
            rw [mul_left_comm, h2, mul_one]
        _ ≤ Y ^ ς * ((len q ι β : ℕ) : ℝ) ^ (-ς) := mul_le_mul_of_nonneg_left h1 hYp
    have h1 := rank_le k 𝒲 (fun a => ((len q j (σ.symm a) : ℕ) : ℝ) ^ (-ς) / S) y T hT
    have h2 : Module.finrank ℂ T ≤ (Finset.univ.filter fun β => y ≤ r β).card := by
      refine (finrank_range_le_card _).trans ?_
      rw [Fintype.card_subtype]
    have h3 := h1.trans (Nat.mul_le_mul_left _ h2)
    exact_mod_cast h3
  · have : ∑ β, r β ≤ 2 * Y ^ ς := by
      simp only [hr]
      rw [← Finset.sum_div, ← Finset.mul_sum, div_le_iff₀ hS]
      have hYp : 0 ≤ Y ^ ς := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hS₂ hYp]
    have hD : (0 : ℝ) ≤ Module.finrank ℂ 𝒲 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hD]

end tr

end ArtinGaloisProofs.A6Kern
