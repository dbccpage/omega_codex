import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory.Glue
open RankinSelbergTheory (G)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]

theorem mk_fin {d : ℕ} {S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop} {wt : H → ℝ} {t₀ : ℂ} {P : Set H} {δ : ℝ}
    {A B : Type} [Fintype A] [Fintype B] (L : A → (H → ℂ) → H → ℂ) (ε : A → ℝ)
    (a : A → ℂ → Vec d →L[ℂ] Vec d) (e : B → H → ℂ)
    (h1 : ∀ i, IsWeightedOperator wt P (L i) (ε i)) (h2 : ∀ i, AnalyticAt ℂ (a i) t₀) (h3 : ∑ i, ε i * ‖a i t₀‖ ≤ δ)
    (h4 : ∀ x, Measurable (e x) ∧ ∃ b, ∀ y ∈ P, ‖e x y‖ ≤ b * wt y)
    (h5 : ∀ᶠ t in 𝓝 t₀, ∀ ψ, S t ψ → (∀ w, MemWeightedSpace wt (ψ w)) → ∀ w, ∃ c : B → ℂ, ∀ y ∈ P,
      ψ w y - ∑ i, L i (ψ (a i t w)) y = ∑ x, c x * e x y) : HasLocalParametrix S wt t₀ P δ := by
  let eA := Fintype.equivFin A
  let eB := Fintype.equivFin B
  refine ⟨_, fun x => L (eA.symm x), fun x => ε (eA.symm x), fun x => a (eA.symm x), _, fun x => e (eB.symm x),
    fun x => h1 _, fun x => h2 _, ?_, fun x => h4 _, ?_⟩
  · rw [Equiv.sum_comp eA.symm (fun i => ε i * ‖a i t₀‖)]
    exact h3
  · filter_upwards [h5] with t ht ψ hS hE w
    obtain ⟨c, hc⟩ := ht ψ hS hE w
    refine ⟨fun x => c (eB.symm x), fun y hy => ?_⟩
    rw [Equiv.sum_comp eA.symm (fun i => L i (ψ (a i t w)) y), Equiv.sum_comp eB.symm (fun x => c x * e x y)]
    exact hc y hy

def partitionPiece {k : ℕ} (f : ℕ → H × Fin k) (N : H → ℕ) (i : Fin k) (F : H → ℂ) (g : H) : ℂ :=
  if (f (N g)).2 = i then F ((f (N g)).1 * g) else 0

theorem cut_meas {k : ℕ} {f : ℕ → H × Fin k} {N : H → ℕ} (hN : Measurable N)
    (hf : ∀ m, Measurable fun g : H => (f m).1 * g) (i : Fin k) {F : H → ℂ} (hF : Measurable F) :
    Measurable (partitionPiece f N i F) := by
  have h : Measurable fun p : ℕ × H => if (f p.1).2 = i then F ((f p.1).1 * p.2) else 0 := by
    refine measurable_from_prod_countable_right fun m => ?_
    by_cases hm : (f m).2 = i
    · simp only [hm, if_true]
      exact hF.comp (hf m)
    · simp only [hm, if_false]
      exact measurable_const
  exact h.comp (hN.prodMk measurable_id)

theorem sum_one {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] (i₀ : Fin k) (Φ : ∀ i, ι i → ℂ) :
    ∑ p : (Σ i, ι i), (if i₀ = p.1 then Φ p.1 p.2 else 0) = ∑ j, Φ i₀ j := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single i₀]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem glue_gen {d : ℕ} {S : ℂ → (Vec d →ₗ[ℂ] (H → ℂ)) → Prop} {wt : H → ℝ} {t₀ : ℂ} {k : ℕ}
    {P : Fin k → Set H} {δ : Fin k → ℝ} (f : ℕ → H × Fin k)
    (hf : ∀ m, Measurable fun g : H => (f m).1 * g)
    (hinv : ∀ t ψ, S t ψ → ∀ w m g, ψ w ((f m).1 * g) = ψ w g)
    (hpos : ∀ g, 0 < wt g) (hwt : ∀ m g, wt ((f m).1 * g) = wt g)
    (hP : ∀ i, MeasurableSet (P i)) (hc : ∀ g, ∃ m, (f m).1 * g ∈ P (f m).2)
    (hL : ∀ i, HasLocalParametrix S wt t₀ (P i) (δ i)) : HasLocalParametrix S wt t₀ Set.univ (∑ i, δ i) := by
  choose kk L ε a l e hW hA hs he hev using hL
  have hN : Measurable fun g => Nat.find (hc g) :=
    measurable_find hc fun m => (hf m) (hP (f m).2)
  set N : H → ℕ := fun g => Nat.find (hc g) with hNdef
  have hNs : ∀ g, (f (N g)).1 * g ∈ P (f (N g)).2 := fun g => Nat.find_spec (hc g)
  have hmem : ∀ (i : Fin k) y, (f (N y)).2 = i → (f (N y)).1 * y ∈ P i := fun i y h => h ▸ hNs y
  refine mk_fin (A := Σ i, Fin (kk i)) (B := Σ i, Fin (l i)) (fun p φ => partitionPiece f N p.1 (L p.1 p.2 φ))
    (fun p => ε p.1 p.2) (fun p => a p.1 p.2) (fun p => partitionPiece f N p.1 (e p.1 p.2)) ?_ (fun p => hA p.1 p.2) ?_ ?_ ?_
  · intro p
    have hw := hW p.1 p.2
    refine ⟨hw.pos, fun φ hφ => cut_meas hN hf _ (hw.meas φ hφ), ?_, ?_, ?_⟩
    · intro φ b hb y _
      have hb0 : 0 ≤ b :=
        le_of_mul_le_mul_right (by simpa using (norm_nonneg _).trans (hb.2 y)) (hpos y)
      by_cases h : (f (N y)).2 = p.1
      · have := hw.bd φ b hb _ (hmem _ y h)
        rw [hwt] at this
        simpa only [partitionPiece, h, if_true] using this
      · simp only [partitionPiece, h, if_false, norm_zero]
        exact mul_nonneg (mul_nonneg hw.pos hb0) (hpos y).le
    · intro φ ψ hφ hψ y _
      by_cases h : (f (N y)).2 = p.1
      · simpa only [partitionPiece, h, if_true] using hw.add φ ψ hφ hψ _ (hmem _ y h)
      · simp [partitionPiece, h]
    · intro c φ hφ y _
      by_cases h : (f (N y)).2 = p.1
      · simpa only [partitionPiece, h, if_true] using hw.smul c φ hφ _ (hmem _ y h)
      · simp [partitionPiece, h]
  · rw [Fintype.sum_sigma]
    exact Finset.sum_le_sum fun i _ => hs i
  · intro p
    obtain ⟨hm, b, hb⟩ := he p.1 p.2
    refine ⟨cut_meas hN hf _ hm, |b|, fun y _ => ?_⟩
    by_cases h : (f (N y)).2 = p.1
    · have := hb _ (hmem _ y h)
      rw [hwt] at this
      simp only [partitionPiece, h, if_true]
      exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self b) (hpos y).le)
    · simp only [partitionPiece, h, if_false, norm_zero]
      exact mul_nonneg (abs_nonneg b) (hpos y).le
  · filter_upwards [eventually_all.2 hev] with t ht ψ hS hE w
    have hex := fun i => ht i ψ hS hE w
    choose c hc' using hex
    refine ⟨fun p => c p.1 p.2, fun y _ => ?_⟩
    have h1 : ∑ p : (Σ i, Fin (kk i)), partitionPiece f N p.1 (L p.1 p.2 (ψ (a p.1 p.2 t w))) y =
        ∑ j, L (f (N y)).2 j (ψ (a (f (N y)).2 j t w)) ((f (N y)).1 * y) :=
      sum_one (f (N y)).2 fun i j => L i j (ψ (a i j t w)) ((f (N y)).1 * y)
    have h2 : ∑ p : (Σ i, Fin (l i)), c p.1 p.2 * partitionPiece f N p.1 (e p.1 p.2) y =
        ∑ j, c (f (N y)).2 j * e (f (N y)).2 j ((f (N y)).1 * y) := by
      simp only [partitionPiece, mul_ite, mul_zero]
      exact sum_one (f (N y)).2 fun i j => c i j * e i j ((f (N y)).1 * y)
    rw [h1, h2]
    have := hc' (f (N y)).2 _ (hNs y)
    rwa [hinv t ψ hS w] at this
end gen
end IsobaricSumTheory.Glue
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RankinSelbergTheory (G)
theorem glue_main : IsobaricSumTheory.Glue := by
  intro K _ _ n d S wt t₀ k P δ hS hpos hwt hP hc hL
  obtain ⟨γ₀, i₀, -⟩ := hc 1
  have hK : Countable K := by
    let b := Module.finBasis ℚ K
    exact b.equivFun.toEquiv.injective.countable
  have hM : Countable (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Countable (Fin n → Fin n → K))
  have hG : Countable (GL (Fin n) K) := Function.Injective.countable (f := fun x : GL (Fin n) K => x.val) Units.val_injective
  have hne : Nonempty (GL (Fin n) K × Fin k) := ⟨(γ₀, i₀)⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat (GL (Fin n) K × Fin k)
  refine Glue.glue_gen (fun m => (rationalToAdelicGL₄ K _ (u m).1, (u m).2)) (fun m => ?_) (fun t ψ h w m g => hS t ψ h w _ g)
    hpos (fun m g => hwt _ g) hP (fun g => ?_) hL
  · exact (continuous_const.mul continuous_id).measurable
  · obtain ⟨γ, i, h⟩ := hc g
    obtain ⟨m, hm⟩ := hu (γ, i)
    refine ⟨m, ?_⟩
    simpa [hm] using h
end IsobaricSumTheory
end
