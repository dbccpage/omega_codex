import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Rank.Existence
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.ProductFormula.Defs
import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.ProductFormula.LocalFunctional

open Finset Tensor Real Filter Topology Discrete NumberField IsDedekindDomain
open Fintype (card)
open scoped NNReal Classical

namespace Gaussian

open Layout Label

section Array

variable {O κ ι : Type} [NormedDomain O] [Fintype κ] [Fintype ι] {n : ℕ} {m : Matrix κ ι O}
  {F : GeodesicFunctional O} {σ : ValuedPoint O} {G : F.WithRates σ} {S : Stage}
  {b : κ → PartitionProfile × ℝ} {a : ι → PartitionProfile × ℝ} {z δ η B : ℝ}

theorem arraySize_le_of_localFunctional (extension : ∀ a, G.1 (σ.baseChange a) = F a)
    {u : ValuedPoint O}
    (G' : F.LocalFunctional u) : arraySize S b a m G'.withRates ≤ arraySize S b a m G := by
  refine arraySize_le_of_blockSize_le m _ (arraySize_nonneg ..) fun n x => ?_
  grw [← blockSize_le_pow m G x]
  refine mul_le_mul_of_nonneg_left (ciSup_le fun P => ?_) (exp_nonneg _)
  exact ((G'.le (restrict _ _ P)).trans_eq (extension _).symm).trans (apply_restrict_le_size _ P)

theorem blockSize_le_pow_mul_exp (hz : 0 < z) (le : arraySize S b a m G ≤ z + B)
    (x : Fin n → κ × ι × Patterns S) : blockSize b a m G x ≤ z ^ n * exp (n / z * B) := by
  have tangent : z + B ≤ z * exp (B / z) := by
    grw [← add_one_le_exp, mul_add_one, mul_div_cancel₀ _ hz.ne', add_comm]
  calc _ ≤ arraySize S b a m G ^ n := blockSize_le_pow ..
    _ ≤ (z * exp (B / z)) ^ n := pow_le_pow_left₀ (arraySize_nonneg ..) (le.trans tangent) n
    _ = _ := by rw [mul_pow, ← exp_nat_mul, div_mul_comm, mul_comm _ (n : ℝ)]

variable {h : κ → ℝ} {c : ι → ℝ} (rows : ∀ j, ∑ i, ‖m j i‖ ≤ exp (h j))
  (columns : ∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i))
include rows columns

theorem sum_norm_blockCoeff_le {A : Type} [Fintype A] {x : Fin n → κ × ι × A} {H C : ℝ} (hC : 0 ≤ C)
    (rows_le : ∑ l, h (x l).1 ≤ H) (columns_le : ∑ l, c (x l).2.1 ≤ C) :
    ∑ y, ‖blockCoeff x m y‖ ≤ exp (H + C + logCardMinRowsColumns x) := by
  let u (s : κ × ι × A) := ‖m s.1 s.2.1‖ / exp (h s.1)
  have factor (y : Block x) : ‖blockCoeff x m y‖ ≤ exp H * ∏ l, u (y.1 l) := by
    have same : ∑ l, h (y.1 l).1 = ∑ l, h (x l).1 := y.row.sum_comp (h ·.1)
    grw [← rows_le, prod_div_distrib, ← exp_sum, same, mul_div_cancel₀ _ (exp_ne_zero _)]
    exact Finset.norm_prod_le ..
  have count {α : Type} [Fintype α] [DecidableEq α] (f : _ → α)
      (k : Block x → Rearrangement (f ∘ x))
      (hk : ∀ y l, f (y.1 l) = (k y).1 l) (g : α → ℝ) (total : ∑ l, g (f (x l)) ≤ C)
      (le : ∀ v, ∑ s with f s = v, u s ≤ exp (g v)) :
      ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (Rearrangement (f ∘ x)))) := by
    have fibre (w) : ∑ y with k y = w, ∏ l, u (y.1 l) ≤ exp C :=
      calc _ ≤ ∏ l, ∑ s with f s = w.1 l, u s := by
            rw [prod_univ_sum]
            exact sum_le_sum_of_injOn (·.1) Subtype.val_injective.injOn
              (by simp +contextual [image_subset_iff, hk]) (fun _ _ => le_rfl) (by intros; positivity)
        _ ≤ exp (∑ l, g (w.1 l)) := by grw [le, exp_sum]
        _ ≤ exp C := exp_le_exp.2 ((w.sum_comp g).trans_le total)
    grw [← sum_fiberwise _ k, fibre, sum_const, nsmul_eq_mul', exp_add, ← le_exp_log, card_univ]
  have byRows := count row Block.row (fun _ _ => rfl) 0 (by simpa) fun v => by
    simpa [u, sum_filter, Fintype.sum_prod_type, Prod.ext_iff, ite_and, ← sum_div,
      div_le_one (exp_pos _)] using rows v.1
  have byColumns := count Prod.snd Block.column (fun _ _ => rfl) (c ·.1) columns_le fun v => by
    simpa [u, sum_filter, Fintype.sum_prod_type (α₁ := κ)] using columns v.1
  have both : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + logCardMinRowsColumns x) := by
    rw [← min_add_add_left, exp_monotone.map_min]
    exact le_min byRows byColumns
  grw [factor, ← mul_sum, both, ← exp_add, add_assoc]

theorem eventually_exists_sum_sub_arraySize_lt [F.IsCurved] [F.IsHomogeneous] [Nonempty κ]
    (hF : F.ObeysLiouville) (extension : ∀ a, G.1 (σ.baseChange a) = F a)
    (𝒱 : WeightedValuedPoints O) (price : 0 < 𝒱.massCoeff) (hδ : 0 < δ)
    (hη : 0 < η) (hz : 0 < z) {N : (κ → ℝ) → (ι → ℝ) → ℝ}
    (limit : ∀ d e, HasArrayRank (fun _ => G) (0, d ·)
      (fun i => ((a i).1, (a i).2 + e i)) m (N d e))
    (lt : z < N 0 0) (raiseRows : N (δ • h) 0 < z + δ * B) (raiseColumns : N 0 c < z + η) :
    ∀ᶠ S in stageUltrafilter₂, ∃ G : ∀ i, F.LocalFunctional (𝒱.valuedPoint i),
      ∑ i, 𝒱.weight i * (z - arraySize S 0 a m (G i).withRates) < 𝒱.massCoeff * (B + 2 * η) := by
  obtain ⟨k, rate, corner, flats⟩ := exists_localFunctional_size_spread_le 𝒱 hF
  set l := 𝒱.massCoeff
  filter_upwards
    [eventually_exists_lt_size_spread (F := F) corner (ε := l * η / z) (by positivity) 0 a m,
    (limit ..).eventually_const_lt lt, (limit ..).eventually_le_const raiseRows,
    (limit ..).eventually_le_const raiseColumns] with S spreads lt raiseRows raiseColumns
  obtain ⟨n, x, large⟩ : ∃ (n : ℕ) (x : Fin n → _), z ^ n < blockSize 0 a m G x := by
    simpa using! mt (arraySize_le_of_blockSize_le m G hz.le) lt.not_ge
  let s := n / z
  have factor {d : κ → ℝ} {e : ι → ℝ} {X}
      (le : arraySize S (0, d ·) (fun i => ((a i).1, (a i).2 + e i)) m G ≤ z + X) :
      ∑ l, (d (x l).1 + e (x l).2.1) ≤ s * X := by
    set D := ∑ l, (d (x l).1 + e (x l).2.1)
    have raised : blockWeight F (0, d ·) (fun i => ((a i).1, (a i).2 + e i)) x =
        exp D * blockWeight F 0 a x := by
      rw [← exp_add, ← sum_add_distrib]
      exact congrArg exp (sum_congr rfl fun _ _ => by simp [logWeight]; ring)
    refine exp_le_exp.1 (le_of_mul_le_mul_right ?_ (pow_pos hz n))
    calc exp D * z ^ n ≤ exp D * blockSize 0 a m G x := by grw [large]
      _ ≤ _ := by simpa only [blockSize, raised, mul_assoc, mul_comm (z ^ n)] using!
          blockSize_le_pow_mul_exp hz le x
  have rows_le : ∑ l, h (x l).1 ≤ s * B := by
    simpa [← mul_sum, mul_left_comm s, hδ] using factor raiseRows
  have columns_le : ∑ l, c (x l).2.1 ≤ s * η := by simpa using factor raiseColumns
  let μ := blockCoeff x m
  let M := logCardMinRowsColumns x
  have mass : ∑ y, ‖μ y‖ ≤ exp (s * B + s * η + M) :=
    sum_norm_blockCoeff_le rows columns (by positivity) rows_le columns_le
  let E := blockLayout 0 a x
  let weight := blockWeight F 0 a x
  obtain ⟨ζ, hζ⟩ : ∃ ζ, weight * exp ζ = z ^ n :=
    ⟨log (z ^ n / weight), by rw [exp_log (by positivity)]; field⟩
  have above : exp ζ < E.size F μ := by
    refine (lt_of_mul_lt_mul_left (hζ.trans_lt large) (exp_nonneg _)).trans_eq ?_
    exact iSup_congr fun P => extension (E.restrict μ P)
  obtain ⟨P, spreads⟩ := spreads n x ζ above
  obtain ⟨G', bound⟩ := flats ⟨E.partitionAt.restrict P, μ⟩
  let Z (i) := arraySize S 0 a m (G' i).withRates
  have small (i) : (G' i).1 (E.restrict ((𝒱.valuedPoint i).hom ∘ μ) P) ≤
      exp (ζ - s * (z - Z i)) := by
    refine (apply_restrict_le_size ..).trans (le_of_mul_le_mul_left (a := weight) ?_ (exp_pos _))
    calc blockSize 0 a m (G' i).withRates x
      _ ≤ z ^ n * exp (s * -(z - Z i)) := blockSize_le_pow_mul_exp hz (by simp [Z]) x
      _ = _ := by rw [← hζ, mul_assoc, ← exp_add, mul_neg, ← sub_eq_add_neg]
  replace bound : ζ + (l * M - n * (l * η / z)) <
      ∑ i, 𝒱.weight i * (ζ - s * (z - Z i)) + l * (s * B + s * η + M) :=
    exp_lt_exp.1 ((rate ▸ spreads).trans_le (bound _ _ mass small))
  have mean : ∑ i, 𝒱.weight i * (ζ - s * (z - Z i)) = ζ - s * ∑ i, 𝒱.weight i * (z - Z i) := by
    simp [mul_sub _ ζ, ← sum_mul, mul_left_comm _ s, ← mul_sum]
  refine ⟨G', lt_of_mul_lt_mul_left ?_ (show 0 ≤ s by positivity)⟩
  linear_combination bound + mean

end Array

theorem exists_gaussianRank_sum_loss_le (K : Type) [Field K] [NumberField K] :
    ∃ N : GaussianRank K, ∀ {P : Finset (HeightOneSpectrum (𝓞 K))}, P.Nonempty →
      ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] [Nonempty ρ] {v : Matrix ρ κ (𝓞 K)} {p} {t : ℝ≥0}
      {h : ρ → ℝ} {c : κ → ℝ} {z δ η B : ℝ}, 0 < t → 0 < δ → 0 < η →
      (∀ j, v.rowNorm j ≤ exp (h j)) → (∀ i, ∑ j, house (v j i : K) / exp (h j) ≤ exp (c i)) →
      let Z (d : ρ → ℝ) (e : κ → ℝ) :=
        N.rank (0, d ·) (fun i => ((p i).1, (p i).2 + e i)) (v.mapAlgebraMap K)
      z ∈ Set.Ioo 0 (Z 0 0) → Z (δ • h) 0 < z + δ * B → Z 0 c < z + η →
      ∃ L : RankFamily K, (L.rank, L.scale) = (N, t) ∧ ∑ 𝔭 ∈ P,
        𝔭.normalizedLogNorm * (z - (L.rankAt 𝔭).rank 0 p (v.mapAlgebraMap _)) ≤
          t * (B + 2 * η) := by
  obtain ⟨F, _, _, hF : F.ObeysLiouville⟩ := exists_obeysLiouville (𝓞 K)
  obtain ⟨w₀, abv_eq⟩ :=
    exists_valuedPoint_abv_eq_valuation (O := K) (K := K) 1 Valuation.one_apply_le_one
  have trivial : (w₀.comap (𝓞 K)).HasOrder 0 := fun a ha => by
    simp [abv_eq, Valuation.one_apply_of_ne_zero, ha]
  obtain ⟨G₀, extension⟩ := F.exists_localFunctional_eq trivial hF
  let N := profileRank (σ := w₀) (fun _ => G₀.withRates)
  refine ⟨N, ?_⟩
  intro P hP ρ ι _ _ _ v p t h c z δ η B ht hδ hη rows columns Z ⟨hz, lt⟩ raiseRows raiseColumns
  have limit (b a) : HasArrayRank (fun _ => G₀.withRates) b a v (N.rank b a (v.mapAlgebraMap K)) :=
    tendsto_arraySize.congr fun _ => (arraySize_comap (σ := w₀) ..).symm
  choose w hw using fun 𝔭 => exists_valuedPoint_hasOrder (K := K) (t := t) (AlgebraicClosure K) 𝔭 ht
  let Flat (𝔭) := F.LocalFunctional ((w 𝔭).comap (𝓞 K))
  let loss (𝔭) (G : Flat 𝔭) (S) :=
    𝔭.normalizedLogNorm * (z - arraySize (σ := w 𝔭) S 0 p (v.mapAlgebraMap _) G.withRates)
  have late {Q : Finset (HeightOneSpectrum (𝓞 K))} (hQ : Q.Nonempty) :
      ∀ᶠ S in stageUltrafilter₂, ∃ G : ∀ 𝔭 : Q, Flat 𝔭.1, ∑ 𝔭, loss _ (G 𝔭) S ≤ t * (B + 2 * η) := by
    obtain ⟨W, total⟩ : ∃ W, ∑ 𝔭 ∈ Q, 𝔭.normalizedLogNorm = W := ⟨_, rfl⟩
    have pos : 0 < W := total ▸ sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) hQ
    let 𝒱 : WeightedValuedPoints (𝓞 K) := .ofPrimes ht hw total pos
    have price : 0 < 𝒱.massCoeff := mul_pos (inv_pos.2 pos) ht
    have sizes : ∀ᶠ S in stageUltrafilter₂, ∃ G : ∀ 𝔭 : Q, Flat 𝔭.1, ∑ 𝔭 : Q,
        𝒱.weight 𝔭 * (z - arraySize S 0 p v (G 𝔭).withRates) < 𝒱.massCoeff * (B + 2 * η) :=
      eventually_exists_sum_sub_arraySize_lt (G := G₀.withRates) rows columns hF extension 𝒱 price
        hδ hη hz (fun _ _ => limit ..) lt raiseRows raiseColumns
    filter_upwards [sizes] with S ⟨G, hG⟩
    have mean : W⁻¹ * ∑ 𝔭, loss _ (G 𝔭) S ≤ W⁻¹ * (t * (B + 2 * η)) := by
      simpa only [loss, ← arraySize_comap, mul_sum, ← mul_assoc] using! hG.le
    exact ⟨G, le_of_mul_le_mul_left mean (inv_pos.2 pos)⟩
  have nonempty (𝔭) : Nonempty (Flat 𝔭) := by
    obtain ⟨S, G, -⟩ := (late (singleton_nonempty 𝔭)).exists
    exact ⟨G ⟨𝔭, mem_singleton_self 𝔭⟩⟩
  have all : ∀ᶠ S in stageUltrafilter₂, ∃ G : ∀ 𝔭, Flat 𝔭, ∑ 𝔭 ∈ P, loss 𝔭 (G 𝔭) S ≤ t * (B + 2 * η) := by
    filter_upwards [late hP] with S ⟨G, le⟩
    obtain ⟨G, rfl⟩ := Subtype.exists_pi_extension G
    exact ⟨G, (sum_coe_sort ..).ge.trans le⟩
  obtain ⟨G, small⟩ : ∃ G : Stage → ∀ 𝔭, Flat 𝔭,
      ∀ᶠ S in stageUltrafilter₂, ∑ 𝔭 ∈ P, loss 𝔭 (G S 𝔭) S ≤ t * (B + 2 * η) := all.choice
  let M (𝔭) := profileRank (σ := w 𝔭) fun S => (G S 𝔭).withRates
  have below (𝔭) {ρ ι : Type} [Fintype ρ] [Fintype ι] (m : Matrix ρ ι (𝓞 K))
      (q : ι → PartitionProfile × ℝ) :
      (M 𝔭).rank 0 q (m.mapAlgebraMap _) ≤ N.rank 0 q (m.mapAlgebraMap K) := by
    refine le_of_tendsto_of_tendsto' tendsto_arraySize tendsto_arraySize fun S => ?_
    rw [← arraySize_comap, ← arraySize_comap]
    exact arraySize_le_of_localFunctional extension (G S 𝔭)
  let L : RankFamily K :=
    { scale := t
      rank := N
      rankAt := M
      hasOrderGE 𝔭 a := hasOrderGE_profileRank _ t fun ne => (hw 𝔭 a (ne_zero_of_map ne)).le
      dilationSlope_le 𝔭 _ _ _ _ m q :=
        div_le_div_of_nonneg_right (sub_le_sub_right (below 𝔭 m (t • q)) _) t.2 }
  have converges : Tendsto (fun S => ∑ 𝔭 ∈ P, loss 𝔭 (G S 𝔭) S) stageUltrafilter₂
      (𝓝 (∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * (z - (M 𝔭).rank 0 p (v.mapAlgebraMap _)))) :=
    tendsto_finsetSum P fun 𝔭 _ => (tendsto_arraySize.const_sub z).const_mul _
  exact ⟨L, rfl, le_of_tendsto converges small⟩

end Gaussian
