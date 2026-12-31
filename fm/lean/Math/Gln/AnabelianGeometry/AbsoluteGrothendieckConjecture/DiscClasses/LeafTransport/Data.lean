import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.LeafTransport.Graph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Assembly.Representatives

namespace AbsoluteGrothendieck.DiscClassDeformation.Tr
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC CC' : Type} [NontriviallyNormedField CC] [NontriviallyNormedField CC']
  {m m' h R f : ℕ} {L : LeafModule₂ p CC m h R f} {L' : LeafModule₂ p CC' m' h R f} {φ0 : CC →+* CC'} {φ : PS m CC →+* PS m' CC'}

structure tr_H (L : LeafModule₂ p CC m h R f) (L' : LeafModule₂ p CC' m' h R f) (φ0 : CC →+* CC') (φ : PS m CC →+* PS m' CC') :
    Prop where
  hX : φ (MvPowerSeries.X 0) = MvPowerSeries.X 0
  w0 : L.w 0 = 1
  w0' : L'.w 0 = 1
  hC : ∀ c, φ (MvPowerSeries.C c) = MvPowerSeries.C (φ0 c)
  hE : ∀ g, φ (WeightedEulerOperator L.w g) = WeightedEulerOperator L'.w (φ g)
  hT : ∀ i j, L'.T i j = φ (L.T i j)
  hd : ∀ i, L'.d i = φ (L.d i)
  hρ : ∀ k i, L'.ρ k i = φ (L.ρ k i)

variable (H : tr_H L L' φ0 φ)

def vectorsRelatedByGraph (ψ : Fin R → LeafSeriesFractionField m CC) (ψ' : Fin R → LeafSeriesFractionField m' CC') : Prop := ∀ i, (ψ i, ψ' i) ∈ tr_G φ H.hX

theorem tr_sum {ι : Type} (S : Finset ι) (x : ι → LeafSeriesFractionField m CC) (x' : ι → LeafSeriesFractionField m' CC')
    (hx : ∀ i ∈ S, (x i, x' i) ∈ tr_G φ H.hX) : (∑ i ∈ S, x i, ∑ i ∈ S, x' i) ∈ tr_G φ H.hX := by
  rw [prod_mk_sum]
  exact (tr_G φ H.hX).sum_mem hx

theorem tr_mul {x y : LeafSeriesFractionField m CC} {x' y' : LeafSeriesFractionField m' CC'} (hx : (x, x') ∈ tr_G φ H.hX) (hy : (y, y') ∈ tr_G φ H.hX) :
    (x * y, x' * y') ∈ tr_G φ H.hX := (tr_G φ H.hX).mul_mem hx hy

theorem tr_sub {x y : LeafSeriesFractionField m CC} {x' y' : LeafSeriesFractionField m' CC'} (hx : (x, x') ∈ tr_G φ H.hX) (hy : (y, y') ∈ tr_G φ H.hX) :
    (x - y, x' - y') ∈ tr_G φ H.hX := (tr_G φ H.hX).sub_mem hx hy

theorem tr_d : vectorsRelatedByGraph H L.dK L'.dK := fun i => by
  unfold LeafModule₂.dK
  rw [H.hd]
  exact powerSeries_pair_mem_graph φ H.hX _

variable {ψ : Fin R → LeafSeriesFractionField m CC} {ψ' : Fin R → LeafSeriesFractionField m' CC'}

theorem minor_pair_mem_graph (hψ : vectorsRelatedByGraph H ψ ψ') (i j : Fin R) : (mn L ψ i j, mn L' ψ' i j) ∈ tr_G φ H.hX :=
  tr_sub H (tr_mul H (hψ i) (tr_d H j)) (tr_mul H (hψ j) (tr_d H i))

theorem vectorsRelatedByGraph_connection (hψ : vectorsRelatedByGraph H ψ ψ') : vectorsRelatedByGraph H (L.na ψ) (L'.na ψ') := fun i =>
  tr_mul H (tr_inv φ H.hX) (tr_sub H (eulerOperator_pair_mem_graph φ H.hX H.w0 H.w0' H.hE (hψ i))
    (tr_sum H _ _ _ fun l _ => tr_mul H (hψ l) (by rw [H.hT]; exact powerSeries_pair_mem_graph φ H.hX _)))

theorem tr_pow (hψ : vectorsRelatedByGraph H ψ ψ') (c : CC) (k : ℕ) : vectorsRelatedByGraph H (L.pol ((Polynomial.X - Polynomial.C c) ^ k) ψ)
    (L'.pol ((Polynomial.X - Polynomial.C (φ0 c)) ^ k) ψ') := by
  induction k with
  | zero => simpa only [pow_zero, connectionPolynomial_one] using hψ
  | succ n ih =>
    rw [pow_succ', pow_succ', connectionPolynomial_mul, connectionPolynomial_mul, pol_X_sub_C, pol_X_sub_C]
    exact fun i => tr_sub H (vectorsRelatedByGraph_connection H ih i) (tr_mul H (by rw [← H.hC]; exact powerSeries_pair_mem_graph φ H.hX _) (ih i))

theorem tr_W1 (hψ : vectorsRelatedByGraph H ψ ψ') (h1 : ψ ∈ L.W1) : ψ' ∈ L'.W1 := by
  rw [mem_W1] at h1 ⊢
  intro k
  have := tr_sum H Finset.univ _ _ fun i _ => tr_mul H (hψ i) (powerSeries_pair_mem_graph φ H.hX (L.ρ k i))
  rw [h1 k] at this
  simpa only [H.hρ] using tr_zero φ H.hX this

theorem vectorsRelatedByGraph_projection (U : Fin f → Fin R → PS m CC) (hψ : vectorsRelatedByGraph H ψ ψ') :
    vectorsRelatedByGraph H (pj L U ψ) (pj L' (fun k i => φ (U k i)) ψ') := fun j =>
  tr_sub H (hψ j) (tr_mul H (tr_inv φ H.hX) (tr_sum H _ _ _ fun k _ => tr_mul H
    (tr_sum H _ _ _ fun i _ => tr_mul H (hψ i) (by rw [H.hρ]; exact powerSeries_pair_mem_graph φ H.hX _)) (powerSeries_pair_mem_graph φ H.hX _)))

theorem tr_single (j : Fin R) : vectorsRelatedByGraph H (Pi.single j 1) (Pi.single j 1) := fun i => by
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_same, Pi.single_eq_same]
    exact (tr_G φ H.hX).one_mem
  · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
    exact (tr_G φ H.hX).zero_mem

include H in
theorem tr_StD {r : Fin (m + 1) → ℝ} {r' : Fin (m' + 1) → ℝ} (hH : ∀ g K, HLe L.β r g K → HLe L'.β r' (φ g) K)
    {hh : Fin R → PS m CC} {U : Fin f → Fin R → PS m CC} (hD : StD L r hh U) (hS : ExistsDiscData L' r') :
    StD L' r' (fun i => φ (hh i)) fun k i => φ (U k i) := by
  obtain ⟨_, _, d⟩ := hS
  refine ⟨d.rg, d.w0, d.holT, d.hold, d.holρ, fun i => (hD.coeffHolomorphic i).elim fun K hK => ⟨K, hH _ _ hK⟩,
    fun k i => (hD.holU k i).elim fun K hK => ⟨K, hH _ _ hK⟩, d.auxiliaryDerivationDatum, d.dρ, d.ρth, ?_, fun k l => ?_⟩
  · simp only [H.hd, ← map_mul, ← map_sum, hD.hd, H.hX]
  · simp only [H.hρ, ← map_mul, ← map_sum, hD.hU]
    split_ifs
    · exact H.hX
    · exact map_zero _

end
end AbsoluteGrothendieck.DiscClassDeformation.Tr
