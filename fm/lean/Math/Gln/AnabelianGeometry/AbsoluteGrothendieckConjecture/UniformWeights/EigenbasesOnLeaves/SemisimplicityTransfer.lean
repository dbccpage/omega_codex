import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.SemisimpleJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Main

namespace AbsoluteGrothendieck.UniformWeights.LC
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine AbsoluteGrothendieck.OpenSubgroupModule.Kos2 AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries
open AbsoluteGrothendieck.L0 (form shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
variable {m n h R f : ℕ}

theorem lc_fold (S : PS m ℂ_[p] →+* PS n CC) (L : LeafModule₂ p ℂ_[p] m h R f) (L' : LeafModule₂ p CC n h R f)
    (hE : ∀ g, S (WeightedEulerOperator L.w g) = WeightedEulerOperator L'.w (S g)) (hT : ∀ r l, L'.T r l = S (L.T r l)) (l : List ℤ)
    (v : Fin R → PS m ℂ_[p]) :
    (fun r => S (l.foldr (fun (u : ℤ) x => k1_A L x - (u : ℂ_[p]) • x) v r)) =
      l.foldr (fun (u : ℤ) x => k1_A L' x - (u : CC) • x) (fun r => S (v r)) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    funext r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul, k1_A_apply, map_sub, map_add, map_mul, map_sum, hE, hT,
      map_intCast]

theorem exists_nodup_foldr_mem_of_isSemisimpleOnAllJets (S : PS m ℂ_[p] →+* PS n CC) (L : LeafModule₂ p ℂ_[p] m h R f) (L' : LeafModule₂ p CC n h R f)
    (hE : ∀ g, S (WeightedEulerOperator L.w g) = WeightedEulerOperator L'.w (S g)) (hT : ∀ r l, L'.T r l = S (L.T r l))
    (hρ : ∀ k r, L'.ρ k r = S (L.ρ k r)) (hJ : ∀ j g, g ∈ k1_J m ℂ_[p] j → S g ∈ k1_J n CC j) (hS : IsSemisimpleOnAllJets L) (j : ℕ) :
    ∃ l : List ℤ, l.Nodup ∧ ∀ r,
      l.foldr (fun (u : ℤ) x => k1_A L' x - (u : CC) • x) (Pi.single r 1) ∈ k1_S L' j := by
  obtain ⟨l, hl, h⟩ := hS j
  refine ⟨l, hl, fun r => ?_⟩
  obtain ⟨c, hc⟩ := h (Pi.single r 1)
  have e : (fun i => S ((Pi.single r 1 : Fin R → PS m ℂ_[p]) i)) = Pi.single r 1 := by
    funext i
    simp only [Pi.single_apply]
    split_ifs
    · exact map_one S
    · exact map_zero S
  rw [← e, ← lc_fold S L L' hE hT]
  refine ⟨fun k => S (c k), fun i => ?_⟩
  have h1 := hJ _ _ (hc i)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul] at h1
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hρ]
  exact h1

theorem torsionPointLeafProperties_md [CharZero CC] (L : LeafModule₂ p CC n h R f) (u : Fin R → PS n CC) (hu : ∑ r, u r * L.d r = 0)
    (auxiliaryDerivationDatum : ∀ r, ∑ l, L.T l r * L.d l = WeightedEulerOperator L.w (L.d r)) (dρ : ∀ k, ∑ r, L.ρ k r * L.d r = 0)
    (ρth : ∀ k, ∃ μ : PS n CC, constantCoeff μ = 1 ∧
      ∀ r, WeightedEulerOperator L.w (L.ρ k r) + ∑ l, L.T r l * L.ρ k l = μ * L.ρ k r)
    (uni : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS n CC, ∀ l,
      ∑ i, u i * L.ρ l i = if l = k then L.d r else 0)
    (hd : ∃ r, L.d r ≠ 0)
    (ssl : ∀ j, ∃ l : List ℤ, l.Nodup ∧ ∀ r,
      l.foldr (fun (a : ℤ) x => k1_A (md L u) x - (a : CC) • x) (Pi.single r 1) ∈ k1_S (md L u) j) :
    torsionPointLeafProperties (md L u) := by
  have ρth' : ∀ k, ∃ μ : PS n CC, constantCoeff μ = 1 ∧
      ∀ r, WeightedEulerOperator (md L u).w ((md L u).ρ k r) + ∑ l, (md L u).T r l * (md L u).ρ k l = μ * (md L u).ρ k r := by
    intro k
    obtain ⟨μ, h0, h1⟩ := ρth k
    refine ⟨μ, h0, fun r => ?_⟩
    show WeightedEulerOperator L.w (L.ρ k r) + ∑ l, (L.T r l - u r * L.d l) * L.ρ k l = μ * L.ρ k r
    have h2 : ∑ l, u r * L.d l * L.ρ k l = u r * ∑ l, L.ρ k l * L.d l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h2, dρ, mul_zero, sub_zero, h1]
  have hρ : k1_St (md L u) := fun k => by
    obtain ⟨μ, -, h⟩ := ρth' k
    exact ⟨μ, funext h⟩
  refine ⟨fun r => ?_, dρ, ρth', uni, k1_lift _ hρ hd uni fun j r => ?_, ?_⟩
  · show ∑ l, (L.T l r - u l * L.d r) * L.d l = WeightedEulerOperator L.w (L.d r)
    have h2 : ∑ l, u l * L.d r * L.d l = L.d r * ∑ l, u l * L.d l := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [h2, hu, mul_zero, sub_zero, auxiliaryDerivationDatum]
  · obtain ⟨l, hl, h⟩ := ssl j
    exact ⟨l.toFinset, by rw [aeval_integerRootPolynomial_toFinset _ l hl]; exact h r⟩
  · obtain ⟨l, hl, h⟩ := ssl 1
    refine ⟨l, hl, fun x => ?_⟩
    have e : (fun r => C (x r) : Fin R → PS n CC) = ∑ r, x r • (Pi.single r 1 : Fin R → PS n CC) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply, smul_eq_C_mul]
    have h1 : l.foldr (fun (a : ℤ) x => k1_A (md L u) x - (a : CC) • x) (fun r => C (x r)) ∈ k1_S (md L u) 1 := by
      rw [← aeval_integerRootPolynomial_toFinset _ l hl, e, map_sum]
      exact sum_mem fun r _ => by
        rw [map_smul, aeval_integerRootPolynomial_toFinset _ l hl]
        exact Submodule.smul_mem _ _ (h r)
    obtain ⟨q, hq⟩ := h1
    refine ⟨fun k => constantCoeff (q k), fun r => ?_⟩
    have h2 := k1_J_one.mp (hq r)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, map_mul, k1_c0_fold,
      constantCoeff_C, sub_eq_zero] at h2
    exact h2

theorem lc_loc (L : LeafModule₂ p CC n h R f) (u : Fin R → PS n CC) {k : ℕ} {wt : Fin k → ℤ} (H : (md L u).Loc wt) :
    L.Loc wt := by
  obtain ⟨v, h1, h2, h3⟩ := H
  refine ⟨v, fun i => ⟨(h1 i).1, ?_⟩, h2, h3⟩
  have e : L.LeafThetaConnection (v i) = (md L u).LeafThetaConnection (v i) - (∑ l, v i l * ik (u l)) • L.dK := by
    funext r
    show EulerDerivationFractionField L.w (v i r) - ∑ l, v i l * ik (L.T l r) =
      EulerDerivationFractionField L.w (v i r) - ∑ l, v i l * ik (L.T l r - u l * L.d r) - (∑ l, v i l * ik (u l)) * ik (L.d r)
    simp only [map_sub, map_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    ring
  rw [e, sub_right_comm]
  exact sub_mem (h1 i).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end
end AbsoluteGrothendieck.UniformWeights.LC
