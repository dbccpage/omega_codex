import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Jets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.IntegralRootPolynomial

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Finsupp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

def k1_A : Module.End CC (Fin R → PS m CC) where
  toFun v := fun r => WeightedEulerOperator L.w (v r) + ∑ l, L.T r l * v l
  map_add' x y := by
    funext r
    simp only [Pi.add_apply, seriesEuler_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    funext r
    simp only [Pi.smul_apply, seriesEuler_smul, mul_smul_comm, RingHom.id_apply, smul_add, Finset.smul_sum]

theorem k1_A_apply (v : Fin R → PS m CC) (r : Fin R) : k1_A L v r = WeightedEulerOperator L.w (v r) + ∑ l, L.T r l * v l := rfl

theorem k1_A_smul (g : PS m CC) (v : Fin R → PS m CC) : k1_A L (g • v) = WeightedEulerOperator L.w g • v + g • k1_A L v := by
  funext r
  simp only [k1_A_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, seriesEuler_mul, mul_add, Finset.mul_sum,
    mul_left_comm _ g]
  ring

def k1_S (j : ℕ) : Submodule CC (Fin R → PS m CC) where
  carrier := {v | ∃ q : Fin f → PS m CC, ∀ r, (v - ∑ k, q k • L.ρ k) r ∈ k1_J m CC j}
  zero_mem' := ⟨0, fun r => by simp⟩
  add_mem' := by
    rintro x y ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', fun r => ?_⟩
    have := add_mem (hq r) (hq' r)
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.sub_apply] at this ⊢
    convert this using 1
    ring
  smul_mem' := by
    rintro c x ⟨q, hq⟩
    refine ⟨fun k => C c * q k, fun r => ?_⟩
    have := Ideal.mul_mem_left _ (C c) (hq r)
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, mul_sub,
      Finset.mul_sum, mul_assoc] at this ⊢
    exact this

theorem k1_S_smul {j : ℕ} (g : PS m CC) {x : Fin R → PS m CC} (hx : x ∈ k1_S L j) : g • x ∈ k1_S L j := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨fun k => g * q k, fun r => ?_⟩
  have := Ideal.mul_mem_left _ g (hq r)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
    mul_assoc] at this ⊢
  exact this

theorem k1_S_J {j : ℕ} {x : Fin R → PS m CC} (hx : ∀ r, x r ∈ k1_J m CC j) : x ∈ k1_S L j :=
  ⟨0, fun r => by simpa using hx r⟩

theorem k1_S_ρ (j : ℕ) (q : Fin f → PS m CC) : ∑ k, q k • L.ρ k ∈ k1_S L j := ⟨q, fun r => by simp⟩

theorem k1_S_mono {j k : ℕ} (hk : j ≤ k) : k1_S L k ≤ k1_S L j := by
  rintro x ⟨q, hq⟩
  exact ⟨q, fun r => k1_J_mono hk (hq r)⟩

theorem k1_A_J {j : ℕ} {x : Fin R → PS m CC} (hx : ∀ r, x r ∈ k1_J m CC j) (r : Fin R) :
    k1_A L x r ∈ k1_J m CC j :=
  add_mem (seriesEuler_mem_jetIdeal _ (hx r)) (sum_mem fun l _ => Ideal.mul_mem_left _ _ (hx l))

def k1_St : Prop := ∀ k, ∃ μ : PS m CC, k1_A L (L.ρ k) = μ • L.ρ k

theorem k1_A_ρ (hρ : k1_St L) (j : ℕ) (q : Fin f → PS m CC) : k1_A L (∑ k, q k • L.ρ k) ∈ k1_S L j := by
  choose μ hμ using hρ
  have : k1_A L (∑ k, q k • L.ρ k) = ∑ k, (WeightedEulerOperator L.w (q k) + q k * μ k) • L.ρ k := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [k1_A_smul, hμ, add_smul, mul_smul]
  rw [this]
  exact k1_S_ρ L j _

theorem k1_A_S (hρ : k1_St L) (j : ℕ) : ∀ x ∈ k1_S L j, k1_A L x ∈ k1_S L j := by
  rintro x ⟨q, hq⟩
  have := add_mem (k1_S_J L (k1_A_J L hq)) (k1_A_ρ L hρ j q)
  rwa [← map_add, sub_add_cancel] at this

theorem k1_Kl_top (hρ : k1_St L) (j : ℕ)
    (he : ∀ r, Pi.single r 1 ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j)) (y : Fin R → PS m CC) :
    y ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j) := by
  have h1 : ∀ r (g : PS m CC), g • (Pi.single r 1 : Fin R → PS m CC) ∈
      k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j) := by
    intro r g
    have hm : ∀ I : Fin (m + 1) →₀ ℕ, (monomial I (1 : CC) : PS m CC) • (Pi.single r 1 : Fin R → PS m CC) ∈
        k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j) := fun I =>
      k1_Kl_shift (k1_A L) _ _ ((LinearMap.lsmul (PS m CC) _ (monomial I (1 : CC))).restrictScalars CC)
        (∑ i, L.w i * (I i : ℤ)) (fun x hx => k1_S_smul L _ hx) (fun x => by
          show k1_A L ((monomial I (1 : CC) : PS m CC) • x) = (monomial I (1 : CC) : PS m CC) • k1_A L x +
            ((∑ i, L.w i * (I i : ℤ) : ℤ) : CC) • (monomial I (1 : CC) : PS m CC) • x
          rw [k1_A_smul, seriesEuler_monomial, smul_assoc, add_comm]) (he r)
    rw [← sub_add_cancel g (∑ I ∈ (finite_of_degree_lt (σ := Fin (m + 1)) j).toFinset,
      coeff I g • (monomial I (1 : CC) : PS m CC)), add_smul]
    refine add_mem ⟨∅, ?_⟩ ?_
    · simp only [integerRootPolynomial, Finset.prod_empty, map_one, Module.End.one_apply]
      exact k1_S_J L fun i => Ideal.mul_mem_right _ _ (k1_J_trunc j g)
    · rw [Finset.sum_smul]
      exact sum_mem fun I _ => by rw [smul_assoc]; exact Submodule.smul_mem _ _ (hm I)
  have h2 : y = ∑ r, y r • (Pi.single r 1 : Fin R → PS m CC) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h2]
  exact sum_mem fun r _ => h1 r _

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
