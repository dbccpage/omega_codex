import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LeafModuleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.EulerOperator

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  {m h : ℕ} {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} {r : Fin (m + 1) → ℝ} {A' : Set (Fin h → ℤ_[p])}

theorem character_add₂ (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (a b : Fin h → ℤ_[p]) :
    (br β (a + b) : PS m CC) = br β a * br β b := by
  rw [br, br, br, ← expSeries_add]; congr 1; funext i; exact hβ i a b

theorem character_zero₂ (hβ : ∀ i a b, β i (a + b) = β i a + β i b) : (br β 0 : PS m CC) = 1 := by
  rw [br, show (fun i => β i 0) = 0 from funext fun i => additiveForm_apply_zero hβ i]; exact expSeries_zero₂

theorem m0_Gen_nn (hG : Gen β r) : ∀ i, 0 ≤ r i := fun i => (hG i).1.le

theorem characterSumBound_sum (hr : ∀ i, 0 ≤ r i) {ι : Type} (s : Finset ι) (a : ι → Fin h → ℤ_[p]) (u : ι → PS m CC)
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ j ∈ s, a j ∈ A') (hu : ∀ j ∈ s, HasGaussNormLe r (u j) K) :
    DLe β A' r (∑ j ∈ s, br β (a j) * u j) K := by
  classical
  refine ⟨s.image a, fun b => ∑ j ∈ s.filter (fun j => a j = b), u j, ?_, ?_, ?_⟩
  · intro b hb; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb; exact ha j hj
  · rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := s.image a) (g := a)
      (fun j hj => Finset.mem_image_of_mem a hj)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  · intro b _; exact gaussLe_sum hr _ _ hK fun j hj => hu j (Finset.mem_filter.mp hj).1

theorem characterSumBound_character_mul {a : Fin h → ℤ_[p]} (ha : a ∈ A') {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    DLe β A' r (br β a * g) K := ⟨{a}, fun _ => g, by simpa using ha, by simp, by simpa using hg⟩

theorem character_mul_mem_characterSumFunctions {a : Fin h → ℤ_[p]} (ha : a ∈ A') {g : PS m CC} {K : ℝ} (hg : HasGaussNormLe r g K) :
    br β a * g ∈ CharacterSumFunctions β A' r := ⟨K, characterSumBound_character_mul ha hg⟩

theorem exists_nonneg_characterSumBound (hr : ∀ i, 0 ≤ r i) {f : PS m CC} {K : ℝ} (hf : DLe β A' r f K) :
    ∃ K', 0 ≤ K' ∧ DLe β A' r f K' := by
  obtain ⟨T, g, hT, rfl, hg⟩ := hf
  exact ⟨max K 0, le_max_right _ _, T, g, hT, rfl, fun a ha => gaussLe_mono (hg a ha) (le_max_left _ _)⟩

theorem add_mem_characterSumFunctions (hr : ∀ i, 0 ≤ r i) {f f' : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) (hf' : f' ∈ CharacterSumFunctions β A' r) :
    f + f' ∈ CharacterSumFunctions β A' r := by
  obtain ⟨K, hK, T, g, hT, rfl, hg⟩ := exists_nonneg_characterSumBound hr hf.choose_spec
  obtain ⟨K', hK', T', g', hT', rfl, hg'⟩ := exists_nonneg_characterSumBound hr hf'.choose_spec
  refine ⟨max K K', ?_⟩
  have := characterSumBound_sum (β := β) (A' := A') hr (T.disjSum T') (Sum.elim id id) (Sum.elim g g')
    (K := max K K') (le_max_of_le_left hK) ?_ ?_
  · rwa [Finset.sum_disjSum] at this
  · rintro (x | x) hx
    · exact hT x (Finset.inl_mem_disjSum.mp hx)
    · exact hT' x (Finset.inr_mem_disjSum.mp hx)
  · rintro (x | x) hx
    · exact gaussLe_mono (hg x (Finset.inl_mem_disjSum.mp hx)) (le_max_left _ _)
    · exact gaussLe_mono (hg' x (Finset.inr_mem_disjSum.mp hx)) (le_max_right _ _)

theorem neg_mem_characterSumFunctions {f : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) : -f ∈ CharacterSumFunctions β A' r := by
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  refine ⟨K, T, fun a => -g a, hT, ?_, fun a ha => gaussLe_neg (hg a ha)⟩
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring

theorem mul_mem_characterSumFunctions (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') {f f' : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) (hf' : f' ∈ CharacterSumFunctions β A' r) :
    f * f' ∈ CharacterSumFunctions β A' r := by
  obtain ⟨K, hK, T, g, hT, rfl, hg⟩ := exists_nonneg_characterSumBound hr hf.choose_spec
  obtain ⟨K', hK', T', g', hT', rfl, hg'⟩ := exists_nonneg_characterSumBound hr hf'.choose_spec
  refine ⟨K * K', ?_⟩
  have := characterSumBound_sum (β := β) (A' := A') hr (T ×ˢ T') (fun x => x.1 + x.2) (fun x => g x.1 * g' x.2)
    (mul_nonneg hK hK') (fun x hx => hadd _ (hT _ (Finset.mem_product.mp hx).1) _ (hT' _ (Finset.mem_product.mp hx).2))
    (fun x hx => gaussLe_mul hr (hg _ (Finset.mem_product.mp hx).1) (hg' _ (Finset.mem_product.mp hx).2))
  convert this using 1
  rw [Finset.sum_mul_sum, Finset.sum_product]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [character_add₂ hβ]; ring

def characterSumSubring (r : Fin (m + 1) → ℝ) (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') : Subring (PS m CC) where
  carrier := CharacterSumFunctions β A' r
  mul_mem' := mul_mem_characterSumFunctions hr hβ hadd
  add_mem' := add_mem_characterSumFunctions hr
  one_mem' := by simpa [character_zero₂ hβ] using character_mul_mem_characterSumFunctions (β := β) h0 (gaussLe_one₂ r)
  zero_mem' := by simpa using character_mul_mem_characterSumFunctions (β := β) h0 (gaussLe_zero r le_rfl)
  neg_mem' := neg_mem_characterSumFunctions

theorem C_mem_characterSumFunctions (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (c : CC) :
    (MvPowerSeries.C c : PS m CC) ∈ CharacterSumFunctions β A' r := by
  simpa [character_zero₂ hβ] using character_mul_mem_characterSumFunctions (β := β) h0 (gaussLe_C (r := r) c)

theorem X_mem_characterSumFunctions (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A')
    (i : Fin (m + 1)) : (MvPowerSeries.X i : PS m CC) ∈ CharacterSumFunctions β A' r := by
  simpa [character_zero₂ hβ] using character_mul_mem_characterSumFunctions (β := β) h0 (gaussLe_X hr i)

theorem character_mem_characterSumFunctions {a : Fin h → ℤ_[p]} (ha : a ∈ A') : (br β a : PS m CC) ∈ CharacterSumFunctions β A' r := by
  simpa using character_mul_mem_characterSumFunctions (β := β) (r := r) ha (gaussLe_one₂ r)

theorem euler_mem_characterSumFunctions (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') (w : Fin (m + 1) → ℤ)
    {f : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) : WeightedEulerOperator w f ∈ CharacterSumFunctions β A' r := by
  let R := characterSumSubring r hr hβ h0 hadd
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  rw [seriesEuler_sum]
  refine R.sum_mem fun a ha => ?_
  have hb : (br β a : PS m CC) ∈ R := character_mem_characterSumFunctions (hT a ha)
  have hgR : g a ∈ R := show g a ∈ CharacterSumFunctions β A' r by simpa [character_zero₂ hβ] using character_mul_mem_characterSumFunctions (β := β) h0 (hg a ha)
  have hEg : WeightedEulerOperator w (g a) ∈ R := show WeightedEulerOperator w (g a) ∈ CharacterSumFunctions β A' r by simpa [character_zero₂ hβ] using character_mul_mem_characterSumFunctions (β := β) h0 (le_seriesEuler_of_le w hr (hg a ha))
  have hS : (∑ i, MvPowerSeries.C ((w i : CC) * β i a) * MvPowerSeries.X i : PS m CC) ∈ R :=
    R.sum_mem fun i _ => R.mul_mem (C_mem_characterSumFunctions hβ h0 _) (X_mem_characterSumFunctions hr hβ h0 i)
  rw [seriesEuler_mul, br, euler_exponential]
  exact R.add_mem (R.mul_mem (R.mul_mem hS hb) hgR) (R.mul_mem hb hEg)

theorem twist_mem_characterSumFunctions (hr : ∀ i, 0 ≤ r i) (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') (γ : CC →+* CC)
    (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC) (hu : ∀ i, ‖u i‖ = 1)
    (hA : ∀ a ∈ A', ∃ a' ∈ A', ∀ i, u i * γ (β i a) = β i a') {f : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) :
    tw γ u f ∈ CharacterSumFunctions β A' r := by
  let R := characterSumSubring r hr hβ h0 hadd
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  rw [← seriesTwistRingHom_apply, map_sum]
  refine R.sum_mem fun a ha => ?_
  obtain ⟨a', ha', he⟩ := hA a (hT a ha)
  rw [map_mul, seriesTwistRingHom_apply, seriesTwistRingHom_apply, br, twist_expSeries, show (fun i => u i * γ (β i a)) = fun i => β i a' from
    funext he]
  exact character_mul_mem_characterSumFunctions ha' (gaussLe_seriesTwist γ hγ u hu (hg a ha))

theorem holomorphic_of_mem_characterSumFunctions {f : PS m CC} (hf : f ∈ CharacterSumFunctions β A' r) : f ∈ HolomorphicFunctions β r := by
  classical
  obtain ⟨K, T, g, hT, rfl, hg⟩ := hf
  refine ⟨K, T.image fun a _ => a, fun b => g (b 0), ?_, ?_⟩
  · rw [Finset.sum_image fun x _ y _ hxy => congrFun hxy 0]; rfl
  · intro b hb; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb; exact hg a ha

def genericCharacterSumSubring (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) (A' : Set (Fin h → ℤ_[p]))
    (hβ : ∀ i a b, β i (a + b) = β i a + β i b)
    (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') : Subring (PS m CC) where
  carrier := DD β A'
  mul_mem' hf hg r hG := (characterSumSubring r (m0_Gen_nn hG) hβ h0 hadd).mul_mem (hf r hG) (hg r hG)
  add_mem' hf hg r hG := (characterSumSubring r (m0_Gen_nn hG) hβ h0 hadd).add_mem (hf r hG) (hg r hG)
  one_mem' r hG := (characterSumSubring r (m0_Gen_nn hG) hβ h0 hadd).one_mem
  zero_mem' r hG := (characterSumSubring r (m0_Gen_nn hG) hβ h0 hadd).zero_mem
  neg_mem' hf r hG := (characterSumSubring r (m0_Gen_nn hG) hβ h0 hadd).neg_mem (hf r hG)

theorem mem_genericCharacterSumSubring {hβ : ∀ i a b, β i (a + b) = β i a + β i b} {h0 : (0 : Fin h → ℤ_[p]) ∈ A'}
    {hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A'} {f : PS m CC} : f ∈ genericCharacterSumSubring β A' hβ h0 hadd ↔ f ∈ DD β A' := Iff.rfl

theorem C_mem_genericCharacterSums (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (c : CC) :
    (MvPowerSeries.C c : PS m CC) ∈ DD β A' := fun _ _ => C_mem_characterSumFunctions hβ h0 c

theorem X_mem_genericCharacterSums (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A') (i : Fin (m + 1)) :
    (MvPowerSeries.X i : PS m CC) ∈ DD β A' := fun _ hG => X_mem_characterSumFunctions (m0_Gen_nn hG) hβ h0 i

theorem character_mem_genericCharacterSums {a : Fin h → ℤ_[p]} (ha : a ∈ A') : (br β a : PS m CC) ∈ DD β A' := fun _ _ => character_mem_characterSumFunctions ha

theorem euler_mem_genericCharacterSums (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A')
    (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') (w : Fin (m + 1) → ℤ) {f : PS m CC} (hf : f ∈ DD β A') :
    WeightedEulerOperator w f ∈ DD β A' := fun r hG => euler_mem_characterSumFunctions (m0_Gen_nn hG) hβ h0 hadd w (hf r hG)

theorem twist_mem_genericCharacterSums (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (h0 : (0 : Fin h → ℤ_[p]) ∈ A')
    (hadd : ∀ a ∈ A', ∀ b ∈ A', a + b ∈ A') (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (u : Fin (m + 1) → CC)
    (hu : ∀ i, ‖u i‖ = 1) (hA : ∀ a ∈ A', ∃ a' ∈ A', ∀ i, u i * γ (β i a) = β i a') {f : PS m CC}
    (hf : f ∈ DD β A') : tw γ u f ∈ DD β A' := fun r hG =>
  twist_mem_characterSumFunctions (m0_Gen_nn hG) hβ h0 hadd γ hγ u hu hA (hf r hG)

theorem holomorphic_of_mem_genericCharacterSums {f : PS m CC} (hf : f ∈ DD β A') {r : Fin (m + 1) → ℝ} (hG : Gen β r) : f ∈ HolomorphicFunctions β r :=
  holomorphic_of_mem_characterSumFunctions (hf r hG)

theorem genericCharacterSums_mono {A'' : Set (Fin h → ℤ_[p])} (hA : A' ⊆ A'') {f : PS m CC} (hf : f ∈ DD β A') : f ∈ DD β A'' :=
  fun r hG => by obtain ⟨K, T, g, hT, e, hg⟩ := hf r hG; exact ⟨K, T, g, fun a ha => hA (hT a ha), e, hg⟩

theorem zero_mem_powerDivisibleExponents (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (j : ℕ) : (0 : Fin h → ℤ_[p]) ∈ PowerDivisibleExponents j β :=
  ⟨0, by rw [additiveForm_apply_zero hβ, mul_zero]⟩

theorem add_mem_powerDivisibleExponents (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (j : ℕ) :
    ∀ a ∈ PowerDivisibleExponents j β, ∀ b ∈ PowerDivisibleExponents j β, a + b ∈ PowerDivisibleExponents j β := by
  rintro a ⟨a', ha⟩ b ⟨b', hb⟩; exact ⟨a' + b', by rw [hβ, hβ, ha, hb, mul_add]⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule
