import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.ScalarCommutant.CocycleFunctional

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck Matrix PowerSeries
open scoped Classical
attribute [-simp] Function.comp_apply
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {M : OnePunctureFrame X} {o : Fin M.C.g} (an : LogarithmConvergenceBounds₂) (hx : ∀ (w : WordCombination X) f, HasGeometricDecay f → ev w f M.x = 0)
include hx
theorem tsT_loop_eq_zero (w) {f} (a : f ∈ univariateSeriesFunctionSpace X) : tsT an w f M.x = 0 := by rw [wordOperator_eq_coeffwise_eval an w a]; exact funext fun I => hx w _ (a I)
variable (L : CharacterLine M o) (hA : ∀ ζ I, (HasGeometricDecay fun y => L.ch ζ y I) ∧ ∀ k, HasGeometricDecay fun y => L.c ζ k y I) {ε : rootsOfUnity p ℂ_[p]} (e1 : ε ≠ 1)
include hA e1
theorem wordOperator_const_cocycle_inr_eq_zero (w k) : tsT an w (tsW L ε k) (M.z (.inr o)) = 0 :=
  (isUnit_character_generator_sub_one L e1).2.mul_right_eq_zero.1 (((dualCocycleData_constantRootCharacter L hA ε).lp (tsT_tsW_twisted_cocycle an w L hA ε k)).symm.trans (tsT_loop_eq_zero an hx w ((dualCocycleData_constantRootCharacter L hA ε).n k)))
variable {w : WordCombination X} {κ : ℂ_[p]} (hl : ev w (tsL L) = κ • tsL L)
include an hl
theorem word_matrix_inr_eq_zero_of_ne (j k : M.J o) (a : j.1 = .inr o) (b : k.1 ≠ .inr o) : L.A ε w j k = 0 := by
  have B := dualCocycleData_line_character L hA ε
  rw [word_matrix_eq_wordSubDerivationOperator an w κ L hA, a]
  refine (isUnit_character_generator_sub_one L e1).1.mul_right_eq_zero.1 ((B.lp (wordSubDerivationOperator_cocycle an L hA hl ε (B.n k) (B.co k))).symm.trans ?_)
  rw [wordSubDerivationOperator_apply, tsT_loop_eq_zero an hx w (B.n k), B.lp (B.co k), B.d, if_neg b.symm]
  simp
variable {d : M.J o → M.J o → X.Q → PS p Unit}
  (hd : ∀ l k, d l k ∈ univariateSeriesFunctionSpace X ∧ (∀ i, d l k (M.z i) = 0) ∧ ∀ x y, d l k (x * y) = d l k x + L.ch 1 x * d l k y + (tsW L ε l * L.ch ε⁻¹) x * L.c ε⁻¹ k y)
include hd
set_option maxHeartbeats 800000 in
theorem splitting_commutes_constantCoeff (k0 : K0) (ni : L.HasNoIntertwiners) (s e : PS p Unit) (S : M.J o → Matrix (M.J o) (M.J o) (PS p Unit)) (he : logTwistedSeriesDerivation κ (s * (L.ch ε⁻¹ (M.z (.inl o)) - 1)) = e * (s * (L.ch ε⁻¹ (M.z (.inl o)) - 1)))
    (s0 : constantCoeff s = 0) (hS : ∀ l : M.J o, l.1 ≠ .inr o → ∀ u ∈ L.W, ∀ m k : M.J o, k.1 ≠ .inr o → s * ((L.ch ε⁻¹ (M.z (.inl o)) - 1) * tsT an u (d l k) (M.z m.1) -
      tsW L ε l (M.z m.1) * tsT an u (L.c ε⁻¹ k) (M.z (.inl o))) = (S l * L.A ε⁻¹ u - L.A 1 u * S l) m k) (l : M.J o) (l0 : l.1 ≠ .inr o) (m k : M.J o) (k1 : k.1 ≠ .inr o) :
    ∑ j, constantCoeff (L.A ε w j l) * constantCoeff (S j m k) + ∑ j, constantCoeff (L.A ε⁻¹ w j k) * constantCoeff (S l m j) =
      ∑ j, constantCoeff (L.A 1 w m j) * constantCoeff (S l j k) + constantCoeff e * constantCoeff (S l m k) := by
  obtain ⟨Γ, g1, g2, g3, g4⟩ := exists_functional_killing_cocycles L hA e1 hd s S
  have B := dualCocycleData_line_character L hA ε⁻¹
  have B1 := dualCocycleData_line_character L hA 1
  have D := dualCocycleData_constantRootCharacter L hA ε
  have wl := fun u (m : u ∈ L.W) => ev_tsL_and_tsT_tsW_eq_zero an u L hA m
  have dw : ∀ u ∈ L.W, ∀ l k, ∃ t g, (L.ch ε⁻¹ (M.z (.inl o)) - 1) * t = tsT an u (L.c ε⁻¹ k) (M.z (.inl o)) ∧ g ∈ univariateSeriesFunctionSpace X ∧ (∀ x y, g (x * y) = g x + L.ch 1 x * g y) ∧
      tsT an u (d l k) = ∑ j, L.A ε⁻¹ u j k • d l j + t • (tsW L ε l * L.ch ε⁻¹) + g := fun u m l k => by
    obtain ⟨t, μ, g, a, b, c, c', q⟩ := wordSubDerivationOperator_corner_decomposition an L hA (wl u m).1 e1 hd l k
    rw [(wl u m).2] at b q
    rw [(isUnit_character_generator_sub_one L e1).2.mul_right_eq_zero.1 b] at q
    exact ⟨t, g, wordSubDerivationOperator_zero an u _ ▸ a, c, c', by simpa [wordSubDerivationOperator_zero] using q⟩
  have p1 : ∀ u ∈ L.W, ∀ l k : M.J o, l.1 ≠ .inr o → k.1 ≠ .inr o → Γ (tsT an u (d l k)) = L.A 1 u *ᵥ Γ (d l k) := fun u m l k a b => funext fun j => by
    obtain ⟨t, g, t1, -, c, q⟩ := dw u m l k
    have r := hS l a u m j k b
    rw [q, ← t1] at r
    rw [q]
    simp only [map_add, map_sum, map_smul, g3 _ (D.co l), Pi.add_apply, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, g4, g1 g c, smul_eq_mul, (hd _ _).2.1, B.v _ j.2, Matrix.sub_apply, mul_apply, mulVec, dotProduct,
      mul_neg, Finset.sum_neg_distrib, mul_zero, Finset.sum_const_zero, Pi.zero_apply, mul_comm (S l j _)] at r ⊢
    linear_combination r
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (X.Q → PS p Unit) →ₗ[PS p Unit] M.J o → PS p Unit, ∀ f, Θ f = Γ (wordSubDerivationOperator an w κ f) - L.A 1 w *ᵥ Γ f + (fun m => logTwistedSeriesDerivation κ (Γ f m)) - e • Γ f :=
    ⟨⟨⟨fun f => Γ (wordSubDerivationOperator an w κ f) - L.A 1 w *ᵥ Γ f + (fun m => logTwistedSeriesDerivation κ (Γ f m)) - e • Γ f, fun f g => by
      rw [show wordSubDerivationOperator an w κ (f + g) = wordSubDerivationOperator an w κ f + wordSubDerivationOperator an w κ g from funext fun y => by simp [wordSubDerivationOperator_apply]; ring]
      funext m; simp [mulVec_add]; ring⟩, fun r f => by
      dsimp only
      rw [show wordSubDerivationOperator an w κ (r • f) = r • wordSubDerivationOperator an w κ f - logTwistedSeriesDerivation κ r • f from funext fun y => by simp [wordSubDerivationOperator_apply]; ring]
      funext m; simp [mulVec_smul]; ring⟩, fun _ => rfl⟩
  have z := ni ε⁻¹ 1 (.of fun m k => Θ (d l k) m) (inv_ne_one.2 e1) (fun u mu m k k1 => by
    obtain ⟨v, hv⟩ := (k0 p X).2.2.2.2.1 u w
    have mv := mem_words_of_ev_commutator an w L hA mu hv
    have p2 : Γ (tsT an u (wordSubDerivationOperator an w κ (d l k))) = L.A 1 u *ᵥ Γ (wordSubDerivationOperator an w κ (d l k)) := by
      obtain ⟨t, μ, g, -, -, c, c', q⟩ := wordSubDerivationOperator_corner_decomposition an L hA hl e1 hd l k
      obtain ⟨Φ, hΦ⟩ : ∃ Φ : (X.Q → PS p Unit) →ₗ[PS p Unit] M.J o → PS p Unit, ∀ f, Φ f = Γ (tsT an u f) - L.A 1 u *ᵥ Γ f := ⟨Γ ∘ₗ tsT an u - (L.A 1 u).mulVecLin ∘ₗ Γ, fun _ => rfl⟩
      have f1 : Φ (tsW L ε l * L.ch ε⁻¹) = 0 := by rw [hΦ, ← wordSubDerivationOperator_zero, wordSubDerivationOperator_mul_character an L hA (wl u mu).1, (wl u mu).2, g3 _ (D.co l)]; simp
      have f2 : Φ (L.c ε⁻¹ k) = 0 := by rw [hΦ, ← wordSubDerivationOperator_zero, g2 _ (B.co k), g2 _ (wordSubDerivationOperator_cocycle an L hA (wl u mu).1 _ (B.n k) (B.co k))]; simp
      have f3 : Φ g = 0 := funext fun j => by
        rw [hΦ, Pi.sub_apply, ← wordSubDerivationOperator_zero, g1 _ (wordSubDerivationOperator_cocycle an L hA (wl u mu).1 _ c c'), wordSubDerivationOperator_zero, wordOperator_generator_eq_sum_word_matrix an L hA (wl u mu).1 c c']
        simp only [mulVec, dotProduct, g1 g c', mul_left_comm (L.A 1 u j _), ← Finset.mul_sum, sub_self, Pi.zero_apply]
      rw [← sub_eq_zero, ← hΦ, q]
      simp only [map_add, map_sub, map_sum, map_smul, f1, f2, f3]
      rw [Finset.sum_eq_zero fun j _ => ?_, Finset.sum_eq_zero fun j _ => ?_]
      · simp
      · by_cases b : j.1 = .inr o
        · rw [word_matrix_inr_eq_zero_of_ne an hx L hA (inv_ne_one.2 e1) hl j k b k1, zero_smul]
        · rw [hΦ, p1 u mu l j l0 b, sub_self, smul_zero]
      · by_cases b : j.1 = .inr o
        · rw [b, wordOperator_const_cocycle_inr_eq_zero an hx L hA e1, zero_smul]
        · rw [hΦ, p1 u mu j k b k1, sub_self, smul_zero]
    have rl : L.A 1 v = L.A 1 u * L.A 1 w - L.A 1 w * L.A 1 u + (L.A 1 u).map (logTwistedSeriesDerivation κ) := Matrix.ext fun i j => by
      have := congrFun (wordSubDerivationOperator_tsT_comm an w κ hv (B1.n j)) (M.z i.1)
      rw [Pi.sub_apply, wordSubDerivationOperator_apply, wordOperator_generator_eq_sum_word_matrix an L hA hl (wordOperator_mem_univariateSeriesFunctionSpace an u (B1.n j)) (wordSubDerivationOperator_zero an u _ ▸ wordSubDerivationOperator_cocycle an L hA (wl u mu).1 _ (B1.n j) (B1.co j)),
        wordOperator_generator_eq_sum_word_matrix an L hA (wl u mu).1 (wordSubDerivationOperator_mem an w κ (B1.n j)) (wordSubDerivationOperator_cocycle an L hA hl _ (B1.n j) (B1.co j))] at this
      simp only [← word_matrix_eq_wordOperator_cocycle an _ L hA, ← word_matrix_eq_wordSubDerivationOperator an w κ L hA] at this
      simp only [Matrix.add_apply, Matrix.sub_apply, mul_apply, map_apply]
      linear_combination this
    have lb : ∀ x : M.J o → PS p Unit, (fun m => logTwistedSeriesDerivation κ ((L.A 1 u *ᵥ x) m)) = (L.A 1 u).map (logTwistedSeriesDerivation κ) *ᵥ x + L.A 1 u *ᵥ fun m => logTwistedSeriesDerivation κ (x m) := fun x => funext fun m => by
      simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
    have t1 : Θ (tsT an u (d l k)) = L.A 1 u *ᵥ Θ (d l k) := by
      rw [hΘ, hΘ, wordSubDerivationOperator_tsT_comm an w κ hv (hd l k).1, map_sub, p2, p1 u mu l k l0 k1, p1 v mv l k l0 k1, lb, rl]
      simp only [mulVec_add, mulVec_sub, add_mulVec, sub_mulVec, mulVec_smul, mulVec_mulVec]
      abel
    obtain ⟨t, g, -, c, c', q⟩ := dw u mu l k
    have f1 : Θ (tsW L ε l * L.ch ε⁻¹) = 0 := by rw [hΘ, wordSubDerivationOperator_mul_character an L hA hl, g3 _ (D.co l), g3 _ (tsT_tsW_twisted_cocycle an w L hA ε l)]; funext j; simp
    have f3 : Θ g = 0 := funext fun j => by
      rw [hΘ]
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, g1 _ (wordSubDerivationOperator_cocycle an L hA hl _ c c'), g1 g c', wordSubDerivationOperator_apply, wordOperator_generator_eq_sum_word_matrix an L hA hl c c', mulVec, dotProduct, mul_left_comm (L.A 1 w j _), ← Finset.mul_sum, smul_eq_mul]
      rw [Derivation.leibniz, he]
      simp; ring
    have := congrFun t1 m
    rw [q] at this
    simpa [f1, f3, mul_apply, mulVec, dotProduct, mul_comm] using this) m k k1
  obtain ⟨t, μ, g, -, -, c, c', q⟩ := wordSubDerivationOperator_corner_decomposition an L hA hl e1 hd l k
  have := congrArg constantCoeff z
  rw [of_apply, hΘ, q] at this
  simp [g4, g3 _ (D.co l), g2 _ (B.co k), g1 g c', s0, wordOperator_const_cocycle_eq_C_constantCoeff an w L hA, logTwistedSeriesDerivation_apply, mulVec, dotProduct] at this
  linear_combination -this
end ProPGrothendieck.SurfaceGroupOuterActions.K
