import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Intertwining.FormalCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
variable {p : ℕ} [Fact p.Prime] {Y Y₀ : ClosedProPSurfaceGroup p} {l : Y.Q → ℂ_[p]} {h r h₀ a : ℕ} {x : Ix h → Y.Q} {i : Ix h} {e : Fin r → Ix h} {x₀ : Ix h₀ → Y₀.Q} {i₀ : Ix h₀} {e₀ : Fin a → Ix h₀}
theorem coeff_exp_sub_one_mul (a : ℂ_[p]) (f : ℂ_[p]⟦X⟧) : coeff 0 ((ex a - 1) * f) = 0 ∧ coeff 1 ((ex a - 1) * f) = a * coeff 0 f := by
  simp [coeff_mul, Finset.Nat.antidiagonal_succ, ex, coeff_rescale, coeff_one, -coeff_zero_eq_constantCoeff]
theorem add_self_le_of_enumeratesComplementOfPair (en : EnumeratesComplementOfPair₂ i e) : h + h ≤ r + 2 := by
  classical
  have := (Finset.card_le_card (s := Finset.univ) (t := insert i (insert i.swap (Finset.univ.image e))) fun j _ => by
    have := en.2 j
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    tauto).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))))
  simpa using this
theorem index_eq_of_conj_on_line {X : ClosedCurveField p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {m : ℕ} {V : Fin m → A.P} (lf : A.StableLineWithZeros ⊤ l V) {j k} (c : A.AreConjugatePlaces₂ ⊤ (V j) (V k)) : k = j := by
  obtain ⟨t, ⟨t1, -⟩, t2⟩ := c
  refine (lf.key ![k, j, j, j] _ ⟨A.π t, trivial, rfl⟩ (k2_nr.2 (((k2_nr.1 ((galoisActionAndLayers_holds p X Y.odd Y.Q A tg).2.2.1 ⊤).1).and (k2_nr.1 lf.hb.2.1.2)).mono fun s ⟨⟨κ, G, _⟩, w⟩ g v => ?_))).elim (·.1) (·.1)
  have c := G.2 t t1
  have := congrArg l (k2_pi A (V := V j) (mul_mem c.1 (v 1).1.1) (mul_mem (v 0).1.1 t1) (by
    rw [mul_smul, mul_smul (g 0), t2, ← show s • (V j).1 = g 1 • (V j).1 from (v 1).2, ← mul_smul, inv_mul_cancel_right, mul_smul, t2]; exact (v 0).2))
  rw [A.mp.mul _ c.1 _ (v 1).1.1, A.mp.mul _ (v 0).1.1 _ t1, map_mul_of_trivial_cocycle lf.hb.1.1, map_mul_of_trivial_cocycle lf.hb.1.1, c.2.2, w κ G _ trivial, pow_one] at this
  rw [k2_pi A (v 2).1.1 (v 3).1.1 ((v 2).2.symm.trans (v 3).2)]
  linear_combination -this
variable (hs : Y.IsSurfaceSystemOf ⊤ x) (U : cocyclesDeterminedByValues₂ p ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (en : EnumeratesComplementOfPair₂ i e) {F : Ix h → Y.Q → ℂ_[p]⟦X⟧} (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = kv i k (ex ∘ l ∘ x - 1))
include hs U hl en hF
theorem map_formalCocycle_eq_sum_formalClassCoordinates (T : (Y.Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin a → ℂ_[p]⟦X⟧) (z : T (ex ∘ l - 1) = 0) {c} (o : c ∈ formalCocycleModule l) (j) : (ex (l (x i)) - 1) ^ 2 * T c j = ∑ k, T (F (e k)) j * formalClassCoordinates l x i e c k := by
  simpa [z, map_sum, Finset.sum_apply, sq, mul_assoc, mul_comm (formalClassCoordinates _ _ _ _ _ _)] using congrFun (congrArg T (smul_formalCocycle_eq_sum_formalClassCoordinates hs U hl en hF o)) j
variable {l₀ : Y₀.Q → ℂ_[p]} (hs₀ : Y₀.IsSurfaceSystemOf ⊤ x₀) (U₀ : cocyclesDeterminedByValues₂ p ⊤ x₀) (hl₀ : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l₀) (en₀ : EnumeratesComplementOfPair₂ i₀ e₀) {F₀ : Ix h₀ → Y₀.Q → ℂ_[p]⟦X⟧} (hF₀ : ∀ k, F₀ k ∈ formalCocycleModule l₀ ∧ F₀ k ∘ x₀ = kv i₀ k (ex ∘ l₀ ∘ x₀ - 1))
  (β : (Y.Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Y₀.Q → ℂ_[p]⟦X⟧) (b1 : ∀ c, IsFormalCocycle l c → IsFormalCocycle l₀ (β c))
include hs₀ U₀ hl₀ en₀ hF₀ b1
theorem formalClassCoordinates_matrix_intertwines (b2 : β (ex ∘ l - 1) = ex ∘ l₀ - 1) {μ : MulAut Y₀.Q} {κ : MulAut Y.Q} (c : Continuous κ) (w : ∀ u, l (κ u) = l u) (w₀ : ∀ u, l₀ (μ u) = l₀ u) {ε : ℂ_[p]⟦X⟧}
    (b3 : ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ε • β c ∘ μ + b • (ex ∘ l₀ - 1)) {M₀ : Matrix (Fin a) (Fin a) ℂ_[p]⟦X⟧} {M : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧} {C : Matrix (Fin a) (Fin r) ℂ_[p]⟦X⟧} (m₀ : ∀ j k, M₀ j k = formalClassCoordinates l₀ x₀ i₀ e₀ (F₀ (e₀ k) ∘ μ) j) (m : ∀ j k, M j k = formalClassCoordinates l x i e (F (e k) ∘ κ) j)
    (hC : ∀ j k, C j k = formalClassCoordinates l₀ x₀ i₀ e₀ (β (F (e k))) j) : ((ex (l (x i)) - 1) ^ 2 * ε) • (M₀ * C) = (ex (l₀ (x₀ i₀)) - 1) ^ 2 • (C * M) := by
  ext1 j k
  have t₀ := map_formalCocycle_eq_sum_formalClassCoordinates hs₀ U₀ hl₀ en₀ hF₀ (formalClassCoordinates l₀ x₀ i₀ e₀ ∘ₗ LinearMap.funLeft _ _ μ) ((congrArg (formalClassCoordinates l₀ x₀ i₀ e₀) (funext fun u => by simp [w₀])).trans (formalClassCoordinates_exp_sub_one _ _ _ _)) (b1 _ (hF (e k)).1) j
  have t := map_formalCocycle_eq_sum_formalClassCoordinates hs U hl en hF (formalClassCoordinates l₀ x₀ i₀ e₀ ∘ₗ β) (by simp [b2, formalClassCoordinates_exp_sub_one]) (c := F (e k) ∘ κ) ⟨fun n => ((hF _).1.1 n).comp c, fun u v => by simp [(hF _).1.2, w]⟩ j
  obtain ⟨b, q⟩ := b3 _ (hF (e k)).1
  simp only [LinearMap.comp_apply, q, map_add, map_smul, formalClassCoordinates_exp_sub_one, smul_zero, add_zero, Pi.smul_apply, smul_eq_mul] at t
  simp only [Matrix.smul_apply, Matrix.mul_apply, m₀, m, hC, smul_eq_mul, ← t]
  change _ * formalClassCoordinates l₀ x₀ i₀ e₀ (β (F (e k)) ∘ μ) j = ∑ n, formalClassCoordinates l₀ x₀ i₀ e₀ (F₀ (e₀ n) ∘ μ) j * _ at t₀
  rw [← t₀]
  ring
omit hs hl in
theorem formalClassCoordinates_map_ne_zero (x0 : l (x i) ≠ 0) (x1 : l₀ (x₀ i₀) ≠ 0) (b4 : ∀ c (t : ℂ_[p]), IsFormalCocycle l c → (fun a => coeff 0 (β c a)) = t • l₀ → (fun a => coeff 0 (c a)) = t • l) (k) : formalClassCoordinates l₀ x₀ i₀ e₀ (β (F (e k))) ≠ 0 := fun o => by
  have f := fun j => congrFun (hF (e k)).2 j
  simp only [Function.comp_apply, kv, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul] at f
  have z := cocycle_lowest_coeff_of_mem_formalCocycleModule (hF (e k)).1 0 (by simp)
  let c := fun u => mk fun n => coeff (n + 1) (F (e k) u)
  have q : ∀ u, F (e k) u = X * c u := fun u => by
    have := U.ex z (dp_z0 z) (fun j => by simp only [f, map_sub, (coeff_exp_sub_one_mul _ _).1, sub_zero, Pi.zero_apply]) (show u ∈ ⊤ from trivial)
    rw [eq_X_mul_shift_add_const (F (e k) u), ← coeff_zero_eq_constantCoeff_apply, show coeff 0 (F (e k) u) = 0 from this, map_zero, add_zero]
  have m : IsFormalCocycle l c := ⟨fun n => by simpa [c] using (hF (e k)).1.1 (n + 1), fun u v => mul_left_cancel₀ X_ne_zero (by rw [← q, (hF _).1.2, q, q]; ring)⟩
  rw [show F (e k) = (X : ℂ_[p]⟦X⟧) • c from funext q, map_smul, map_smul, smul_eq_zero, or_iff_right X_ne_zero] at o
  have t := smul_formalCocycle_eq_sum_formalClassCoordinates hs₀ U₀ hl₀ en₀ hF₀ (b1 _ m)
  simp only [o, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at t
  rw [smul_eq_zero, or_iff_right (coeff_zero_exp_sub_one_and_ne_zero x1).2, sub_eq_zero] at t
  have := b4 c (coeff 0 (β c (x₀ i₀)) / l₀ (x₀ i₀)) m (funext fun u => by
    have := congrArg (coeff 1) (congrFun t u)
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Function.comp_apply, Pi.one_apply, mul_comm (β c _), (coeff_exp_sub_one_mul _ _).2] at this ⊢
    field_simp
    linear_combination this)
  refine one_ne_zero ((Pi.single_eq_same k _).symm.trans (congrFun (q2_inj en (d := l ∘ x) x0 (w := Pi.single k 1) _ (funext fun j => Eq.trans ?_ (congrFun this (x j)))) k))
  have : ∀ a b : Ix h, coeff 0 (standardSymplecticMatrix₃ a b : ℂ_[p]⟦X⟧) = standardSymplecticMatrix₃ a b := fun a b => by rcases a with k | k <;> simp [standardSymplecticMatrix₃, Pi.single_apply, apply_ite]
  simp [c, f, Pi.single_apply, ite_apply, kv, (coeff_exp_sub_one_mul _ _).2, this, -coeff_zero_eq_constantCoeff]
end ProPGrothendieck.HyperbolicCurves
