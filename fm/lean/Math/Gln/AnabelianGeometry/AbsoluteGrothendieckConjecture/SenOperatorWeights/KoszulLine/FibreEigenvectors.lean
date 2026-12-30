import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.ColumnOperator

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Finsupp
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h R f : ℕ} (L : LeafModule₂ p CC m h R f)

theorem k1_S_closed (hd : ∃ r, L.d r ≠ 0)
    (hu : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS m CC, ∀ l,
      ∑ i, u i * L.ρ l i = if l = k then L.d r else 0)
    {y : Fin R → PS m CC} (hy : ∀ j, y ∈ k1_S L j) : ∃ q : Fin f → PS m CC, y = ∑ k, q k • L.ρ k := by
  obtain ⟨r0, hr0⟩ := hd
  obtain ⟨a, ha⟩ := k1_J_cancel hr0
  choose q hq using hy
  have h1 : ∀ k j, q (j + 1 + a) k - q (j + a) k ∈ k1_J m CC j := by
    intro k j
    obtain ⟨u, hu⟩ := hu r0 k
    refine ha _ _ ?_
    have h2 : ∀ r, ∑ l, (q (j + 1 + a) l - q (j + a) l) * L.ρ l r ∈ k1_J m CC (j + a) := fun r => by
      have := sub_mem (hq (j + a) r) (k1_J_mono (j := j + a) (by omega) (hq (j + 1 + a) r))
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_sub_sub_cancel_left] at this
      simpa only [sub_mul, Finset.sum_sub_distrib] using this
    have h3 := sum_mem (t := Finset.univ) fun r (_ : r ∈ Finset.univ) => Ideal.mul_mem_left _ (u r) (h2 r)
    simp only [Finset.mul_sum, mul_left_comm (u _)] at h3
    rw [Finset.sum_comm] at h3
    simp only [← Finset.mul_sum, hu] at h3
    simpa using h3
  choose Q hQ using fun k => k1_J_lim (fun j => q (j + a) k) (h1 k)
  refine ⟨Q, funext fun r => sub_eq_zero.mp (k1_J_all fun j => ?_)⟩
  have h4 := sub_mem (k1_J_mono (j := j) (by omega) (hq (j + a) r))
    (sum_mem (t := Finset.univ) fun l (_ : l ∈ Finset.univ) => Ideal.mul_mem_right (L.ρ l r) _ (hQ l j))
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib] at h4 ⊢
  convert h4 using 1
  ring

theorem k1_lift_S [CharZero CC] (hρ : k1_St L)
    (he : ∀ j r, Pi.single r 1 ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j)) (k : ℤ) (y : Fin R → PS m CC)
    (hy : k1_A L y - (k : CC) • y ∈ k1_S L 1) :
    ∃ v : Fin R → PS m CC, (∀ r, v r - y r ∈ k1_J m CC 1) ∧ ∀ j, k1_A L v - (k : CC) • v ∈ k1_S L j := by
  have step : ∀ (j : ℕ) (x : {x // k1_A L x - (k : CC) • x ∈ k1_S L (j + 1)}),
      ∃ x' : {x // k1_A L x - (k : CC) • x ∈ k1_S L (j + 1 + 1)}, ∀ r, x'.1 r - x.1 r ∈ k1_J m CC (j + 1) := by
    intro j x
    obtain ⟨s, hs⟩ := k1_Kl_top L hρ (j + 1 + 1) (he _) x.1
    obtain ⟨z, ⟨q, hq⟩, hz⟩ := k1_step (k1_A L) (k1_S L (j + 1)) _ (k1_S_mono L (Nat.le_succ _))
      (k1_A_S L hρ _) s x.2 hs
    refine ⟨⟨z - ∑ l, q l • L.ρ l, ?_⟩, fun r => ?_⟩
    · have := sub_mem hz (sub_mem (k1_A_ρ L hρ _ q) (Submodule.smul_mem _ (k : CC) (k1_S_ρ L _ q)))
      rw [map_sub, smul_sub]
      convert this using 1
      abel
    · have := hq r
      simp only [Pi.sub_apply] at this ⊢
      rwa [sub_right_comm]
  choose nx hnx using step
  let sq : ∀ j : ℕ, {x // k1_A L x - (k : CC) • x ∈ k1_S L (j + 1)} := fun j =>
    Nat.rec (motive := fun j => {x // k1_A L x - (k : CC) • x ∈ k1_S L (j + 1)}) ⟨y, hy⟩ nx j
  have hs : ∀ j r, (sq (j + 1)).1 r - (sq j).1 r ∈ k1_J m CC (j + 1) := fun j r => hnx j (sq j) r
  choose v hv using fun r => k1_J_lim (fun j => (sq (j - 1)).1 r) (fun j => by
    cases j with
    | zero => intro I hI; omega
    | succ j => exact hs j r)
  refine ⟨v, fun r => hv r 1, fun j => k1_S_mono L (Nat.le_succ j) ?_⟩
  have h1 : ∀ r, (v - (sq j).1) r ∈ k1_J m CC (j + 1) := fun r => hv r (j + 1)
  have := add_mem (sub_mem (k1_S_J L (k1_A_J L h1)) (Submodule.smul_mem _ (k : CC) (k1_S_J L h1))) (sq j).2
  rw [map_sub, smul_sub] at this
  convert this using 1
  abel

theorem constantCoeff_euler_eq_zero₂ (w : Fin (m + 1) → ℤ) (g : PS m CC) : constantCoeff (WeightedEulerOperator w g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_seriesEuler]
  simp

theorem k1_lift [CharZero CC] (hρ : k1_St L) (hd : ∃ r, L.d r ≠ 0)
    (hu : ∀ (r : Fin R) (k : Fin f), ∃ u : Fin R → PS m CC, ∀ l,
      ∑ i, u i * L.ρ l i = if l = k then L.d r else 0)
    (he : ∀ j r, Pi.single r 1 ∈ k1_Kl (k1_A L) (k1_S L j) (k1_A_S L hρ j))
    (x : Fin R → CC) (k : ℤ) (q0 : Fin f → CC)
    (hx : ∀ r, ∑ l, constantCoeff (L.T r l) * x l - (k : CC) * x r = ∑ j, q0 j * constantCoeff (L.ρ j r)) :
    ∃ (v : Fin R → PS m CC) (q : Fin f → PS m CC), (∀ r, constantCoeff (v r) = x r) ∧
      ∀ r, WeightedEulerOperator L.w (v r) + ∑ l, L.T r l * v l - C (k : CC) * v r = ∑ j, q j * L.ρ j r := by
  obtain ⟨v, hv, hv2⟩ := k1_lift_S L hρ he k (fun r => C (x r)) ⟨fun j => C (q0 j), fun r => by
    rw [k1_J_one]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, k1_A_apply, map_sub,
      map_add, map_sum, map_mul, constantCoeff_C, constantCoeff_euler_eq_zero₂, zero_add, hx, sub_self]⟩
  obtain ⟨q, hq⟩ := k1_S_closed L hd hu hv2
  refine ⟨v, q, fun r => ?_, fun r => ?_⟩
  · have := k1_J_one.mp (hv r)
    rwa [map_sub, constantCoeff_C, sub_eq_zero] at this
  · simpa only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_eq_C_mul, k1_A_apply]
      using congrFun hq r

theorem k1_c0_fold (l : List ℤ) (y : Fin R → PS m CC) (r : Fin R) :
    constantCoeff (l.foldr (fun (w : ℤ) x => k1_A L x - (w : CC) • x) y r) =
      l.foldr (fun (w : ℤ) (y : Fin R → CC) => fun i => ∑ j, constantCoeff (L.T i j) * y j - (w : CC) * y i)
        (fun i => constantCoeff (y i)) r := by
  induction l generalizing r with
  | nil => rfl
  | cons u l ih =>
    simp only [List.foldr_cons, Pi.sub_apply, Pi.smul_apply, smul_eq_C_mul, k1_A_apply, map_sub,
      map_add, map_sum, map_mul, constantCoeff_C, constantCoeff_euler_eq_zero₂, zero_add, ih]

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
