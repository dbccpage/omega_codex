import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.OrderOneVanishing.LinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.LatticePushforwardStatements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.S
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent Matrix
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

lemma two_le {h : ℕ} (L : Module.End ℤ_[p] (Lat p (Fin h))) (z : Lat p (Fin h)) (hz : Prim p z)
    (hne : ¬ Eig p (AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L) z) : 2 ≤ h := by
  obtain ⟨i0, hi0⟩ := hz
  by_contra hc
  have hall : ∀ i : Fin h, i = i0 := fun i => Fin.ext (by omega)
  obtain ⟨U, hU⟩ := PadicInt.isUnit_iff.mpr hi0
  apply hne
  refine ⟨(AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p 2 L z i0) * ((U⁻¹ : ℤ_[p]ˣ) : ℤ_[p]), funext fun i => ?_⟩
  rw [hall i, Pi.smul_apply, smul_eq_mul, mul_assoc, ← hU, Units.inv_mul, mul_one]

lemma cell_trans {h : ℕ} {a b x : Lat p (Fin h)} {m n1 n2 : ℕ} (h1 : m ≤ n1) (h2 : m ≤ n2)
    (hx : x ∈ cell p n1 b) (hb : b ∈ cell p n2 a) : x ∈ cell p m a := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.out.one_lt.le
  intro i
  have e : x i - a i = (x i - b i) + (b i - a i) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hx i).trans ?_) ((hb i).trans ?_))
  · exact zpow_le_zpow_right₀ hp1 (by omega)
  · exact zpow_le_zpow_right₀ hp1 (by omega)

lemma dot_expand {h : ℕ} (a y Ly Ny : Fin h → ℤ_[p]) (β c : ℤ_[p]) :
    a ⬝ᵥ (β • Ny) - a ⬝ᵥ y = (β - 1) * (a ⬝ᵥ y) + β * (c * (a ⬝ᵥ Ly)) +
      β * (a ⬝ᵥ (fun i => Ny i - y i - c * Ly i)) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (p) in
theorem est : LinearFormEstimates p := by
  intro h L z hz hne
  have hh := two_le L z hz hne
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hpZ : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hza : ∀ a b : ℤ, (p : ℝ) ^ a * (p : ℝ) ^ b = (p : ℝ) ^ (a + b) :=
    fun a b => (zpow_add₀ hp0.ne' a b).symm
  obtain ⟨κ, hκ⟩ := (nonEigenvectorNeighborhoodBound_holds p).1 h L z hz hne
  refine ⟨κ + 3, 2 + κ, fun k hk v hv h' P ΦY b hPΦ himg hsurj hb => ?_⟩
  have hv1 : v ∈ cell p (κ + 1) z := cell_trans (le_refl _) (by omega) (fun i => by rw [sub_self, norm_zero]; positivity) hv
  obtain ⟨hvprim, -, hvj⟩ := hκ v hv1
  obtain ⟨-, Lk, hLk, -, hle, l0, hl0z, hl0⟩ := hvj k
  obtain ⟨A, hAdelicDetProperties, hA0, hAk, hAmax, -⟩ := adaptedFormMatrix_holds p h hh v (Lk v) 0 hvprim (Or.inl rfl)
  obtain ⟨a1, ha1⟩ : ∃ a, a = A ⟨0, by omega⟩ := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a, a = A ⟨1, by omega⟩ := ⟨_, rfl⟩
  have ha1v : a1 ⬝ᵥ v = 1 := by rw [ha1]; exact hA0
  have ha2v : a2 ⬝ᵥ v = 0 := by rw [ha2]; exact hAk _ (by simp [Fin.ext_iff])
  have ha2L : ‖a2 ⬝ᵥ Lk v‖ = (p : ℝ) ^ (-(κ : ℤ)) :=
    le_antisymm (hle (fv a2) ha2v) (hl0.symm.le.trans (ha2 ▸ hAmax l0 hl0z))
  have hcoef : ∀ i : Fin h', ∃ c : ℤ_[p], a2 ⬝ᵥ P (Pi.single i 1) = (p : ℤ_[p]) ^ k * c := by
    intro i
    obtain ⟨u, w, huw⟩ := himg (Pi.single i 1)
    exact ⟨a2 ⬝ᵥ w, by rw [huw, dotProduct_add, dotProduct_smul, dotProduct_smul, ha2v,
      smul_zero, zero_add, smul_eq_mul]⟩
  choose c hc using hcoef
  have hs'' : ∀ x, (p : ℤ_[p]) ^ k * fv c x = a2 ⬝ᵥ P x := by
    intro x
    have h1 := LinearMap.pi_apply_eq_sum_univ ((fv a2).comp P) x
    rw [show a2 ⬝ᵥ P x = ((fv a2).comp P) x from rfl, h1, linear_form_apply_eq_dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun j => if i = j then (1 : ℤ_[p]) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [e, LinearMap.comp_apply, linear_form_apply_eq_dotProduct, hc i, smul_eq_mul]; ring
  have hcancel : ∀ a b : ℤ_[p], (p : ℤ_[p]) ^ k * a = (p : ℤ_[p]) ^ k * b → a = b :=
    fun a b hab => mul_left_cancel₀ (pow_ne_zero _ hpZ) hab
  have hdec : ∀ x, x ∈ FormCongruentOneSet p ((fv a1).comp P) k → ∃ (u : ℤ_[p]) (w : Lat p (Fin h)),
      P x = u • v + (p : ℤ_[p]) ^ k • w ∧ ‖u - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    intro x hx
    obtain ⟨u, w, huw⟩ := himg x
    refine ⟨u, w, huw, ?_⟩
    have e : u - 1 = (a1 ⬝ᵥ P x - 1) - (p : ℤ_[p]) ^ k * (a1 ⬝ᵥ w) := by
      rw [huw, dotProduct_add, dotProduct_smul, dotProduct_smul, ha1v, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    refine (padicInt_norm_sub_le_max₂ _ _).trans (max_le hx ?_)
    rw [norm_mul, PadicInt.norm_p_pow]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
  have hUUc : ∀ x, x ∈ FormCongruentOneSet p ((fv a1).comp P) k ↔ P x ∈ cell p k v := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, w, huw, hu⟩ := hdec x hx
      intro i
      have e : P x i - v i = (u - 1) * v i + (p : ℤ_[p]) ^ k * w i := by
        rw [huw, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans hu
      · rw [norm_mul, PadicInt.norm_p_pow]
        exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
    · intro hx
      show ‖a1 ⬝ᵥ P x - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ))
      have e : a1 ⬝ᵥ P x - 1 = a1 ⬝ᵥ (P x - v) := by rw [dotProduct_sub, ha1v]
      rw [e]
      exact dot_bound a1 _ _ (by positivity) hx
  obtain ⟨e1, he1⟩ := hsurj 1 0
  rw [one_smul, smul_zero, add_zero] at he1
  obtain ⟨w2, hw2⟩ : ∃ w2 : Lat p (Fin h), A *ᵥ w2 = Pi.single (⟨1, by omega⟩ : Fin h) 1 :=
    ⟨A⁻¹ *ᵥ Pi.single (⟨1, by omega⟩ : Fin h) 1, by
      rw [mulVec_mulVec, mul_nonsing_inv A hAdelicDetProperties, one_mulVec]⟩
  have ha1w2 : a1 ⬝ᵥ w2 = 0 := by
    have := congrFun hw2 ⟨0, by omega⟩
    rw [Pi.single_apply, if_neg (by simp [Fin.ext_iff])] at this
    rw [ha1]; exact this
  have ha2w2 : a2 ⬝ᵥ w2 = 1 := by
    have := congrFun hw2 ⟨1, by omega⟩
    rw [Pi.single_apply, if_pos rfl] at this
    rw [ha2]; exact this
  obtain ⟨e2, he2⟩ := hsurj 0 w2
  rw [zero_smul, zero_add] at he2
  refine ⟨(fv a1).comp P, fv c, 2 + κ, le_refl _, by omega, by omega, ⟨e1, e2, ?_, ?_, ?_, ?_⟩,
    fun x hx t => ?_, hUUc, fun x hx => ?_⟩
  · show a1 ⬝ᵥ P e1 = 1; rw [he1, ha1v]
  · apply hcancel; rw [hs'', he1, ha2v, mul_zero]
  · show a1 ⬝ᵥ P e2 = 0; rw [he2, dotProduct_smul, ha1w2, smul_zero]
  · apply hcancel; rw [hs'', he2, dotProduct_smul, ha2w2, smul_eq_mul, mul_one]
  · obtain ⟨u, w, huw, hu⟩ := hdec x hx
    obtain ⟨N, hN⟩ : ∃ N, N = AbsoluteGrothendieck.ScaledProcyclicMoments.ChartLinearAlgebra.One p (k + 2) Lk := ⟨_, rfl⟩
    have hPN : ∀ y, P (ΦY y) = N (P y) := fun y => by rw [hPΦ, hLk, hN]
    have hit := iter_P P ΦY N b hPN t x
    obtain ⟨y, hy⟩ : ∃ y, y = P x := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : Lat p (Fin h), R = fun i =>
        (N ^ t) y i - y i - (t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2) * Lk y i := ⟨_, rfl⟩
    have hRb : ∀ i, ‖R i‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(2 * (k : ℤ) + 3)) := fun i => by
      rw [hR, hN]; exact mat3 p h Lk k t y i
    have hbt := pow_near_one k t b hb
    have hnear : ∀ q : ℤ_[p], ‖q - 1‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖q‖ = 1 := by
      intro q hq
      have h1 : ‖q - 1‖ < 1 := lt_of_le_of_lt hq (zpow_lt_one_of_neg₀ hp1 (by omega))
      have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : ℤ_[p])) (y := q - 1)
        (by rw [norm_one]; exact h1.ne')
      rw [add_sub_cancel, norm_one, max_eq_left h1.le] at e
      exact e
    have hb1 : ‖b‖ = 1 := hnear b (hb.trans (zpow_le_zpow_right₀ hp1.le (by omega)))
    have hbtn : ‖b ^ t‖ = 1 := by rw [norm_pow, hb1, one_pow]
    have hdiff : ∀ a : Fin h → ℤ_[p], a ⬝ᵥ P (((b • ΦY) ^ t) x) - a ⬝ᵥ P x =
        (b ^ t - 1) * (a ⬝ᵥ y) + b ^ t * (((t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2)) * (a ⬝ᵥ Lk y)) +
          b ^ t * (a ⬝ᵥ R) := by
      intro a; rw [hit, ← hy, hR]; exact dot_expand a y (Lk y) ((N ^ t) y) (b ^ t) _
    have hT3 : ∀ a : Fin h → ℤ_[p], ‖b ^ t * (a ⬝ᵥ R)‖ ≤
        ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(2 * (k : ℤ) + 3)) := fun a => by
      rw [norm_mul, hbtn, one_mul]; exact dot_bound a R _ (by positivity) hRb
    have hnt : ∀ q : ℤ_[p], ‖((t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2)) * q‖ ≤
        ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2)) := fun q => by
      rw [norm_mul, norm_mul, PadicInt.norm_p_pow]
      calc _ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) * 1 :=
            mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
        _ = _ := by rw [mul_one]; push_cast; ring_nf
    refine ⟨?_, ?_⟩
    · show ‖a1 ⬝ᵥ P (((b • ΦY) ^ t) x) - a1 ⬝ᵥ P x‖ ≤ _
      rw [hdiff a1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
      · rw [norm_mul]
        refine (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hbt.trans ?_)
        exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp1.le (by omega)) (norm_nonneg _)
      · rw [norm_mul, hbtn, one_mul]
        exact (hnt _).trans
          (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp1.le (by omega)) (norm_nonneg _))
      · exact (hT3 a1).trans
          (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp1.le (by omega)) (norm_nonneg _))
    · by_cases ht : t = 0
      · subst ht; simp
      have htpos : 0 < ‖(t : ℤ_[p])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr ht)
      have hay : a2 ⬝ᵥ y = (p : ℤ_[p]) ^ k * (a2 ⬝ᵥ w) := by
        rw [hy, huw, dotProduct_add, dotProduct_smul, dotProduct_smul, ha2v, smul_zero, zero_add,
          smul_eq_mul]
      have hu1 : ‖u‖ = 1 := hnear u hu
      have hLy : ‖a2 ⬝ᵥ Lk y‖ = (p : ℝ) ^ (-(κ : ℤ)) := by
        rw [hy, huw, map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        have h1 : ‖u * (a2 ⬝ᵥ Lk v)‖ = (p : ℝ) ^ (-(κ : ℤ)) := by rw [norm_mul, hu1, one_mul, ha2L]
        have h2 : ‖(p : ℤ_[p]) ^ k * (a2 ⬝ᵥ Lk w)‖ < (p : ℝ) ^ (-(κ : ℤ)) := by
          rw [norm_mul, PadicInt.norm_p_pow]
          calc _ ≤ (p : ℝ) ^ (-(k : ℤ)) * 1 :=
                mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity)
            _ < _ := by rw [mul_one]; exact zpow_lt_zpow_right₀ hp1 (by omega)
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact h2.ne'), h1,
          max_eq_left h2.le]
      have hT2 : ‖b ^ t * (((t : ℤ_[p]) * (p : ℤ_[p]) ^ (k + 2)) * (a2 ⬝ᵥ Lk y))‖ =
          ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2 + κ)) := by
        rw [norm_mul, hbtn, one_mul, norm_mul, norm_mul, PadicInt.norm_p_pow, hLy, mul_assoc, hza]
        congr 2; push_cast; ring
      have hA : ‖(b ^ t - 1) * (a2 ⬝ᵥ y)‖ ≤ ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-(2 * (k : ℤ) + 2)) := by
        rw [hay, norm_mul, norm_mul, PadicInt.norm_p_pow]
        calc ‖b ^ t - 1‖ * ((p : ℝ) ^ (-(k : ℤ)) * ‖a2 ⬝ᵥ w‖)
            ≤ (‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2))) * ((p : ℝ) ^ (-(k : ℤ)) * 1) :=
              mul_le_mul hbt (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by rw [mul_one, mul_assoc, hza]; congr 2; ring
      have hT13 : ‖(b ^ t - 1) * (a2 ⬝ᵥ y) + b ^ t * (a2 ⬝ᵥ R)‖ <
          ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2 + κ)) := by
        refine lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le hA ((hT3 a2).trans ?_))) ?_
        · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hp1.le (by omega)) (norm_nonneg _)
        · exact mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ hp1 (by omega)) htpos
      have hsum : ‖a2 ⬝ᵥ P (((b • ΦY) ^ t) x) - a2 ⬝ᵥ P x‖ =
          ‖(t : ℤ_[p])‖ * (p : ℝ) ^ (-((k : ℤ) + 2 + κ)) := by
        rw [hdiff a2, show ∀ A B C : ℤ_[p], A + B + C = B + (A + C) from fun _ _ _ => by ring]
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hT2]; exact hT13.ne'), hT2,
          max_eq_left hT13.le]
      have e : (p : ℤ_[p]) ^ k * (fv c (((b • ΦY) ^ t) x) - fv c x) =
          a2 ⬝ᵥ P (((b • ΦY) ^ t) x) - a2 ⬝ᵥ P x := by rw [mul_sub, hs'', hs'']
      have hn := congrArg norm e
      rw [norm_mul, PadicInt.norm_p_pow, hsum] at hn
      have hpk : (p : ℝ) ^ (-(k : ℤ)) ≠ 0 := by positivity
      apply mul_left_cancel₀ hpk
      rw [hn, mul_left_comm, hza]
      congr 2; push_cast; ring
  · have hPx := (hUUc x).mp hx
    have hc1 : P x ∈ cell p (κ + 1) z := cell_trans (by omega) (by omega) hPx hv
    obtain ⟨hpr, -, hj⟩ := hκ (P x) hc1
    exact ⟨hpr, fun ⟨j, hjE⟩ => (hj j).1 hjE⟩

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.S
