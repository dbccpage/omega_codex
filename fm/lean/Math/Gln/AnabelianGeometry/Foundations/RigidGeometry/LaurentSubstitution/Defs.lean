import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.WeightedUnits
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSubstitution.Multiplicativity
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
section O6SbE
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

theorem hasGeometricCoeffBound_pow {c : ℝ} (hc : 0 < c) {x : K} {d : ℤ} (hx : HasGeometricCoeffBound L c x d) (k : ℕ) :
    HasGeometricCoeffBound L c (x ^ k) (k * d) := by
  induction k with
  | zero => rw [pow_zero]; simpa using hasGeometricCoeffBound_one L hc
  | succ k ih =>
    rw [pow_succ]
    have := hasGeometricCoeffBound_mul L hc ih hx
    have e : (k : ℤ) * d + d = ((k + 1 : ℕ) : ℤ) * d := by push_cast; ring
    rwa [e] at this

theorem norm_pow_le_one_of_norm_one_le (h1 : ‖(1 : K)‖ ≤ 1) {x : K} (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖x ^ k‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; rwa [pow_zero]
  · exact (norm_pow_le' x hk).trans (pow_le_one₀ (norm_nonneg _) hx)

theorem norm_zpow_le_and_hasGeometricCoeffBound (h1 : ‖(1 : K)‖ ≤ 1) {c : ℝ} (hc : 0 < c) (U : Kˣ) (hU : ‖(U : K)‖ ≤ 1) (hU' : ‖((U⁻¹ : Kˣ) : K)‖ ≤ 1)
    (hW : HasGeometricCoeffBound L c U 1) (hW' : HasGeometricCoeffBound L c ((U⁻¹ : Kˣ) : K) (-1)) (n : ℤ) :
    ‖((U ^ n : Kˣ) : K)‖ ≤ 1 ∧ HasGeometricCoeffBound L c ((U ^ n : Kˣ) : K) n := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    refine ⟨norm_pow_le_one_of_norm_one_le h1 hU k, ?_⟩
    simpa using hasGeometricCoeffBound_pow L hc hW k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    refine ⟨norm_pow_le_one_of_norm_one_le h1 hU' (k + 1), ?_⟩
    have := hasGeometricCoeffBound_pow L hc hW' (k + 1)
    have e : ((k + 1 : ℕ) : ℤ) * (-1) = Int.negSucc k := by rw [Int.negSucc_eq]; push_cast; ring
    rwa [e] at this

theorem hasSum_coeff_zpow_mul_coeff_zpow (U : Kˣ) (j : Fin (r + 1)) (n n' m : ℤ) :
    HasSum (fun i => L.co ((U ^ n : Kˣ) : K) j i * L.co ((U ^ n' : Kˣ) : K) j (m - i)) (L.co ((U ^ (n + n') : Kˣ) : K) j m) := by
  rw [zpow_add, Units.val_mul]
  exact L.mu _ _ j m

end O6SbE

section SubstitutedCoefficients
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] (L : Lr r S K)

structure UnitZpowCoeffBounds (c : ℝ) (U : Kˣ) : Prop where
  c0 : 0 < c
  c1 : c < 1
  P1 : ∀ (n : ℤ) j i, ‖L.co ((U ^ n : Kˣ) : K) j i‖ ≤ 1
  Pc : ∀ (n : ℤ) j i, ‖L.co ((U ^ n : Kˣ) : K) j i‖ ≤ c ^ (n - i)

theorem unitZpowCoeffBounds_of_geometricCoeffBound (h1 : ‖(1 : K)‖ ≤ 1) {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (U : Kˣ) (hU : ‖(U : K)‖ ≤ 1)
    (hU' : ‖((U⁻¹ : Kˣ) : K)‖ ≤ 1) (hW : HasGeometricCoeffBound L c U 1) (hW' : HasGeometricCoeffBound L c ((U⁻¹ : Kˣ) : K) (-1)) :
    UnitZpowCoeffBounds L c U :=
  ⟨hc, hc1, fun n j i => (norm_laurentCoeff_le₂ L _ j i).trans (norm_zpow_le_and_hasGeometricCoeffBound L h1 hc U hU hU' hW hW' n).1,
    fun n j i => (norm_zpow_le_and_hasGeometricCoeffBound L h1 hc U hU hU' hW hW' n).2 j i⟩

variable (π : Equiv.Perm (Fin (r + 1))) (φ : S →+* S) (U : Kˣ)

def SubstitutedCoeffFamily (x : K) : LaurentCoefficientFamily r S := fun j m => ∑' n : ℤ, φ (L.co x (π j) n) * L.co ((U ^ n : Kˣ) : K) j m

variable {L π φ U}

theorem tendsto_map_coeff_atBot_zero (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) (j : Fin (r + 1)) :
    Tendsto (fun n => φ (L.co x (π j) n)) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [hφ]
  exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_laurentCoeff_atBot₂ L x (π j))

theorem hasSum_substitutedCoeffFamily {c : ℝ} (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) (j : Fin (r + 1)) (m : ℤ) :
    HasSum (fun n => φ (L.co x (π j) n) * L.co ((U ^ n : Kˣ) : K) j m) (SubstitutedCoeffFamily L π φ U x j m) :=
  (summable_mul_of_geometric_bound hy.c0 hy.c1 m (A := ‖x‖) (fun n => by rw [hφ]; exact norm_laurentCoeff_le₂ L x _ n)
    (tendsto_map_coeff_atBot_zero hφ x j) (fun n => hy.P1 n j m) (fun n => hy.Pc n j m)).hasSum

theorem norm_substitutedCoeffFamily_le {c : ℝ} (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) (j : Fin (r + 1)) (m : ℤ) :
    ‖SubstitutedCoeffFamily L π φ U x j m‖ ≤ ‖x‖ :=
  norm_le_of_hasSum_of_forall_le₂ (norm_nonneg _) (hasSum_substitutedCoeffFamily hy hφ x j m) (fun n => by
    rw [norm_mul, hφ]
    calc ‖L.co x (π j) n‖ * ‖L.co ((U ^ n : Kˣ) : K) j m‖ ≤ ‖x‖ * 1 :=
          mul_le_mul (norm_laurentCoeff_le₂ L x _ n) (hy.P1 n j m) (norm_nonneg _) (norm_nonneg _)
      _ = ‖x‖ := mul_one _)

theorem exists_uniform_norm_substitutedCoeffFamily_le {c : ℝ} (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) {A ε : ℝ} (hA0 : 0 ≤ A) (hε : 0 < ε)
    (N1 : ℤ) : ∃ M : ℤ, ∀ (x : K) j m, m ≤ M → ‖x‖ ≤ A → (∀ n ≤ N1, ‖L.co x (π j) n‖ ≤ ε) →
      ‖SubstitutedCoeffFamily L π φ U x j m‖ ≤ ε := by
  obtain ⟨M, hM⟩ := exists_uniform_norm_mul_le (S := S) hy.c0 hy.c1 hA0 hε N1
  refine ⟨M, fun x j m hm hx hN => ?_⟩
  refine norm_le_of_hasSum_of_forall_le₂ hε.le (hasSum_substitutedCoeffFamily hy hφ x j m) (fun n => ?_)
  exact hM (fun n => φ (L.co x (π j) n)) (fun n => L.co ((U ^ n : Kˣ) : K) j m) m hm
    (fun n => by rw [hφ]; exact (norm_laurentCoeff_le₂ L x _ n).trans hx) (fun n hn => by rw [hφ]; exact hN n hn)
    (fun n => hy.P1 n j m) (fun n => hy.Pc n j m) n

theorem tendsto_substitutedCoeffFamily_atBot {c : ℝ} (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) (j : Fin (r + 1)) :
    Tendsto (SubstitutedCoeffFamily L π φ U x j) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_atBot]
  obtain ⟨N1, hN1⟩ := exists_forall_norm_lt_of_tendsto_atBot (tendsto_laurentCoeff_atBot₂ L x (π j)) (show 0 < ε / 2 by positivity)
  obtain ⟨M, hM⟩ := exists_uniform_norm_substitutedCoeffFamily_le (π := π) hy hφ (norm_nonneg x) (show 0 < ε / 2 by positivity) N1
  refine ⟨M, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_norm]
  have := hM x j m hm le_rfl (fun n hn => (hN1 n hn).le)
  linarith

theorem coeff_of_substitutedCoeffFamily {c : ℝ} (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) :
    L.co (L.of (SubstitutedCoeffFamily L π φ U x)) = SubstitutedCoeffFamily L π φ U x :=
  laurentCoeff_of₂ L _ ⟨‖x‖, fun j m => norm_substitutedCoeffFamily_le hy hφ x j m⟩ (fun j => tendsto_substitutedCoeffFamily_atBot hy hφ x j)

end SubstitutedCoefficients

section SubstitutionRingHom
variable {r : ℕ} {S K : Type} [NormedField S] [IsUltrametricDist S] [CompleteSpace S] [NormedCommRing K] {L : Lr r S K}
  {π : Equiv.Perm (Fin (r + 1))} {φ : S →+* S} {U : Kˣ} {c : ℝ}

theorem substitutedCoeffFamily_add (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x y : K) :
    SubstitutedCoeffFamily L π φ U (x + y) = SubstitutedCoeffFamily L π φ U x + SubstitutedCoeffFamily L π φ U y := by
  funext j m
  have h := (hasSum_substitutedCoeffFamily (π := π) hy hφ x j m).add (hasSum_substitutedCoeffFamily (π := π) hy hφ y j m)
  have h2 := hasSum_substitutedCoeffFamily (π := π) hy hφ (x + y) j m
  refine h2.unique (h.congr_fun (fun n => ?_))
  simp only [map_add, Pi.add_apply, add_mul]

theorem substitutedCoeff_one (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) : SubstitutedCoeffFamily L π φ U 1 = L.co 1 := by
  funext j m
  have h2 := hasSum_substitutedCoeffFamily (π := π) hy hφ 1 j m
  have h3 : HasSum (fun n : ℤ => if n = 0 then L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m else 0) (L.co ((U ^ (0 : ℤ) : Kˣ) : K) j m) :=
    hasSum_ite_eq 0 _
  have e := h2.unique (h3.congr_fun (fun n => ?_))
  · rw [e, zpow_zero, Units.val_one]
  · rw [laurentCoeff_one₂]
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn]

theorem substitutedCoeffFamily_zero (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) : SubstitutedCoeffFamily L π φ U 0 = 0 := by
  funext j m
  have h2 := hasSum_substitutedCoeffFamily (π := π) hy hφ 0 j m
  exact h2.unique (hasSum_zero.congr_fun (fun n => by simp))

theorem hasSum_substitutedCoeffFamily_mul (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x y : K) (j : Fin (r + 1)) (m : ℤ) :
    HasSum (fun i => SubstitutedCoeffFamily L π φ U x j i * SubstitutedCoeffFamily L π φ U y j (m - i)) (SubstitutedCoeffFamily L π φ U (x * y) j m) := by
  have hφc : Continuous φ := AddMonoidHomClass.continuous_of_bound φ 1 (fun z => by rw [hφ, one_mul])
  have hab : ∀ p, HasSum (fun n => φ (L.co x (π j) n) * φ (L.co y (π j) (p - n))) (φ (L.co (x * y) (π j) p)) :=
    fun p => ((L.mu x y (π j) p).map φ hφc).congr_fun (fun n => by simp [map_mul])
  obtain ⟨s, hs1, hs2⟩ := exists_hasSum_convolution_substitution hy.c0 hy.c1 (fun n i => L.co ((U ^ n : Kˣ) : K) j i) (fun n i => hy.P1 n j i)
    (fun n i => hy.Pc n j i) (fun n n' m => hasSum_coeff_zpow_mul_coeff_zpow L U j n n' m) (A := ‖x‖) (B := ‖y‖)
    (fun n => by rw [hφ]; exact norm_laurentCoeff_le₂ L x _ n) (fun n => by rw [hφ]; exact norm_laurentCoeff_le₂ L y _ n)
    (tendsto_map_coeff_atBot_zero (π := π) hφ x j) (tendsto_map_coeff_atBot_zero (π := π) hφ y j) hab m
  have e := (hasSum_substitutedCoeffFamily (π := π) hy hφ (x * y) j m).unique hs2
  rw [e]
  exact hs1

variable (L π φ U) in
def DiscSubstitutionRingHom (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) : K →+* K where
  toFun x := L.of (SubstitutedCoeffFamily L π φ U x)
  map_one' := laurentCoeff_injective₂ L (by rw [coeff_of_substitutedCoeffFamily hy hφ, substitutedCoeff_one hy hφ])
  map_zero' := laurentCoeff_injective₂ L (by rw [coeff_of_substitutedCoeffFamily hy hφ, substitutedCoeffFamily_zero hy hφ, map_zero])
  map_add' x y := laurentCoeff_injective₂ L (by rw [map_add, coeff_of_substitutedCoeffFamily hy hφ, coeff_of_substitutedCoeffFamily hy hφ, coeff_of_substitutedCoeffFamily hy hφ, substitutedCoeffFamily_add hy hφ])
  map_mul' x y := laurentCoeff_injective₂ L (by
    rw [coeff_of_substitutedCoeffFamily hy hφ]
    funext j m
    have h := L.mu (L.of (SubstitutedCoeffFamily L π φ U x)) (L.of (SubstitutedCoeffFamily L π φ U y)) j m
    rw [coeff_of_substitutedCoeffFamily hy hφ, coeff_of_substitutedCoeffFamily hy hφ] at h
    exact (hasSum_substitutedCoeffFamily_mul hy hφ x y j m).unique h)

theorem discSubstitutionRingHom_co (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) :
    L.co (DiscSubstitutionRingHom L π φ U hy hφ x) = SubstitutedCoeffFamily L π φ U x := coeff_of_substitutedCoeffFamily hy hφ x

theorem discSubstitutionRingHom_le (hy : UnitZpowCoeffBounds L c U) (hφ : ∀ z, ‖φ z‖ = ‖z‖) (x : K) : ‖DiscSubstitutionRingHom L π φ U hy hφ x‖ ≤ ‖x‖ :=
  norm_le_of_laurentCoeff_le L (norm_nonneg x) (fun j m => by rw [discSubstitutionRingHom_co]; exact norm_substitutedCoeffFamily_le hy hφ x j m)

end SubstitutionRingHom
end PadicSections.G.LocalCurveModels
