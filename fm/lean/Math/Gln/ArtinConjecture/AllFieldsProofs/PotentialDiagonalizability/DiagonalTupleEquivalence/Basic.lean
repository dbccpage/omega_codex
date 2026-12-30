import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DiagonalPoint
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DiagonalPermutationEquivalence
open PadicHodge
open scoped Matrix Classical

section
variable {V : Type} [CommRing V] {n : ℕ}

theorem diagonal_mul_permMatrix (σ : Equiv.Perm (Fin n)) (x : Fin n → V) :
    Matrix.diagonal x * pm V σ = pm V σ * Matrix.diagonal (fun l => x (σ l)) := by
  rw [permMatrix_mul_diagonal σ (fun l => x (σ l))]
  congr 2
  funext l
  simp

theorem diagonal_mul_permMatrix_inv (σ : Equiv.Perm (Fin n)) (x : Fin n → V) :
    Matrix.diagonal (fun l => x (σ l)) * pm V σ⁻¹ = pm V σ⁻¹ * Matrix.diagonal x := by
  rw [diagonal_mul_permMatrix σ⁻¹]
  congr 2
  funext l
  simp

theorem diagonalUnit_val₇ (v : Fin n → Vˣ) : (dgU v).val = Matrix.diagonal fun l => (v l).val := rfl

theorem diagonalUnit_inv_val₂ (v : Fin n → Vˣ) : ((dgU v)⁻¹).val = Matrix.diagonal fun l => ((v l)⁻¹ : Vˣ).val := rfl

theorem v_unit {N : ℕ} (w : Fin N → Equiv.Perm (Fin n)) (v : Fin n → V) (x : GL (Fin n) V)
    (h1 : x.val = dgT w v (Fin.last N)) (l : Fin n) : IsUnit (v l) := by
  rw [dgT, if_pos rfl, ← permMatrix_map_mul₂] at h1
  generalize ((Fin.cons 1 w : Fin (N + 1) → _) (Fin.last N))⁻¹ * (Fin.snoc w 1 : Fin (N + 1) → _) (Fin.last N) = s at h1
  have := ((pmU V s)⁻¹ * x).isUnit
  rw [Units.val_mul, h1, show pm V s = (pmU V s).val from rfl, Units.inv_mul_cancel_left] at this
  exact (Pi.isUnit_iff.1 (Matrix.isUnit_diagonal.1 this)) l

theorem col_ne {K : Type} [Field K] (g : GL (Fin n) K) (l : Fin n) : ∃ k, g.val k l ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have := congrFun (congrFun g.inv_mul l) l
  simp [Matrix.mul_apply, hc] at this

theorem unit_of_pow [IsDomain V] [ValuationRing V] {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
    (ρ : K) (U : Vˣ) (e : ℕ) (he : e ≠ 0) (h : ρ ^ e = algebraMap V K U) : ∃ R : Vˣ, algebraMap V K R = ρ := by
  rcases ValuationRing.isInteger_or_isInteger V ρ with ⟨x, hx⟩ | ⟨x, hx⟩
  · have h2 : x ^ e = U := IsFractionRing.injective V K (by rw [map_pow, hx, h])
    have hu : IsUnit x := (isUnit_pow_iff he).1 (by rw [h2]; exact U.isUnit)
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, hx]⟩
  · have h2 : x ^ e = ((U⁻¹ : Vˣ) : V) :=
      IsFractionRing.injective V K (by rw [map_pow, hx, inv_pow, h, map_units_inv])
    have hu : IsUnit x := (isUnit_pow_iff he).1 (by rw [h2]; exact U⁻¹.isUnit)
    refine ⟨hu.unit⁻¹, ?_⟩
    rw [map_units_inv, IsUnit.unit_spec, hx, inv_inv]
end

section
variable {V : Type} [CommRing V] [IsDomain V] {n N : ℕ}

def dP (S : SpecialFibreDatum V n N) (w : S.J → Fin N → Equiv.Perm (Fin n)) (ψ : S.J) (l : Fin n) : V :=
  ∏ i, if ((w ψ i)⁻¹ l).val < S.a i then S.d ψ i else 1

omit [IsDomain V] in
theorem chainMatrix_eq_diagonal_of_diagonalTuple (S : SpecialFibreDatum V n N) (w : S.J → Fin N → Equiv.Perm (Fin n)) (v : S.J → Fin n → V) (h : S.Tp V)
    (hv : ∀ ψ i, (h ψ i).val = dgT (w ψ) (v ψ) i) (ψ : S.J) :
    S.mat h ψ = Matrix.diagonal fun l => dP S w ψ l * v ψ l := by
  simp only [SpecialFibreDatum.mat, hv, dgT]
  rw [tup_Dm_eq_pm_mul_diagonal, inv_one, pm_one, Matrix.one_mul]
  rfl

theorem φF_alg (S : SpecialFibreDatum V n N) (x : V) : S.φF (algebraMap V _ x) = algebraMap V _ (S.φ x) := by
  simp [SpecialFibreDatum.φF, IsFractionRing.map]

theorem φF_pow (S : SpecialFibreDatum V n N) (q : ℕ) (hφ : ∀ a : V, S.φ a = a ^ q) (x : FractionRing V) :
    S.φF x = x ^ q := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := V) x
  rw [map_div₀, φF_alg, φF_alg, hφ, hφ, map_pow, map_pow, div_pow]

theorem rank_one (S : SpecialFibreDatum V n N) (l : Fin n) (g : S.J → GL (Fin n) (FractionRing V)) (α : S.J → FractionRing V)
    (hg : ∀ ψ k, S.φF ((g (S.prev ψ)).val k l) = (g ψ).val k l * α ψ) :
    ∃ s : S.J → FractionRing V, (∀ ψ, s ψ ≠ 0) ∧ (∀ ψ, α ψ ≠ 0) ∧ ∀ ψ, S.φF (s (S.prev ψ)) = s ψ * α ψ := by
  have : Nonempty (Fin n) := ⟨l⟩
  have α0 : ∀ ψ, α ψ ≠ 0 := fun ψ h0 => by
    obtain ⟨k, hk⟩ := col_ne (g (S.prev ψ)) l
    have := hg ψ k
    rw [h0, mul_zero] at this
    exact hk ((map_eq_zero_iff _ S.φF.injective).1 this)
  obtain ⟨k, k0, k1⟩ : ∃ k : S.J → Fin n, (∀ ψ, (g ψ).val (k ψ) l ≠ 0) ∧ ∀ ψ, k (S.prev ψ) = k ψ := by
    refine ⟨fun ψ => Classical.epsilon fun k => (g ψ).val k l ≠ 0,
      fun ψ => Classical.epsilon_spec (p := fun k => (g ψ).val k l ≠ 0) (col_ne _ _), fun ψ => ?_⟩
    have e : (fun k => (g (S.prev ψ)).val k l ≠ 0) = fun k => (g ψ).val k l ≠ 0 := funext fun j => by
      rw [eq_iff_iff, ← map_ne_zero_iff S.φF S.φF.injective, hg, mul_ne_zero_iff, and_iff_left (α0 ψ)]
    exact congrArg Classical.epsilon e
  refine ⟨fun ψ => (g ψ).val (k ψ) l, k0, α0, fun ψ => ?_⟩
  dsimp only
  rw [k1]
  exact hg ψ (k ψ)

theorem diag_same [ValuationRing V] (S : SpecialFibreDatum V n N) [Finite S.J] (hinj : Function.Injective S.prev) (q : ℕ)
    (hq : 1 < q) (hφ : ∀ a : V, S.φ a = a ^ q) (w : S.J → Fin N → Equiv.Perm (Fin n)) (z z' : S.Tp V)
    (hd : S.IsDiagonalChain w z) (hd' : S.IsDiagonalChain w z') (hs : S.Sol z) (hs' : S.Sol z') : S.SameLatticeChain z z' := by
  obtain ⟨v, hv⟩ := hd
  obtain ⟨v', hv'⟩ := hd'
  obtain ⟨g, hg⟩ := hs
  obtain ⟨g', hg'⟩ := hs'
  have col : ∀ (u : S.J → Fin n → V) (h : S.Tp V) (G : S.J → GL (Fin n) (FractionRing V)),
      (∀ ψ i, (h ψ i).val = dgT (w ψ) (u ψ) i) →
      (∀ ψ, (G (S.prev ψ)).val.map S.φF = (G ψ).val * (S.mat h ψ).map (algebraMap _ _)) →
      ∀ l ψ k, S.φF ((G (S.prev ψ)).val k l) = (G ψ).val k l * algebraMap V _ (dP S w ψ l * u ψ l) := by
    intro u h G hu hG l ψ k
    have := congrFun (congrFun (hG ψ) k) l
    simpa only [chainMatrix_eq_diagonal_of_diagonalTuple S w u h hu, Matrix.diagonal_map (map_zero _), Matrix.mul_diagonal,
      Matrix.map_apply] using this
  have vu : ∀ ψ l, IsUnit (v ψ l) := fun ψ l => v_unit (w ψ) (v ψ) (z ψ (Fin.last N)) (hv ψ _) l
  have vu' : ∀ ψ l, IsUnit (v' ψ l) := fun ψ l => v_unit (w ψ) (v' ψ) (z' ψ (Fin.last N)) (hv' ψ _) l
  have hR : ∀ l, ∃ R : S.J → Vˣ, ∀ ψ, S.φ (R (S.prev ψ)) * v ψ l = R ψ * v' ψ l := by
    intro l
    obtain ⟨s, s0, a0, hs⟩ := rank_one S l g _ (col v z g hv hg l)
    obtain ⟨s', s0', -, hs'⟩ := rank_one S l g' _ (col v' z' g' hv' hg' l)
    have P0 : ∀ ψ, algebraMap V (FractionRing V) (dP S w ψ l) ≠ 0 := fun ψ =>
      (mul_ne_zero_iff.1 (by rw [← map_mul]; exact a0 ψ)).1
    have V0 : ∀ ψ, algebraMap V (FractionRing V) (v ψ l) ≠ 0 := fun ψ =>
      (mul_ne_zero_iff.1 (by rw [← map_mul]; exact a0 ψ)).2
    obtain ⟨T, hT⟩ : ∃ T : S.J → Vˣ, ∀ ψ, (T ψ : V) * v ψ l = v' ψ l :=
      ⟨fun ψ => (vu' ψ l).unit * (vu ψ l).unit⁻¹, fun ψ => by
        simp only [Units.val_mul, mul_assoc, IsUnit.val_inv_mul, mul_one, IsUnit.unit_spec]⟩
    have key : ∀ ψ, S.φF (s' (S.prev ψ) / s (S.prev ψ)) = s' ψ / s ψ * algebraMap V _ (T ψ) := fun ψ => by
      rw [map_div₀, hs, hs']
      have e1 : algebraMap V (FractionRing V) (v' ψ l) = algebraMap V _ (T ψ) * algebraMap V _ (v ψ l) := by
        rw [← map_mul, hT]
      rw [map_mul, map_mul, e1]
      have := s0 ψ
      have := P0 ψ
      have := V0 ψ
      field_simp
    have ρ0 : ∀ ψ, s' ψ / s ψ ≠ 0 := fun ψ => div_ne_zero (s0' ψ) (s0 ψ)
    have unitR : ∀ ψ0, ∃ R : Vˣ, algebraMap V (FractionRing V) R = s' ψ0 / s ψ0 := by
      intro ψ0
      have hit : ∀ m : ℕ, ∃ U : Vˣ, (s' (S.prev^[m] ψ0) / s (S.prev^[m] ψ0)) ^ (q ^ m) =
          s' ψ0 / s ψ0 * algebraMap V _ U := by
        intro m
        induction m with
        | zero => exact ⟨1, by simp⟩
        | succ m ih =>
          obtain ⟨U, hU⟩ := ih
          refine ⟨U * T (S.prev^[m] ψ0) ^ (q ^ m), ?_⟩
          rw [Function.iterate_succ_apply', pow_succ', pow_mul, ← φF_pow S q hφ, key, mul_pow, hU,
            Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, mul_assoc]
      have hper : ψ0 ∈ Function.periodicPts S.prev := hinj.mem_periodicPts ψ0
      have f0 := Function.minimalPeriod_pos_of_mem_periodicPts hper
      obtain ⟨U, hU⟩ := hit (Function.minimalPeriod S.prev ψ0)
      rw [Function.iterate_minimalPeriod] at hU
      have hqf : 1 < q ^ Function.minimalPeriod S.prev ψ0 := Nat.one_lt_pow f0.ne' hq
      refine unit_of_pow _ U (q ^ Function.minimalPeriod S.prev ψ0 - 1) (by omega) ?_
      apply mul_left_cancel₀ (ρ0 ψ0)
      rw [← pow_succ', Nat.sub_add_cancel hqf.le, hU]
    choose R hR using unitR
    refine ⟨R, fun ψ => IsFractionRing.injective V (FractionRing V) ?_⟩
    rw [map_mul, map_mul, ← φF_alg, hR, hR, key, ← hT, map_mul]
    ring
  choose R hR using hR
  refine ⟨fun ψ => dgU fun l => R l ψ, fun ψ i => dgU fun l => R (w ψ i l) ψ,
    fun ψ i => dgU fun l => R (w ψ i l) ψ, fun ψ i => diagonalUnit_mul_partialDiagonal_comm _ _ _, fun ψ i => ?_⟩
  have hc : (Fin.cons (dgU fun l => R l ψ) (fun i => dgU fun l => R (w ψ i l) ψ) : Fin (N + 1) → GL (Fin n) V) i =
      dgU fun l => R ((Fin.cons 1 (w ψ) : Fin (N + 1) → Equiv.Perm (Fin n)) i l) ψ := by
    induction i using Fin.cases <;> simp
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, hc, hv' ψ i, hv ψ i, diagonalUnit_inv_val₂]
  induction i using Fin.lastCases with
  | last =>
    have e2 : (Matrix.GeneralLinearGroup.map S.φ (dgU fun l => R l (S.prev ψ))).val =
        Matrix.diagonal fun l => S.φ (R l (S.prev ψ)) := by
      show ((dgU fun l => R l (S.prev ψ)).val).map S.φ = _
      rw [diagonalUnit_val₇]
      exact Matrix.diagonal_map (map_zero _)
    beta_reduce
    rw [Fin.snoc_last, dgT, dgT, if_pos rfl, if_pos rfl, Fin.snoc_last, pm_one, Matrix.mul_one, e2]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (pm V _), diagonal_mul_permMatrix_inv (x := fun l => ((R l ψ)⁻¹ : Vˣ).val),
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg _ (congrArg Matrix.diagonal (funext fun l => ?_))
    rw [mul_comm (v ψ l), hR l ψ, ← mul_assoc, Units.inv_mul, one_mul]
  | cast j =>
    have e3 : (Matrix.diagonal fun l => (((R (w ψ j l) ψ)⁻¹ : Vˣ) : V) * (R (w ψ j l) ψ : V)) = 1 := by
      rw [← Matrix.diagonal_one]
      exact congrArg Matrix.diagonal (funext fun l => Units.inv_mul _)
    beta_reduce
    rw [Fin.snoc_castSucc, dgT, dgT, if_neg (Fin.castSucc_lt_last j).ne, if_neg (Fin.castSucc_lt_last j).ne,
      Fin.snoc_castSucc, Matrix.mul_one, diagonalUnit_val₇]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (pm V _), diagonal_mul_permMatrix_inv (x := fun l => ((R l ψ)⁻¹ : Vˣ).val),
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _) (pm V (w ψ j)), diagonal_mul_permMatrix, Matrix.mul_assoc,
      Matrix.diagonal_mul_diagonal, e3, Matrix.mul_one]
end
end ArtinAllFieldsProofs.DiagonalPermutationEquivalence
