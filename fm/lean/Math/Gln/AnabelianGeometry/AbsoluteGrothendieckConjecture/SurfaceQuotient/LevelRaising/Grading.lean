import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.Substitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.GroupElements

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules MvPowerSeries
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev up_Q (h : ℕ) : Type := Fin h → ZMod p
abbrev groupRingModPrimePow (h K : ℕ) : Type := AddMonoidAlgebra (ZMod (p ^ K)) (up_Q p h)
abbrev up_B (h K : ℕ) : Type := MvPowerSeries (Fin h) (groupRingModPrimePow p h K)
abbrev powerSeriesModPrimePow (h K : ℕ) : Type := MvPowerSeries (Fin h) (ZMod (p ^ K))

def up_bar {h : ℕ} (a : Fin h → ℤ_[p]) : up_Q p h := fun j => PadicInt.toZMod (a j)
def up_T (h K : ℕ) (q : up_Q p h) : groupRingModPrimePow p h K := AddMonoidAlgebra.single q 1
def padicIntToGroupRingModPrimePow (h K : ℕ) : ℤ_[p] →+* groupRingModPrimePow p h K :=
  (AddMonoidAlgebra.singleZeroRingHom : ZMod (p ^ K) →+* groupRingModPrimePow p h K).comp (PadicInt.toZModPow K)
def up_mc (h K : ℕ) : padicIntMvPowerSeries p h →+* up_B p h K := MvPowerSeries.map (padicIntToGroupRingModPrimePow p h K)
def up_rK (h K : ℕ) : padicIntMvPowerSeries p h →+* powerSeriesModPrimePow p h K := MvPowerSeries.map (PadicInt.toZModPow K)
def up_Z (h K : ℕ) : Fin h → up_B p h K :=
  fun i => C (up_T p h K (-Pi.single i 1)) * (1 + X i) - 1

theorem up_dvd_iff (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

theorem up_T_add (h K : ℕ) (q q' : up_Q p h) : up_T p h K (q + q') = up_T p h K q * up_T p h K q' := by
  simp only [up_T, AddMonoidAlgebra.single_mul_single, mul_one]

theorem up_T_zero (h K : ℕ) : up_T p h K 0 = 1 := rfl

theorem up_Q_nsmul {h : ℕ} (q : up_Q p h) : p • q = 0 := by
  funext j
  simp

theorem up_T_pow (h K : ℕ) (q : up_Q p h) : up_T p h K q ^ p = 1 := by
  rw [up_T, AddMonoidAlgebra.single_pow, one_pow, up_Q_nsmul]
  rfl

theorem up_nilp {R : Type} [CommRing R] {x : R} {K : ℕ} (hx : x ^ p = 1) (hK : (p : R) ^ K = 0) :
    IsNilpotent (x - 1) := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (x - 1) 1
  rw [sub_add_cancel, hx, one_pow] at hr
  have e : (x - 1) ^ p = (p : R) * (-((x - 1) * r)) := by linear_combination -hr
  exact ⟨p * K, by rw [pow_mul, e, mul_pow, hK, zero_mul]⟩

theorem up_Z_hasSubst (h K : ℕ) : HasSubst (up_Z p h K) := by
  refine hasSubst_of_constantCoeff_nilpotent fun i => ?_
  have e : constantCoeff (up_Z p h K i) = up_T p h K (-Pi.single i 1) - 1 := by
    simp [up_Z]
  rw [e]
  refine up_nilp p (K := K) (up_T_pow p h K _) ?_
  rw [← Nat.cast_pow, ← map_natCast (AddMonoidAlgebra.singleZeroRingHom : ZMod (p ^ K) →+* groupRingModPrimePow p h K),
    ZMod.natCast_self, map_zero]

def up_Psi (h K : ℕ) : padicIntMvPowerSeries p h →+* up_B p h K :=
  (substAlgHom (R := groupRingModPrimePow p h K) (up_Z_hasSubst p h K)).toRingHom.comp (up_mc p h K)

theorem up_Psi_apply (h K : ℕ) (x : padicIntMvPowerSeries p h) : up_Psi p h K x = subst (up_Z p h K) (up_mc p h K x) :=
  substAlgHom_apply (up_Z_hasSubst p h K) _

def up_Deg (h : ℕ) (q : up_Q p h) : Set (padicIntMvPowerSeries p h) :=
  {x | ∀ K : ℕ, up_Psi p h K x = C (up_T p h K q) * up_mc p h K x}

theorem up_deg_mul {h : ℕ} {q q' : up_Q p h} {x x' : padicIntMvPowerSeries p h} (hx : x ∈ up_Deg p h q)
    (hx' : x' ∈ up_Deg p h q') : x * x' ∈ up_Deg p h (q + q') := by
  intro K
  rw [map_mul, map_mul, hx K, hx' K, up_T_add, map_mul]
  ring

theorem up_deg_one {h : ℕ} : (1 : padicIntMvPowerSeries p h) ∈ up_Deg p h 0 := by
  intro K
  rw [up_T_zero, map_one, map_one, map_one, mul_one]

theorem up_deg_pow {h : ℕ} {q : up_Q p h} {x : padicIntMvPowerSeries p h} (hx : x ∈ up_Deg p h q) (n : ℕ) :
    x ^ n ∈ up_Deg p h (n • q) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact up_deg_one p
  | succ n ih => rw [pow_succ, succ_nsmul]; exact up_deg_mul p ih hx

theorem up_deg_prod {h : ℕ} {ι : Type} (s : Finset ι) (q : ι → up_Q p h) (x : ι → padicIntMvPowerSeries p h)
    (hx : ∀ i, x i ∈ up_Deg p h (q i)) : ∏ i ∈ s, x i ∈ up_Deg p h (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact up_deg_one p
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha]; exact up_deg_mul p (hx a) ih

theorem up_deg_X {h : ℕ} (i : Fin h) : (1 + X i : padicIntMvPowerSeries p h) ∈ up_Deg p h (-Pi.single i 1) := by
  intro K
  have e : up_mc p h K (X i) = X i := map_X _ _
  rw [map_add, map_add, map_one, map_one, up_Psi_apply, e, subst_X (up_Z_hasSubst p h K), up_Z]
  ring

theorem up_grp_row {h : ℕ} (i : Fin h) :
    DeterminantFactorization.grp p (((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) i) = (1 + X i) ^ p := by
  have e : ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) i = p • Pi.single i (1 : ℤ_[p]) := by
    funext k
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have g : ∀ n : ℕ, DeterminantFactorization.grp p (n • Pi.single i (1 : ℤ_[p])) = (1 + X i) ^ n := by
    intro n
    induction n with
    | zero => rw [zero_smul, pow_zero, DeterminantFactorization.IntegralLogarithm₃.grp_zero_eq_one]
    | succ n ih => rw [succ_nsmul, DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul, ih, pow_succ, DeterminantFactorization.IntegralLogarithm₃.grp_single]
  rw [e, g]

theorem up_deg_phi {h : ℕ} (f : padicIntMvPowerSeries p h) :
    DeterminantFactorization.push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) f ∈ up_Deg p h 0 := by
  intro K
  have hs := DeterminantFactorization.IntegralLogarithm₃.push_hasSubst (p := p) ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p]))
  set Y : Fin h → padicIntMvPowerSeries p h :=
    fun i => DeterminantFactorization.grp p (((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) i) - 1 with hY
  have e : up_mc p h K (DeterminantFactorization.push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) f) =
      subst (fun i => up_mc p h K (Y i)) (up_mc p h K f) := map_subst hs f
  have hs' : HasSubst (fun i => up_mc p h K (Y i)) := by
    refine hasSubst_of_constantCoeff_zero fun i => ?_
    rw [up_mc, constantCoeff_map, hY]
    simp only [map_sub, DeterminantFactorization.IntegralLogarithm₃.grp_cc, map_one, sub_self, map_zero]
  have hfix : (fun i => subst (up_Z p h K) (up_mc p h K (Y i))) = fun i => up_mc p h K (Y i) := by
    funext i
    have h1 := up_deg_pow p (up_deg_X p i) p K
    rw [up_Q_nsmul, up_T_zero, map_one, one_mul] at h1
    rw [← up_Psi_apply, hY]
    simp only [up_grp_row]
    rw [map_sub, map_sub, h1, map_one, map_one]
  rw [up_T_zero, map_one, one_mul, up_Psi_apply, e,
    subst_comp_subst_apply hs' (up_Z_hasSubst p h K), hfix]

theorem up_deg_push {j h : ℕ} (B : Matrix (Fin j) (Fin h) ℤ_[p]) (f : padicIntMvPowerSeries p j) :
    DeterminantFactorization.push p ((p : ℤ_[p]) • B) f ∈ up_Deg p h 0 := by
  have := up_deg_phi p (DeterminantFactorization.push p B f)
  rwa [DeterminantFactorization.IntegralLogarithm₃.push_push_eq_push_mul, Matrix.mul_smul, Matrix.mul_one] at this

theorem up_deg_th {h : ℕ} (a : Fin h → ℤ_[p]) : th p a ∈ up_Deg p h (-up_bar p a) := by
  have hc : ∀ j, ∃ c : ℤ_[p], a j - ((PadicInt.toZMod (a j)).val : ℤ_[p]) = p * c := fun j =>
    (up_dvd_iff p _).2 (by rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self])
  choose c hc using hc
  have ea : a = (fun j => ((PadicInt.toZMod (a j)).val : ℤ_[p])) +
      Matrix.vecMul c ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) := by
    rw [Matrix.vecMul_smul, Matrix.vecMul_one]
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination hc j
  have e1 : th p a = (∏ j, (1 + X j : padicIntMvPowerSeries p h) ^ (PadicInt.toZMod (a j)).val) *
      DeterminantFactorization.push p ((p : ℤ_[p]) • (1 : Matrix (Fin h) (Fin h) ℤ_[p])) (DeterminantFactorization.grp p c) := by
    rw [DeterminantFactorization.IntegralLogarithm₃.push_grp]
    have := congrArg (DeterminantFactorization.grp p) ea
    rw [DeterminantFactorization.IntegralLogarithm₃.grp_add_eq_mul] at this
    refine this.trans ?_
    congr 1
    exact Finset.prod_congr rfl fun j _ => MultivariableSenOperator.MultiplicativeLeafOperator.padicBinomialPow_natCast j _
  have h1 := up_deg_mul p (up_deg_prod p Finset.univ _ _
    fun j => up_deg_pow p (up_deg_X p j) (PadicInt.toZMod (a j)).val) (up_deg_phi p (DeterminantFactorization.grp p c))
  have e2 : (∑ j, (PadicInt.toZMod (a j)).val • (-Pi.single j 1 : up_Q p h)) + 0 = -up_bar p a := by
    funext i
    have h0 := ZMod.natCast_zmod_val (PadicInt.toZMod (a i))
    simp [Finset.sum_apply, Pi.single_apply, up_bar] at h0 ⊢
    exact h0
  rwa [e2, ← e1] at h1

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
