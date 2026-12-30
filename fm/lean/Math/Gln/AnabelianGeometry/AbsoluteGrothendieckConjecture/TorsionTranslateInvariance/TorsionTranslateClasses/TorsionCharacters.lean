import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.Statement
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.W72.U
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem gaussField_variables_linearIndependent {g : ℕ} (G : GaussField₂ p g) (b : Fin g → ℂ_[p]) (hb : ∑ l, G.θ l * G.io (b l) = 0) : b = 0 := by
  classical
  let a : Fin g → G.C' := fun l => ⟨G.io (b l), (G.memIffMemRangeEmbedding _).2 ⟨b l, rfl⟩⟩
  let P : MvPolynomial (Fin g) G.C' := ∑ l, MvPolynomial.C (a l) * MvPolynomial.X l
  have hev : MvPolynomial.eval₂ G.C'.subtype G.θ P = 0 := by
    rw [← hb]
    simp [P, a, mul_comm]
  have h0 := G.gauss P
  rw [hev, norm_zero] at h0
  have hco : ∀ l, MvPolynomial.coeff (Finsupp.single l 1) P = a l := by
    intro l
    simp only [P, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_X]
    rw [Finset.sum_eq_single l]
    · simp
    · intro l' _ hl'
      rw [if_neg]; · simp
      intro e; exact hl' (Finsupp.single_left_injective one_ne_zero e)
    · simp
  funext l
  by_contra hne
  have ha : a l ≠ 0 := by
    intro e
    apply hne
    have : G.io (b l) = 0 := congrArg Subtype.val e
    exact (map_eq_zero_iff G.io G.io.injective).1 this
  have hm : Finsupp.single l 1 ∈ P.support := by
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hco]; exact ha
  have hle : ‖((P.coeff (Finsupp.single l 1) : G.C') : G.CC)‖₊ ≤
      P.support.sup fun m => ‖((P.coeff m : G.C') : G.CC)‖₊ :=
    Finset.le_sup (f := fun m => ‖((P.coeff m : G.C') : G.CC)‖₊) hm
  have hz : (P.support.sup fun m => ‖((P.coeff m : G.C') : G.CC)‖₊) = 0 := by
    unfold mvPolynomialGaussNorm at h0
    exact_mod_cast h0.symm
  rw [hz, hco] at hle
  have : ‖((a l : G.C') : G.CC)‖₊ = 0 := le_antisymm hle bot_le
  rw [nnnorm_eq_zero] at this
  exact ha (Subtype.ext this)

theorem pow_mod_of_pow_eq_one {M : Type*} [Monoid M] {z : M} {N : ℕ} (hz : z ^ N = 1) (k : ℕ) : z ^ (k % N) = z ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k N, pow_add, pow_mul, hz, one_pow, one_mul]

def powZModPow {CC : Type*} [Monoid CC] (m : ℕ) (z : CC) (u : ℤ_[p]) : CC := z ^ (PadicInt.toZModPow m u).val

theorem powZModPow_add {CC : Type*} [Monoid CC] (m : ℕ) (z : CC) (hz : z ^ p ^ m = 1) (u v : ℤ_[p]) :
    powZModPow m z (u + v) = powZModPow m z u * powZModPow m z v := by
  unfold powZModPow
  have e : PadicInt.toZModPow m (u + v) = PadicInt.toZModPow m u + PadicInt.toZModPow m v :=
    RingHom.map_add _ u v
  rw [e, ZMod.val_add, pow_mod_of_pow_eq_one hz, pow_add]

theorem powZModPow_zero {CC : Type*} [Monoid CC] (m : ℕ) (z : CC) : powZModPow m z (0 : ℤ_[p]) = 1 := by
  unfold powZModPow
  rw [RingHom.map_zero, ZMod.val_zero, pow_zero]

theorem powZModPow_one {CC : Type*} [Monoid CC] (m : ℕ) (z : CC) (hm : 1 < p ^ m) : powZModPow m z (1 : ℤ_[p]) = z := by
  haveI : Fact (1 < p ^ m) := ⟨hm⟩
  unfold powZModPow
  rw [RingHom.map_one, ZMod.val_one, pow_one]

def addCharOfRootsOfUnity {CC : Type*} [CommMonoid CC] {h : ℕ} (m : ℕ) (z : Fin h → CC) (hz : ∀ i, z i ^ p ^ m = 1) :
    AddChar (Fin h → ℤ_[p]) CC where
  toFun a := ∏ i, powZModPow m (z i) (a i)
  map_zero_eq_one' := Finset.prod_eq_one fun i _ => powZModPow_zero m (z i)
  map_add_eq_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => powZModPow_add m (z i) (hz i) (a i) (b i)

theorem addCharOfRootsOfUnity_apply {CC : Type*} [CommMonoid CC] {h : ℕ} (m : ℕ) (z : Fin h → CC) (hz : ∀ i, z i ^ p ^ m = 1)
    (a : Fin h → ℤ_[p]) : addCharOfRootsOfUnity m z hz a = ∏ i, powZModPow m (z i) (a i) := rfl

theorem exists_addChar_of_pow_eq_one {CC : Type*} [CommMonoid CC] {h : ℕ} (z : Fin h → CC) (n : ℕ) (hz : ∀ i, z i ^ p ^ n = 1) :
    ∃ ψ : AddChar (Fin h → ℤ_[p]) CC, (∀ i, ψ (Pi.single i 1) = z i) ∧ ∀ a, ψ a ^ p ^ n = 1 := by
  have hz' : ∀ i, z i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hz, one_pow]
  have hm : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt
  refine ⟨addCharOfRootsOfUnity (n + 1) z hz', fun i => ?_, fun a => ?_⟩
  · rw [addCharOfRootsOfUnity_apply]
    rw [Finset.prod_eq_single i]
    · rw [Pi.single_eq_same, powZModPow_one _ _ hm]
    · intro i' _ hi'; rw [Pi.single_eq_of_ne hi', powZModPow_zero]
    · simp
  · rw [addCharOfRootsOfUnity_apply]
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by
      unfold powZModPow; rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]

end
end AbsoluteGrothendieck.W72.U
