import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.SystemMember
import Gln.Functoriality.SmallRank.AutomorphicForms.DworkAutomorphy.CharactersOverTowers
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityWeightTwo.BigImage
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSurfaces.GroupObjectPullback
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Matrix
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseSystemMember
open SystemCharacterData
variable {S : Sys} {F k M : Fld} {t v : S.E} {b b' : ℤ} {c : G} {δ δ' : M} {χ : G → M} {n : ℕ} {l : ℕ} [Fact l.Prime]
  {lam : M →+* ℚ_[l]} {β : ℤ_[l]} {κ : G → ℤ_[l]} {j : Matrix (Fin 4) (Fin 2) ℤ_[l]} {p : Matrix (Fin 2) (Fin 4) ℤ_[l]}
  {s : G →* SquareMatrix₄ 2 ℤ_[l]}
def rp (s : G →* SquareMatrix₄ 2 ℤ_[l]) : Rep 2 ℤ_[l] := fun g => s.toHomUnits g
theorem up_val {m : ℕ} (r : Rep m ℤ_[l]) (g : G) : (up r g).val = (r g).val.map (zq l) := rfl
theorem injective_padicIntToAlgClosure : Function.Injective (zq l) := (algebraMap ℚ_[l] (Ql l)).injective.comp Subtype.val_injective
theorem continuous_padicIntToAlgClosure : Continuous (zq l) := (continuous_algebraMap ℚ_[l] (Ql l)).comp continuous_subtype_val
theorem sq_mem (q : IsQuadraticExtensionFld ⊥ F) (g : G) : g * g ∈ Gal F := by
  by_cases h : g ∈ Gal F
  exacts [mul_mem h h, two q _ _ h h]

theorem complexConjugation_isConj {c c' : G} (h : IsComplexConjugation₄ c) (h' : IsComplexConjugation₄ c') : ∃ x : G, c' = x * c * x⁻¹ := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  letI := ψ.toAlgebra
  haveI : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq fun q => by simp
  have e : ∀ z, ψ ((φ.toRatAlgHom.restrictNormal' Qb) z) = φ z := fun z => φ.toRatAlgHom.restrictNormal_commutes Qb z
  refine ⟨φ.toRatAlgHom.restrictNormal' Qb, AlgEquiv.ext fun z => ψ.injective ?_⟩
  rw [hψ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, hφ, ← e]
  simp

section
variable (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (m : IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s)
include m
theorem s_eq (g : G) : s g = κ g • (p * (A0 F v l g * j)) := by
  rw [← Matrix.mul_smul, ← Matrix.smul_mul, m.eq, ← Matrix.mul_assoc, m.pj, Matrix.one_mul]

theorem tr_s (g : G) : 2 * β * (s g).trace = κ g * (β * (A0 F v l g).trace + (S.τ l t * A0 F v l g).trace) := by
  rw [s_eq m, trace_smul, trace_mul_comm, Matrix.mul_assoc, smul_eq_mul, mul_left_comm, ← smul_eq_mul (2 * β), ← trace_smul,
    ← mul_smul_comm, m.jp, mul_add, trace_add, trace_mul_comm _ (S.τ l t)]
  simp

include D
theorem b0 : β ≠ 0 := fun h => D.st.1 (by have := m.bb; rw [h] at this; exact_mod_cast this.symm)

theorem sk {g : G} (h : g ∈ Gal k) : (S.ρ l g).val * j = j * s g := by
  have hF := Gal_anti D.le h
  have : κ g = 1 := Subtype.val_injective (by rw [m.hκ]; simp [ka, hF, (D.triv g h).1])
  simpa [this, A0, U, hF] using m.eq g

theorem member_character_pow_eq_one {g : G} (h : g ∈ Gal F) : κ g ^ n = 1 := Subtype.val_injective (by
  show ((κ g ^ n : ℤ_[l]) : ℚ_[l]) = _
  push_cast; rw [m.hκ, ← map_pow]; simp [ka, h, D.pw])

include o
theorem cont : Continuous s := by
  haveI := D.fdk
  refine continuous_of_continuousAt_one s (ContinuousAt.congr (f := fun g => p * ((S.ρ l g).val * j))
    (continuous_const.matrix_mul ((o.cts l).matrix_mul continuous_const)).continuousAt ?_)
  filter_upwards [(isOpen_Gal k).mem_nhds (one_mem _)] with g hg
  rw [sk D m hg, ← Matrix.mul_assoc, m.pj, Matrix.one_mul]

theorem unr {P : Ideal Zb} (hP : P.IsMaximal) (hB : Off S.B P) (hl : (l : Zb) ∉ P) (hk : Ine P ≤ Gal k) {g : G}
    (hg : g ∈ Ine P) : s g = 1 := by
  have := sk D m (hk hg)
  rw [(o.frob l P hP hB hl).1 g ⟨hg, mem_bot g⟩, Units.val_one, Matrix.one_mul] at this
  rw [← Matrix.one_mul (s g), ← m.pj, Matrix.mul_assoc, ← this]

theorem eig (g : G) {z : Ql l} (hz : z ∈ (up (rp s) g).val.charpoly.roots) :
    ∃ y ∈ (up (S.ρ l) g).val.charpoly.roots, z ^ (2 * n) = y ^ (2 * n) := by
  have h := sq_mem D.qd g
  refine root_pow (j := j.map (zq l)) (p := p.map (zq l)) (x := zq l (κ (g * g)))
    (by rw [← Matrix.map_mul, m.pj]; simp) D.n0 (by rw [← map_pow, member_character_pow_eq_one D m h, map_one]) ?_ hz
  have := congrArg (Matrix.map · (zq l)) (m.eq (g * g))
  simp only [A0, U, if_pos h, map_one, one_mul, map_mul, rmul o, Matrix.map_mul] at this
  rw [Matrix.map_smul' _ _ _ (map_mul (zq l)), Matrix.map_mul] at this
  exact this

theorem odd (hO : T.PieceOddDeterminant) {c' : G} (h : IsComplexConjugation₄ c') : (s c').det = -1 := by
  obtain ⟨x, rfl⟩ := complexConjugation_isConj D.cc h
  have vc : S.τ l v * (S.ρ l c).val = (S.ρ l c).val * S.τ l v := by simpa [D.cv] using o.eqv l c v
  have e1 : (A0 F v l c).trace = 0 := by simpa [A0, U, D.cF] using hO S v b' c o D.sv D.cc D.cv l
  have e2 : (S.τ l t * A0 F v l c).trace = 0 := by
    refine tr0 (T := S.τ l v) D.sv.1 (by rw [← map_mul, D.sv.2.1, map_intCast]) ?_
    simp only [A0, U, if_neg D.cF]
    rw [← mul_assoc, ← map_mul, D.vt, map_neg, map_mul, neg_mul, mul_assoc, mul_assoc, mul_assoc, ← vc]
  have e3 := tr_s m c
  rw [e1, e2, mul_zero, add_zero, mul_zero, mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero (b0 D m))] at e3
  have e4 := two_mul_det_eq_trace_sq_sub (s c)
  rw [e3, ← map_mul, TotallyRealModularity.SmoothingRotationAverages.cc_sq D.cc, map_one] at e4
  have e5 : (s c).det = -1 := mul_left_cancel₀ two_ne_zero (by rw [e4]; simp)
  rw [map_mul, map_mul, det_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul, e5]

theorem isContinuousFinitelyRamified_member {B : Finset ℕ} (hB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal k) : IsContinuousFinitelyRamified ⊥ (up (rp s)) where
  hom a _ a' _ := by simp [up, rp]
  cont := ((cont o D m).matrix_map continuous_padicIntToAlgClosure).continuousOn
  fin := ⟨S.B ∪ B ∪ {l}, fun P hP h g hg => Units.ext (by
    have := unr o D m hP (fun q hq => h q (by simp [hq])) (h l (by simp) Fact.out)
      (hB P hP fun q hq => h q (by simp [hq])) hg.1
    show (s g).map (zq l) = 1
    rw [this]; simp)⟩

theorem wt (h : IsPureOfWeight₅ 1 ⊥ (up (S.ρ l))) : IsPureOfWeight₅ 1 ⊥ (up (rp s)) := by
  obtain ⟨B, h⟩ := h
  refine ⟨B, fun P hP hB φ hφ z hz ι => ?_⟩
  obtain ⟨y, hy, e⟩ := eig o D m φ hz
  rw [← h P hP hB φ hφ y hy ι]
  have := D.n0
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by omega : 2 * n ≠ 0)).1 ?_
  rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, e]

omit o in
theorem inertiaEigenvaluesOneOrCyclotomic_up_rp (hs : SplC l k) (h : InertiaEigenvaluesOneOrCyclotomic ⊥ (up (S.ρ l))) : InertiaEigenvaluesOneOrCyclotomic ⊥ (up (rp s)) := fun P hP hl g hg z hz => by
  refine h P hP hl g hg z (root_sub (j := j.map (zq l)) (p := p.map (zq l)) (by rw [← Matrix.map_mul, m.pj]; simp) ?_ hz)
  rw [up_val, up_val, ← Matrix.map_mul, ← Matrix.map_mul, sk D m (hs P hP hl (Ine_le_Dec P hg.1))]; rfl

theorem pz : S.IsEigenlatticeAction (Gal k) t β (rp s) ∧ S.IsEigenlatticeAction (Gal k) t (-β) (rp s) := by
  have ij : Function.Injective j.mulVec := fun x y h => by
    rw [← one_mulVec x, ← one_mulVec y, ← m.pj, ← mulVec_mulVec, ← mulVec_mulVec, h]
  refine ⟨⟨j, ij, m.tj, fun g hg => sk D m hg⟩, S.τ l v * j, fun x y h => ij ?_, ?_, fun g hg => ?_⟩
  · have := congrArg (S.τ l v).mulVec h
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← map_mul, D.sv.2.1, map_intCast, ← zsmul_one,
      Matrix.smul_mul, Matrix.one_mul, smul_mulVec, smul_mulVec] at this
    exact smul_right_injective _ D.sv.1 this
  · rw [← Matrix.mul_assoc, ← map_mul, ← neg_neg (t * v), ← D.vt, map_neg, map_mul, Matrix.neg_mul, Matrix.mul_assoc, m.tj,
      Matrix.mul_smul, neg_smul]
  · rw [← Matrix.mul_assoc, ← o.eqv, (D.triv g hg).2, Matrix.mul_assoc, sk D m hg, Matrix.mul_assoc]; rfl
end

end GammaCaseSystemMember
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Matrix
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseSystemMember
open SystemCharacterData
variable {S : Sys} {F k M : Fld} {t v : S.E} {b b' : ℤ} {c : G} {δ δ' : M} {χ : G → M} {n : ℕ}
variable (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n)
include o D
theorem exists_prime_isSystemMemberAt (hs : T.OrdinaryDistinguishedPrimes) (N : Fld) (hN : FiniteDimensional ℚ N) (B : Finset ℕ) : ∃ c₀ : ℕ, ∀ b₀ : ℕ,
    ∃ (l : ℕ) (_ : Fact l.Prime), b₀ < l ∧ SplC l N ∧ SplC l k ∧ Bdd B c₀ l ∧ S.Ord l ∧ S.IsDistinguishedAt₂ l ∧
      ∃ (lam : M →+* ℚ_[l]), ∃ β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s := by
  haveI := D.fdk; haveI := D.fdM
  obtain ⟨c₀, h⟩ := hs S (N ⊔ k ⊔ M) B o inferInstance
  refine ⟨c₀, fun b₀ => ?_⟩
  obtain ⟨l, hl, h1, h2, h3⟩ := h (max b₀ (2 * b * b').natAbs)
  haveI := Fact.mk hl
  have sp : ∀ K ≤ N ⊔ k ⊔ M, SplC l K := fun K e P hP h => (h2 P hP h).trans (Gal_anti e)
  obtain ⟨lam⟩ := TotallyRealModularity.ResidualImagePowerSums.ex_lam D.fdM (sp M le_sup_right)
  refine ⟨l, this, (le_max_left _ _).trans_lt h1, sp N (le_sup_left.trans le_sup_left), sp k (le_sup_right.trans le_sup_left),
    h3.1, h3.2.1, h3.2.2, lam, con o D lam (PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun e => ?_)))⟩
  have := Nat.le_of_dvd (Int.natAbs_pos.2 (mul_ne_zero (mul_ne_zero two_ne_zero D.st.1) D.sv.1))
    (Int.natCast_dvd.1 ((PadicInt.norm_int_lt_one_iff_dvd _).1 e))
  omega

theorem val {P : Ideal Zb} (hP : P.IsMaximal) (hB : Off S.B P) {φ : G} (hφ : IsFrob ⊥ P φ) (i : ℕ) : ∃ a : M,
    ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s → (l : Zb) ∉ P →
      (((s (φ ^ (i + 1))).trace : ℤ_[l]) : ℚ_[l]) = lam a := by
  obtain ⟨x, hx⟩ := o.rat (U F v (φ ^ (i + 1))) P φ i hP hB hφ
  obtain ⟨y, hy⟩ := o.rat (t * U F v (φ ^ (i + 1))) P φ i hP hB hφ
  refine ⟨ka F c δ' χ (φ ^ (i + 1)) * (δ * x + y) / (2 * δ), fun l _ lam β κ j p s m hl => ?_⟩
  have pw : ∀ r, (S.ρ l (φ ^ r)).val = (S.ρ l φ).val ^ r := fun r => by
    induction r with
    | zero => simpa using system_rho_one o
    | succ r ih => rw [pow_succ, rmul o, ih, pow_succ]
  have e := tr_s m (φ ^ (i + 1))
  rw [A0, pw, ← mul_assoc, ← map_mul, hx l hl, hy l hl] at e
  have e' := congrArg ((↑) : ℤ_[l] → ℚ_[l]) e
  have b0 : (β : ℚ_[l]) ≠ 0 := PadicInt.coe_ne_zero.2 (b0 D m)
  push_cast at e'
  simp only [map_div₀, map_mul, map_add, map_intCast, map_ofNat, ← m.hβ, ← m.hκ, ← e']
  field_simp
  rfl

theorem ad (hs : T.OrdinaryDistinguishedPrimes) (hL : CoefficientIntegralityPurity) {B : Finset ℕ} (hB : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Ine P ≤ Gal k)
    (P : Ideal Zb) : ∃ a d : M, (IsIntegral ℤ a ∧ IsIntegral ℤ d) ∧ (P.IsMaximal → Off (S.B ∪ B) P →
      (∀ (σ : M →+* ℂ) (α : ℂ), α ^ 2 - σ a * α + σ d = 0 → ‖α‖ = √(normOfPlaceUnder ⊥ P)) ∧
      ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s → (l : Zb) ∉ P →
        Unram ⊥ P (rp s) ∧ ∀ φ, IsFrob ⊥ P φ → (((rp s φ).val.trace : ℤ_[l]) : ℚ_[l]) = lam a ∧
          (((rp s φ).val.det : ℤ_[l]) : ℚ_[l]) = lam d) := by
  by_cases h : P.IsMaximal ∧ Off (S.B ∪ B) P
  swap
  · exact ⟨0, 0, ⟨isIntegral_zero, isIntegral_zero⟩, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  obtain ⟨hP, h⟩ := h
  have h1 : Off S.B P := fun q hq => h q (by simp [hq])
  have h2 := hB P hP fun q hq => h q (by simp [hq])
  obtain ⟨φ, hφ⟩ := EllipticTateModule.ine.2.2.1 ⊥ P inferInstance hP
  obtain ⟨a, ha⟩ := val o D hP h1 hφ 0
  obtain ⟨a₂, ha₂⟩ := val o D hP h1 hφ 1
  have key : ∀ (l : ℕ) [Fact l.Prime] (lam : M →+* ℚ_[l]) β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s → (l : Zb) ∉ P →
      Unram ⊥ P (rp s) ∧ ∀ φ, IsFrob ⊥ P φ → (((rp s φ).val.trace : ℤ_[l]) : ℚ_[l]) = lam a ∧
        (((rp s φ).val.det : ℤ_[l]) : ℚ_[l]) = lam ((a ^ 2 - a₂) / 2) := fun l _ lam β κ j p s m hl => by
    refine ⟨fun g hg => Units.ext (unr o D m hP h1 hl h2 hg.1), fun ψ hψ => ?_⟩
    have e : (rp s ψ).val = s φ := by
      rw [← mul_one (s φ), ← unr o D m hP h1 hl h2 (ClassFieldsTheory.A.frob_eq hφ hψ), ← map_mul, mul_inv_cancel_left]; rfl
    have e1 := ha l lam _ _ _ _ _ m hl
    have e2 := ha₂ l lam _ _ _ _ _ m hl
    have e3 := congrArg ((↑) : ℤ_[l] → ℚ_[l]) (two_mul_det_eq_trace_sq_sub (s φ))
    rw [zero_add, pow_one] at e1
    rw [pow_succ, pow_one, map_mul] at e2
    push_cast at e3
    simp only [e, e1, map_div₀, map_sub, map_pow, map_ofNat, ← e2, true_and]
    rw [← e1, ← e3]; exact (mul_div_cancel_left₀ _ two_ne_zero).symm
  obtain ⟨l, _, hl, lam, β, κ, j, p, s, m⟩ : ∃ (l : ℕ) (_ : Fact l.Prime), (l : Zb) ∉ P ∧
      ∃ (lam : M →+* ℚ_[l]), ∃ β κ j p s, IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s := by
    obtain ⟨c₀, h⟩ := exists_prime_isSystemMemberAt o D hs ⊥ inferInstance ∅
    obtain ⟨l, i, -, -, -, -, -, -, m⟩ := h 0
    obtain ⟨l', i', lt, -, -, -, -, -, m'⟩ := h l
    by_cases hl : (l : Zb) ∈ P
    · refine ⟨l', i', fun hl' => hP.ne_top ?_, m'⟩
      obtain ⟨x, y, e⟩ := (Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes i.out i'.out).2 lt.ne)).map (Int.castRingHom Zb)
      exact (Ideal.eq_top_iff_one _).2 (e ▸ add_mem (P.mul_mem_left _ (by simpa using hl)) (P.mul_mem_left _ (by simpa using hl')))
    · exact ⟨l, i, hl, m⟩
  obtain ⟨e1, e2⟩ := (key l lam _ _ _ _ _ m hl).2 φ hφ
  have n0 := D.n0
  have := hL l M lam a ((a ^ 2 - a₂) / 2) (S.Q P) (normOfPlaceUnder ⊥ P) (2 * n) (by omega) (o.pol P hP h1).1 (o.pol P hP h1).2.2.1
    fun z hz => by
      obtain ⟨y, hy, e⟩ := eig o D m φ (z := z) (by
        rw [mem_roots (charpoly_monic _).ne_zero, up_val, charpoly_map, charpoly_fin_two]
        rw [← e1, ← e2] at hz
        simp only [IsRoot, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
          eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
        exact hz)
      rw [mem_roots (charpoly_monic _).ne_zero, up_val, charpoly_map, (o.frob l P hP h1 hl).2 φ hφ, Polynomial.map_map,
        IsRoot, eval_map] at hy
      exact ⟨y, by rw [aeval_def, ← hy]; congr 1, e⟩
  exact ⟨a, _, this.1, fun _ _ => ⟨this.2, key⟩⟩

variable {l : ℕ} [Fact l.Prime] {lam : M →+* ℚ_[l]} {β : ℤ_[l]} {κ : G → ℤ_[l]} {j : Matrix (Fin 4) (Fin 2) ℤ_[l]}
  {p : Matrix (Fin 2) (Fin 4) ℤ_[l]} {s : G →* SquareMatrix₄ 2 ℤ_[l]} (m : IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s)
include m
theorem pab (hP : T.EndomorphismActionPieces) (h : PAb ⊥ (up (rp s))) : PAb ⊥ (up (S.ρ l)) := by
  obtain ⟨N, θ, -, fN, h1, h2⟩ := h
  haveI := D.fdk
  have H := (hP S o).2 l k t b D.st fun g hg => D.pos g (Gal_anti D.le hg)
  have H1 := (H.2 β m.bb).2 _ (pz o D m).1
  have H2 := (H.2 (-β) (by rw [neg_sq, m.bb])).2 _ (pz o D m).2
  rw [map_neg] at H2
  have H3 := ((H.1 (zq l β) (by rw [← map_pow, m.bb, map_intCast])).2 _ _ H1 H2).2.1
  have le : Gal (N ⊔ k) ≤ Gal N := Gal_anti le_sup_left
  refine ⟨N ⊔ k, fun i => θ (![0, 1, 0, 1] i), bot_le, inferInstance, fun i =>
    ⟨fun a ha a' ha' => (h1 _).1 a (le ha) a' (le ha'), (h1 _).2.mono le⟩, fun g hg => ?_⟩
  rw [(H3 g (Gal_anti le_sup_right hg)).1, h2 g (le hg)]
  simp [Fin.prod_univ_four, mul_assoc]

theorem trF {g : G} (hg : g ∈ Gal F) : κ g * κ (c * g * c) * (S.ρ l g).val.trace = (s g).trace * (κ (c * g * c) + κ g) := by
  have cc := TotallyRealModularity.SmoothingRotationAverages.cc_sq D.cc
  have h2 : c * g * c ∈ Gal F := two D.qd _ _ (fun e => D.cF ((mul_mem_cancel_right hg).1 e)) D.cF
  have e1 := tr_s m g
  have e2 := tr_s m (c * g * c)
  have e3 : (s (c * g * c)).trace = (s g).trace := by
    rw [map_mul, trace_mul_comm, ← map_mul, ← mul_assoc, cc, one_mul]
  have e4 : (S.ρ l (c * g * c)).val.trace = (S.ρ l g).val.trace := by
    rw [rmul o, trace_mul_comm, ← rmul o, ← mul_assoc, cc, one_mul]
  have e5 : (S.τ l t * (S.ρ l (c * g * c)).val).trace = -(S.τ l t * (S.ρ l g).val).trace := by
    have := o.eqv l c t
    rw [D.neg c D.cF, map_neg, neg_mul] at this
    rw [rmul o, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← this, neg_mul, mul_assoc, ← rmul o, ← mul_assoc, cc, one_mul,
      trace_neg]
  simp only [A0, U, if_pos hg, if_pos h2, map_one, one_mul, e3, e4, e5] at e1 e2
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (b0 D m)) ?_
  linear_combination -κ (c * g * c) * e1 - κ g * e2

theorem fin (hT : T.TensorProductModularity) (hI : InducedRepresentationModular) (hk : SplC l k) (ι : Ql l ≃+* ℂ) (h : Mod 1 ι ⊥ (up (rp s))) : Mod 1 ι ⊥ (up (S.ρ l)) := by
  have k0 : ∀ g ∈ Gal F, zq l (κ g) ≠ 0 := fun g hg e => by
    have := congrArg (zq l) (member_character_pow_eq_one D m hg)
    simp [e, D.n0.ne'] at this
  let θ : G → (Ql l)ˣ := fun g => if h : g ∈ Gal F then (Units.mk0 _ (k0 g h))⁻¹ else 1
  have kv : ∀ g ∈ Gal F, zq l (κ g) = algebraMap ℚ_[l] (Ql l) (lam (χ g)) := fun g hg => by
    have := m.hκ g
    rw [ka, if_pos hg] at this; rw [← this]; rfl
  have tk : ∀ g ∈ Gal k, θ g = 1 := fun g hg => by
    have := Gal_anti D.le hg
    ext; simp [θ, this, kv, (D.triv g hg).1]
  obtain ⟨I, i1, i2, i3, i4⟩ := hI l ι F c θ D.qd D.cc D.cF ⟨fun a ha a' ha' => by
    simp only [θ, dif_pos ha, dif_pos ha', dif_pos (mul_mem ha ha'), ← mul_inv, _root_.inv_inj]
    ext; simp only [Units.val_mul, Units.val_mk0]
    rw [kv _ ha, kv _ ha', kv _ (mul_mem ha ha'), D.hom a ha a' ha', map_mul, map_mul], k, D.fdk, fun g hg => tk g hg.2⟩
    fun P hP hl g hg => tk g (hk P hP hl (Ine_le_Dec P hg.1))
  refine hT l 4 2 2 ι 1 0 ⊥ _ _ I (Or.inl EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot) (fun a _ a' _ => by simp [up, o.hom l a trivial a' trivial])
    (fun a _ a' _ => by simp [up, rp]) i1 i2 (fun g _ => ?_) h i3
  rw [i4, up_val, up_val, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace]
  split_ifs with hg
  · have h2 : c * g * c ∈ Gal F := two D.qd _ _ (fun e => D.cF ((mul_mem_cancel_right hg).1 e)) D.cF
    have e := congrArg (zq l) (trF o D m hg)
    have := k0 g hg
    have := k0 _ h2
    simp only [map_mul, map_add] at e
    simp only [θ, dif_pos hg, dif_pos h2, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    rw [mul_rotate]; exact e
  · have := o.eqv l g t
    rw [D.neg g hg, map_neg, neg_mul, neg_eq_iff_eq_neg] at this
    rw [tr0 D.st.1 (by rw [← map_mul, D.st.2.1, map_intCast]) this, map_zero, mul_zero]

end GammaCaseSystemMember
open GammaCaseSystemMember SystemCharacterData in
theorem gamma (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.GL2) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD) (hA : T.PotentiallyAbelianCase)
    (hT : T.TensorProductModularity) (hE : DescentCharacterExists) (hI : InducedRepresentationModular) (hL : CoefficientIntegralityPurity) : T.GammaCaseModular := by
  intro S o hg
  obtain ⟨F, k, M, t, v, b, b', c, δ, δ', χ, n, D⟩ := hE S o hg
  obtain ⟨B, hB⟩ := DworkFamily.CharacterTwistImage.ram_B D.fdk
  choose a d h1 h2 using ad o D hs hL hB
  obtain ⟨N, fN, hN⟩ := hG ⊥ M a d (S.B ∪ B) EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot ⟨D.fdM, h1, fun P hP h => (h2 P hP h).1⟩
  obtain ⟨c₀, h⟩ := exists_prime_isSystemMemberAt o D hs N fN (S.B ∪ B)
  obtain ⟨b₀, hb⟩ := hN c₀
  obtain ⟨l, _, lt, sN, sk, bd, ord, dis, lam, β, κ, j, p, s, m⟩ := h b₀
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨⟨r1, r2⟩, r3⟩ := hd S l o
  have ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (rp s g).val.det = ez l g := fun P hP hl g hg => by
    have := (hD l ⊥ c _ inferInstance D.cc (mem_bot c) (isContinuousFinitelyRamified_member o D m hB) (inertiaEigenvaluesOneOrCyclotomic_up_rp D m sk (r3 ord).1) (wt o D m r2)).1 P hP hl g
      ⟨hg, mem_bot g⟩
    exact injective_padicIntToAlgClosure (by rw [RingHom.map_det]; exact this)
  have od := hR S l k t b β _ _ o ord dis D.st m.bb D.fdk sk (fun g hg => D.pos g (Gal_anti D.le hg)) (pz o D m).1
    (pz o D m).2 ine
  refine ⟨l, inferInstance, ι, (hb l lam (rp s) ι lt sN bd ⟨fun a _ a' _ => by simp [rp], (cont o D m).continuousOn,
    fun P hP h hl => (h2 P hP h).2 l lam _ _ _ _ _ m hl, fun c' h => odd o D m hO h, fun P hP hl g hg => ine P hP hl g hg.1,
    fun P hP hl => ?_⟩).elim (fun h => ?_) (fin o D m hT hI sk ι)⟩
  · obtain ⟨X, x1, x2, x3⟩ := od P hP hl
    exact ⟨X, fun g hg => x1 g ⟨hg.1, sk P hP hl hg.1⟩, fun g hg => x2 g ⟨hg.1, sk P hP hl (Ine_le_Dec P hg.1)⟩,
      fun φ hφ _ => x3 φ hφ (sk P hP hl (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hP hφ).1.1)⟩
  · refine hA l 4 ι _ r1 (r3 ord).1 r2 (pab o D m hP h) (Or.inr ⟨rfl, S.B ∪ {l}, fun P hP h φ hφ => ⟨S.Q P, ?_⟩⟩)
    rw [up_val, charpoly_map, (o.frob l P hP (fun q hq => h q (by simp [hq])) (h l (by simp) Fact.out)).2 φ hφ,
      Polynomial.map_map]
    congr 1
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial NumberField Matrix
open EllipticTateModule (IsOpenKernelHom ez um IsComplexConjugation₄ SplC normOfPlaceUnder IsQuadraticExtensionFld Full)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GammaCaseUnipotentInertia
open SystemCharacterData GammaCaseSystemMember
variable {S : Sys} {F k M : Fld} {t v : S.E} {b b' : ℤ} {c : G} {δ δ' : M} {χ : G → M} {n : ℕ} {q : ℕ}
variable {l : ℕ} [Fact l.Prime] {lam : M →+* ℚ_[l]} {β : ℤ_[l]} {κ : G → ℤ_[l]} {j : Matrix (Fin 4) (Fin 2) ℤ_[l]}
  {p : Matrix (Fin 2) (Fin 4) ℤ_[l]} {s : G →* SquareMatrix₄ 2 ℤ_[l]}

theorem member_unramified_over (hU : S.IsUnramifiedOverPrime q) (hq : ∀ P : Ideal Zb, P.IsMaximal → q.Prime → (q : Zb) ∈ P →
    Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, χ g = 1 ∧ S.a g v = v) (m : IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s)
    {P : Ideal Zb} (hP : P.IsMaximal) (h : LiesOverPrimeNe l q P) {g : G} (hg : g ∈ Ine P) : s g = 1 := by
  obtain ⟨h1, h2⟩ := hq P hP h.1 h.2.2
  have hF := h1 hg
  have e : κ g = 1 := Subtype.val_injective (by rw [m.hκ]; simp [ka, hF, (h2 g hg).1])
  have r : (S.ρ l g).val = 1 := by rw [hU l P hP h g ⟨hg, mem_bot g⟩]; rfl
  have this : j = j * s g := by simpa [e, A0, U, hF, r] using m.eq g
  rw [← Matrix.one_mul (s g), ← m.pj, Matrix.mul_assoc, ← this]

theorem uni {P : Ideal Zb} (h : ∀ g ∈ Ine P, s g = 1) : Uni ⊥ P (up (rp s)) := fun g hg => by
  have e : (up (rp s) g).val = 1 := by
    rw [up_val]
    show (s g).map (zq l) = 1
    rw [h g hg.1]; simp
  have c2 : (C (2 : Ql l) : (Ql l)[X]) = 2 := map_ofNat C 2
  rw [e, charpoly_fin_two]; simp; rw [c2]; ring

theorem exactlyModular_system_of_exactlyModular_member (o : S.SystemConsequences) (D : QuadraticEndomorphismCaseData S F k M t v b b' c δ δ' χ n) (m : IsSystemMemberAt F t v b c δ δ' χ lam β κ j p s)
    (hU : S.IsUnramifiedOverPrime q) (hq : ∀ P : Ideal Zb, P.IsMaximal → q.Prime → (q : Zb) ∈ P →
      Ine P ≤ Gal F ∧ ∀ g ∈ Ine P, χ g = 1 ∧ S.a g v = v)
    (hT : T.MTc) (hI : T.QuadraticInductionModularExact) (hk : SplC l k) (ι : Ql l ≃+* ℂ) (h : IsExactlyModularAt q 1 ι ⊥ (up (rp s))) :
    IsExactlyModularAt q 1 ι ⊥ (up (S.ρ l)) := by
  have k0 : ∀ g ∈ Gal F, zq l (κ g) ≠ 0 := fun g hg e => by
    have := congrArg (zq l) (member_character_pow_eq_one D m hg)
    simp [e, D.n0.ne'] at this
  let θ : G → (Ql l)ˣ := fun g => if h : g ∈ Gal F then (Units.mk0 _ (k0 g h))⁻¹ else 1
  have kv : ∀ g ∈ Gal F, zq l (κ g) = algebraMap ℚ_[l] (Ql l) (lam (χ g)) := fun g hg => by
    have := m.hκ g
    rw [ka, if_pos hg] at this; rw [← this]; rfl
  have t1 : ∀ g ∈ Gal F, χ g = 1 → θ g = 1 := fun g hg e => by
    ext; simp [θ, hg, kv, e]
  have tk : ∀ g ∈ Gal k, θ g = 1 := fun g hg => t1 g (Gal_anti D.le hg) (D.triv g hg).1
  obtain ⟨I, i1, i2, i3, i5, i4⟩ := hI q l ι F c θ D.qd D.cc D.cF ⟨fun a ha a' ha' => by
    simp only [θ, dif_pos ha, dif_pos ha', dif_pos (mul_mem ha ha'), ← mul_inv, _root_.inv_inj]
    ext; simp only [Units.val_mul, Units.val_mk0]
    rw [kv _ ha, kv _ ha', kv _ (mul_mem ha ha'), D.hom a ha a' ha', map_mul, map_mul], k, D.fdk, fun g hg => tk g hg.2⟩
    (fun P hP hl g hg => tk g (hk P hP hl (Ine_le_Dec P hg.1)))
    (fun P hP h => ⟨(hq P hP h.1 h.2.2).1, fun g hg =>
      t1 g ((hq P hP h.1 h.2.2).1 hg) ((hq P hP h.1 h.2.2).2 g hg).1⟩)
  refine hT q l 4 2 2 ι 1 0 ⊥ _ _ I (Or.inl EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot) (fun a _ a' _ => by simp [up, o.hom l a trivial a' trivial])
    (fun a _ a' _ => by simp [up, rp]) i1 i2 (fun g _ => ?_)
    (fun P hP e _ => ⟨uni fun g hg => member_unramified_over hU hq m hP e hg, i5 P hP e⟩) h i3
  rw [i4, up_val, up_val, ← AddMonoidHom.map_trace, ← AddMonoidHom.map_trace]
  split_ifs with hg
  · have h2 : c * g * c ∈ Gal F := two D.qd _ _ (fun e => D.cF ((mul_mem_cancel_right hg).1 e)) D.cF
    have e := congrArg (zq l) (trF o D m hg)
    have := k0 g hg
    have := k0 _ h2
    simp only [map_mul, map_add] at e
    simp only [θ, dif_pos hg, dif_pos h2, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp
    rw [mul_rotate]; exact e
  · have := o.eqv l g t
    rw [D.neg g hg, map_neg, neg_mul, neg_eq_iff_eq_neg] at this
    rw [tr0 D.st.1 (by rw [← map_mul, D.st.2.1, map_intCast]) this, map_zero, mul_zero]

end GammaCaseUnipotentInertia
open GammaCaseUnipotentInertia GammaCaseSystemMember SystemCharacterData in
theorem gammaCaseExact_of (q : ℕ) (hP : T.EndomorphismActionPieces) (hO : T.PieceOddDeterminant) (hD : T.WeightTwoCharIsCyclotomic) (hR : T.PiecesOrdinary) (hG : T.ExactModularityRankTwoSystem q) (hs : T.OrdinaryDistinguishedPrimes) (hd : T.ORD)
    (hA : T.PAc) (hT : T.MTc) (hE : T.GammaCaseCharacterExact) (hI : T.QuadraticInductionModularExact) (hL : CoefficientIntegralityPurity) : T.GammaCaseModularExact q := by
  intro S o hU hg
  obtain ⟨F, k, M, t, v, b, b', c, δ, δ', χ, n, D, hq⟩ := hE q S o hg hU
  obtain ⟨B, hB⟩ := DworkFamily.CharacterTwistImage.ram_B D.fdk
  choose a d h1 h2 using ad o D hs hL hB
  obtain ⟨N, fN, hN⟩ := hG ⊥ M a d (S.B ∪ B) EllipticTateModule.NonDihedralAuxiliaryChoice.tr_bot ⟨D.fdM, h1, fun P hP h => (h2 P hP h).1⟩
  obtain ⟨c₀, h⟩ := exists_prime_isSystemMemberAt o D hs N fN (S.B ∪ B)
  obtain ⟨b₀, hb⟩ := hN c₀
  obtain ⟨l, _, lt, sN, sk, bd, ord, dis, lam, β, κ, j, p, s, m⟩ := h (max b₀ q)
  obtain ⟨ι⟩ : Nonempty (Ql l ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨⟨r1, r2⟩, r3⟩ := hd S l o
  have ine : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∀ g ∈ Ine P, (rp s g).val.det = ez l g := fun P hP hl g hg => by
    have := (hD l ⊥ c _ inferInstance D.cc (mem_bot c) (isContinuousFinitelyRamified_member o D m hB) (inertiaEigenvaluesOneOrCyclotomic_up_rp D m sk (r3 ord).1) (wt o D m r2)).1 P hP hl g
      ⟨hg, mem_bot g⟩
    exact injective_padicIntToAlgClosure (by rw [RingHom.map_det]; exact this)
  have od := hR S l k t b β _ _ o ord dis D.st m.bb D.fdk sk (fun g hg => D.pos g (Gal_anti D.le hg)) (pz o D m).1
    (pz o D m).2 ine
  refine ⟨l, inferInstance, ι, ((le_max_right _ _).trans_lt lt).ne', (hb l lam (rp s) ι ((le_max_left _ _).trans_lt lt) sN bd
    ⟨fun a _ a' _ => by simp [rp], (cont o D m).continuousOn,
    fun P hP h hl => (h2 P hP h).2 l lam _ _ _ _ _ m hl, fun c' h => odd o D m hO h, fun P hP hl g hg => ine P hP hl g hg.1,
    fun P hP hl => ?_⟩ fun P hP h g hg => Units.ext (member_unramified_over hU hq m hP h hg.1)).elim (fun h => ?_)
    (exactlyModular_system_of_exactlyModular_member o D m hU hq hT hI sk ι)⟩
  · obtain ⟨X, x1, x2, x3⟩ := od P hP hl
    exact ⟨X, fun g hg => x1 g ⟨hg.1, sk P hP hl hg.1⟩, fun g hg => x2 g ⟨hg.1, sk P hP hl (Ine_le_Dec P hg.1)⟩,
      fun φ hφ _ => x3 φ hφ (sk P hP hl (EllipticTateModule.ine.2.2.2 ⊥ ⊥ P φ inferInstance inferInstance hP hφ).1.1)⟩
  · refine hA q l 4 ι _ r1 (r3 ord).1 r2 (pab o D m hP h) (Or.inr ⟨rfl, S.B ∪ {l}, fun P hP h φ hφ => ⟨S.Q P, ?_⟩⟩)
    rw [up_val, charpoly_map, (o.frob l P hP (fun q hq => h q (by simp [hq])) (h l (by simp) Fact.out)).2 φ hφ,
      Polynomial.map_map]
    congr 1
end AbelianSurfaceModularity
end
end
