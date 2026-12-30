import Mathlib
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IrreducibleMatrixFiniteField
open Matrix

theorem ex_irr_of (k L : Type) [Field k] [Field L] [Finite L] [Algebra k L] [FiniteDimensional k L] (N : ℕ)
    (h : Module.finrank k L = N) :
    ∃ Z : Matrix (Fin N) (Fin N) k, ∀ S : Submodule k (Fin N → k),
      (∀ v ∈ S, Z *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := Lˣ)
  let B : Module.Basis (Fin N) k L := Module.finBasisOfFinrankEq k L h
  refine ⟨Algebra.leftMulMatrix B (α : L), fun S hS => ?_⟩
  have hmul : ∀ x : L, B.equivFun x ∈ S → B.equivFun ((α : L) * x) ∈ S := fun x hx => by
    have := LinearMap.toMatrix_mulVec_repr B B (Algebra.lmul k L (α : L)) x
    have e : B.equivFun ((α : L) * x) = Algebra.leftMulMatrix B (α : L) *ᵥ B.equivFun x := by
      simpa [Algebra.leftMulMatrix_apply] using this.symm
    rw [e]; exact hS _ hx
  have hpow : ∀ (n : ℕ) (x : L), B.equivFun x ∈ S → B.equivFun (((α : L)) ^ n * x) ∈ S := fun n => by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih => intro x hx; rw [pow_succ', mul_assoc]; exact hmul _ (ih x hx)
  by_cases h0 : S = ⊥
  · exact Or.inl h0
  refine Or.inr ?_
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff S).1 h0
  have hx : B.equivFun (B.equivFun.symm v) ∈ S := by rw [LinearEquiv.apply_symm_apply]; exact hv
  have x0 : B.equivFun.symm v ≠ 0 := fun c => v0 (by rw [← B.equivFun.apply_symm_apply v, c, map_zero])
  rw [eq_top_iff]
  intro w _
  have key : B.equivFun (B.equivFun.symm w) ∈ S := by
    by_cases t0 : B.equivFun.symm w = 0
    · rw [t0, map_zero]; exact S.zero_mem
    set x := B.equivFun.symm v
    set t := B.equivFun.symm w
    let u : Lˣ := Units.mk0 (t / x) (div_ne_zero t0 x0)
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 (hα u)
    have e : (α : L) ^ n = t / x := by
      have := congrArg Units.val hn
      simpa [u] using this
    have := hpow n x hx
    rwa [e, div_mul_cancel₀ _ x0] at this
  rwa [LinearEquiv.apply_symm_apply] at key

theorem ex_irr (k : Type) [Field k] [Finite k] (N : ℕ) (hN : 0 < N) :
    ∃ Z : Matrix (Fin N) (Fin N) k, ∀ S : Submodule k (Fin N → k),
      (∀ v ∈ S, Z *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤ := by
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : NeZero N := ⟨hN.ne'⟩
  exact ex_irr_of k (FiniteField.Extension k p N) N (FiniteField.finrank_extension k p N)

theorem no_stab {k : Type} [Field k] {N : ℕ} {Z A B : Matrix (Fin N) (Fin N) k}
    (hZ : ∀ S : Submodule k (Fin N → k), (∀ v ∈ S, Z *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hAB : A * B = 1) (hBA : B * A = 1) {c b : Fin N} (hc : c < b) :
    ∃ i j, i ≤ c ∧ c < j ∧ (A * Z * B) j i ≠ 0 := by
  by_contra hn
  push Not at hn
  let S : Submodule k (Fin N → k) :=
    { carrier := {v | ∀ j, c < j → (A *ᵥ v) j = 0}
      add_mem' := fun {x y} hx hy j hj => by simp [mulVec_add, hx j hj, hy j hj]
      zero_mem' := fun j hj => by simp
      smul_mem' := fun r x hx j hj => by simp [mulVec_smul, hx j hj] }
  have e1 : ∀ d : Fin N, A *ᵥ (B *ᵥ Pi.single d 1) = Pi.single d 1 := fun d => by
    rw [mulVec_mulVec, hAB, one_mulVec]
  have inv : ∀ v ∈ S, Z *ᵥ v ∈ S := fun v hv j hj => by
    have e : A *ᵥ (Z *ᵥ v) = (A * Z * B) *ᵥ (A *ᵥ v) := by
      rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (A * Z), hBA, Matrix.mul_one]
    rw [e, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ≤ c
    · rw [hn i j hi hj, zero_mul]
    · rw [hv i (not_le.1 hi), mul_zero]
  rcases hZ S inv with h | h
  · have m : B *ᵥ Pi.single c 1 ∈ S := fun j hj => by
      rw [e1, Pi.single_eq_of_ne hj.ne']
    rw [h, Submodule.mem_bot] at m
    have := e1 c
    rw [m, mulVec_zero] at this
    simpa using congrFun this c
  · have m : B *ᵥ Pi.single b 1 ∈ S := h ▸ Submodule.mem_top
    have := m b hc
    rw [e1] at this
    simp at this

theorem ex_retract (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (A : Type) [AddCommGroup A] [Finite A] (a : A)
    (h0 : ∀ x : A, (p ^ k) • x = 0) (h1 : (p ^ (k - 1)) • a ≠ 0) : ∃ f : A →+ ZMod (p ^ k), f a = 1 := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨ψ, hψ⟩ := (AddChar.exists_apply_ne_zero (a := (p ^ (k - 1)) • a)).2 h1
  let φ : Multiplicative A →* ℂˣ := MonoidHom.toHomUnits ψ.toMonoidHom
  have hφ : ∀ x : A, ((φ (Multiplicative.ofAdd x) : ℂˣ) : ℂ) = ψ x := fun x => rfl
  have hpw : ∀ (n : ℕ) (x : A), φ (Multiplicative.ofAdd x) ^ n = φ (Multiplicative.ofAdd (n • x)) := fun n x => by
    rw [← map_pow, ofAdd_nsmul]
  let ζ := φ (Multiplicative.ofAdd a)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hnot : ¬ ζ ^ p ^ j = 1 := fun c => hψ (by
    have := congrArg Units.val ((hpw _ a).symm.trans c)
    rw [hφ] at this
    simpa using this)
  have hfin : ζ ^ p ^ (j + 1) = 1 := by rw [hpw, h0]; simp
  have hp := Fact.out (p := p.Prime)
  have ho : orderOf ζ = p ^ (j + 1) := orderOf_eq_prime_pow hnot hfin
  have pr : IsPrimitiveRoot ζ (p ^ (j + 1)) := ho ▸ IsPrimitiveRoot.orderOf ζ
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have mem : ∀ x : A, φ (Multiplicative.ofAdd x) ∈ Subgroup.zpowers ζ := fun x => by
    rw [pr.zpowers_eq, mem_rootsOfUnity, hpw, h0]; simp
  let f : A →+ ZMod (p ^ (j + 1)) := AddMonoidHom.mk' (fun x => pr.zmodEquivZPowers.symm
    (Additive.ofMul ⟨φ (Multiplicative.ofAdd x), mem x⟩)) (fun x y => by
      rw [← map_add]; congr 1
      exact congrArg Additive.ofMul (Subtype.ext (map_mul φ (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))))
  refine ⟨f, ?_⟩
  have := pr.zmodEquivZPowers_symm_apply_zpow 1
  simpa [f, ζ] using this
end UnitaryTraceFormula.IrreducibleMatrixFiniteField
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IrreducibleMatrixFiniteField
open AdelicSymplecticBasics (Pl Fv toV)
variable {F : Type} [Field F] [NumberField F] (v : Pl F)

abbrev CompletionIntegers₃ : ValuationSubring (Fv F v) := v.adicCompletionIntegers F

theorem res_zero (x : CompletionIntegers₃ v) : IsLocalRing.residue (CompletionIntegers₃ v) x = 0 ↔ ‖(x : Fv F v)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hx : ‖(x : Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 x.2
  constructor
  · intro h
    refine lt_of_le_of_ne hx fun e => h ?_
    have x0 : (x : Fv F v) ≠ 0 := fun c => by rw [c, norm_zero] at e; exact zero_ne_one e
    have hy : (x : Fv F v)⁻¹ ∈ CompletionIntegers₃ v := (SymplecticTransfer.mem_int_iff _).2 (by rw [norm_inv, e, inv_one])
    exact IsUnit.of_mul_eq_one ⟨_, hy⟩ (Subtype.ext (mul_inv_cancel₀ x0))
  · intro h hu
    obtain ⟨y, hy⟩ := hu.exists_right_inv
    have e : ‖(x : Fv F v)‖ * ‖(y : Fv F v)‖ = 1 := by
      rw [← norm_mul]
      have := congrArg (fun z : CompletionIntegers₃ v => ‖(z : Fv F v)‖) hy
      simpa using this
    have hy1 : ‖(y : Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 y.2
    nlinarith [norm_nonneg (x : Fv F v), norm_nonneg (y : Fv F v)]

theorem fin_res : Finite (IsLocalRing.ResidueField (CompletionIntegers₃ v)) := by
  obtain ⟨R, -, h1, -, h3⟩ := SymplecticTransfer.exists_reps v
  let f : {r // r ∈ R} → IsLocalRing.ResidueField (CompletionIntegers₃ v) := fun r =>
    IsLocalRing.residue _ ⟨r.1, (SymplecticTransfer.mem_int_iff _).2 (h1 _ r.2)⟩
  refine Finite.of_surjective f fun c => ?_
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective c
  obtain ⟨r, hr, e⟩ := h3 x ((SymplecticTransfer.mem_int_iff _).1 x.2)
  refine ⟨⟨r, hr⟩, ?_⟩
  have : IsLocalRing.residue (CompletionIntegers₃ v) (x - ⟨r, (SymplecticTransfer.mem_int_iff _).2 (h1 _ hr)⟩) = 0 := (res_zero v _).2 e
  rw [map_sub, sub_eq_zero] at this; exact this.symm

theorem ex_Z (N : ℕ) (hN : 0 < N) : ∃ Z : Matrix (Fin N) (Fin N) (Fv F v), SymplecticTransfer.IsIntegralMatrix₃ v Z ∧
    ∀ A B : Matrix (Fin N) (Fin N) (Fv F v), SymplecticTransfer.IsIntegralMatrix₃ v A → SymplecticTransfer.IsIntegralMatrix₃ v B → A * B = 1 → B * A = 1 →
      ∀ c b : Fin N, c < b → ∃ i j, i ≤ c ∧ c < j ∧ ‖(A * Z * B) j i‖ = 1 := by
  have := fin_res v
  obtain ⟨Zb, hZ⟩ := ex_irr (IsLocalRing.ResidueField (CompletionIntegers₃ v)) N hN
  choose Z0 hZ0 using fun i j => IsLocalRing.residue_surjective (Zb i j)
  let Φ := ((CompletionIntegers₃ v).subtype).mapMatrix (m := Fin N)
  let Ψ := (IsLocalRing.residue (CompletionIntegers₃ v)).mapMatrix (m := Fin N)
  have hΦ : ∀ (M : Matrix (Fin N) (Fin N) (CompletionIntegers₃ v)) i j, Φ M i j = (M i j : Fv F v) := fun _ _ _ => rfl
  have inj : Function.Injective Φ := fun x y h => by
    exact Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)
  let Z1 : Matrix (Fin N) (Fin N) (CompletionIntegers₃ v) := Matrix.of Z0
  refine ⟨Φ Z1, fun i j => (SymplecticTransfer.mem_int_iff _).1 (Z0 i j).2, fun A B hA hB hAB hBA c b hc => ?_⟩
  let A0 : Matrix (Fin N) (Fin N) (CompletionIntegers₃ v) := fun i j => ⟨A i j, (SymplecticTransfer.mem_int_iff _).2 (hA i j)⟩
  let B0 : Matrix (Fin N) (Fin N) (CompletionIntegers₃ v) := fun i j => ⟨B i j, (SymplecticTransfer.mem_int_iff _).2 (hB i j)⟩
  have eA : Φ A0 = A := by ext i j; rfl
  have eB : Φ B0 = B := by ext i j; rfl
  have h1 : A0 * B0 = 1 := inj (by rw [map_mul, eA, eB, hAB, map_one])
  have h2 : B0 * A0 = 1 := inj (by rw [map_mul, eA, eB, hBA, map_one])
  obtain ⟨i, j, hi, hj, ne⟩ := no_stab hZ (A := Ψ A0) (B := Ψ B0) (by rw [← map_mul, h1, map_one])
    (by rw [← map_mul, h2, map_one]) hc
  refine ⟨i, j, hi, hj, ?_⟩
  have e : Ψ A0 * Zb * Ψ B0 = Ψ (A0 * Z1 * B0) := by
    rw [map_mul, map_mul]; congr 2; ext i j; exact (hZ0 i j).symm
  have e2 : A * Φ Z1 * B = Φ (A0 * Z1 * B0) := by rw [map_mul, map_mul, eA, eB]
  rw [e] at ne
  rw [e2, hΦ]
  refine le_antisymm ((SymplecticTransfer.mem_int_iff _).1 ((A0 * Z1 * B0) j i).2) (not_lt.1 fun h => ne ?_)
  exact (res_zero v _).2 h

theorem ex_s (p k : ℕ) [Fact p.Prime] (hk : 0 < k) (hp : ‖(p : Fv F v)‖ < 1) :
    ∃ s : Fv F v → ZMod (p ^ k), (∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → s (x + y) = s x + s y) ∧
      (∀ x, ‖x‖ ≤ ‖(p : Fv F v)‖ ^ k → s x = 0) ∧ s 1 = 1 := by
  have p0 : (p : Fv F v) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  set r := ‖(p : Fv F v)‖ with hr
  have r0 : 0 < r := norm_pos_iff.2 p0
  have rk1 : r ^ k ≤ 1 := pow_le_one₀ r0.le hp.le
  let T : AddSubgroup (Fv F v) :=
    { carrier := {x | ‖x‖ ≤ 1}
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  have : CompactSpace T := isCompact_iff_compactSpace.1 (SymplecticTransfer.isCompact_int v)
  let H : AddSubgroup T :=
    { carrier := {x | ‖(x : Fv F v)‖ ≤ r ^ k}
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a.1 b.1).trans (max_le ha hb)
      zero_mem' := by simp [(pow_pos r0 k).le]
      neg_mem' := fun {a} ha => by simpa using ha }
  have hH : IsOpen (H : Set T) :=
    (SymplecticTransfer.isClopen_ball v (r ^ k) (pow_ne_zero _ r0.ne')).isOpen.preimage continuous_subtype_val
  have : Finite (T ⧸ H) := AddSubgroup.quotient_finite_of_isOpen H hH
  let mk : T →+ T ⧸ H := QuotientAddGroup.mk' H
  have n1 : ‖(1 : Fv F v)‖ ≤ 1 := by simp
  have mk0 : ∀ x : T, ‖(x : Fv F v)‖ ≤ r ^ k → mk x = 0 := fun x hx => (QuotientAddGroup.eq_zero_iff x).2 hx
  have mk0' : ∀ x : T, mk x = 0 → ‖(x : Fv F v)‖ ≤ r ^ k := fun x hx => (QuotientAddGroup.eq_zero_iff x).1 hx
  have nsm : ∀ (n : ℕ) (x : T), ((n • x : T) : Fv F v) = n * (x : Fv F v) := fun n x => by simp
  obtain ⟨f, hf⟩ := ex_retract p k hk (T ⧸ H) (mk ⟨1, n1⟩)
    (fun x => by
      induction x using QuotientAddGroup.induction_on with
      | H x =>
        change (p ^ k) • mk x = 0
        rw [← map_nsmul]
        refine mk0 _ ?_
        rw [nsm, norm_mul, Nat.cast_pow, norm_pow]
        exact mul_le_of_le_one_right (pow_pos r0 k).le x.2)
    (fun c => by
      rw [← map_nsmul] at c
      have := mk0' _ c
      rw [nsm, Nat.cast_pow, norm_mul, norm_pow, norm_one, mul_one, ← hr] at this
      have h3 := pow_lt_pow_right_of_lt_one₀ r0 hp (show k - 1 < k by omega)
      exact absurd this (not_le.2 h3))
  let s : Fv F v → ZMod (p ^ k) := fun x => if h : ‖x‖ ≤ 1 then f (mk ⟨x, h⟩) else 0
  have hs : ∀ x (h : ‖x‖ ≤ 1), s x = f (mk ⟨x, h⟩) := fun x h => dif_pos h
  refine ⟨s, fun x y hx hy => ?_, fun x hx => ?_, ?_⟩
  · have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
    rw [hs _ hxy, hs _ hx, hs _ hy, ← map_add, ← map_add]
    exact congrArg (fun t => f (mk t)) (Subtype.ext rfl)
  · have h1 : ‖x‖ ≤ 1 := hx.trans rk1
    rw [hs _ h1, mk0 ⟨x, h1⟩ hx, map_zero]
  · exact (hs 1 n1).trans hf
end UnitaryTraceFormula.IrreducibleMatrixFiniteField
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IrreducibleMatrixFiniteField
open AdelicSymplecticBasics (Pl Fv toV)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {N : ℕ}

theorem nat_le (n : ℕ) : ‖(n : Fv F v)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ n
theorem int_le (n : ℤ) : ‖(n : Fv F v)‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ n

theorem norm_cop {p j : ℕ} (hp : ‖(p : Fv F v)‖ < 1) (hc : Nat.Coprime p j) : ‖(j : Fv F v)‖ = 1 := by
  refine le_antisymm (nat_le j) (not_lt.1 fun h => ?_)
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 hc
  have e' : (a : Fv F v) * p + b * j = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Fv F v) e
  have h1 : ‖(a : Fv F v) * p‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (int_le a)).trans_lt hp
  have h2 : ‖(b : Fv F v) * j‖ < 1 := by
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (int_le b)).trans_lt h
  have := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  rw [e', norm_one] at this
  exact lt_irrefl _ this

theorem nat_ge {p : ℕ} (hpp : p.Prime) (hp : ‖(p : Fv F v)‖ < 1) (m : ℕ) : ‖(p : Fv F v)‖ ^ m ≤ ‖((m + 1 : ℕ) : Fv F v)‖ := by
  obtain ⟨e, j, hj, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m + 1) (by omega) p hpp.ne_one
  have hc : Nat.Coprime p j := (Nat.Prime.coprime_iff_not_dvd hpp).2 hj
  have lt : e < m + 1 := by
    have h1 : e < p ^ e := Nat.lt_pow_self hpp.one_lt
    have h2 : p ^ e ≤ m + 1 := by
      rw [h]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun c => hj (c ▸ dvd_zero p))
    omega
  rw [h, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, norm_cop hp hc, mul_one]
  exact pow_le_pow_of_le_one (norm_nonneg _) hp.le (by omega)

def Bd (M : Matrix (Fin N) (Fin N) (Fv F v)) (t : ℝ) : Prop := ∀ i j, ‖M i j‖ ≤ t

theorem Bd.mul {A B : Matrix (Fin N) (Fin N) (Fv F v)} {a b : ℝ} (hA : Bd A a) (hB : Bd B b) (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    Bd (A * B) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg a0 b0) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA _ _) (hB _ _) (norm_nonneg _) a0

theorem Bd.pow {A : Matrix (Fin N) (Fin N) (Fv F v)} {a : ℝ} (hA : Bd A a) (a0 : 0 ≤ a) (n : ℕ) : Bd (A ^ (n + 1)) (a ^ (n + 1)) := by
  induction n with
  | zero => simpa using hA
  | succ n ih => rw [pow_succ A, pow_succ a]; exact ih.mul hA (pow_nonneg a0 _) a0

theorem no_tors {p : ℕ} (hpp : p.Prime) (hp : ‖(p : Fv F v)‖ < 1) {u : Matrix (Fin N) (Fin N) (Fv F v)}
    (hu : Bd (u - 1) (‖(p : Fv F v)‖ ^ 2)) {n : ℕ} (hn : 0 < n) (h : u ^ n = 1) : u = 1 := by
  classical
  set q := ‖(p : Fv F v)‖ with hq
  have q0 : 0 ≤ q := norm_nonneg _
  by_contra hne
  set x := u - 1 with hx
  have hu' : u = x + 1 := by simp [hx]
  have x0 : ∃ i j, x i j ≠ 0 := by
    by_contra c
    push Not at c
    exact hne (by rw [hu', show x = 0 from Matrix.ext c, zero_add])
  obtain ⟨a, b, hab⟩ := x0
  have : Nonempty (Fin N × Fin N) := ⟨(a, b)⟩
  obtain ⟨⟨i₀, j₀⟩, hmax⟩ := Finite.exists_max (fun t : Fin N × Fin N => ‖x t.1 t.2‖)
  set r := ‖x i₀ j₀‖ with hrd
  have r0 : 0 < r := (norm_pos_iff.2 hab).trans_le (hmax (a, b))
  have hB : Bd x r := fun i j => hmax (i, j)
  have rq : r ≤ q ^ 2 := hu i₀ j₀
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have e := (Commute.one_right x).add_pow (n' + 1)
  rw [← hu', h, Finset.sum_range_succ', Finset.sum_range_succ'] at e
  simp only [one_pow, mul_one, pow_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right, pow_one] at e
  have e1 : x * ((n' + 1 : ℕ) : Matrix (Fin N) (Fin N) (Fv F v)) =
      -∑ m ∈ Finset.range n', x ^ (m + 1 + 1) * (((n' + 1).choose (m + 1 + 1) : ℕ) : Matrix (Fin N) (Fin N) (Fv F v)) := by
    have : (∑ m ∈ Finset.range n', x ^ (m + 1 + 1) * (((n' + 1).choose (m + 1 + 1) : ℕ) : Matrix (Fin N) (Fin N) (Fv F v))) +
        x * ((n' + 1 : ℕ) : Matrix (Fin N) (Fin N) (Fv F v)) = 0 := add_eq_right.1 e.symm
    exact eq_neg_of_add_eq_zero_right this
  have e2 := congrFun (congrFun e1 i₀) j₀
  simp only [← nsmul_eq_mul', Matrix.smul_apply, Matrix.neg_apply, Matrix.sum_apply] at e2
  simp only [nsmul_eq_mul] at e2
  have hb : ‖∑ m ∈ Finset.range n', (((n' + 1).choose (m + 1 + 1) : ℕ) : Fv F v) * (x ^ (m + 1 + 1)) i₀ j₀‖ ≤
      ‖((n' + 1 : ℕ) : Fv F v)‖ * (q * r) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun m _ => ?_
    have h1 : ‖(((n' + 1).choose (m + 1 + 1) : ℕ) : Fv F v)‖ * ‖((m + 1 + 1 : ℕ) : Fv F v)‖ ≤ ‖((n' + 1 : ℕ) : Fv F v)‖ := by
      rw [← norm_mul, ← Nat.cast_mul, ← Nat.add_one_mul_choose_eq n' (m + 1), Nat.cast_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (nat_le _)
    have h2 := nat_ge (v := v) hpp hp (m + 1)
    have h3 := (hB.pow r0.le (m + 1)) i₀ j₀
    have h4 : r ^ (m + 1) ≤ q ^ (m + 1) * q := by
      have a1 : r ^ (m + 1) ≤ (q ^ 2) ^ (m + 1) := pow_le_pow_left₀ r0.le rq _
      have a2 : (q ^ 2) ^ (m + 1) = q ^ (m + 1) * q ^ (m + 1) := by ring
      have a3 : q ^ (m + 1) ≤ q := by
        simpa using pow_le_pow_of_le_one q0 hp.le (show 1 ≤ m + 1 by omega)
      rw [a2] at a1
      exact a1.trans (mul_le_mul_of_nonneg_left a3 (pow_nonneg q0 _))
    set c := ‖(((n' + 1).choose (m + 1 + 1) : ℕ) : Fv F v)‖
    have c0 : 0 ≤ c := norm_nonneg _
    rw [norm_mul]
    calc c * ‖(x ^ (m + 1 + 1)) i₀ j₀‖ ≤ c * r ^ (m + 1 + 1) := mul_le_mul_of_nonneg_left h3 c0
      _ = c * (r ^ (m + 1) * r) := by rw [pow_succ r (m + 1)]
      _ ≤ c * (q ^ (m + 1) * q * r) := by gcongr
      _ = (c * q ^ (m + 1)) * (q * r) := by ring
      _ ≤ (c * ‖((m + 1 + 1 : ℕ) : Fv F v)‖) * (q * r) := by gcongr
      _ ≤ ‖((n' + 1 : ℕ) : Fv F v)‖ * (q * r) := by gcongr
  have n0 : 0 < ‖((n' + 1 : ℕ) : Fv F v)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (by omega))
  have e3 : ‖((n' + 1 : ℕ) : Fv F v)‖ * r ≤ ‖((n' + 1 : ℕ) : Fv F v)‖ * (q * r) := by
    have := congrArg norm e2
    rw [norm_mul, norm_neg] at this
    exact this.le.trans hb
  have := le_of_mul_le_mul_left e3 n0
  nlinarith
end UnitaryTraceFormula.IrreducibleMatrixFiniteField
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.IrreducibleMatrixFiniteField
open AdelicSymplecticBasics (Pl Fv toV)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ}

def tau (Z : Matrix (Fin N) (Fin N) (Fv E w)) (P : Fv E w) (M : Matrix (Fin N) (Fin N) (Fv E w)) : Fv E w :=
  (Z * (P⁻¹ • (M - 1))).trace

theorem tr_le {A : Matrix (Fin N) (Fin N) (Fv E w)} {t : ℝ} (h : Bd A t) (t0 : 0 ≤ t) : ‖A.trace‖ ≤ t :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg t0 fun i _ => h i i

theorem Bd.smul_inv {A : Matrix (Fin N) (Fin N) (Fv E w)} {P : Fv E w} {t : ℝ} (hP : P ≠ 0) (h : Bd A (‖P‖ * t)) :
    Bd (P⁻¹ • A) t := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hP)]
  exact h i j

theorem tau_le {Z M : Matrix (Fin N) (Fin N) (Fv E w)} {P : Fv E w} {t : ℝ} (hZ : Bd Z 1) (hP : P ≠ 0) (t0 : 0 ≤ t)
    (h : Bd (M - 1) (‖P‖ * t)) : ‖tau Z P M‖ ≤ t := by
  have := hZ.mul (h.smul_inv hP) zero_le_one t0
  rw [one_mul] at this
  exact tr_le this t0

theorem tau_mul (Z a b : Matrix (Fin N) (Fin N) (Fv E w)) (P : Fv E w) :
    tau Z P (a * b) = tau Z P a + tau Z P b + (Z * (P⁻¹ • ((a - 1) * (b - 1)))).trace := by
  have e : a * b - 1 = (a - 1) + (b - 1) + (a - 1) * (b - 1) := by noncomm_ring
  simp only [tau]
  rw [e]
  simp only [smul_add, Matrix.mul_add, trace_add]

theorem ex_chi (U : Subgroup (GL (Fin N) (Fv E w))) {n : ℕ} {Z : Matrix (Fin N) (Fin N) (Fv E w)} {P : Fv E w}
    {s : Fv E w → ZMod n} (hZ : Bd Z 1) (hP0 : P ≠ 0) (hP1 : ‖P‖ ≤ 1) (hU : ∀ g ∈ U, Bd (g.val - 1) ‖P‖)
    (hadd : ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → s (x + y) = s x + s y) (h0 : ∀ x, ‖x‖ ≤ ‖P‖ → s x = 0) :
    ∃ χ : U →* Multiplicative (ZMod n), ∀ u, χ u = Multiplicative.ofAdd (s (tau Z P u.1.val)) := by
  have hP : 0 ≤ ‖P‖ := norm_nonneg _
  have hu : ∀ u : U, ‖tau Z P u.1.val‖ ≤ 1 := fun u =>
    tau_le hZ hP0 zero_le_one (by rw [mul_one]; exact hU _ u.2)
  refine ⟨MonoidHom.mk' (fun u => Multiplicative.ofAdd (s (tau Z P u.1.val))) fun a b => ?_, fun _ => rfl⟩
  have e : ((a * b : U) : GL (Fin N) (Fv E w)).val = a.1.val * b.1.val := rfl
  rw [e, tau_mul, ← ofAdd_add]
  have h1 : ‖(Z * (P⁻¹ • ((a.1.val - 1) * (b.1.val - 1)))).trace‖ ≤ ‖P‖ := by
    have := hZ.mul (((hU _ a.2).mul (hU _ b.2) hP hP).smul_inv hP0) zero_le_one hP
    rw [one_mul] at this
    exact tr_le this hP
  have h2 : ‖tau Z P a.1.val + tau Z P b.1.val‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hu a) (hu b))
  rw [hadd _ _ h2 (h1.trans hP1), hadd _ _ (hu a) (hu b), h0 _ h1, add_zero]

abbrev Up (M : Matrix (Fin N) (Fin N) (Fv E w)) : Prop := Matrix.BlockTriangular M id

theorem upper_mul_torus_and_inv (n : GL (Fin N) (Fv E w)) (hn : SymplecticTransfer.UniT n) (μ : Fin N → ℤ) :
    Up (n * SymplecticTransfer.tμ N w μ).val ∧ Up ((n * SymplecticTransfer.tμ N w μ)⁻¹).val := by
  have h1 : Up n.val := fun a b h => by
    have hba : b < a := h
    exact (hn a b hba.le).trans (Matrix.one_apply_ne hba.ne')
  have h2 : Up (SymplecticTransfer.tμ N w μ).val := Matrix.blockTriangular_diagonal _
  have h3 : Up (n * SymplecticTransfer.tμ N w μ).val := h1.mul h2
  refine ⟨h3, ?_⟩
  let _ : Invertible (n * SymplecticTransfer.tμ N w μ).val := (n * SymplecticTransfer.tμ N w μ).invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h3

theorem rad_mem (B G : GL (Fin N) (Fv E w)) (hB : Up B.val) (hBi : Up (B⁻¹).val) {c i j : Fin N} (hi : i ≤ c) (hj : c < j)
    (t : Fv E w) (hG : G.val = 1 + Matrix.single i j t) :
    B * G * B⁻¹ ∈ SymplecticTransfer.unipotentRadicalGL (fun a : Fin N => if a ≤ c then (1 : ℤ) else 0) (Fv E w) := by
  refine Subgroup.subset_closure ?_
  intro a b hab
  have e : (B * G * B⁻¹).val = 1 + B.val * Matrix.single i j t * (B⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, hG, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel,
      Units.val_one]
  have e2 : (B.val * Matrix.single i j t * (B⁻¹).val) a b = B.val a i * t * (B⁻¹).val j b := by
    have f1 : ∀ x, (B.val * Matrix.single i j t) a x = if x = j then B.val a i * t else 0 := fun x => by
      rw [Matrix.mul_apply]
      by_cases h : x = j
      · subst h; simp [Matrix.single_apply]
      · have h' : ¬ j = x := fun c => h c.symm
        simp [Matrix.single_apply, h, h']
    rw [Matrix.mul_apply]
    simp_rw [f1]
    simp
  rw [e, Matrix.add_apply, e2]
  by_cases ha : a ≤ c
  · by_cases hb : b ≤ c
    · rw [hBi (show id b < id j from hb.trans_lt hj)]; simp
    · simp [ha, hb] at hab
  · rw [hB (show id i < id a from hi.trans_lt (not_le.1 ha))]; simp

theorem psi_one {n : ℕ} [NeZero n] (ψ : Multiplicative (ZMod n) →* ℂˣ) (h : ψ ≠ 1) : ψ (Multiplicative.ofAdd 1) ≠ 1 := by
  intro c
  refine h (MonoidHom.ext fun z => ?_)
  have e : z = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd z).val := by
    rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_zmod_val]; rfl
  rw [e, map_pow, c, one_pow]; simp
end UnitaryTraceFormula.IrreducibleMatrixFiniteField
end
end
