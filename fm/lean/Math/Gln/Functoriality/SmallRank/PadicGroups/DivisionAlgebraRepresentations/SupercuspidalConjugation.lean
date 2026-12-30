import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.CharacterDecomposition
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.CommonPrime
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.CharactersMatchingElements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory
variable {W : Type} [Group W] {n : ℕ}

theorem monomial (hn : 0 < n) (ρ : W →* Mat n ℂ) (hi : Irred ρ) (χ : W →* ℂ) (e : trc (twR χ ρ) = trc ρ)
    (F : W) (hF : IsPrimitiveRoot (χ F) n) (I : Subgroup W) [I.Normal] (hI : ∀ g ∈ I, χ g = 1) :
    ∃ ξ : I →* ℂˣ, (∀ g : I, ρ g = 1 → ξ g = 1) ∧ (∀ g, ξ ((MulAut.conjNormal F⁻¹ ^ n) g) = ξ g) ∧
      ∀ g : I, (ρ g).trace = ∑ j : Fin n, (ξ ((MulAut.conjNormal F⁻¹ ^ j.val) g) : ℂ) ∧
        (ρ g).det = ∏ j : Fin n, (ξ ((MulAut.conjNormal F⁻¹ ^ j.val) g) : ℂ) := by
  obtain ⟨A, B, h1, h2, h3⟩ := bn' (hi.tw χ) hi e
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have Av : A *ᵥ v = μ • v := hv.apply_eq_smul
  have μ0 : μ ≠ 0 := fun c => hv.2 (by
    rw [← Matrix.one_mulVec v, ← h2, ← Matrix.mulVec_mulVec, Av, c, zero_smul, Matrix.mulVec_zero])
  have a : ∀ g, A *ᵥ (ρ g *ᵥ v) = (χ g * μ) • (ρ g *ᵥ v) := fun g => by
    rw [Matrix.mulVec_mulVec, ← h3, ← Matrix.mulVec_mulVec, Av, twistRep_apply₅, Matrix.smul_mulVec,
      Matrix.mulVec_smul, smul_smul]
  have nz : ∀ g, ρ g *ᵥ v ≠ 0 := fun g c => hv.2 (by
    rw [← Matrix.one_mulVec v, ← map_one ρ, ← inv_mul_cancel g, map_mul, ← Matrix.mulVec_mulVec, c,
      Matrix.mulVec_zero])
  have inj : Function.Injective fun j : Fin n => χ (F ^ j.val) * μ := fun i j h =>
    Fin.ext (hF.pow_inj i.2 j.2 (by simpa [μ0] using h))
  let b := basisOfLinearIndependentOfCardEqFinrank (Module.End.eigenvectors_linearIndependent' (Matrix.toLin' A) _ inj
    (fun j => ρ (F ^ j.val) *ᵥ v) fun j => ⟨Module.End.mem_eigenspace_iff.2 (a _), nz _⟩) (by simp)
  have hb : ∀ j, b j = ρ (F ^ j.val) *ᵥ v := fun j => by simp [b]
  let z : Fin n := ⟨0, hn⟩
  have line : ∀ g, χ g = 1 → ρ g *ᵥ v = b.repr (ρ g *ᵥ v) z • v := fun g hg => by
    have e1 := a g
    generalize ρ g *ᵥ v = u at e1
    have e2 : ∀ j, b.repr (A *ᵥ u) j = χ (F ^ j.val) * μ * b.repr u j := fun j => by
      have : ∀ i, A *ᵥ b i = (χ (F ^ i.val) * μ) • b i := fun i => by rw [hb, a]
      conv_lhs => rw [← b.sum_repr u, Matrix.mulVec_sum]; simp only [Matrix.mulVec_smul, this]
      simp [Finsupp.single_apply, mul_comm]
    conv_lhs => rw [← b.sum_repr u, Finset.sum_eq_single z (fun j _ hj => by
      have := e2 j
      rw [e1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff] at this
      rw [this.resolve_left fun c => hj (inj (c.symm.trans (by simp [hg, z]))), zero_smul]) (by simp), hb]
    simp [z]
  let x : W → ℂ := fun g => b.repr (ρ g *ᵥ v) z
  have xm : ∀ g h, χ h = 1 → x (g * h) = x g * x h := fun g h hh => by
    simp only [x]
    rw [map_mul, ← Matrix.mulVec_mulVec, line h hh, Matrix.mulVec_smul, ← line h hh, map_smul]
    exact mul_comm _ _
  have x1 : ∀ g, ρ g = 1 → x g = 1 := fun g hg => by
    have : v = b z := by simp [hb, z]
    simp only [x]; rw [hg, Matrix.one_mulVec, this]; simp
  let ξ : I →* ℂ := ⟨⟨fun g => x g, x1 _ (map_one ρ)⟩, fun g h => xm _ _ (hI _ h.2)⟩
  have cj : ∀ (j : ℕ) (g : I), (((MulAut.conjNormal F⁻¹ ^ j) g : I) : W) = (F ^ j)⁻¹ * g * F ^ j := fun j g => by
    rw [← map_pow, MulAut.conjNormal_apply, inv_pow, inv_inv]
  refine ⟨ξ.toHomUnits, fun g hg => Units.ext (x1 _ hg), fun g => Units.ext ?_, fun g => ?_⟩
  · have p : χ (F ^ n) = 1 := by rw [map_pow, hF.pow_eq_one]
    have p' : χ (F ^ n)⁻¹ = 1 := by rw [← one_mul (χ _), ← p, ← map_mul, mul_inv_cancel, map_one, p]
    change x _ = x g
    rw [cj, xm _ _ p, xm _ _ (hI _ g.2), mul_right_comm, ← xm _ _ p, inv_mul_cancel, x1 _ (map_one ρ), one_mul]
  · have d : LinearMap.toMatrix b b (Matrix.toLin' (ρ g)) =
        Matrix.diagonal fun j : Fin n => x ((MulAut.conjNormal F⁻¹ ^ j.val) g : I) := by
      ext i j
      have : ρ g *ᵥ b j = x ((MulAut.conjNormal F⁻¹ ^ j.val) g : I) • b j := by
        rw [hb, ← Matrix.mulVec_smul, ← line _ (hI _ (Subtype.prop _)), cj, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← map_mul, ← map_mul]; congr 2; group
      rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, this]
      by_cases h : i = j <;> simp [h]
    refine ⟨?_, ?_⟩
    · rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace ℂ b, d, Matrix.trace_diagonal]; rfl
    · rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b, d, Matrix.det_diagonal]; rfl

theorem hom_ne (hn : 0 < n) (U : Subgroup W) [U.Normal] [U.FiniteIndex] (ρ ρ' : W →* Mat n ℂ)
    (h : ∀ u ∈ U, ρ u = 1) (h' : ∀ u ∈ U, ρ' u = 1) (e : trc ρ' = trc ρ) :
    ∃ A : Mat n ℂ, A ≠ 0 ∧ ∀ g, ρ' g * A = A * ρ g := by
  obtain ⟨T, _, r, hr⟩ := exists_reps ⊤ U inferInstance
  by_contra! hc
  have z : ∀ X, ∑ t, ρ' (r t) * X * ρ (r t)⁻¹ = 0 := fun X => by
    by_contra c
    obtain ⟨g, hg⟩ := hc _ c
    exact hg (orth_aux hr h' h X g)
  have s := orth_sum (r := r) ρ' ρ
  simp only [z, Matrix.zero_apply, Finset.sum_const_zero, e] at s
  obtain ⟨M, m1, m2, m3⟩ := IsCharacterWithCoeffsIn.dec n _ ⟨ρ, coef_leftInvariantFunctions_iff.2 h, rfl⟩
  have key : ∀ M' : Multiset (W → ℂ), (∀ a ∈ M', IsIrreducibleCharacterWithCoeffsIn (LeftInvariantFunctions ℂ U) a) → ∑ t, M.sum (r t) * M'.sum (r t)⁻¹ =
      ((M'.map (M.count ·)).sum : ℕ) * (Fintype.card T : ℂ) := fun M' hM => by
    induction M' using Multiset.induction_on with
    | empty => simp
    | cons a M' ih =>
      simp only [Multiset.sum_cons, Pi.add_apply, mul_add, Finset.sum_add_distrib, Multiset.map_cons,
        Nat.cast_add, add_mul]
      rw [sum_mul_inv_eq_count_mul_card hr (hM a (by simp)) M m1, ih fun a ha => hM a (by simp [ha])]
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (m3 hn)
  obtain ⟨t, -⟩ := hr.ex 1 trivial
  have : Nonempty T := ⟨t⟩
  rw [← m2, key M m1, mul_eq_zero, Nat.cast_eq_zero, Nat.cast_eq_zero, Multiset.sum_eq_zero_iff] at s
  rcases s with s | s
  · exact Multiset.count_ne_zero.2 ha (s _ (Multiset.mem_map_of_mem _ ha))
  · exact Fintype.card_ne_zero s

theorem cliff (d : W →* Multiplicative ℤ) (F : W) (hF : d F = .ofAdd 1) (ρ ρ' : W →* Mat n ℂ) (hi : Irred ρ)
    (h : ∃ A : Mat n ℂ, A ≠ 0 ∧ ∀ g, d g = 1 → ρ' g * A = A * ρ g) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ g, (ρ' g).trace = c ^ (d g).toAdd * (ρ g).trace := by
  let S : Submodule ℂ (Mat n ℂ) :=
    { carrier := {A | ∀ g, d g = 1 → ρ' g * A = A * ρ g}
      add_mem' := fun a b g hg => by rw [mul_add, add_mul, a g hg, b g hg]
      zero_mem' := by simp
      smul_mem' := fun c A a g hg => by simp [a g hg] }
  obtain ⟨A₀, a0, a1⟩ := h
  have : Nontrivial S := ⟨⟨A₀, a1⟩, 0, fun c => a0 (congrArg Subtype.val c)⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue
    (((LinearMap.mulLeft ℂ (ρ' F)).comp (LinearMap.mulRight ℂ (ρ F⁻¹))).restrict (p := S) (q := S)
      fun A hA g hg => by
        have := hA (F⁻¹ * g * F) (by simp [hg])
        change ρ' g * (ρ' F * (A * ρ F⁻¹)) = ρ' F * (A * ρ F⁻¹) * ρ g
        rw [← mul_assoc, ← map_mul, show g * F = F * (F⁻¹ * g * F) by group, map_mul, mul_assoc,
          ← mul_assoc _ A, this]
        simp only [mul_assoc, ← map_mul, mul_inv_cancel, mul_one])
  obtain ⟨⟨A, hA⟩, hx⟩ := hc.exists_hasEigenvector
  have A0 : A ≠ 0 := fun c => hx.2 (Subtype.ext c)
  have e : ρ' F * (A * ρ F⁻¹) = c • A := congrArg Subtype.val hx.apply_eq_smul
  have c0 : c ≠ 0 := fun c0 => A0 (by
    have := congrArg (fun X => ρ' F⁻¹ * X * ρ F) e
    simpa [c0, ← mul_assoc, ← map_mul, mul_assoc A] using this)
  let Z : Subgroup W :=
    { carrier := {g | ρ' g * A = c ^ (d g).toAdd • (A * ρ g)}
      one_mem' := by simp
      mul_mem' := fun {g g'} a b => by
        simp only [Set.mem_ofPred_eq, map_mul, toAdd_mul, zpow_add₀ c0] at *
        rw [mul_assoc, b, mul_smul_comm, ← mul_assoc, a, smul_mul_assoc, smul_smul, mul_comm, mul_assoc]
      inv_mem' := fun {g} a => by
        simp only [Set.mem_ofPred_eq, map_inv, toAdd_inv, zpow_neg] at *
        rw [eq_inv_smul_iff₀ (zpow_ne_zero _ c0)]
        have := congrArg (fun X => ρ' g⁻¹ * X * ρ g⁻¹) a
        simpa [← mul_assoc, ← map_mul, mul_assoc (ρ' g⁻¹ * A)] using this.symm }
  have hZ : ∀ g, g ∈ Z := fun g => by
    have f : F ∈ Z := by
      change ρ' F * A = _
      rw [hF, toAdd_ofAdd, zpow_one, ← smul_mul_assoc, ← e]; simp [mul_assoc, ← map_mul]
    have := Z.mul_mem (Z.zpow_mem f (d g).toAdd) (show F ^ (-(d g).toAdd) * g ∈ Z by
      have : d (F ^ (-(d g).toAdd) * g) = 1 := by
        rw [map_mul, map_zpow, hF, ← ofAdd_zsmul]; simp
      change _ = _
      rw [hA _ this, this]; simp)
    simpa [← mul_assoc] using this
  have hk : LinearMap.ker A.mulVecLin = ⊥ := (hi.2 _ fun g v hv => by
    have := congrArg (· *ᵥ v) (show _ = _ from hZ g)
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    simpa [← Matrix.mulVec_mulVec, hv, Matrix.smul_mulVec, zpow_ne_zero _ c0] using this.symm).resolve_right
    fun c => A0 (Matrix.toLin'.injective ((LinearMap.ker_eq_top.1 c).trans (map_zero _).symm))
  obtain ⟨u, rfl⟩ : IsUnit A := Matrix.mulVec_injective_iff_isUnit.1 (LinearMap.ker_eq_bot.1 hk)
  refine ⟨c, c0, fun g => ?_⟩
  rw [← u.mul_inv_cancel_right (ρ' g), show _ = _ from hZ g, smul_mul_assoc, Matrix.trace_smul,
    Matrix.trace_mul_cycle]; simp

theorem char_mem {ι : Type} [Fintype ι] (α β : ι → W →* ℂˣ) (h : ∀ g, ∑ i, (α i g : ℂ) = ∑ i, (β i g : ℂ))
    (i : ι) : ∃ j, α i = β j := by
  have := multiset_map_sum_injective (linearIndependent_monoidHom W ℂ)
    (a₁ := Finset.univ.val.map fun i => (Units.coeHom ℂ).comp (α i))
    (a₂ := Finset.univ.val.map fun i => (Units.coeHom ℂ).comp (β i)) (by
      funext g; simpa [Finset.sum_apply] using h g)
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 (this ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  exact ⟨j, MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun hj g).symm⟩

theorem ex_aut {M e : ℕ} (hM : 0 < M) (he : e.Coprime M) :
    ∃ s : ℂ ≃+* ℂ, ∀ z : ℂ, z ^ M = 1 → s z = z ^ e := by
  have : NeZero M := ⟨hM.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp M hM.ne'
  have : IsDomain (AdjoinRoot (cyclotomic M ℤ)) :=
    AdjoinRoot.isDomain_of_prime (cyclotomic.irreducible hM).prime
  have := (cyclotomic.monic M ℤ).finite_adjoinRoot
  have r : ∀ {z : ℂ}, IsPrimitiveRoot z M → eval₂ (Int.castRingHom ℂ) z (cyclotomic M ℤ) = 0 := fun h => by
    rw [← eval_map, map_cyclotomic]; exact h.isRoot_cyclotomic hM
  obtain ⟨s, hs⟩ := CellEstimates.HeckeCongruences.exists_aut (AdjoinRoot.lift _ _ (r hζ)) (AdjoinRoot.lift _ _ (r (hζ.pow_of_coprime e he)))
  refine ⟨s, fun z hz => ?_⟩
  obtain ⟨k, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
  have := hs (AdjoinRoot.root _)
  rw [AdjoinRoot.lift_root, AdjoinRoot.lift_root] at this
  rw [map_pow, this, pow_right_comm]

theorem zmod_two_eq_one_or_eq_zero : ∀ y : ZMod 2, y = 1 ∨ y = 0 := by decide
theorem count {t q : ℕ} (hn : n.Prime) (h2 : n ≠ 2) (ht : t.Prime) (hq : orderOf (q : ZMod t) = n)
    (ξ : W →* ℂˣ) (fin : IsOfFinOrder ξ) (c : MulAut W) (per : ∀ g, ξ ((c ^ n) g) = ξ g)
    (det : ∀ g, ∏ j : Fin n, (ξ ((c ^ j.val) g) : ℂ) = 1)
    (H : ∀ (s : ℂ ≃+* ℂ) (e : ℕ), (∀ z : ℂ, z ^ t = 1 → s z = z ^ e) →
      ((∀ g, s (∑ j : Fin n, (ξ ((c ^ j.val) g) : ℂ)) = ∑ j : Fin n, (ξ ((c ^ j.val) g) : ℂ)) ↔
        ∃ j, (e : ZMod t) = q ^ j)) : (∀ g, ξ g ^ t = 1) ∧ ∃ g, ξ g ≠ 1 := by
  have := Fact.mk ht
  have odd := hn.odd_of_ne_two h2
  obtain ⟨m, hm⟩ : ∃ m, m = orderOf ξ := ⟨_, rfl⟩
  have m0 : 0 < m := hm ▸ fin.orderOf_pos
  have pw : ∀ a b, (∀ g, ξ g ^ a = ξ g ^ b) ↔ a ≡ b [MOD m] := fun a b =>
    DFunLike.ext_iff (f := ξ ^ a) (g := ξ ^ b).symm.trans (hm ▸ pow_eq_pow_iff_modEq (x := ξ))
  have aut : ∀ e : ℕ, e.Coprime (m * t) → ((∀ g, ∑ j : Fin n, ((ξ ((c ^ j.val) g) ^ e : ℂˣ) : ℂ) =
      ∑ j : Fin n, (ξ ((c ^ j.val) g) : ℂ)) ↔ ∃ j, (e : ZMod t) = q ^ j) := fun e he => by
    obtain ⟨s, hs⟩ := ex_aut (Nat.mul_pos m0 ht.pos) he
    rw [← H s e fun z hz => hs z (by rw [mul_comm, pow_mul, hz, one_pow])]
    refine forall_congr' fun g => Eq.congr_left ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => (hs _ ?_).symm
    rw [pow_mul, ← Units.val_pow_eq_pow_val, (pw m 0).2 (by simp [Nat.ModEq])]; simp
  have q1 : (q : ZMod t) ≠ 1 := fun c => hn.ne_one (by rw [← hq, c, orderOf_one])
  have q0 : (q : ZMod t) ≠ 0 := fun c => by
    have := pow_orderOf_eq_one (q : ZMod t)
    rw [hq, c, zero_pow hn.ne_zero] at this; exact zero_ne_one this
  have tm : t ∣ m := by
    by_contra nd
    have co : m.Coprime t := ((Nat.Prime.coprime_iff_not_dvd ht).2 nd).symm
    obtain ⟨e, e1, e2⟩ := Nat.chineseRemainder co 1 (t - 1)
    have e3 : (e : ZMod t) = -1 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 e2, Nat.cast_sub ht.one_le]; simp
    obtain ⟨j, hj⟩ := (aut e (Nat.Coprime.mul_right (Nat.coprime_of_mul_modEq_one 1 (by simpa using e1))
      ((ZMod.isUnit_iff_coprime e t).1 (e3 ▸ isUnit_one.neg)))).1 fun g => by simp [(pw _ _).2 e1]
    have : (-1 : ZMod t) = 1 := by
      rw [← odd.neg_one_pow, ← e3, hj, pow_right_comm, ← hq, pow_orderOf_eq_one, one_pow]
    obtain rfl : t = 2 := (Nat.prime_dvd_prime_iff_eq ht Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 t).1 (by push_cast; linear_combination -this))
    exact (zmod_two_eq_one_or_eq_zero _).elim q1 q0
  have orb : ∀ e : ℕ, e.Coprime (m * t) → (∃ j, (e : ZMod t) = q ^ j) →
      ∃ i : Fin n, ∀ g, ξ g ^ e = ξ ((c ^ i.val) g) := fun e a b =>
    (char_mem (fun j : Fin n => ξ.comp (c ^ j.val).toMonoidHom ^ e) (fun j => ξ.comp (c ^ j.val).toMonoidHom)
      ((aut e a).2 b) ⟨0, hn.pos⟩).imp fun i hi g => DFunLike.congr_fun hi g
  obtain ⟨e₀, big, pr, he₀⟩ := Nat.forall_exists_prime_gt_and_eq_mod q0.isUnit (m * t + 2)
  obtain ⟨i, hi⟩ := orb e₀ (Nat.coprime_of_lt_prime (Nat.mul_pos m0 ht.pos).ne' (by omega) pr) ⟨1, by simp [he₀]⟩
  have md : ∀ {a b : ℕ}, (∀ g, ξ g ^ a = ξ g ^ b) → (a : ZMod t) = b := fun h =>
    (ZMod.natCast_eq_natCast_iff _ _ _).2 (((pw _ _).1 h).of_dvd tm)
  have Tk : ∀ k g, ξ ((c ^ (i * k)) g) = ξ g ^ e₀ ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro g; rw [pow_succ', pow_mul (ξ g), hi, mul_add, mul_one, pow_add, MulAut.mul_apply, ih]
  have Tn : ∀ a b g, ξ ((c ^ (a + n * b)) g) = ξ ((c ^ a) g) := fun a b g => by
    induction b with
    | zero => simp
    | succ b ih => rw [← ih, mul_add, mul_one, ← add_assoc, add_comm, pow_add, MulAut.mul_apply, per]
  have i0 : i.val ≠ 0 := fun c => q1 (by simpa [he₀] using md (a := e₀) (b := 1) (by simp [hi, c]))
  have gn : ∀ j : Fin n, ∃ k : ℕ, ∀ g, ξ ((c ^ j.val) g) = ξ ((c ^ (i * k)) g) := fun j => by
    have := Fact.mk hn
    obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (((i.val : ZMod n))⁻¹ * (j.val : ZMod n))
    have : i * k ≡ j [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).1 (by
      rw [Nat.cast_mul, hk, mul_inv_cancel_left₀]
      exact fun c => i0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 c) i.2))
    exact ⟨k, fun g => by rw [← Nat.mod_add_div (i * k) n, Tn, this, Nat.mod_eq_of_lt j.2]⟩
  have : NeZero m := ⟨m0.ne'⟩
  have inj : Function.Injective (ZMod.unitsMap tm) := (injective_iff_map_eq_one _).2 fun u hu => by
    have e1 : ((u.val.val : ℕ) : ZMod t) = 1 := by
      simpa [ZMod.unitsMap_val] using congrArg Units.val hu
    have co := ZMod.val_coe_unit_coprime u
    obtain ⟨j, hj⟩ := orb _ (co.mul_right (co.coprime_dvd_right tm)) ⟨0, by simp [e1]⟩
    obtain ⟨k, b⟩ := gn j
    have := md fun g => (hj g).trans ((b g).trans (Tk k g))
    rw [e1, Nat.cast_pow, he₀, eq_comm, ← orderOf_dvd_iff_pow_eq_one, hq] at this
    obtain ⟨k, rfl⟩ := this
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 ((pw u.val.val 1).1 fun g => by
      rw [hj, b, mul_left_comm, ← zero_add (n * _), Tn]; simp)
    exact Units.ext (by simpa using this)
  have le := Fintype.card_le_of_injective _ inj
  rw [ZMod.card_units_eq_totient, ZMod.card_units_eq_totient] at le
  obtain ⟨m', rfl⟩ := tm
  have l2 : m'.totient = 1 := by
    have := (Nat.totient_super_multiplicative t m').trans le
    have p1 := Nat.totient_pos.2 ht.pos
    have p2 := Nat.totient_pos.2 (Nat.pos_of_mul_pos_left m0)
    nlinarith
  have sq : ∀ g, (ξ g ^ t) ^ 2 = 1 := fun g => by
    rw [← pow_mul, (pw _ 0).2 (Nat.modEq_zero_iff_dvd.2 ?_), pow_zero]
    rcases Nat.totient_eq_one_iff.1 l2 with rfl | rfl <;> simp
  refine ⟨fun g => Units.ext ?_, by_contra fun c => ?_⟩
  · have o : ∀ {a}, Odd a → (ξ g ^ t) ^ a = ξ g ^ t := fun ⟨b, hb⟩ => by
      rw [hb, pow_succ, pow_mul, sq g]; simp
    have := congrArg (· ^ t) (det g)
    rw [← Finset.prod_pow, Finset.prod_congr rfl (g := fun _ => ((ξ g ^ t : ℂˣ) : ℂ)) fun j _ => by
      obtain ⟨k, a⟩ := gn j
      rw [← o ((pr.odd_of_ne_two (by omega)).pow (n := k)), pow_right_comm, ← Tk, ← a]; rfl] at this
    rw [← o odd]; simpa using this
  · push Not at c
    simpa using md (a := 1) (b := 0) (by simp [c])
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Polynomial
open AutomorphicComparison (Rp)
open WeilDeligneTheory (Mat Pt)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
open WeilDeligneTheory AutomorphicRepresentationsGL
theorem sum_reidx {M : Type} [AddCommMonoid M] {n c : ℕ} (hn : 0 < n) (hc : c.Coprime n) (a : ℕ) (f : ℕ → M)
    (hf : ∀ i, f (i % n) = f i) : ∑ j : Fin n, f (c * j + a) = ∑ j : Fin n, f j := by
  let e : Fin n → Fin n := fun j => ⟨(c * j + a) % n, Nat.mod_lt _ hn⟩
  have : Function.Injective e := fun i j h => Fin.ext (Nat.ModEq.eq_of_lt_of_lt
    (Nat.ModEq.cancel_left_of_coprime hc.symm (Nat.ModEq.add_right_cancel' a (congrArg Fin.val h))) i.2 j.2)
  exact Fintype.sum_bijective e (Finite.injective_iff_bijective.1 this) _ _ fun j => (hf _).symm
theorem root_pow {t a b : ℕ} {ζ : ℂ} (h : ζ ^ t = 1) (e : (a : ZMod t) = b) : ζ ^ a = ζ ^ b := by
  rw [pow_eq_pow_mod a h, pow_eq_pow_mod b h, (ZMod.natCast_eq_natCast_iff' _ _ _).1 e]
theorem root_per {t q n : ℕ} {ζ : ℂ} (h : ζ ^ t = 1) (hq : orderOf (q : ZMod t) = n) (i : ℕ) :
    ζ ^ q ^ (i % n) = ζ ^ q ^ i := root_pow h (by rw [Nat.cast_pow, Nat.cast_pow, ← hq, pow_mod_orderOf])

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {w : Pl E} (N : ReducedNormProperties n E B) {L : LocDiv n B w} {ϖ : (Ew E w)ˣ}
theorem tr_map (η : L.κ →* ℂ) (s : ℂ →+* ℂ) (g) :
    (inducedTameCharacterMatrix L ϖ (s.toMonoidHom.comp η) g).trace = s (inducedTameCharacterMatrix L ϖ η g).trace := by
  simp only [Matrix.trace, Matrix.diag, inducedTameCharacterMatrix, Matrix.of_apply, map_sum, tameCharacterExtendedByZero]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
noncomputable abbrev sc (B : Type) [DivisionRing B] [Algebra E B] {w : Pl E} : (Ew E w)ˣ →* (LocalAlgebraAt B w)ˣ :=
  Units.map (algebraMap (Ew E w) (LocalAlgebraAt B w)).toMonoidHom
def IsNonScalar (x : LocalAlgebraAt B w) : Prop := ∀ a, x ≠ algebraMap (Ew E w) _ a
include N
theorem IsNonScalar.irr (hn : n.Prime) (hd : Module.finrank E B = n ^ 2) (hD : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
    {x : LocalAlgebraAt B w} (h : IsNonScalar x) {p} (hp : IsPrd n (Ew E w) x p) : Irreducible p := by
  have : Nontrivial (LocalAlgebraAt B w) := ⟨x, 0, fun c => h 0 (by simp [c])⟩
  have : NoZeroDivisors (LocalAlgebraAt B w) := ⟨fun {a b} e => or_iff_not_imp_left.2 fun c => (hD a c).mul_right_eq_zero.1 e⟩
  have : IsDomain (LocalAlgebraAt B w) := NoZeroDivisors.to_isDomain _
  have i := Algebra.IsIntegral.isIntegral (R := Ew E w) x
  have ir := minpoly.irreducible i
  obtain ⟨k, r, h1, h2⟩ := WfDvdMonoid.max_power_factor hp.1.ne_zero ir
  have u : IsUnit r := by
    by_contra c
    obtain ⟨π, a, b⟩ := WfDvdMonoid.exists_irreducible_factor c (right_ne_zero_of_mul (h2 ▸ hp.1.ne_zero))
    let e := Module.finBasis (Ew E w) (LocalAlgebraAt B w)
    have := dvd_of_separable_dvd_charpoly_of_aeval_eq_zero (Algebra.leftMulMatrix e x) a.separable (r := minpoly _ x) (by
      rw [Algebra.leftMulMatrix_apply, LinearMap.charpoly_toMatrix]
      exact (((b.mul_left _).trans (dvd_of_eq h2.symm)).trans (dvd_pow_self p hn.ne_zero)).trans (dvd_of_eq hp.2))
      (by rw [aeval_algHom_apply, minpoly.aeval, map_zero])
    exact h1 ((a.dvd_symm ir this).trans b)
  have d := natDegree_eq_of_isPrd_local N hn.pos hd hp
  rw [h2, natDegree_mul (pow_ne_zero _ ir.ne_zero) u.ne_zero, natDegree_pow, natDegree_eq_zero_of_isUnit u,
    add_zero] at d
  rcases (Nat.dvd_prime hn).1 (Dvd.intro_left _ d) with e | e
  · obtain ⟨a, ha⟩ := minpoly.natDegree_eq_one_iff.1 e
    exact (h a ha.symm).elim
  · rw [e] at d
    rw [h2, Nat.eq_of_mul_eq_mul_right hn.pos (d.trans (one_mul n).symm), pow_one]
    exact (irreducible_mul_isUnit u).2 ir
variable (hn : n.Prime) (hd : Module.finrank E B = n ^ 2) (hD : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
include hn hd hD
theorem IsNonScalar.match {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) {g : AutomorphicComparison.GLv (Fin n) w}
    (h' : ∀ p, IsPrd n (Ew E w) (g' : LocalAlgebraAt B w) p → aeval g.val p = 0) : Match g g' := by
  obtain ⟨p, hp⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  have ir := h.irr N hn hd hD hp
  have : Nonempty (Fin n) := ⟨⟨0, hn.pos⟩⟩
  have e := minpoly.eq_of_irreducible_of_monic ir (h' p hp) hp.1
  have : g.val.charpoly = p := eq_of_monic_of_dvd_of_natDegree_le hp.1 g.val.charpoly_monic
    (e ▸ g.val.minpoly_dvd_charpoly) (by simp [natDegree_eq_of_isPrd_local N hn.pos hd hp])
  exact ⟨this ▸ ir.separable, this ▸ hp⟩
theorem IsNonScalar.ex {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) : ∃ g : AutomorphicComparison.GLv (Fin n) w, Match g g' := by
  obtain ⟨p, hp⟩ := N.ex _ (g' : LocalAlgebraAt B w)
  have := Fact.mk (h.irr N hn hd hD hp)
  let b := (AdjoinRoot.powerBasis hp.1.ne_zero).basis.reindex (finCongr (natDegree_eq_of_isPrd_local N hn.pos hd hp))
  have r : AdjoinRoot.root p ≠ 0 := fun c => by
    have := AdjoinRoot.aeval_eq (f := p) X
    rw [aeval_X, c, eq_comm, AdjoinRoot.mk_eq_zero] at this
    have := (natDegree_le_of_dvd this X_ne_zero).trans natDegree_X_le
    rw [natDegree_eq_of_isPrd_local N hn.pos hd hp] at this
    exact hn.one_lt.not_ge this
  refine ⟨Units.map (Algebra.leftMulMatrix b).toMonoidHom (Units.mk0 _ r), h.match N hn hd hD fun q hq => ?_⟩
  rw [N.uniq _ _ _ _ hq hp]
  exact (aeval_algHom_apply (Algebra.leftMulMatrix b) _ p).trans (by simp)
theorem IsNonScalar.smul {g' : (LocalAlgebraAt B w)ˣ} (h : IsNonScalar (g' : LocalAlgebraAt B w)) {g : AutomorphicComparison.GLv (Fin n) w} (m : Match g g')
    (u : (Ew E w)ˣ) : Match (Matrix.GeneralLinearGroup.scalar (Fin n) u * g) (sc B u * g') := by
  refine IsNonScalar.match N hn hd hD (fun a e => h (u⁻¹ * a) ?_) fun p hp => ?_
  · rw [map_mul, ← e]; exact (Units.inv_mul_cancel_left (sc B u) _).symm
  · have := N.root _ _ _ hp
    have e : ∀ {A : Type} [Ring A] [Algebra (Ew E w) A] (y : A),
      aeval (algebraMap _ A u.val * y) p = aeval y (p.comp (C u.val * X)) := fun y => by simp [aeval_comp]
    obtain ⟨r, hr⟩ := m.2.dvd hn.pos m.1 ((e _).symm.trans this)
    refine (e g.val).trans ?_
    rw [hr, map_mul, Matrix.aeval_self_charpoly, zero_mul]
omit hd in
theorem exists_isNonScalar_unit_red_eq {u : L.κ} (hu : u ≠ 0) : ∃ (g : (LocalAlgebraAt B w)ˣ) (x : L.O), (g : LocalAlgebraAt B w) = x ∧ L.red x = u ∧ IsNonScalar g.val := by
  obtain ⟨x, rfl⟩ := L.surj u
  obtain ⟨g, hg⟩ := ex_unit N x hu
  by_cases h : IsNonScalar g.val
  · exact ⟨g, x, hg, rfl, h⟩
  obtain ⟨y, a, b⟩ := one_add_P N (L := L) 1
  obtain ⟨g', hg'⟩ := ex_unit N (x * y) (by simp [b, hu])
  refine ⟨g', _, hg', by simp [b], fun c hc => ?_⟩
  obtain ⟨d, hd⟩ := not_forall.1 h
  rw [not_not] at hd
  have d0 : d ≠ 0 := fun e => by
    have := (red_ne L).1 hu
    rw [← hg, hd, N.scal, e, zero_pow hn.ne_zero, map_zero] at this; exact zero_ne_one this
  have : (L.P : LocalAlgebraAt B w) = algebraMap _ _ (d⁻¹ * c - 1) := by
    rw [map_sub, map_mul, ← hc, hg', Subring.coe_mul, ← hg, hd, ← mul_assoc, ← map_mul, a,
      inv_mul_cancel₀ d0, map_one]; simp
  have v := L.unif
  rw [this, N.scal, map_pow] at v
  have := congrArg WithZero.log v
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at this
  exact hn.ne_one (by simpa using Int.natAbs_dvd_natAbs.2 (Dvd.intro _ this))
omit hd hD
variable (hϖ : Valued.v (ϖ : Ew E w) = WithZero.exp (-1 : ℤ)) (η : L.κ →* ℂ)
include hϖ
omit hn in
theorem tr_zero {g} (h : ¬ (n : ℤ) ∣ dv n g) : (inducedTameCharacterMatrix L ϖ η g).trace = 0 :=
  Finset.sum_eq_zero fun j _ => eta_zero N hϖ η (by rwa [reducedNormOrder_pow_inv_mul_mul_pow N, add_sub_cancel_right])
theorem tr_sc (u : (Ew E w)ˣ) (r : ℤ) (x : L.O) (hx : L.red x ≠ 0)
    (e : ((sc B u : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = ((ϖ ^ r : (Ew E w)ˣ) : Ew E w) • (x : LocalAlgebraAt B w)) (g) :
    (inducedTameCharacterMatrix L ϖ η (sc B u * g)).trace = η (L.red x) * (inducedTameCharacterMatrix L ϖ η g).trace := by
  simp only [Matrix.trace, Matrix.diag, inducedTameCharacterMatrix, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← eta_eq N hϖ hn.pos η r x hx e, ← eta_mul N hϖ hn.pos η ⟨r, reducedNormOrder_eq_of_valuation N (by
    rw [e, valuation_reducedNorm_zpow_smul N hϖ, (red_ne L).1 hx, mul_one, mul_comm])⟩]
  congr 1
  simp only [Units.val_mul, mul_assoc]
  exact Algebra.left_comm (R := Ew E w) (A := LocalAlgebraAt B w) _ u.val _
variable {t : ℕ} (h1 : ∀ u ≠ 0, η u ^ t = 1) (hq : orderOf ((Ideal.absNorm w.asIdeal : ℕ) : ZMod t) = n)
include h1 hq
theorem tr_O (g : (LocalAlgebraAt B w)ˣ) (x : L.O) (e : (g : LocalAlgebraAt B w) = x) (hx : L.red x ≠ 0) :
    (inducedTameCharacterMatrix L ϖ η g).trace = ∑ j : Fin n, η (L.red x) ^ Ideal.absNorm w.asIdeal ^ j.val := by
  rw [rho_diag N hϖ hn.pos η g x e hx, Matrix.trace_diagonal]
  simpa using sum_reidx hn.pos (c := (n - 1) * L.s) (Nat.Coprime.mul_left
    (Nat.coprime_of_lt_prime (by have := hn.two_le; omega) (by have := hn.two_le; omega) hn).symm L.cop) 0
    (fun i => η (L.red x) ^ Ideal.absNorm w.asIdeal ^ i) (root_per (h1 _ hx) hq)
theorem tr_unit (ht : t.Prime) (u : (Ew E w)ˣ) (hu : Valued.v u.val = 1) (g) :
    (inducedTameCharacterMatrix L ϖ η (sc B u * g)).trace = (inducedTameCharacterMatrix L ϖ η g).trace := by
  have v : Valued.v (reducedNorm₂ n (Ew E w) (algebraMap _ (LocalAlgebraAt B w) u.val)) = 1 := by rw [N.scal, map_pow, hu, one_pow]
  let x : L.O := ⟨_, (L.mem _).2 v.le⟩
  have hx : L.red x ≠ 0 := (red_ne L).2 v
  rw [tr_sc N hn hϖ η u 0 x hx (by simp [x]), show η (L.red x) = 1 from by_contra fun c => ?_, one_mul]
  have := Fact.mk ht
  have p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime (h1 _ hx) c)
  have e : η (L.red x) ^ Ideal.absNorm w.asIdeal = η (L.red x) ^ 1 := by rw [← map_pow, L.scal x u rfl, pow_one]
  rw [pow_eq_pow_mod _ (h1 _ hx), pow_eq_pow_mod 1 (h1 _ hx)] at e
  rw [(ZMod.natCast_eq_natCast_iff' _ 1 _).2 (p.pow_inj (Nat.mod_lt _ ht.pos) (Nat.mod_lt _ ht.pos) e)] at hq
  exact hn.ne_one (by simpa using hq.symm)
theorem tr_frob (η' : L.κ →* ℂ) {e a : ℕ} (h : ∀ u ≠ 0, η' u = η u ^ e)
    (he : (e : ZMod t) = (Ideal.absNorm w.asIdeal : ℕ) ^ a) (g) :
    (inducedTameCharacterMatrix L ϖ η' g).trace = (inducedTameCharacterMatrix L ϖ η g).trace := by
  by_cases d : (n : ℤ) ∣ dv n g
  · obtain ⟨r, x, a1, a2⟩ := eta_dec N hϖ L d
    obtain ⟨y, hy⟩ := ex_unit N x a1
    have : g = sc B (ϖ ^ r) * y := Units.ext (by rw [a2, Algebra.smul_def, ← hy]; rfl)
    have o : ((sc B (ϖ ^ r) : (LocalAlgebraAt B w)ˣ) : LocalAlgebraAt B w) = ((ϖ ^ r : (Ew E w)ˣ) : Ew E w) • ((1 : L.O) : LocalAlgebraAt B w) :=
      Algebra.algebraMap_eq_smul_one _
    rw [this, tr_sc N hn hϖ η _ r 1 (by simp) o, tr_sc N hn hϖ η' _ r 1 (by simp) o,
      tr_O N hn hϖ η h1 hq y x hy a1, tr_O N hn hϖ η' (fun u hu => by
        rw [h u hu, pow_right_comm, h1 u hu, one_pow]) hq y x hy a1,
      ← sum_reidx hn.pos (Nat.coprime_one_left n) a (fun i => η (L.red x) ^ Ideal.absNorm w.asIdeal ^ i)
        (root_per (h1 _ a1) hq)]
    simp only [map_one, one_mul, h _ a1, ← pow_mul]
    exact Finset.sum_congr rfl fun j _ => root_pow (h1 _ a1) (by push_cast; rw [he]; ring)
  · rw [tr_zero N hϖ _ d, tr_zero N hϖ _ d]
end

noncomputable def cjR {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ : Rp H) : Rp H :=
  @Rp.mk H _ σ.Y _ (Module.compHom σ.Y s.symm.toRingHom) <|
    letI f : Module.End ℂ σ.Y →* @Module.End ℂ σ.Y _ _ (Module.compHom σ.Y s.symm.toRingHom) :=
      { toFun := fun T => @LinearMap.mk _ _ _ _ _ _ _ _ _ (_) (_) ⟨T, T.map_add⟩ fun z y => T.map_smul (s.symm z) y
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    f.comp σ.π
theorem isConjugateRep_conjugate {H : Type} [Group H] (s : ℂ ≃+* ℂ) (σ : Rp H) : IsConjugateRep s σ (cjR s σ) :=
  ⟨AddEquiv.refl σ.Y, fun z y => show z • y = s.symm (s z) • y by rw [s.symm_apply_apply], fun _ _ => rfl⟩
theorem supercuspidal_of_isConjugateRep {E : Type} [Field E] [NumberField E] {w : Pl E} {n : ℕ} {σ σ' : Rp (AutomorphicComparison.GLv (Fin n) w)}
    {s : ℂ ≃+* ℂ} (h : IsConjugateRep s σ σ') (hs : SCusp σ) : SCusp σ' := fun c hc y => by
  obtain ⟨e, h1, h2⟩ := h
  obtain ⟨y, rfl⟩ := e.surjective y
  have := hs c hc y
  induction this using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, hk, y, rfl⟩ := hz
    exact Submodule.subset_span ⟨k, hk, e y, by rw [map_sub, h2]⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul a b _ hb => rw [h1]; exact Submodule.smul_mem _ _ hb
end DefiniteUnitaryGroup
end
