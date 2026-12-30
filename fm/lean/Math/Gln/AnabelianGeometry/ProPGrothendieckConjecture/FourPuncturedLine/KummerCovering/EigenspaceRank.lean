import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CoveringStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.CommutatorInKernel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.GroupElementAction

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.K
open Module Multiplicative TensorProduct ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension ProPGrothendieck.IR ProPGrothendieck.AbsoluteGenusZero.N
variable {p : ℕ} [Fact p.Prime]
theorem continuous_hom_padicInt_ext {P : Type} [Group P] [TopologicalSpace P] [T2Space P] {f g : Multiplicative ℤ_[p] →* P} (cf : Continuous f) (cg : Continuous g) (h : f (ofAdd 1) = g (ofAdd 1)) (s : ℤ_[p]) : f (ofAdd s) = g (ofAdd s) :=
  PadicInt.denseRange_intCast.induction_on s (isClosed_eq cf cg) fun n => by rw [← zsmul_one, ofAdd_zsmul, map_zpow, map_zpow, h]
variable {B : Type} [Group B] [TopologicalSpace B] {χ : B →* ℤ_[p]ˣ} (X : MovingFourthPointWithInvolution χ) (ψ : X.Q →* ℂ_[p])
def cuspConjugates : Set X.Q := {y | ∃ i s q, y = q * X.A.N.S.c i s * q⁻¹}
def nrA : Subgroup (MulAut X.Q) where
  carrier := {σ | Continuous σ ∧ (∀ y, σ y ∈ cuspConjugates X ↔ y ∈ cuspConjugates X) ∧ ((∀ q, ψ (σ q) = ψ q) ∨ ∀ q, ψ (σ q) = ψ q⁻¹)}
  one_mem' := ⟨continuous_id, fun _ => Iff.rfl, .inl fun _ => rfl⟩
  mul_mem' := fun {σ τ} a b => ⟨a.1.comp b.1, fun y => (a.2.1 _).trans (b.2.1 y), by
    rcases a.2.2 with a | a <;> rcases b.2.2 with b | b <;> simp [a, b]⟩
  inv_mem' := fun {σ} a => ⟨a.1.continuous_symm_of_equiv_compact_to_t2 (f := σ.toEquiv), σ.surjective.forall.2 fun y => by simp [a.2.1],
    a.2.2.imp (fun a => σ.surjective.forall.2 fun y => by simp [a]) fun a => σ.surjective.forall.2 fun y => by simp [a]⟩
variable {X ψ}
def nrK (σ : nrA X ψ) (y : ψ.ker) : ψ.ker := ⟨σ.1 y, σ.2.2.2.elim (fun a => (a _).trans y.2) fun a => (a _).trans (inv_mem y.2)⟩
theorem nr_rho : ∃ ρ : nrA X ψ →* (End ℚ_[p] (CuspKillingMapsOnCovering X ψ))ˣ, ∀ σ l z, ((ρ σ).1 l).1 z = l.1 (nrK σ⁻¹ z) :=
  ⟨MonoidHom.toHomUnits {
    toFun := fun σ => (LinearMap.funLeft ℚ_[p] ℚ_[p] (nrK σ⁻¹)).restrict fun l h => let ⟨a, b, c⟩ := ge_h1.1 h
      ge_h1.2 ⟨a.comp ((σ⁻¹.2.1.comp continuous_subtype_val).subtype_mk _), fun y z => (congrArg l (Subtype.ext (map_mul σ⁻¹.1 y.1 z.1))).trans (b (nrK σ⁻¹ y) (nrK σ⁻¹ z)),
        fun y m => c _ ((σ⁻¹.2.2.1 y).2 m)⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }, fun _ _ _ => rfl⟩
theorem exists_end_of_character_invariant (σ : nrA X ψ) (k : ∀ q, ψ (σ.1 q) = ψ q) : ∃ T : End ℂ_[p] (X.KernelEigenHomomorphismSpan ψ), ∀ l z, (T l).1 z = l.1 (nrK σ⁻¹ z) :=
  ⟨(LinearMap.funLeft ℂ_[p] ℂ_[p] (nrK σ⁻¹)).restrict fun l h => let ⟨a, b, c⟩ := (p0_mem X).1 h
    (p0_mem X).2 ⟨a.comp ((σ⁻¹.2.1.comp continuous_subtype_val).subtype_mk _), fun y z => (congrArg l (Subtype.ext (map_mul σ⁻¹.1 y.1 z.1))).trans (b (nrK σ⁻¹ y) (nrK σ⁻¹ z)),
      σ.1.surjective.forall.2 fun q y => by rw [k]; exact (congrArg l (Subtype.ext (by simp [nrK]))).trans (c q (nrK σ⁻¹ y))⟩, fun _ _ => rfl⟩
theorem nr_cc (q y : X.Q) : q * y * q⁻¹ ∈ cuspConjugates X ↔ y ∈ cuspConjugates X :=
  ⟨fun ⟨i, s, r, e⟩ => ⟨i, s, q⁻¹ * r, by rw [mul_inv_rev, inv_inv, mul_assoc q⁻¹, mul_assoc q⁻¹, ← mul_assoc _ r⁻¹, ← e]; group⟩, fun ⟨i, s, r, e⟩ => ⟨i, s, q * r, by rw [e]; group⟩⟩
theorem nr_to (σ : X.Q →* X.Q) (c : Continuous σ) (h : ∀ i, ∃ j u q, σ (X.A.N.S.c i (ofAdd 1)) = q * X.A.N.S.c j (ofAdd u) * q⁻¹) : ∀ y ∈ cuspConjugates X, σ y ∈ cuspConjugates X := by
  rintro _ ⟨i, s, r, rfl⟩
  obtain ⟨j, u, q, e⟩ := h i
  rw [map_mul, map_mul, map_inv, nr_cc]
  exact ⟨j, _, q, continuous_hom_padicInt_ext (f := σ.comp (X.A.N.S.c i).toMonoidHom) (g := (MulAut.conj q).toMonoidHom.comp ((X.A.N.S.c j).toMonoidHom.comp (AddMonoidHom.mulLeft u).toMultiplicative))
    (c.comp (X.A.N.S.c i).continuous_toFun) ((((X.A.N.S.c j).continuous_toFun.comp (continuous_const_mul u)).const_mul q).mul_const _) (e.trans (by simp)) s.toAdd⟩
theorem character_conj₄ (q y : X.Q) : ψ (q * y * q⁻¹) = ψ y := by rw [map_mul, map_mul, mul_right_comm, character_mul_character_inv_eq_one, one_mul]
theorem character_inv (q : X.Q) : ψ q⁻¹ = (ψ q)⁻¹ := eq_inv_of_mul_eq_one_right (character_mul_character_inv_eq_one X q)
theorem conj_mem_kerStabilizer (q : X.Q) : MulAut.conj q ∈ nrA X ψ := ⟨(continuous_const_mul q).mul_const _, nr_cc q, .inl (character_conj₄ q)⟩
variable (X) in
theorem nr_s : ∃ s : X.D →* MulAut X.Q, (∀ d q, X.A.N.j (s d q) = d * X.A.N.j q * d⁻¹) ∧ (∀ d, Continuous (s d) ∧ ∀ y, s d y ∈ cuspConjugates X ↔ y ∈ cuspConjugates X) ∧ (∀ q, Continuous (s · q)) ∧
    (Continuous fun d => (χ (X.M.π (X.A.N.π d)) : ℤ_[p])) ∧ ∀ d, s d = 1 → χ (X.M.π (X.A.N.π d)) = 1 := by
  choose σ c h using exists_continuous_conj_hom_on_fibre X
  have k : ∀ d, (σ d⁻¹).comp (σ d) = .id _ := fun d => MonoidHom.ext fun q => X.A.N.inj (by simp [h, mul_assoc])
  have t := fun d => nr_to (σ d) (c d) fun i => let ⟨q, e⟩ := X.fix d i; ⟨i, _, q, X.A.N.inj ((h _ _).trans e)⟩
  have cq : ∀ q, Continuous (σ · q) := fun q => (X.A.N.j.continuous_toFun.isClosedEmbedding X.A.N.inj).isInducing.continuous_iff.2
    (Continuous.congr (f := fun d => d * X.A.N.j q * d⁻¹) (by fun_prop) fun d => (h d q).symm)
  obtain ⟨_, pz, -⟩ := padicPowersInProPGroups_holds p
  obtain ⟨l, -, -, l3⟩ := p0_free X.A.N.S pz 1 1 (ofAdd 1)
  have e : ∀ d, (l (σ d (X.A.N.S.c 3 (ofAdd 1)))).toAdd = χ (X.M.π (X.A.N.π d)) := fun d => by
    obtain ⟨q, e⟩ := X.fix d 3
    rw [X.A.N.inj ((h _ _).trans e), map_mul l, map_mul l, map_inv l, mul_inv_cancel_comm]
    exact continuous_hom_padicInt_ext (f := l.toMonoidHom.comp (X.A.N.S.c 3).toMonoidHom) (g := .id _) (l.continuous_toFun.comp (X.A.N.S.c 3).continuous_toFun) continuous_id l3 _
  refine ⟨.mk' (fun d => (σ d).toMulEquiv (σ d⁻¹) (k d) (by simpa using k d⁻¹)) fun a b => MulEquiv.ext fun q => X.A.N.inj ((h _ q).trans (.trans ?_ (h a (σ b q)).symm)), h,
    fun d => ⟨c d, fun y => ⟨fun m => Set.mem_of_eq_of_mem (DFunLike.congr_fun (k d) y).symm (t d⁻¹ _ m), t d y⟩⟩, cq, (continuous_toAdd.comp (l.continuous_toFun.comp (cq _))).congr e,
    fun d o => Units.ext ((e d).symm.trans (congrArg toAdd ((congrArg l (DFunLike.congr_fun o _)).trans l3)))⟩
  rw [h]; group
variable {β m : ℕ} (h : X.IsCharacterOfSlopeAndLevel ψ β m)
include h
theorem character_comp_eq_inv_of_cusps {σ : X.Q →* X.Q} (c : Continuous σ) (k : ∀ i, ψ (σ (X.A.N.S.c i (ofAdd 1))) * ψ (X.A.N.S.c i (ofAdd 1)) = 1) (q : X.Q) : ψ (σ q) = ψ q⁻¹ :=
  (eq_inv_of_mul_eq_one_left (p0_ext X.A.N.S (f := ψ.comp σ * ψ) (g := 1) ((h.1.continuous.comp c).mul h.1.continuous) continuous_const (k 0) (k 1) (k 3) q)).trans (character_inv q).symm
theorem character_opposite_cusps_mul (i : Fin 4) : ψ (X.A.N.S.c (i + 2) (ofAdd 1)) * ψ (X.A.N.S.c i (ofAdd 1)) = 1 := by
  obtain ⟨-, θ, -, h1, h2, -⟩ := h
  have a : ψ (X.A.N.S.c 3 (ofAdd 1)) * ψ (X.A.N.S.c 1 (ofAdd 1)) = 1 := by rw [h2, ← h1, ← character_inv, character_mul_character_inv_eq_one]
  have b := congrArg ψ X.A.N.S.one
  rw [p0_rel, map_mul, map_mul, map_mul, map_one ψ] at b
  have c : ψ (X.A.N.S.c 2 (ofAdd 1)) * ψ (X.A.N.S.c 0 (ofAdd 1)) = 1 := by linear_combination b - ψ (X.A.N.S.c 2 (ofAdd 1)) * ψ (X.A.N.S.c 0 (ofAdd 1)) * a
  fin_cases i
  exacts [c, a, (mul_comm _ _).trans c, (mul_comm _ _).trans a]
theorem character_involution_eq_inv {o : X.Q} (e : ∀ q, X.io (X.io q) = o * q * o⁻¹) : X.io.toMulEquiv ∈ nrA X ψ ∧ ∀ q, ψ (X.io q) = ψ q⁻¹ := by
  have t := nr_to X.io.toMonoidHom X.io.continuous_toFun fun i => let ⟨q, e⟩ := isConj_iff.1 (X.sw i); ⟨_, 1, q, e.symm⟩
  have k := character_comp_eq_inv_of_cusps h (σ := X.io.toMonoidHom) X.io.continuous_toFun fun i => by
    obtain ⟨q, e⟩ := isConj_iff.1 (X.sw i)
    exact (congrArg (ψ · * _) e.symm).trans (by simp only [character_conj₄, character_opposite_cusps_mul h])
  exact ⟨⟨X.io.continuous_toFun, fun y => ⟨fun m => (nr_cc o y).1 (e y ▸ t _ m), t y⟩, .inr k⟩, k⟩
theorem character_comp_eq_or_eq_inv (p2 : p ≠ 2) {d : X.D} (hd : (p : ℤ_[p]) ^ m ∣ χ (X.M.π (X.A.N.π d)) ^ 2 - 1) {σ : X.Q →* X.Q} (c : Continuous σ)
    (e : ∀ q, X.A.N.j (σ q) = d * X.A.N.j q * d⁻¹) : (∀ q, ψ (σ q) = ψ q) ∨ ∀ q, ψ (σ q) = ψ q⁻¹ := by
  have u : IsUnit ((2 : ℕ) : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 p2))
  rw [show ∀ z : ℤ_[p], z ^ 2 - 1 = (z + 1) * (z - 1) from fun z => by ring] at hd
  refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (a := χ (X.M.π (X.A.N.π d)) + (1 : ℤ_[p])) (b := -(χ (X.M.π (X.A.N.π d)) - 1)) (by convert u using 1; ring)).imp
    (fun a => character_conj_eq_of_prime_pow_dvd X h (a.dvd_mul_left.1 hd) c e) fun a => character_comp_eq_inv_of_cusps h c fun i => ?_
  obtain ⟨r, hr⟩ := X.fix d i
  obtain ⟨t, ht⟩ := (IsUnit.neg_iff _ |>.1 a).dvd_mul_right.1 hd
  rw [X.A.N.inj ((e _).trans hr), character_conj₄, ← map_mul, ← map_mul, ← ofAdd_add, ht, ← Nat.cast_pow, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, map_pow, character_pow_prime_pow_eq_one X h]
theorem exists_cusp_pow_mul_ker (q : X.Q) : ∃ (k : ℕ) (y : ψ.ker), q = X.A.N.S.c 3 (ofAdd 1) ^ k * y := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨-, θ, h0, rfl, -⟩ := id h
  obtain ⟨k, -, e⟩ := h0.eq_pow_of_pow_eq_one (character_pow_prime_pow_eq_one X h q)
  exact ⟨k, ⟨(X.A.N.S.c 3 (ofAdd 1) ^ k)⁻¹ * q, by rw [MonoidHom.mem_ker, map_mul, ← e, ← map_pow ψ, mul_comm, character_mul_character_inv_eq_one]⟩, by simp⟩
theorem nr_hs (n : ¬ p ^ m ∣ β) {w : ℕ} (η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ) {δ} (hδ : ActsInCoordinatesAs η (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) δ) :
    ∃ (J : ℂ_[p] ⊗[ℚ_[p]] (Fin w → ℚ_[p]) →ₗ[ℂ_[p]] ψ.ker → ℂ_[p]) (φ : X.KernelEigenHomomorphismSpan ψ ≃ₗ[ℂ_[p]] End.eigenspace (δ.baseChange ℂ_[p]) (ψ (X.A.N.S.c 3 (ofAdd 1)))⁻¹), Function.Injective J ∧
      (∀ k T, ActsInCoordinatesAs η k T → ∀ x (y z : ψ.ker), k y z → J (T.baseChange ℂ_[p] x) z = J x y) ∧ ∀ l, J (φ l) = l := by
  obtain ⟨J, hJ⟩ : ∃ J : ℂ_[p] ⊗[ℚ_[p]] (Fin w → ℚ_[p]) →ₗ[ℂ_[p]] ψ.ker → ℂ_[p], ∀ c v y, J (c ⊗ₜ v) y = (η v).1 y • c :=
    ⟨((Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _ ∘ₗ (CuspKillingMapsOnCovering X ψ).subtype ∘ₗ η.toLinearMap).liftBaseChange _, fun c v y => by
      rw [LinearMap.liftBaseChange_tmul, Pi.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl⟩
  have ji : Function.Injective J := (injective_iff_map_eq_zero _).2 fun x o => by
    obtain ⟨c, rfl⟩ : ∃ c : Fin w → ℂ_[p], x = ∑ i, c i ⊗ₜ Pi.basisFun ℚ_[p] _ i := ⟨_, ((Algebra.TensorProduct.basis ℂ_[p] (Pi.basisFun ℚ_[p] _)).sum_repr x).symm.trans
      (Finset.sum_congr rfl fun i _ => by rw [Algebra.TensorProduct.basis_apply, smul_tmul', smul_eq_mul, mul_one])⟩
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [(forall_dual_apply_eq_zero_iff ℚ_[p] (c i)).1 fun τ => ?_, zero_tmul]
    refine Fintype.linearIndependent_iff.1 (Pi.basisFun ℚ_[p] _).linearIndependent (fun i => τ (c i)) (η.map_eq_zero_iff.1 (Subtype.ext (funext fun y => ?_))) i
    simpa [hJ, mul_comm] using congrArg τ (congrFun o y)
  have ac : ∀ k T, ActsInCoordinatesAs η k T → ∀ x (y z : ψ.ker), k y z → J (T.baseChange ℂ_[p] x) z = J x y := fun k T a x y z o => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul c v => rw [LinearMap.baseChange_tmul, hJ, hJ, a v y z o]
    | add _ _ a b => simp [a, b]
  have c0 : ψ (X.A.N.S.c 3 (ofAdd 1)) ≠ 0 := left_ne_zero_of_mul_eq_one (character_mul_character_inv_eq_one X _)
  have e : (End.eigenspace (δ.baseChange ℂ_[p]) (ψ (X.A.N.S.c 3 (ofAdd 1)))⁻¹).map J = X.KernelEigenHomomorphismSpan ψ := Submodule.ext fun l => ⟨?_, fun m => ?_⟩
  · let f := (Submodule.equivMapOfInjective J ji _).trans (.ofEq _ _ e)
    exact ⟨J, f.symm, ji, ac, fun l => congrArg Subtype.val (f.apply_symm_apply l)⟩
  · rintro ⟨x, o, rfl⟩
    have ad : Continuous (J x) ∧ ∀ y z, J x (y * z) = J x y + J x z := by
      clear o
      induction x using TensorProduct.induction_on with
      | zero => exact ⟨by rw [map_zero]; exact continuous_const, by simp⟩
      | tmul c v => exact ⟨(funext (hJ c v) :) ▸ (ge_h1.1 (η v).2).1.smul continuous_const, fun y z => by simp only [hJ, (ge_h1.1 (η v).2).2.1, add_smul]⟩
      | add _ _ a b => exact ⟨by rw [map_add]; exact a.1.add b.1, fun y z => by simp only [map_add, Pi.add_apply, a.2, b.2]; ring⟩
    refine (p0_mem X).2 ⟨ad.1, ad.2, fun q y => ?_⟩
    obtain ⟨k, u, rfl⟩ := exists_cusp_pow_mul_ker h q
    induction k with
    | zero =>
      have := ad.2 (u * y * u⁻¹) u
      rw [inv_mul_cancel_right, ad.2, add_comm, add_left_inj] at this
      rw [pow_zero, one_mul, u.2, one_mul, this]; rfl
    | succ k ih =>
      have := ac _ _ hδ x (MulAut.conjNormal (X.A.N.S.c 3 (ofAdd 1) ^ k * u) y) (MulAut.conjNormal (X.A.N.S.c 3 (ofAdd 1)) _) rfl
      rw [End.mem_eigenspace_iff.1 o, map_smul, Pi.smul_apply, inv_smul_eq_iff₀ c0] at this
      rw [pow_succ', mul_assoc, map_mul, MulAut.mul_apply, this, ih, map_mul ψ (X.A.N.S.c 3 _), mul_assoc, smul_eq_mul]
  obtain ⟨l1, l2, l3⟩ := (p0_mem X).1 m
  have ne : ∀ i, ψ (X.A.N.S.c i (ofAdd 1)) ≠ 1 := fun i => by
    obtain ⟨-, θ, h0, h1, -, h3⟩ := id h
    have a : ψ (X.A.N.S.c 0 (ofAdd 1)) ≠ 1 := fun e => n (h0.dvd_of_pow_eq_one _ (h3.symm.trans e))
    have b : ψ (X.A.N.S.c 3 (ofAdd 1)) ≠ 1 := fun e => a (by rw [h3, ← h1, e, one_pow])
    fin_cases i
    exacts [a, fun e => b (by simpa [show ψ (X.A.N.S.c 1 (ofAdd 1)) = 1 from e] using character_opposite_cusps_mul h 1), fun e => a (by simpa [show ψ (X.A.N.S.c 2 (ofAdd 1)) = 1 from e] using character_opposite_cusps_mul h 2), b]
  obtain ⟨c, c1, c2, c3⟩ : ∃ c : X.Q → ℂ_[p], Continuous c ∧ (∀ u v, c (u * v) = c u + ψ u * c v) ∧ ∀ y : ψ.ker, c y = l y := by
    obtain ⟨a, b, -, d⟩ := p0_up X (Submodule.smul_mem _ (ψ (X.A.N.S.c 3 (ofAdd 1)) - 1)⁻¹ m) (X.A.N.S.c 3 (ofAdd 1))
    exact ⟨_, a, b, fun y => (d y).trans (mul_inv_cancel_left₀ (sub_ne_zero.2 (ne 3)) _)⟩
  let V := Submodule.span ℚ_[p] (Set.image2 (· * ·) (Set.range ψ) (Set.range fun i => c (X.A.N.S.c i (ofAdd 1))))
  have : FiniteDimensional ℚ_[p] V := FiniteDimensional.span_of_finite _ (h.1.range_finite.image2 _ (Set.finite_range _))
  have g : ∀ i r, ψ r * c (X.A.N.S.c i (ofAdd 1)) ∈ V := fun i r => Submodule.subset_span ⟨_, ⟨r, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
  have hV : ∀ y, l y ∈ V := fun y => by
    have := p0_dn X.A.N.S ⟨⟨⟨{q | ∀ r, ψ r * c q ∈ V}, fun {a b} u v r => by rw [c2, mul_add, ← mul_assoc, ← map_mul]; exact add_mem (u r) (v _)⟩, fun r => by rw [twistedCocycle_one c2, mul_zero]; exact zero_mem _⟩,
      fun {a} u r => by rw [twistedCocycle_inv c2, mul_neg, ← mul_assoc, ← map_mul]; exact neg_mem (u _)⟩
      (show IsClosed {q | ∀ r, ψ r * c q ∈ V} from Set.ofPred_forall _ ▸ isClosed_iInter fun r => V.closed_of_finiteDimensional.preimage (c1.const_mul _)) (g 0) (g 1) (g 3) y 1
    rwa [map_one, one_mul, c3] at this
  let b := finBasis ℚ_[p] V
  let u : _ → CuspKillingMapsOnCovering X ψ := fun i => ⟨fun y => b.coord i ⟨l y, hV y⟩, ge_h1.2 ⟨(b.coord i).continuous_of_finiteDimensional.comp (l1.subtype_mk _),
    fun y z => (congrArg (b.coord i) (Subtype.ext (l2 y z))).trans (map_add (b.coord i) ⟨_, hV y⟩ ⟨_, hV z⟩), fun y ⟨j, s, q, e⟩ => (congrArg (b.coord i) (Subtype.ext (by
      have := l3 (q * X.A.N.S.c j (ofAdd 1) * q⁻¹) y
      rw [character_conj₄, show MulAut.conjNormal _ y = y from Subtype.ext (by
        rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul, e]; exact (((Commute.all _ _).map (X.A.N.S.c j)).conj q).eq)] at this
      exact eq_zero_of_mul_eq_self_left (ne j) this.symm))).trans (map_zero (b.coord i))⟩⟩
  have a : J (∑ i, (b i).1 ⊗ₜ η.symm (u i)) = l := funext fun y => by
    have := congrArg V.subtype (b.sum_repr ⟨_, hV y⟩)
    rw [map_sum] at this
    simpa [hJ, u] using this
  refine ⟨_, End.mem_eigenspace_iff.2 (ji (funext ((MulAut.conjNormal (X.A.N.S.c 3 (ofAdd 1))).surjective.forall.2 fun y => ?_))), a⟩
  rw [ac _ _ hδ _ y _ rfl, map_smul, a, Pi.smul_apply, l3, smul_eq_mul, inv_mul_cancel_left₀ c0]
theorem nr_rk (p0 : ∀ ψ, X.IsCharacterOfSlopeAndLevel ψ β m → finrank ℂ_[p] (X.KernelEigenHomomorphismSpan ψ) = 2) (n : ¬ p ^ m ∣ β) {w : ℕ} (η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] CuspKillingMapsOnCovering X ψ) {δ}
    (hδ : ActsInCoordinatesAs η (fun y z => z = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹) δ) (ζ : ℂ_[p]) (z : IsPrimitiveRoot ζ (p ^ m)) : finrank ℂ_[p] (End.eigenspace (δ.baseChange ℂ_[p]) ζ) = 2 := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨lc, θ, h0, h1, h2, h3⟩ := id h
  obtain ⟨a, -, c, e⟩ := h0.isPrimitiveRoot_iff.1 z.inv
  let ψ' := (powMonoidHom a).comp ψ
  have t : ψ' (X.A.N.S.c 3 (ofAdd 1)) = ζ⁻¹ := (congrArg (· ^ a) h1).trans e
  have h' : X.IsCharacterOfSlopeAndLevel ψ' β m := ⟨lc.comp (· ^ a), _, z.inv, t, (congrArg (· ^ a) h2).trans (e ▸ inv_pow θ a), (congrArg (· ^ a) h3).trans (e ▸ pow_right_comm θ β a)⟩
  have : ∀ K : Subgroup X.Q, ψ'.ker = K → ∀ η : (Fin w → ℚ_[p]) ≃ₗ[ℚ_[p]] AbsoluteGenusZero.H1 p {y : K | ∃ i s q, y.1 = q * X.A.N.S.c i s * q⁻¹},
      (∀ v (y z : K), z.1 = X.A.N.S.c 3 (ofAdd 1) * y * (X.A.N.S.c 3 (ofAdd 1))⁻¹ → (η (δ v)).1 z = (η v).1 y) → finrank ℂ_[p] (End.eigenspace (δ.baseChange ℂ_[p]) ζ) = 2 := by
    rintro _ rfl η o
    obtain ⟨-, φ, -⟩ := nr_hs h' n η o
    rw [t, inv_inv] at φ
    exact φ.finrank_eq.symm.trans (p0 _ h')
  exact this _ (Subgroup.ext fun q => ⟨fun o => (pow_eq_one_iff_of_coprime c).1 ⟨o, character_pow_prime_pow_eq_one X h q⟩, fun o => (congrArg (· ^ a) o).trans (one_pow a)⟩) η hδ
end ProPGrothendieck.FourPuncturedLine.K
