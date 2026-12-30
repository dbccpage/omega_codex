import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

abbrev MatrixPairPolynomialRing (E : Cf l) (a : ℕ) : Type := MvPolynomial (Bool × Fin a × Fin a) (OE E)
noncomputable def vB (E : Cf l) (a : ℕ) : Matrix (Fin a) (Fin a) (MatrixPairPolynomialRing E a) :=
  of fun i j => MvPolynomial.X (false, i, j)
noncomputable def genericMatrixSecond (E : Cf l) (a : ℕ) : Matrix (Fin a) (Fin a) (MatrixPairPolynomialRing E a) :=
  of fun i j => MvPolynomial.X (true, i, j)
noncomputable def tameRelationMatrix (q : ℕ) (z : OE E) (a : ℕ) : Matrix (Fin a) (Fin a) (MatrixPairPolynomialRing E a) :=
  (scalar (Fin a) (MvPolynomial.C z) + vB E a) * (1 + genericMatrixSecond E a) -
    (1 + genericMatrixSecond E a) ^ q * (scalar (Fin a) (MvPolynomial.C z) + vB E a)
noncomputable def rel (q : ℕ) (z : OE E) (a : ℕ) : Ideal (MatrixPairPolynomialRing E a) :=
  Ideal.span (Set.range fun ij : Fin a × Fin a => tameRelationMatrix q z a ij.1 ij.2)
abbrev TameRelationRing (q : ℕ) (z : OE E) (a : ℕ) : Type := MatrixPairPolynomialRing E a ⧸ rel q z a
noncomputable instance (q : ℕ) (z : OE E) (a : ℕ) : CommRing (TameRelationRing q z a) := Ideal.Quotient.commRing _
noncomputable instance (q : ℕ) (z : OE E) (a : ℕ) : Algebra (OE E) (TameRelationRing q z a) := Ideal.Quotient.algebra _
noncomputable def aΦ (q : ℕ) (z : OE E) (a : ℕ) : Matrix (Fin a) (Fin a) (TameRelationRing q z a) :=
  (scalar (Fin a) (MvPolynomial.C z) + vB E a).map (Ideal.Quotient.mk _)
noncomputable def aσ (q : ℕ) (z : OE E) (a : ℕ) : Matrix (Fin a) (Fin a) (TameRelationRing q z a) := (1 + genericMatrixSecond E a).map (Ideal.Quotient.mk _)
noncomputable def val {a : ℕ} (z : OE E) {T : Type} [CommRing T] [Algebra (OE E) T] (Φ' σ' : Matrix (Fin a) (Fin a) T) :
    Bool × Fin a × Fin a → T
  | (false, i, j) => (Φ' - scalar (Fin a) (algebraMap _ T z)) i j
  | (true, i, j) => (σ' - 1) i j
variable {q a : ℕ} {z : OE E}
section
variable {T : Type} [CommRing T] [Algebra (OE E) T]
theorem mkC (c : OE E) :
    Ideal.Quotient.mk (rel q z a) (MvPolynomial.C c) = algebraMap (OE E) (TameRelationRing q z a) c := rfl
theorem map_mats (g : MatrixPairPolynomialRing E a →ₐ[OE E] T) :
    (scalar (Fin a) (MvPolynomial.C z) + vB E a).map g = scalar (Fin a) (algebraMap _ T z) + (vB E a).map g ∧
    (1 + genericMatrixSecond E a).map g = 1 + (genericMatrixSecond E a).map g := by
  constructor <;> ext i j <;> simp [Matrix.add_apply, one_apply, scalar_apply, diagonal_apply,
    apply_ite g, MvPolynomial.algebraMap_eq]
theorem aeval_mats (Φ' σ' : Matrix (Fin a) (Fin a) T) :
    (scalar (Fin a) (MvPolynomial.C z) + vB E a).map (MvPolynomial.aeval (val z Φ' σ')) = Φ' ∧
    (1 + genericMatrixSecond E a).map (MvPolynomial.aeval (val z Φ' σ')) = σ' := by
  obtain ⟨h1, h2⟩ := map_mats (T := T) (z := z) (MvPolynomial.aeval (val z Φ' σ'))
  rw [h1, h2]
  constructor <;> ext i j <;> simp [vB, genericMatrixSecond, val]
theorem A_lift (Φ' σ' : Matrix (Fin a) (Fin a) T) (h : Φ' * σ' = σ' ^ q * Φ') :
    ∃ f : TameRelationRing q z a →ₐ[OE E] T, (aΦ q z a).map f = Φ' ∧ (aσ q z a).map f = σ' := by
  obtain ⟨h1, h2⟩ := aeval_mats (z := z) Φ' σ'
  have hr : rel q z a ≤ RingHom.ker (MvPolynomial.aeval (val z Φ' σ')) :=
    Ideal.span_le.2 <| Set.range_subset_iff.2 fun ij => by
      have key : (MvPolynomial.aeval (R := OE E) (val z Φ' σ')).toRingHom.mapMatrix (tameRelationMatrix q z a) = 0 := by
        rw [tameRelationMatrix, map_sub, map_mul, map_mul, map_pow]
        simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, h2, h, sub_self]
      have := congrFun (congrFun key ij.1) ij.2
      simpa using this
  refine ⟨Ideal.Quotient.liftₐ _ _ hr, ?_, ?_⟩
  · rw [aΦ, Matrix.map_map]; exact h1
  · rw [aσ, Matrix.map_map]; exact h2
theorem A_ext {f f' : TameRelationRing q z a →ₐ[OE E] T} (h1 : (aΦ q z a).map f = (aΦ q z a).map f')
    (h2 : (aσ q z a).map f = (aσ q z a).map f') : f = f' := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun v => ?_)
  obtain ⟨b, i, j⟩ := v
  cases b
  · have := congrArg (fun M => M i j) h1
    simpa [aΦ, Matrix.add_apply, scalar_apply, diagonal_apply, vB, apply_ite, mkC] using this
  · have := congrArg (fun M => M i j) h2
    simpa [aσ, Matrix.add_apply, one_apply, genericMatrixSecond, apply_ite] using this
end
theorem A_rel : aΦ q z a * aσ q z a = aσ q z a ^ q * aΦ q z a := by
  rw [← sub_eq_zero]
  ext i j
  have : tameRelationMatrix q z a i j ∈ rel q z a := Ideal.subset_span ⟨(i, j), rfl⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem] at this
  have e : (Ideal.Quotient.mk (rel q z a)).mapMatrix (tameRelationMatrix q z a) =
      aΦ q z a * aσ q z a - aσ q z a ^ q * aΦ q z a := by
    rw [tameRelationMatrix, map_sub, map_mul, map_mul, map_pow]; rfl
  rw [← e]; exact this
theorem triv_rel : scalar (Fin a) z * (1 : Matrix (Fin a) (Fin a) (OE E)) = 1 ^ q * scalar (Fin a) z := by
  rw [one_pow, one_mul, mul_one]
noncomputable def triv : TameRelationRing q z a →ₐ[OE E] OE E :=
  (A_lift (T := OE E) (q := q) (z := z) (a := a) (scalar (Fin a) z) 1 triv_rel).choose
theorem triv_spec : (aΦ q z a).map triv = scalar (Fin a) z ∧ (aσ q z a).map triv = 1 :=
  (A_lift (T := OE E) (q := q) (z := z) (a := a) (scalar (Fin a) z) 1 triv_rel).choose_spec
noncomputable def xv (v : Bool × Fin a × Fin a) : TameRelationRing q z a := Ideal.Quotient.mk _ (MvPolynomial.X v)
theorem triv_matrixVariable (v : Bool × Fin a × Fin a) : triv (xv (q := q) (z := z) v) = 0 := by
  obtain ⟨h1, h2⟩ := triv_spec (q := q) (z := z) (a := a)
  obtain ⟨b, i, j⟩ := v
  cases b
  · have := congrArg (fun M => M i j) h1
    by_cases e : i = j <;> simpa [aΦ, Matrix.add_apply, scalar_apply, diagonal_apply, vB, apply_ite, xv, mkC, e]
      using this
  · have := congrArg (fun M => M i j) h2
    by_cases e : i = j <;> simpa [aσ, Matrix.add_apply, one_apply, genericMatrixSecond, apply_ite, xv, e] using this
noncomputable def VariablesIdeal₃ (q : ℕ) (z : OE E) (a : ℕ) : Ideal (TameRelationRing q z a) := Ideal.span (Set.range xv)
theorem dec (r : TameRelationRing q z a) : r - algebraMap _ _ (triv r) ∈ VariablesIdeal₃ q z a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    have : Ideal.Quotient.mk (rel q z a) (MvPolynomial.C c) = algebraMap (OE E) (TameRelationRing q z a) c := rfl
    rw [this, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    exact zero_mem _
  | add p p' h h' => simpa [add_sub_add_comm] using add_mem h h'
  | mul_X p v h =>
    have : triv (Ideal.Quotient.mk (rel q z a) (MvPolynomial.X v)) = 0 := triv_matrixVariable v
    rw [map_mul, map_mul, this, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨v, rfl⟩)
noncomputable def mA (q : ℕ) (z : OE E) (a : ℕ) : Ideal (TameRelationRing q z a) := (maximalIdeal (OE E)).comap triv
theorem Vx_le_mA : VariablesIdeal₃ q z a ≤ mA q z a := Ideal.span_le.2 <| Set.range_subset_iff.2 fun v => by
  simp [mA, triv_matrixVariable]
theorem algebraMap_mem_maximal_of_norm_lt_one {o : OE E} (h : ‖(o : Ql l)‖ < 1) : algebraMap _ (TameRelationRing q z a) o ∈ mA q z a := by
  simpa [mA] using mem_lam.2 h
theorem mA_ne_top : mA q z a ≠ ⊤ := fun e => by
  have := (e ▸ Submodule.mem_top : (1 : TameRelationRing q z a) ∈ mA q z a)
  simp [mA] at this
theorem exists_sub_algebraMap_mem_Vx_of_mem_mA {r : TameRelationRing q z a} (h : r ∈ mA q z a) : ∃ o : OE E, ‖(o : Ql l)‖ < 1 ∧
    r - algebraMap _ _ o ∈ VariablesIdeal₃ q z a := ⟨_, mem_lam.1 h, dec r⟩
theorem exists_sub_algebraMap_mem_quotient {n : ℕ} (r : TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) : ∃ o : OE E,
    r - algebraMap _ _ o ∈ (mA q z a).map (Ideal.Quotient.mk (mA q z a ^ (n + 1))) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine ⟨triv r, ?_⟩
  have : algebraMap (OE E) (TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) (triv r) =
    Ideal.Quotient.mk _ (algebraMap _ _ (triv r)) := rfl
  rw [this, ← map_sub]
  exact Ideal.mem_map_of_mem _ (Vx_le_mA (dec r))
noncomputable def qA (fd : FiniteDimensional ℚ_[l] E) (q : ℕ) (z : OE E) (a n : ℕ) : CompleteNoetherianLocalAlgebra E :=
  have := noethO fd
  have : Nontrivial (TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.2
    (ne_top_of_le_ne_top mA_ne_top (Ideal.pow_le_self n.succ_ne_zero))
  artinianCompleteLocal (B := TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) (map_mk_pow (mA q z a) (n + 1))
    (fun o h => Ideal.mem_map_of_mem (Ideal.Quotient.mk _) (algebraMap_mem_maximal_of_norm_lt_one h))
    (fun r => exists_sub_algebraMap_mem_quotient r)
theorem qA_R_eq_quotient_mA_pow (fd : FiniteDimensional ℚ_[l] E) (n) : (qA fd q z a n).R = (TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) := rfl
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E} {R : CompleteNoetherianLocalAlgebra E}
  {Φ σ : Matrix (Fin a) (Fin a) R.R}

noncomputable def phi (hU : IsUniversalTameLiftingPair q z R Φ σ) : TameRelationRing q z a →ₐ[OE E] R.R := (A_lift Φ σ hU.1.rel).choose
theorem phi_spec (hU : IsUniversalTameLiftingPair q z R Φ σ) : (aΦ q z a).map (phi hU) = Φ ∧ (aσ q z a).map (phi hU) = σ :=
  (A_lift Φ σ hU.1.rel).choose_spec
theorem toLiftingRing_variable_mem_maximalIdeal (hU : IsUniversalTameLiftingPair q z R Φ σ) (v) : phi hU (xv v) ∈ maximalIdeal R.R := by
  obtain ⟨h1, h2⟩ := phi_spec hU
  obtain ⟨b, i, j⟩ := v
  cases b
  · have e : xv (q := q) (z := z) (false, i, j) = aΦ q z a i j - (scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a) z)) i j := by
      by_cases hij : i = j <;> simp [xv, aΦ, vB, Matrix.add_apply, mkC, scalar_apply, diagonal_apply, hij]
    rw [e, map_sub, ← Matrix.map_apply (f := phi hU), h1]
    simpa [scalar_apply, diagonal_apply, apply_ite] using hU.1.hΦ i j
  · have e : xv (q := q) (z := z) (true, i, j) = aσ q z a i j - (1 : Matrix (Fin a) (Fin a) (TameRelationRing q z a)) i j := by
      by_cases hij : i = j <;> simp [xv, aσ, genericMatrixSecond, Matrix.add_apply, one_apply, hij]
    rw [e, map_sub, ← Matrix.map_apply (f := phi hU), h2]
    simpa [one_apply, apply_ite] using hU.1.hσ i j
theorem toLiftingRing_mem_maximalIdeal (hU : IsUniversalTameLiftingPair q z R Φ σ) {p} (hp : p ∈ mA q z a) : phi hU p ∈ maximalIdeal R.R := by
  obtain ⟨o, ho, h⟩ := exists_sub_algebraMap_mem_Vx_of_mem_mA hp
  have h1 : phi hU (p - algebraMap _ _ o) ∈ maximalIdeal R.R := by
    refine (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 (Set.range_subset_iff.2 fun v => toLiftingRing_variable_mem_maximalIdeal hU v)))
      (Ideal.mem_map_of_mem (phi hU) h)
  rw [map_sub, AlgHom.commutes] at h1
  simpa using add_mem h1 (R.lam o ho)
theorem upNil (hU : IsUniversalTameLiftingPair q z R Φ σ) {B : Type} [CommRing B] [Algebra (OE E) B] [IsNoetherianRing B]
    [Nontrivial B] {𝔟 : Ideal B} {N : ℕ} (hN : 𝔟 ^ N = ⊥)
    (lam : ∀ o : OE E, ‖(o : Ql l)‖ < 1 → algebraMap _ B o ∈ 𝔟)
    (res : ∀ r : B, ∃ o : OE E, r - algebraMap _ B o ∈ 𝔟) (Φ' σ' : Matrix (Fin a) (Fin a) B)
    (h1 : ∀ i j, Φ' i j - scalar (Fin a) (algebraMap (OE E) B z) i j ∈ 𝔟) (h2 : ∀ i j, (σ' - 1) i j ∈ 𝔟)
    (h3 : Φ' * σ' = σ' ^ q * Φ') : ∃! f : R.R →ₐ[OE E] B, Φ.map f = Φ' ∧ σ.map f = σ' :=
  hU.2 (artinianCompleteLocal hN lam res) Φ' σ' ⟨fun i j => by rw [artinianCompleteLocal_max]; exact h1 i j,
    fun i j => by rw [artinianCompleteLocal_max]; exact h2 i j, h3⟩
theorem nontrivial_quotient_pow (n : ℕ) : Nontrivial (TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.2
  (ne_top_of_le_ne_top mA_ne_top (Ideal.pow_le_self n.succ_ne_zero))
theorem exists_algHom_quotient_pow (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    ∃! f : R.R →ₐ[OE E] TameRelationRing q z a ⧸ mA q z a ^ (n + 1), Φ.map f = (aΦ q z a).map (Ideal.Quotient.mk _) ∧
      σ.map f = (aσ q z a).map (Ideal.Quotient.mk _) := by
  have := noethO fd
  have := nontrivial_quotient_pow (q := q) (z := z) (a := a) n
  refine upNil hU (map_mk_pow (mA q z a) (n + 1))
    (fun o h => Ideal.mem_map_of_mem (Ideal.Quotient.mk _) (algebraMap_mem_maximal_of_norm_lt_one h)) exists_sub_algebraMap_mem_quotient _ _ (fun i j => ?_)
    (fun i j => ?_) ?_
  · have e : ((aΦ q z a).map (Ideal.Quotient.mk (mA q z a ^ (n + 1)))) i j -
        scalar (Fin a) (algebraMap (OE E) (TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) z) i j =
        Ideal.Quotient.mk _ (xv (false, i, j)) := by
      by_cases hij : i = j <;>
        simp [xv, aΦ, vB, Matrix.add_apply, mkC, scalar_apply, diagonal_apply, hij] <;> rfl
    rw [e]; exact Ideal.mem_map_of_mem _ (Vx_le_mA (Ideal.subset_span ⟨_, rfl⟩))
  · have e : ((aσ q z a).map (Ideal.Quotient.mk (mA q z a ^ (n + 1))) - 1) i j =
        Ideal.Quotient.mk _ (xv (true, i, j)) := by
      by_cases hij : i = j <;> simp [xv, aσ, genericMatrixSecond, Matrix.add_apply, one_apply, hij]
    rw [e]; exact Ideal.mem_map_of_mem _ (Vx_le_mA (Ideal.subset_span ⟨_, rfl⟩))
  · have := congrArg (Ideal.Quotient.mk (mA q z a ^ (n + 1))).mapMatrix (A_rel (q := q) (z := z) (a := a))
    simpa only [map_mul, map_pow, RingHom.mapMatrix_apply] using this
noncomputable def fq (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    R.R →ₐ[OE E] TameRelationRing q z a ⧸ mA q z a ^ (n + 1) := (exists_algHom_quotient_pow hU fd n).exists.choose
theorem map_fq_eq_map_mk (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    Φ.map (fq hU fd n) = (aΦ q z a).map (Ideal.Quotient.mk _) ∧
    σ.map (fq hU fd n) = (aσ q z a).map (Ideal.Quotient.mk _) := (exists_algHom_quotient_pow hU fd n).exists.choose_spec
theorem eq_fq_of_map_eq (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ)
    (g : R.R →ₐ[OE E] TameRelationRing q z a ⧸ mA q z a ^ (n + 1)) (h1 : Φ.map g = (aΦ q z a).map (Ideal.Quotient.mk _))
    (h2 : σ.map g = (aσ q z a).map (Ideal.Quotient.mk _)) : g = fq hU fd n :=
  (exists_algHom_quotient_pow hU fd n).unique ⟨h1, h2⟩ (map_fq_eq_map_mk hU fd n)
theorem fq_comp_phi_eq_mk (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) :
    (fq hU fd n).comp (phi hU) = Ideal.Quotient.mkₐ (OE E) (mA q z a ^ (n + 1)) := by
  obtain ⟨h1, h2⟩ := phi_spec hU
  obtain ⟨h3, h4⟩ := map_fq_eq_map_mk hU fd n
  refine A_ext ?_ ?_
  · rw [AlgHom.coe_comp, ← Matrix.map_map, h1, h3]; rfl
  · rw [AlgHom.coe_comp, ← Matrix.map_map, h2, h4]; rfl
theorem fq_mem_map_mA_of_mem_maximalIdeal (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) {x : R.R}
    (hx : x ∈ maximalIdeal R.R) : fq hU fd n x ∈ (mA q z a).map (Ideal.Quotient.mk _) := by
  have := noethO fd
  have := nontrivial_quotient_pow (q := q) (z := z) (a := a) n
  have h := map_max (A := artinianCompleteLocal (map_mk_pow (mA q z a) (n + 1))
    (fun o h => Ideal.mem_map_of_mem (Ideal.Quotient.mk _) (algebraMap_mem_maximal_of_norm_lt_one h)) exists_sub_algebraMap_mem_quotient) (fq hU fd n) hx
  rwa [artinianCompleteLocal_max] at h
theorem fq_eq_zero_of_mem_maximalIdeal_pow (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) (n : ℕ) {x : R.R}
    (hx : x ∈ maximalIdeal R.R ^ (n + 1)) : fq hU fd n x = 0 := by
  have h1 : (maximalIdeal R.R).map (fq hU fd n) ≤ (mA q z a).map (Ideal.Quotient.mk _) :=
    Ideal.map_le_iff_le_comap.2 fun _ hr => fq_mem_map_mA_of_mem_maximalIdeal hU fd n hr
  have h2 := Ideal.mem_map_of_mem (fq hU fd n) hx
  rw [Ideal.map_pow] at h2
  have h3 := Ideal.pow_right_mono h1 (n + 1) h2
  rwa [map_mk_pow, Ideal.mem_bot] at h3
theorem factor_comp_fq (hU : IsUniversalTameLiftingPair q z R Φ σ) (fd : FiniteDimensional ℚ_[l] E) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right (I := mA q z a) (Nat.succ_le_succ h))).comp
      (fq hU fd n) = fq hU fd m := by
  obtain ⟨h1, h2⟩ := map_fq_eq_map_mk hU fd n
  refine eq_fq_of_map_eq hU fd m _ ?_ ?_
  · rw [AlgHom.coe_comp, ← Matrix.map_map, h1, Matrix.map_map]; rfl
  · rw [AlgHom.coe_comp, ← Matrix.map_map, h2, Matrix.map_map]; rfl
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem rel_zero {a q : ℕ} {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) (c : T)
    (B N : Matrix (Fin a) (Fin a) S) (hB : B.map f = scalar (Fin a) c) (hN : N.map f = 1) (i j) :
    f ((B * N - N ^ q * B) i j) = 0 := by
  have : f.mapMatrix (B * N - N ^ q * B) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow]
    simp only [RingHom.mapMatrix_apply, hB, hN, one_pow, one_mul, mul_one, sub_self]
  exact congrFun (congrFun this i) j

theorem univEx : UnivEx := by
  intro l _ E a q z fd
  obtain ⟨S, x, hx, h⟩ := ps_UP fd (Bool × Fin a × Fin a)
  let BS : Matrix (Fin a) (Fin a) S.R := scalar (Fin a) (algebraMap _ S.R z) + of fun i j => x (false, i, j)
  let NS : Matrix (Fin a) (Fin a) S.R := 1 + of fun i j => x (true, i, j)
  let J : Ideal S.R := Ideal.span (Set.range fun ij : Fin a × Fin a => (BS * NS - NS ^ q * BS) ij.1 ij.2)
  have hres : ∀ v, residue S.R (x v) = 0 := fun v => (residue_eq_zero_iff _).2 (hx v)
  have hJ : J ≤ maximalIdeal S.R := Ideal.span_le.2 <| Set.range_subset_iff.2 fun ij =>
    (residue_eq_zero_iff _).1 (rel_zero (residue S.R) (residue S.R (algebraMap _ S.R z)) BS NS
      (by ext i j; simp [BS, Matrix.add_apply, scalar_apply, diagonal_apply, hres, apply_ite (residue S.R)])
      (by ext i j; simp [NS, Matrix.add_apply, one_apply, hres, apply_ite (residue S.R)]) ij.1 ij.2)
  let R := quotientCompleteLocal S J hJ
  let p : S.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) J
  have hp : Function.Surjective p := Ideal.Quotient.mk_surjective
  have hpJ : ∀ r ∈ J, p r = 0 := fun r hr => Ideal.Quotient.eq_zero_iff_mem.2 hr
  have hrel : ∀ {T : Type} [CommRing T] (f : S.R →+* T), (∀ r ∈ J, f r = 0) →
      BS.map f * NS.map f = NS.map f ^ q * BS.map f := by
    intro T _ f hf
    have : f.mapMatrix (BS * NS - NS ^ q * BS) = 0 := by
      ext i j
      exact hf _ (Ideal.subset_span ⟨(i, j), rfl⟩)
    rw [map_sub, map_mul, map_mul, map_pow, sub_eq_zero] at this
    exact this
  have hB : ∀ {T : Type} [CommRing T] [Algebra (OE E) T] (f : S.R →ₐ[OE E] T) (i j),
      (BS.map f - scalar (Fin a) (algebraMap _ T z)) i j = f (x (false, i, j)) := by
    intro T _ _ f i j
    simp [BS, Matrix.add_apply, Matrix.sub_apply, scalar_apply, diagonal_apply, apply_ite f]
  have hN : ∀ {T : Type} [CommRing T] [Algebra (OE E) T] (f : S.R →ₐ[OE E] T) (i j),
      (NS.map f - 1) i j = f (x (true, i, j)) := by
    intro T _ _ f i j
    simp [NS, Matrix.add_apply, Matrix.sub_apply, one_apply, apply_ite f]
  refine ⟨R, BS.map p, NS.map p, ⟨fun i j => ?_, fun i j => ?_, hrel p.toRingHom hpJ⟩, ?_⟩
  · have := hB (T := R.R) p i j
    rw [Matrix.sub_apply] at this
    rw [this]; exact map_max (R := S) (A := R) p (hx _)
  · have := hN (T := R.R) p i j
    rw [this]; exact map_max (R := S) (A := R) p (hx _)
  intro A Φ' σ' hA
  obtain ⟨f, hf⟩ := (h A).2 (val z Φ' σ') (by
    rintro ⟨b, i, j⟩
    cases b
    · exact hA.hΦ i j
    · exact hA.hσ i j)
  have e1 : BS.map f = Φ' := by
    ext i j
    have := hB (T := A.R) f i j
    rw [hf] at this
    simpa [val, Matrix.sub_apply] using this
  have e2 : NS.map f = σ' := by
    ext i j
    have := hN (T := A.R) f i j
    rw [hf] at this
    simpa [val, Matrix.sub_apply] using this
  have hker : ∀ r ∈ J, f r = 0 := by
    intro r hr
    have : J ≤ RingHom.ker f.toRingHom := Ideal.span_le.2 <| Set.range_subset_iff.2 fun ij => by
      have : f.toRingHom.mapMatrix (BS * NS - NS ^ q * BS) = 0 := by
        rw [map_sub, map_mul, map_mul, map_pow]
        simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, e1, e2, hA.rel, sub_self]
      exact congrFun (congrFun this ij.1) ij.2
    exact this hr
  let f' : R.R →ₐ[OE E] A.R := Ideal.Quotient.liftₐ J f hker
  have hf' : ∀ r, f' (p r) = f r := fun r => rfl
  refine ⟨f', ⟨?_, ?_⟩, ?_⟩
  · rw [← e1]; ext i j; exact hf' _
  · rw [← e2]; ext i j; exact hf' _
  · rintro f2 ⟨h1, h2⟩
    have : f2.comp p = f := (h A).1 _ _ fun v => by
      obtain ⟨b, i, j⟩ := v
      rw [hf]
      cases b
      · have t1 := hB (T := R.R) p i j
        have t2 := congrArg f2 t1
        change f2 (p (x (false, i, j))) = _
        rw [← t2]
        rw [Matrix.sub_apply, map_sub]
        have e : f2 (BS.map p i j) = Φ' i j := congrFun (congrFun h1 i) j
        rw [e]
        simp [val, Matrix.sub_apply, scalar_apply, diagonal_apply, apply_ite f2]
      · have t1 := hN (T := R.R) p i j
        have t2 := congrArg f2 t1
        change f2 (p (x (true, i, j))) = _
        rw [← t2]
        rw [Matrix.sub_apply, map_sub]
        have e : f2 (NS.map p i j) = σ' i j := congrFun (congrFun h2 i) j
        rw [e]
        simp [val, Matrix.sub_apply, one_apply, apply_ite f2]
    refine AlgHom.ext fun r => ?_
    obtain ⟨r, rfl⟩ := hp r
    exact (AlgHom.congr_fun this r).trans (hf' r).symm
end TameTaylorWilesSystems.TameRingJordanTypes
end
