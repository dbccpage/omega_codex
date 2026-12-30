import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChangeLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.DegreeNormPower
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionFiniteResidueField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.LinearAlgebra.Endomorphisms.ResidueRangeIndexDeterminant
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryShimuraModels.IsogenyPointLifting
open AbS Cl
variable {R : Type} [CommRing R] {g g' g'' : ℕ} {X : AbS R g} {Y : AbS R g'}

theorem lift (φ : Hom X Y) (hφ : IsIsog φ) {T : Type} [CommRing T] [Algebra R T] (y : Y.P T) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (h : T →ₐ[R] B) (x : X.P B),
      Function.Injective (P.map Y h) ∧ Hom.app φ _ x = P.map Y h y := by
  obtain ⟨h1, h2, h3⟩ := hφ
  let p1 : pullback y.1 (Hom.m φ) ⟶ Sp T := pullback.fst _ _
  let p2 : pullback y.1 (Hom.m φ) ⟶ X.A := pullback.snd _ _
  haveI : IsFinite p1 := MorphismProperty.pullback_fst _ _ h1
  haveI : Flat p1 := MorphismProperty.pullback_fst _ _ h2
  haveI : Surjective p1 := MorphismProperty.pullback_fst _ _ h3
  haveI : IsAffine (pullback y.1 (Hom.m φ)) := isAffine_of_isAffineHom p1
  let Q := pullback y.1 (Hom.m φ)
  let B : Type := Γ(Q, ⊤)
  let e : Sp B ⟶ Sp T := Q.isoSpec.inv ≫ p1
  let h : T →+* B := (Spec.preimage e).hom
  have he : spm h = e := Spec.map_preimage e
  letI : Algebra R B := (h.comp (algebraMap R T)).toAlgebra
  let hA : T →ₐ[R] B := { h with commutes' := fun _ => rfl }
  have hs : spm hA.toRingHom = e := he
  haveI : Epi p1 := Flat.epi_of_flat_of_surjective p1
  haveI : Epi e := epi_comp _ _
  have cond : p1 ≫ y.1 = p2 ≫ Hom.m φ := pullback.condition
  have hover : (Q.isoSpec.inv ≫ p2) ≫ X.f = spm (algebraMap R B) := by
    have e1 : spm (algebraMap R B) = e ≫ spm (algebraMap R T) := by
      rw [← he]; exact Cl.specMap_comp_eq₁₃ (algebraMap R T) h
    rw [e1, Category.assoc, ← Hom.over φ, ← Category.assoc p2, ← cond, Category.assoc, y.2]
    simp only [e, Category.assoc]
  refine ⟨B, inferInstance, inferInstance, hA, ⟨Q.isoSpec.inv ≫ p2, hover⟩, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    have := congrArg Subtype.val hab
    simp only [P.map, Pt.res_val] at this
    rw [hs] at this
    exact (cancel_epi e).1 this
  · apply Subtype.ext
    simp only [Hom.app_val, P.map, Pt.res_val]
    rw [hs]
    simp only [e, Category.assoc, cond]

section act
variable {O : Type} [Ring O] {T : Type} [CommRing T] {X : AbS T g} {X' : AbS T g'} {S : SmallScheme₄} {t : S ⟶ Sp T}
def actHom (i : O →+* End X) (t : S ⟶ Sp T) : O →+* AddMonoid.End (X.Pt t) where
  toFun b := Hom.app (End.h (i b)) t
  map_one' := by
    ext x; rw [map_one]; exact Hom.app_id t x
  map_mul' a b := by
    ext x; rw [map_mul]; exact Hom.comp_app _ _ t x
  map_zero' := by
    ext x; rw [map_zero]; exact Hom.app_zero t x
  map_add' a b := by
    ext x; rw [map_add]; exact Hom.add_app _ _ t x
theorem orderActionOnPoints_eq_actHom (i : O →+* End X) (b : O) (x : X.Pt t) : orderActionOnPoints i b x = actHom i t b x := rfl
theorem orderActionOnPoints_mul (i : O →+* End X) (a b : O) (x : X.Pt t) : orderActionOnPoints i (a * b) x = orderActionOnPoints i a (orderActionOnPoints i b x) := by
  simp only [orderActionOnPoints_eq_actHom, map_mul]; rfl
theorem orderActionOnPoints_add (i : O →+* End X) (a b : O) (x : X.Pt t) : orderActionOnPoints i (a + b) x = orderActionOnPoints i a x + orderActionOnPoints i b x := by
  simp only [orderActionOnPoints_eq_actHom, map_add]; rfl
theorem orderActionOnPoints_natCast (i : O →+* End X) (n : ℕ) (x : X.Pt t) : orderActionOnPoints i (n : O) x = n • x := by
  simp only [orderActionOnPoints_eq_actHom, map_natCast, AddMonoid.End.natCast_apply]
theorem orderActionOnPoints_intCast (i : O →+* End X) (n : ℤ) (x : X.Pt t) : orderActionOnPoints i (n : O) x = n • x := by
  simp only [orderActionOnPoints_eq_actHom, map_intCast, AddMonoid.End.intCast_apply]
theorem orderActionOnPoints_zero_right (i : O →+* End X) (b : O) : orderActionOnPoints i b (0 : X.Pt t) = 0 := map_zero _
theorem isOrderLinearHom_app {i : O →+* End X} {i' : O →+* End X'} {φ : Hom X X'} (h : IsOrderLinearHom i i' φ) (b : O) (x : X.Pt t) :
    Hom.app φ t (orderActionOnPoints i b x) = orderActionOnPoints i' b (Hom.app φ t x) := by
  have := congrArg (fun f => Hom.app f t x) (h b)
  simpa only [Hom.comp_app] using this
end act

theorem bez {Z : Type} [CommRing Z] (a b : Z) (r s : ℕ) : ∃ A B : Z, (a + b) ^ (r + s) = A * a ^ r + B * b ^ s := by
  have ha : a ^ r ∈ Ideal.span {a ^ r, b ^ s} := Ideal.subset_span (by simp)
  have hb : b ^ s ∈ Ideal.span {a ^ r, b ^ s} := Ideal.subset_span (by simp)
  have h := Ideal.add_pow_mem_of_pow_mem_of_le (k := r + s) _ ha hb (by omega)
  obtain ⟨A, B, e⟩ := Ideal.mem_span_pair.1 h
  exact ⟨A, B, e.symm⟩

theorem sameCl_of_nsmul (cc : ClCalc) [IsNoetherianRing R] {M M' : X.A.Modules} (hM : Inv M) (hM' : Inv M') (e : ℕ)
    (he : 0 < e) (h : ∀ (T : SmallScheme₄) (t : T ⟶ Sp R) (x y : X.Pt t),
      e • bil (cl M hM) x y = e • bil (cl M' hM') x y) : SameCl X M M' := by
  rw [← (cc R g g X X).2.2.2.1 M M' e hM hM' he, sameCl_iff (invertible_tensorPower hM e) (invertible_tensorPower hM' e), cl_tensorPower hM, cl_tensorPower hM']
  simpa only [bil_nsmul] using h

end UnitaryShimuraModels.IsogenyPointLifting
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} (l : Loc D w)

theorem v_bound (x : Kw w) : ∃ e : ℕ, Valued.v x ≤ WithZero.exp (e : ℤ) := by
  by_cases h : Valued.v x = 0
  · exact ⟨0, by simp [h]⟩
  · refine ⟨(WithZero.log (Valued.v x)).toNat, ?_⟩
    calc Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) := (WithZero.exp_log h).symm
      _ ≤ _ := WithZero.exp_le_exp.2 (Int.self_le_toNat _)

theorem bound {m n : Type} [Fintype m] [Fintype n] (Y : Matrix m n (Kw w)) :
    ∃ e : ℕ, ∀ i j, Valued.v (Y i j) ≤ WithZero.exp (e : ℤ) := by
  classical
  choose f hf using v_bound (w := w)
  refine ⟨Finset.univ.sup (fun ij : m × n => f (Y ij.1 ij.2)), fun i j => (hf _).trans
    (WithZero.exp_le_exp.2 ?_)⟩
  exact_mod_cast Finset.le_sup (f := fun ij : m × n => f (Y ij.1 ij.2)) (Finset.mem_univ (i, j))

theorem isIntegralMatrix_mul_of_valuation_le {m n r : Type} [Fintype n] (Y : Matrix m n (Kw w)) (Δ : Matrix n r (Kw w)) (e : ℤ)
    (hY : ∀ i j, Valued.v (Y i j) ≤ WithZero.exp e) (hΔ : ∀ i j, Valued.v (Δ i j) ≤ WithZero.exp (-e)) :
    IsIntegralMatrix₅ (Y * Δ) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun a _ => ?_
  rw [map_mul]
  calc _ ≤ WithZero.exp e * WithZero.exp (-e) := mul_le_mul' (hY _ _) (hΔ _ _)
    _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

theorem isIntegralMatrix_mul₃ {m n r : Type} [Fintype n] {Y : Matrix m n (Kw w)} {Δ : Matrix n r (Kw w)} (hY : IsIntegralMatrix₅ Y)
    (hΔ : IsIntegralMatrix₅ Δ) : IsIntegralMatrix₅ (Y * Δ) :=
  isIntegralMatrix_mul_of_valuation_le Y Δ 0 (fun i j => by simpa using hY i j) (fun i j => by simpa using hΔ i j)

theorem approx (Y Y' : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hY' : IsIntegralMatrix₅ Y') :
    ∃ b : D.O, l.ι (Y * Y') - b • l.ι Y ∈ D.Λ := by
  obtain ⟨e, he⟩ := bound Y
  obtain ⟨b, hb⟩ := l.ρ_surj e Y' hY'
  refine ⟨b, ?_⟩
  rw [← l.ι_lin, ← map_sub, ← Matrix.mul_sub, l.ι_mem]
  refine isIntegralMatrix_mul_of_valuation_le _ _ e he fun i j => ?_
  rw [← neg_sub, Matrix.neg_apply, Valuation.map_neg]
  exact hb i j

theorem kill (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) (e : ℕ) (hY : ∀ i j, Valued.v (Y i j) ≤ WithZero.exp (e : ℤ))
    (Q : D.O) (hQ : ∃ b₁ b₂ : D.O, Q = (l.b₀ : D.O) ^ e * b₁ + (l.p : D.O) ^ e * b₂) : Q • l.ι Y ∈ D.Λ := by
  rw [← l.ι_lin, l.ι_mem]
  exact isIntegralMatrix_mul_of_valuation_le _ _ e hY ((l.ρ_ker e Q).2 hQ)

theorem bezout_exists_mul_eq_one_add_of_notMem {c : D.Z} (hc : D.τ c ∉ w.asIdeal) (n : ℕ) :
    ∃ z z₁ z₂ : D.Z, c * z = 1 + l.b₀ ^ n * z₁ + (l.p : D.Z) ^ n * z₂ := by
  have hm : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨x, i, hi, e⟩ := hm.exists_inv hc
  obtain ⟨A, B, h⟩ := IsogenyPointLifting.bez (x * D.τ c) i 1 n
  rw [e, one_pow, pow_one] at h
  obtain ⟨z, hz⟩ := l.τ_surj n (A * x)
  have h1 : D.τ (c * z - 1) ∈ w.asIdeal ^ n := by
    have h2 : D.τ (c * z - 1) = D.τ c * (D.τ z - A * x) - B * i ^ n := by
      rw [map_sub, map_mul, map_one]
      linear_combination (-1 : 𝓞 k) * h
    rw [h2]
    exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hi n))
  obtain ⟨z₁, z₂, h3⟩ := (l.τ_pow n _).1 h1
  exact ⟨z, z₁, z₂, by rw [add_assoc, ← h3]; ring⟩

theorem bezout_three_pow {Z : Type} [CommRing Z] (U q r s A B : Z) (h : s * U + A * q + B * r = 1) (n : ℕ) :
    ∃ α β γ : Z, α * U + β * q ^ n + γ * r ^ n = 1 := by
  obtain ⟨C, E, h1⟩ := IsogenyPointLifting.bez (A * q) (B * r) n n
  have h2 : A * q + B * r = 1 - s * U := by rw [← h]; ring
  rw [h2] at h1
  obtain ⟨F, hF⟩ := sub_dvd_pow_sub_pow (1 : Z) (1 - s * U) (n + n)
  rw [one_pow] at hF
  refine ⟨(s * F), C * A ^ n, E * B ^ n, ?_⟩
  have e1 : (1 : Z) - (1 - s * U) = s * U := by ring
  rw [e1] at hF
  rw [mul_pow, mul_pow] at h1
  linear_combination -hF - h1

variable [NeZero D.N]
def columnMatrix₃ (y : Fin D.N → Kw w) : Matrix (Fin D.N) (Fin D.N) (Kw w) := Matrix.of fun i j => if j = 0 then y i else 0

theorem col_def (y : Fin D.N → Kw w) : l.col y = l.ι (columnMatrix₃ y) := rfl

theorem columnMatrix_add (y y' : Fin D.N → Kw w) : columnMatrix₃ (y + y') = columnMatrix₃ y + columnMatrix₃ y' := by
  ext i j; by_cases h : j = 0 <;> simp [columnMatrix₃, h]

theorem columnMatrix_smul (y : Fin D.N → Kw w) (c : Kw w) : columnMatrix₃ (c • y) = columnMatrix₃ y * (c • (1 : Matrix _ _ (Kw w))) := by
  ext i j; by_cases h : j = 0 <;> simp [columnMatrix₃, h]

theorem columnMatrix_column (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) (j : Fin D.N) :
    columnMatrix₃ (fun i => Y i j) = Y * Matrix.single j 0 1 := by
  ext a b
  by_cases h : b = 0
  · subst h
    rw [Matrix.mul_single_apply_same]
    simp [columnMatrix₃]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h]
    simp [columnMatrix₃, h]

theorem sum_cols (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    Y = ∑ j, columnMatrix₃ (fun i => Y i j) * Matrix.single 0 j 1 := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same]
    simp [columnMatrix₃]
  · intro j _ h
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h)]
  · simp

theorem isIntegralMatrix_single (i j : Fin D.N) : IsIntegralMatrix₅ (Matrix.single i j (1 : Kw w)) := by
  intro a b
  by_cases h : i = a ∧ j = b <;> simp [Matrix.single_apply, h]

theorem isIntegralMatrix_smul_one {c : Kw w} (hc : Valued.v c ≤ 1) : IsIntegralMatrix₅ (c • (1 : Matrix (Fin D.N) (Fin D.N) (Kw w))) := by
  intro a b
  by_cases h : a = b <;> simp [h, hc]

theorem isIntegralMatrix_columnMatrix {y : Fin D.N → Kw w} (hy : IntV y) : IsIntegralMatrix₅ (columnMatrix₃ y) := by
  intro a b
  by_cases h : b = 0 <;> simp [columnMatrix₃, h]
  exact hy a

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k}

structure SpecialisationProperties (l : Loc D w) (P : Type) [AddCommGroup P] where
  act : D.O → P →+ P
  sp : D.V →+ P
  lin : ∀ (b : D.O) y, sp (b • y) = act b (sp y)
  mem : ∀ y ∈ D.Λ, sp y = 0
  tor : ∀ x, act (l.b₀ : D.O) x = 0 → l.p • x = 0 → ∃ y, (l.b₀ : D.O) • y ∈ D.Λ ∧ l.p • y ∈ D.Λ ∧ sp y = x
  tors : ∀ (x : P) (n : ℕ), 0 < n → n • x = 0 → ∃ y, sp y = x
  inj : ∀ (c : D.Z) y, l.EtC c → (c : D.O) • y ∈ D.Λ → sp y = 0 → y ∈ D.Λ

variable {l : Loc D w} {P : Type} [AddCommGroup P] (S : SpecialisationProperties l P)

theorem nat_smul (m : ℕ) (y : D.V) : ((m : D.Z) : D.O) • y = m • y := by
  rw [Subring.coe_natCast, Nat.cast_smul_eq_nsmul]

theorem mul_smul' (a b : D.Z) (y : D.V) : ((a * b : D.Z) : D.O) • y = (a : D.O) • (b : D.O) • y := by
  rw [Subring.coe_mul, mul_smul]

theorem exists_bezout_of_not_dvd (la : LocAlg) (l : Loc D w) (m m' e : ℕ) (h1 : ¬ l.p ∣ m) (h2 : ¬ l.p ∣ m') :
    ∃ s A B : D.Z, s * ((m : D.Z) * m' * l.π ^ e) + A * l.π' + B * (l.p : D.Z) = 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, n₀, m₁, -, hm, -, -, hpm, -⟩ := la k D w l
  have hp : Prime (l.p : ℤ) := Nat.prime_iff_prime_int.1 l.prime
  have hc : ¬ (l.p : ℤ) ∣ (m : ℤ) * m' * m₁ ^ e := by
    intro h
    rcases hp.dvd_or_dvd h with h | h
    · rcases hp.dvd_or_dvd h with h | h
      · exact h1 (Int.natCast_dvd_natCast.1 h)
      · exact h2 (Int.natCast_dvd_natCast.1 h)
    · exact hpm (hp.dvd_of_dvd_pow h)
  obtain ⟨a, b, hab⟩ := (hp.irreducible.coprime_iff_not_dvd).2 hc
  obtain ⟨G, hG⟩ := sub_dvd_pow_sub_pow (m₁ : D.Z) l.π e
  have hπ : (m₁ : D.Z) - l.π = l.π' := by rw [← hm]; ring
  rw [hπ] at hG
  have hab' : (a : D.Z) * l.p + b * ((m : D.Z) * m' * (m₁ : D.Z) ^ e) = 1 := by
    have := congrArg (Int.cast : ℤ → D.Z) hab
    push_cast at this
    exact this
  refine ⟨b, b * m * m' * G, a, ?_⟩
  linear_combination hab' - (b * m * m') * hG

theorem exists_visible_specialisation_eq (la : LocAlg) (x : P) (hx : ∃ n : ℕ, 0 < n ∧ n • x = 0)
    (hv : ∃ m n : ℕ, ¬ l.p ∣ m ∧ S.act ((l.π : D.O) ^ n) (m • x) = 0) : ∃ y, l.HasTrivialConjugateComponent y ∧ S.sp y = x := by
  obtain ⟨n₁, hn₁, hx₁⟩ := hx
  obtain ⟨y, rfl⟩ := S.tors x n₁ hn₁ hx₁
  obtain ⟨m, n, hpm, hmn⟩ := hv
  obtain ⟨-, -, h3, -⟩ := la k D w l
  obtain ⟨y', z, hvis, ⟨e, hz1, hz2⟩, rfl⟩ := h3 y
  refine ⟨y', hvis, ?_⟩
  suffices hz : S.sp z = 0 by rw [map_add, hz, add_zero]
  obtain ⟨m', n', hpm', hy'⟩ := hvis
  obtain ⟨s, A, B, hb⟩ := exists_bezout_of_not_dvd la l m m' (n + n') hpm hpm'
  let U : D.Z := (m : D.Z) * m' * l.π ^ (n + n')
  have hU1 : U = (l.π ^ n' * m') * (l.π ^ n * m) := by simp only [U]; ring
  have hU2 : U = (l.π ^ n * m) * (l.π ^ n' * m') := by simp only [U]; ring
  have hpow : ∀ (a : D.Z) (j : ℕ), ((a ^ j : D.Z) : D.O) = (a : D.O) ^ j := fun a j => by simp
  have hY : S.sp ((U : D.O) • (y' + z)) = 0 := by
    rw [hU1, mul_smul', S.lin, mul_smul', S.lin, nat_smul, map_nsmul, hpow, hmn, map_zero]
  have hy'U : (U : D.O) • y' ∈ D.Λ := by
    rw [hU2, mul_smul', mul_smul' _ (m' : D.Z), nat_smul, hpow]
    exact D.Λ.smul_mem _ hy'
  have hUz : S.sp ((U : D.O) • z) = 0 := by
    rw [smul_add, map_add, S.mem _ hy'U, zero_add] at hY
    exact hY
  obtain ⟨α, β, γ, hbz⟩ := bezout_three_pow U l.π' (l.p : D.Z) s A B hb e
  have hz3 : z = (α : D.O) • (U : D.O) • z + (β : D.O) • ((l.π' : D.O) ^ e • z) + (γ : D.O) • (l.p ^ e • z) := by
    have h1 := congrArg (fun a : D.Z => (a : D.O) • z) hbz
    simp only [Subring.coe_add, add_smul, mul_smul', hpow, Subring.coe_one, one_smul] at h1
    rw [← nat_smul (l.p ^ e) z]
    push_cast
    rw [Subring.coe_natCast] at h1
    simpa using h1.symm
  rw [hz3, map_add, map_add, S.lin, hUz, map_zero, zero_add, S.mem _ (D.Λ.smul_mem _ hz1),
    S.mem _ (D.Λ.smul_mem _ hz2), add_zero]

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {P : Type} [AddCommGroup P]
  (S : SpecialisationProperties l P) [NeZero D.N]

theorem sp_mul_eq_zero_of_intM {Y Y' : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : S.sp (l.ι Y) = 0) (hY' : IsIntegralMatrix₅ Y') :
    S.sp (l.ι (Y * Y')) = 0 := by
  obtain ⟨b, hb⟩ := approx l Y Y' hY'
  have := S.mem _ hb
  rwa [map_sub, S.lin, h, map_zero, sub_zero] at this

theorem v_le_of_mem (c : w.adicCompletionIntegers k) : Valued.v (c : Kw w) ≤ 1 := c.2

def Tm : Submodule (w.adicCompletionIntegers k) (Fin D.N → Kw w) where
  carrier := {y | S.sp (l.ι (columnMatrix₃ y)) = 0}
  zero_mem' := by
    have : columnMatrix₃ (0 : Fin D.N → Kw w) = 0 := by ext i j; by_cases h : j = 0 <;> simp [columnMatrix₃, h]
    show S.sp (l.ι (columnMatrix₃ 0)) = 0
    rw [this, map_zero, map_zero]
  add_mem' := fun {a b} ha hb => by
    show S.sp (l.ι (columnMatrix₃ (a + b))) = 0
    rw [columnMatrix_add, map_add, map_add, show S.sp (l.ι (columnMatrix₃ a)) = 0 from ha, show S.sp (l.ι (columnMatrix₃ b)) = 0 from hb, add_zero]
  smul_mem' := fun c y hy => by
    show S.sp (l.ι (columnMatrix₃ ((c : Kw w) • y))) = 0
    rw [columnMatrix_smul]
    exact sp_mul_eq_zero_of_intM S hy (isIntegralMatrix_smul_one (v_le_of_mem c))

theorem mem_iff_specialisation_columnMatrix_eq_zero (y : Fin D.N → Kw w) : y ∈ Tm S ↔ S.sp (l.ι (columnMatrix₃ y)) = 0 := Iff.rfl

theorem col_mem {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : S.sp (l.ι Y) = 0) (j : Fin D.N) :
    (fun i => Y i j) ∈ Tm S := by
  rw [mem_iff_specialisation_columnMatrix_eq_zero, columnMatrix_column]
  exact sp_mul_eq_zero_of_intM S h (isIntegralMatrix_single _ _)

theorem specialisation_eq_zero_of_columns {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : ∀ j, (fun i => Y i j) ∈ Tm S) :
    S.sp (l.ι Y) = 0 := by
  rw [sum_cols Y, map_sum, map_sum]
  exact Finset.sum_eq_zero fun j _ => sp_mul_eq_zero_of_intM S (h j) (isIntegralMatrix_single _ _)

variable (l) in
def uu : Kw w := integersToCompletion w (D.τ l.b₀)

theorem valuation_uniformiser₂ : Valued.v (uu l) = WithZero.exp (-1 : ℤ) := l.b₀_val

theorem uniformiser_ne_zero : uu l ≠ 0 := fun h => by
  have := valuation_uniformiser₂ (l := l)
  rw [h, map_zero] at this
  exact WithZero.exp_ne_zero this.symm

theorem z_smul (z : D.Z) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) :
    (z : D.O) • l.ι Y = l.ι (integersToCompletion w (D.τ z) • Y) := by
  rw [← l.ι_lin, l.ρ_cen]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, mul_comm]

theorem p_val : Valued.v (l.p : Kw w) ≤ WithZero.exp (-1 : ℤ) := by
  have h := (l.ρ_ker 1 ((l.p : D.Z) : D.O)).2 ⟨0, 1, by simp⟩ 0 0
  rw [l.ρ_cen, Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h
  simpa [integersToCompletion] using h

theorem p_smul (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) : l.p • l.ι Y = l.ι ((l.p : Kw w) • Y) := by
  rw [← nat_smul, z_smul]
  simp [integersToCompletion]

variable (l) in
def tt : Kw w := (l.p : Kw w) * (uu l)⁻¹

theorem tt_val : Valued.v (tt l) ≤ 1 := by
  rw [tt, map_mul, map_inv₀, valuation_uniformiser₂]
  calc _ ≤ WithZero.exp (-1 : ℤ) * (WithZero.exp (-1 : ℤ))⁻¹ := mul_le_mul' p_val le_rfl
    _ = 1 := mul_inv_cancel₀ WithZero.exp_ne_zero

theorem tor_of {Y : Matrix (Fin D.N) (Fin D.N) (Kw w)} (h : S.sp (l.ι Y) = 0) :
    S.act (l.b₀ : D.O) (S.sp (l.ι ((uu l)⁻¹ • Y))) = 0 ∧ l.p • S.sp (l.ι ((uu l)⁻¹ • Y)) = 0 := by
  constructor
  · rw [← S.lin, z_smul]
    show S.sp (l.ι (uu l • (uu l)⁻¹ • Y)) = 0
    rwa [smul_smul, mul_inv_cancel₀ uniformiser_ne_zero, one_smul]
  · rw [← map_nsmul, p_smul, smul_smul]
    have : (l.p : Kw w) * (uu l)⁻¹ = tt l := rfl
    rw [this, show tt l • Y = Y * (tt l • (1 : Matrix _ _ (Kw w))) by simp]
    exact sp_mul_eq_zero_of_intM S h (isIntegralMatrix_smul_one tt_val)

theorem lift_tor (x : P) (h1 : S.act (l.b₀ : D.O) x = 0) (h2 : l.p • x = 0) :
    ∃ Y, IsIntegralMatrix₅ (uu l • Y) ∧ S.sp (l.ι Y) = x := by
  obtain ⟨y, a1, a2, rfl⟩ := S.tor x h1 h2
  obtain ⟨Y, hY⟩ := l.ι_range y ⟨1, by simpa using a1, by simpa using a2⟩
  refine ⟨Y, ?_, ?_⟩
  · rw [← l.ι_mem]
    have := D.Λ.sub_mem a1 (D.Λ.smul_mem (l.b₀ : D.O) hY)
    rw [smul_sub, sub_sub_cancel, z_smul] at this
    exact this
  · have := S.mem _ hY
    rw [map_sub, sub_eq_zero] at this
    exact this.symm

variable (l) in
def ϖ : w.adicCompletionIntegers k :=
  ⟨uu l, show Valued.v (uu l) ≤ 1 by
    rw [valuation_uniformiser₂, ← WithZero.exp_zero]; exact WithZero.exp_le_exp.2 (by norm_num)⟩

theorem ϖ_irr : Irreducible (ϖ l) := by
  have hv : Valued.v ((ϖ l : w.adicCompletionIntegers k) : Kw w) = WithZero.exp (-1 : ℤ) := valuation_uniformiser₂
  refine ⟨fun hu => ?_, fun a b hab => ?_⟩
  · have := (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 hu
    rw [hv] at this
    have h2 := WithZero.exp_eq_one.1 this
    omega
  · have h1 : Valued.v ((a : Kw w)) * Valued.v (b : Kw w) = WithZero.exp (-1 : ℤ) := by
      rw [← map_mul, ← Subring.coe_mul, ← hab, hv]
    by_contra hn
    rw [not_or] at hn
    have key : ∀ c : w.adicCompletionIntegers k, ¬ IsUnit c → Valued.v (c : Kw w) ≠ 0 →
        Valued.v (c : Kw w) ≤ WithZero.exp (-1 : ℤ) := by
      intro c hc h0
      have ne1 : Valued.v (c : Kw w) ≠ 1 :=
        fun h => hc ((HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).2 h)
      have h3 : WithZero.exp (WithZero.log (Valued.v (c : Kw w))) < WithZero.exp (0 : ℤ) := by
        rw [WithZero.exp_log h0, WithZero.exp_zero]
        exact lt_of_le_of_ne (v_le_of_mem c) ne1
      have h4 := WithZero.exp_lt_exp.1 h3
      rw [← WithZero.exp_log h0]
      exact WithZero.exp_le_exp.2 (by omega)
    have hne : Valued.v (a : Kw w) * Valued.v (b : Kw w) ≠ 0 := by rw [h1]; exact WithZero.exp_ne_zero
    have h5 := mul_le_mul' (key a hn.1 (left_ne_zero_of_mul hne)) (key b hn.2 (right_ne_zero_of_mul hne))
    rw [h1, ← WithZero.exp_add] at h5
    have h6 := WithZero.exp_le_exp.1 h5
    omega

theorem div_T (y : Fin D.N → Kw w) (hy : y ∈ Tm S) : ∃ y' ∈ Tm S, ∃ z : Fin D.N → w.adicCompletionIntegers k,
    y = ϖ l • y' + fun i => algebraMap (w.adicCompletionIntegers k) (Kw w) (z i) := by
  obtain ⟨h1, h2⟩ := tor_of S hy
  obtain ⟨Y₂, hY₂, hs⟩ := lift_tor S _ h1 h2
  have hD : S.sp (l.ι ((uu l)⁻¹ • columnMatrix₃ y - Y₂)) = 0 := by rw [map_sub, map_sub, hs, sub_self]
  refine ⟨_, col_mem S hD 0, fun i => ⟨uu l * Y₂ i 0, by
    have h : Valued.v (uu l * Y₂ i 0) ≤ 1 := hY₂ i 0
    exact h⟩, ?_⟩
  funext i
  have : uu l * ((uu l)⁻¹ * y i) = y i := by rw [← mul_assoc, mul_inv_cancel₀ uniformiser_ne_zero, one_mul]
  show y i = uu l * (((uu l)⁻¹ • columnMatrix₃ y - Y₂) i 0) + uu l * Y₂ i 0
  simp [columnMatrix₃, mul_sub, this]

theorem div_main [Finite (𝓞 k ⧸ w.asIdeal)] : ∃ W : Submodule (Kw w) (Fin D.N → Kw w),
    (∀ y, y ∈ W ↔ ∀ c : Kw w, c • y ∈ Tm S) ∧
    (∀ y, y ∈ Tm S ↔ ∃ y' ∈ W, ∃ z : Fin D.N → w.adicCompletionIntegers k,
      y = y' + fun i => algebraMap (w.adicCompletionIntegers k) (Kw w) (z i)) ∧
    Nat.card {y : Fin D.N → ResidueField (w.adicCompletionIntegers k) //
      ∃ z : Fin D.N → w.adicCompletionIntegers k, (∀ i, residue _ (z i) = y i) ∧
      (fun i => algebraMap (w.adicCompletionIntegers k) (Kw w) (z i) /
        algebraMap (w.adicCompletionIntegers k) (Kw w) (ϖ l)) ∈ Tm S} =
      Nat.card (ResidueField (w.adicCompletionIntegers k)) ^ Module.finrank (Kw w) W := by
  haveI := HeightOneSpectrum.finite_residueField_adicCompletionIntegers (R := 𝓞 k) k w
  haveI := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 k) k w
  refine divSub_holds (w.adicCompletionIntegers k) (Kw w) D.N (ϖ l) (Tm S) ϖ_irr ?_ (div_T S)
  intro y
  rw [mem_iff_specialisation_columnMatrix_eq_zero]
  exact S.mem _ ((l.ι_mem _).2 (isIntegralMatrix_columnMatrix fun i => v_le_of_mem (y i)))

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {P : Type} [AddCommGroup P]
  (S : SpecialisationProperties l P) [NeZero D.N]

theorem et_iff {W : Submodule (Kw w) (Fin D.N → Kw w)} (hW1 : ∀ y, y ∈ W ↔ ∀ c : Kw w, c • y ∈ Tm S)
    (hW2 : ∀ y, y ∈ Tm S ↔ ∃ y' ∈ W, ∃ z : Fin D.N → w.adicCompletionIntegers k,
      y = y' + fun i => algebraMap (w.adicCompletionIntegers k) (Kw w) (z i))
    (y : D.V) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hy : l.Et y) :
    S.sp (y + l.ι Y) = 0 ↔ y ∈ D.Λ ∧ ∀ j, ∃ a ∈ W, ∃ z, IntV z ∧ (fun i => Y i j) = a + z := by
  constructor
  · intro h
    obtain ⟨c, hc, hcy⟩ := hy
    obtain ⟨e, he⟩ := bound Y
    obtain ⟨z, z₁, z₂, hz⟩ := bezout_exists_mul_eq_one_add_of_notMem l hc.1 e
    have hK : (((l.b₀ ^ e * z₁ + (l.p : D.Z) ^ e * z₂ : D.Z)) : D.O) • l.ι Y ∈ D.Λ :=
      kill l Y e he _ ⟨z₁, z₂, by simp⟩
    have h1 : S.sp (((c * z : D.Z) : D.O) • (y + l.ι Y)) = 0 := by rw [S.lin, h, map_zero]
    have h2 : ((c * z : D.Z) : D.O) • y ∈ D.Λ := by
      rw [mul_comm, mul_smul']
      exact D.Λ.smul_mem _ hcy
    rw [smul_add, map_add, S.mem _ h2, zero_add, hz, add_assoc, Subring.coe_add, add_smul, map_add,
      S.mem _ hK, add_zero, Subring.coe_one, one_smul] at h1
    have h3 : S.sp y = 0 := by rwa [map_add, h1, add_zero] at h
    refine ⟨S.inj c y hc hcy h3, fun j => ?_⟩
    obtain ⟨a, ha, z', hz'⟩ := (hW2 _).1 (col_mem S h1 j)
    exact ⟨a, ha, _, fun i => v_le_of_mem (z' i), hz'⟩
  · rintro ⟨hyΛ, hcols⟩
    rw [map_add, S.mem y hyΛ, zero_add]
    refine specialisation_eq_zero_of_columns S fun j => ?_
    obtain ⟨a, ha, z, hz, e⟩ := hcols j
    rw [e]
    refine (Tm S).add_mem ?_ ?_
    · simpa using (hW1 a).1 ha 1
    · exact S.mem _ ((l.ι_mem _).2 (isIntegralMatrix_columnMatrix hz))

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} {P : Type} [AddCommGroup P]
  (S : SpecialisationProperties l P) [NeZero D.N]

abbrev CompletionIntegers₂ (w : FinitePlace₂ k) : Type := w.adicCompletionIntegers k
abbrev CompletionResidueField (w : FinitePlace₂ k) : Type := ResidueField (CompletionIntegers₂ w)

def toE (Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) : Matrix (Fin D.N) (Fin D.N) (Kw w) :=
  Matrix.of fun i j => ((Z j i : CompletionIntegers₂ w) : Kw w)

theorem matrixOfIntegers_add (a b : Fin D.N → Fin D.N → CompletionIntegers₂ w) : toE (a + b) = toE a + toE b := by
  funext i j
  simp [toE]

theorem isIntegralMatrix_matrixOfIntegers (Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) : IsIntegralMatrix₅ (toE Z) := fun i j => v_le_of_mem (Z j i)

def SpecialisedMatrixMap : (Fin D.N → Fin D.N → CompletionIntegers₂ w) →+ P :=
  AddMonoidHom.mk' (fun Z => S.sp (l.ι ((uu l)⁻¹ • toE Z))) fun a b => by
    rw [matrixOfIntegers_add, smul_add, map_add, map_add]

theorem Ps_apply (Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) : SpecialisedMatrixMap S Z = S.sp (l.ι ((uu l)⁻¹ • toE Z)) := rfl

def rd : (Fin D.N → Fin D.N → CompletionIntegers₂ w) →+ (Fin D.N → Fin D.N → CompletionResidueField w) :=
  AddMonoidHom.mk' (fun Z j i => residue _ (Z j i)) fun a b => by
    funext j i
    simp

theorem reduction_surjective₂ : Function.Surjective (rd (D := D) (w := w)) := fun x =>
  ⟨fun j i => Function.surjInv (residue_surjective (R := CompletionIntegers₂ w)) (x j i), by
    funext j i
    exact Function.surjInv_eq _ _⟩

theorem dvd_of_res (x : CompletionIntegers₂ w) (h : residue (CompletionIntegers₂ w) x = 0) : ∃ x', x = ϖ l * x' := by
  have h1 : x ∈ maximalIdeal (CompletionIntegers₂ w) := (residue_eq_zero_iff x).1 h
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer _).1 (ϖ_irr (l := l))] at h1
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 h1
  exact ⟨a, by rw [← ha, mul_comm]⟩

theorem inv_mul_ϖ (a : CompletionIntegers₂ w) : (uu l)⁻¹ * ((ϖ l * a : CompletionIntegers₂ w) : Kw w) = (a : Kw w) := by
  have : ((ϖ l * a : CompletionIntegers₂ w) : Kw w) = uu l * (a : Kw w) := rfl
  rw [this, ← mul_assoc, inv_mul_cancel₀ uniformiser_ne_zero, one_mul]

theorem Ps_zero (Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) (h : rd Z = 0) : SpecialisedMatrixMap S Z = 0 := by
  have h1 : ∀ j i, ∃ d, Z j i = ϖ l * d := fun j i => dvd_of_res _ (congrFun (congrFun h j) i)
  choose d hd using h1
  have h2 : (uu l)⁻¹ • toE Z = toE d := by
    funext i j
    show (uu l)⁻¹ * ((Z j i : CompletionIntegers₂ w) : Kw w) = _
    rw [hd, inv_mul_ϖ]
    rfl
  rw [Ps_apply, h2]
  exact S.mem _ ((l.ι_mem _).2 (isIntegralMatrix_matrixOfIntegers d))

def ReducedMatrixMap : (Fin D.N → Fin D.N → CompletionResidueField w) →+ P :=
  AddMonoidHom.mk' (fun x => SpecialisedMatrixMap S (Function.surjInv reduction_surjective₂ x)) fun a b => by
    have h : rd (Function.surjInv reduction_surjective₂ (a + b) - Function.surjInv reduction_surjective₂ a - Function.surjInv reduction_surjective₂ b :
        Fin D.N → Fin D.N → CompletionIntegers₂ w) = 0 := by
      rw [map_sub, map_sub, Function.surjInv_eq reduction_surjective₂, Function.surjInv_eq reduction_surjective₂, Function.surjInv_eq reduction_surjective₂]
      abel
    have h2 := Ps_zero S _ h
    rw [map_sub, map_sub, sub_sub, sub_eq_zero] at h2
    exact h2

theorem Ph_rd_eq_Ps (Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) : ReducedMatrixMap S (rd Z) = SpecialisedMatrixMap S Z := by
  have h : rd (Function.surjInv reduction_surjective₂ (rd Z) - Z : Fin D.N → Fin D.N → CompletionIntegers₂ w) = 0 := by
    rw [map_sub, Function.surjInv_eq reduction_surjective₂, sub_self]
  have h2 := Ps_zero S _ h
  rw [map_sub, sub_eq_zero] at h2
  exact h2

theorem mem_range_Ph_iff (x : P) : x ∈ (ReducedMatrixMap S).range ↔ S.act (l.b₀ : D.O) x = 0 ∧ l.p • x = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨Z, rfl⟩ := reduction_surjective₂ a
    rw [Ph_rd_eq_Ps, Ps_apply]
    exact tor_of S (S.mem _ ((l.ι_mem _).2 (isIntegralMatrix_matrixOfIntegers Z)))
  · rintro ⟨h1, h2⟩
    obtain ⟨Y, hY, rfl⟩ := lift_tor S x h1 h2
    let Z : Fin D.N → Fin D.N → CompletionIntegers₂ w := fun j i => ⟨uu l * Y i j, by
      have h : Valued.v (uu l * Y i j) ≤ 1 := hY i j
      exact h⟩
    refine ⟨rd Z, ?_⟩
    rw [Ph_rd_eq_Ps, Ps_apply]
    have : (uu l)⁻¹ • toE Z = Y := by
      funext i j
      show (uu l)⁻¹ * (uu l * Y i j) = _
      rw [← mul_assoc, inv_mul_cancel₀ uniformiser_ne_zero, one_mul]
    rw [this]

def IsKernelColumnReduction (y : Fin D.N → CompletionResidueField w) : Prop := ∃ z : Fin D.N → CompletionIntegers₂ w, (∀ i, residue _ (z i) = y i) ∧
  (fun i => algebraMap (CompletionIntegers₂ w) (Kw w) (z i) / algebraMap (CompletionIntegers₂ w) (Kw w) (ϖ l)) ∈ Tm S

theorem mem_ker_Ph_iff (x : Fin D.N → Fin D.N → CompletionResidueField w) : x ∈ (ReducedMatrixMap S).ker ↔ ∀ j, IsKernelColumnReduction S (x j) := by
  obtain ⟨Z, rfl⟩ := reduction_surjective₂ x
  rw [AddMonoidHom.mem_ker, Ph_rd_eq_Ps, Ps_apply]
  have hcol : ∀ (j : Fin D.N) (i : Fin D.N), ((uu l)⁻¹ • toE Z) i j =
      algebraMap (CompletionIntegers₂ w) (Kw w) (Z j i) / algebraMap (CompletionIntegers₂ w) (Kw w) (ϖ l) := fun j i => by
    show (uu l)⁻¹ * ((Z j i : CompletionIntegers₂ w) : Kw w) = ((Z j i : CompletionIntegers₂ w) : Kw w) / uu l
    rw [div_eq_inv_mul]
  constructor
  · intro h j
    refine ⟨Z j, fun i => rfl, ?_⟩
    have := col_mem S h j
    simp only [hcol] at this
    exact this
  · intro hq
    refine specialisation_eq_zero_of_columns S fun j => ?_
    obtain ⟨z, hz, hT⟩ := hq j
    have h1 : ∀ i, ∃ d, Z j i - z i = ϖ l * d := fun i => dvd_of_res _ (by
      rw [map_sub, hz]
      exact sub_self _)
    choose d hd using h1
    have h2 : (fun i => ((uu l)⁻¹ • toE Z) i j) =
        (fun i => algebraMap (CompletionIntegers₂ w) (Kw w) (z i) / algebraMap (CompletionIntegers₂ w) (Kw w) (ϖ l)) + fun i => ((d i : CompletionIntegers₂ w) : Kw w) := by
      funext i
      rw [hcol]
      have h3 : ((Z j i : CompletionIntegers₂ w) : Kw w) = (z i : Kw w) + uu l * (d i : Kw w) := by
        have h4 : ((Z j i : CompletionIntegers₂ w) : Kw w) - (z i : Kw w) = uu l * (d i : Kw w) :=
          congrArg (fun a : CompletionIntegers₂ w => (a : Kw w)) (hd i)
        rw [← sub_eq_iff_eq_add']
        exact h4
      show ((Z j i : CompletionIntegers₂ w) : Kw w) / uu l = (z i : Kw w) / uu l + (d i : Kw w)
      rw [h3, add_div, mul_div_cancel_left₀ _ uniformiser_ne_zero]
    rw [h2]
    exact (Tm S).add_mem hT (S.mem _ ((l.ι_mem _).2 (isIntegralMatrix_columnMatrix fun i => v_le_of_mem (d i))))

theorem count [Finite (CompletionResidueField w)] {h : ℕ}
    (hc : Nat.card {y : Fin D.N → CompletionResidueField w // IsKernelColumnReduction S y} = Nat.card (CompletionResidueField w) ^ h) (hh : h ≤ D.N) :
    Nat.card {x : P // S.act (l.b₀ : D.O) x = 0 ∧ l.p • x = 0} = Nat.card (CompletionResidueField w) ^ (D.N * (D.N - h)) := by
  set q := Nat.card (CompletionResidueField w) with hq
  have hq0 : 0 < q := Nat.card_pos
  have e1 : Nat.card (Fin D.N → Fin D.N → CompletionResidueField w) = q ^ (D.N * D.N) := by
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
  have e2 := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (ReducedMatrixMap S).ker
  have e3 : Nat.card ((Fin D.N → Fin D.N → CompletionResidueField w) ⧸ (ReducedMatrixMap S).ker) = Nat.card (ReducedMatrixMap S).range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (ReducedMatrixMap S)).toEquiv
  have e4 : Nat.card (ReducedMatrixMap S).ker = (q ^ h) ^ D.N := by
    have h1 : Nat.card (ReducedMatrixMap S).ker = Nat.card {x : Fin D.N → Fin D.N → CompletionResidueField w // ∀ j, IsKernelColumnReduction S (x j)} :=
      Nat.card_congr (Equiv.subtypeEquivRight (mem_ker_Ph_iff S))
    rw [h1, Nat.card_congr (Equiv.subtypePiEquivPi (p := fun _ => IsKernelColumnReduction S)), Nat.card_fun, hc, Nat.card_fin]
  have e5 : Nat.card (ReducedMatrixMap S).range = Nat.card {x : P // S.act (l.b₀ : D.O) x = 0 ∧ l.p • x = 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight (mem_range_Ph_iff S))
  rw [e1, e3, e4, e5] at e2
  have e6 : D.N * D.N = D.N * (D.N - h) + h * D.N := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hh
    rw [hm, Nat.add_sub_cancel_left]
    ring
  rw [e6, pow_add, ← pow_mul] at e2
  exact (Nat.eq_of_mul_eq_mul_right (pow_pos hq0 _) e2).symm

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
section
open NumberField IsDedekindDomain IsLocalRing
open scoped Matrix
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels
namespace SpecialisationMapLemmas
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {w : FinitePlace₂ k} {l : Loc D w} [NeZero D.N]

theorem v_ϖ_pow (n : ℕ) : Valued.v (((ϖ l ^ n : CompletionIntegers₂ w)) : Kw w) = WithZero.exp (-(n : ℤ)) := by
  have h1 : (((ϖ l ^ n : CompletionIntegers₂ w)) : Kw w) = uu l ^ n := rfl
  rw [h1, map_pow, valuation_uniformiser₂, ← WithZero.exp_nsmul]
  simp

theorem assoc_of_v (l : Loc D w) (a : CompletionIntegers₂ w) (n : ℕ) (h : Valued.v (a : Kw w) = WithZero.exp (-(n : ℤ))) :
    Associated a (ϖ l ^ n) := by
  have ha : a ≠ 0 := fun e => by
    rw [e] at h
    simp only [ZeroMemClass.coe_zero, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha (ϖ_irr (l := l))
  have hu1 : Valued.v (((u : (CompletionIntegers₂ w)ˣ) : CompletionIntegers₂ w) : Kw w) = 1 :=
    (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one).1 u.isUnit
  have h2 : Valued.v (a : Kw w) * Valued.v (((u : (CompletionIntegers₂ w)ˣ) : CompletionIntegers₂ w) : Kw w) = Valued.v ((ϖ l ^ m : CompletionIntegers₂ w) : Kw w) := by
    rw [← map_mul, ← hu]
    rfl
  rw [hu1, mul_one, h, v_ϖ_pow] at h2
  have h3 := WithZero.exp_injective h2
  have h4 : n = m := by omega
  rw [h4]
  exact ⟨u, hu⟩

theorem index_A [Finite (CompletionResidueField w)] (l : Loc D w) (A : Matrix (Fin D.N) (Fin D.N) (CompletionIntegers₂ w)) (n : ℕ)
    (hv : Valued.v ((A.det : CompletionIntegers₂ w) : Kw w) = WithZero.exp (-(n : ℤ))) :
    (LinearMap.range (Matrix.toLin' A)).toAddSubgroup.index = Nat.card (CompletionResidueField w) ^ n := by
  have hdet : A.det ≠ 0 := fun e => by
    rw [e] at hv
    simp only [ZeroMemClass.coe_zero, map_zero] at hv
    exact WithZero.exp_ne_zero hv.symm
  refine LinearMap.index_range_eq_card_residueField_pow_of_associated_det_pow (CompletionIntegers₂ w) _ (Matrix.toLin' A) ?_
    (ϖ l) ϖ_irr n ?_
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hz
  · rw [LinearMap.det_toLin']
    exact assoc_of_v l _ n hv

theorem det_int (A : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hA : IsIntegralMatrix₅ A) : Valued.v A.det ≤ 1 := by
  let AO : Matrix (Fin D.N) (Fin D.N) (CompletionIntegers₂ w) := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hAO : AO.map (algebraMap (CompletionIntegers₂ w) (Kw w)) = A := by
    funext i j
    rfl
  have := RingHom.map_det (algebraMap (CompletionIntegers₂ w) (Kw w)) AO
  rw [RingHom.mapMatrix_apply, hAO] at this
  rw [← this]
  exact v_le_of_mem _

theorem count_lat [Finite (CompletionResidueField w)] {Q : Type} [AddCommGroup Q] (l : Loc D w) (G : D.V →+ Q) (hG : ∀ y, G y = 0 ↔ y ∈ D.Λ)
    (A B : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hA : IsIntegralMatrix₅ A) (hAB : A * B = 1) (hBA : B * A = 1) (n : ℕ)
    (hv : Valued.v A.det = WithZero.exp (-(n : ℤ))) (S₁ : Q → Prop)
    (h1 : ∀ Y, IsIntegralMatrix₅ (A * Y) → S₁ (G (l.ι Y))) (h2 : ∀ x, S₁ x → ∃ Y, IsIntegralMatrix₅ (A * Y) ∧ G (l.ι Y) = x) :
    Nat.card {x // S₁ x} = Nat.card (CompletionResidueField w) ^ (n * D.N) := by
  classical
  let AO : Matrix (Fin D.N) (Fin D.N) (CompletionIntegers₂ w) := Matrix.of fun i j => ⟨A i j, hA i j⟩
  have hAO : AO.map (algebraMap (CompletionIntegers₂ w) (Kw w)) = A := by
    funext i j
    rfl
  have hdet : ((AO.det : CompletionIntegers₂ w) : Kw w) = A.det := by
    have := RingHom.map_det (algebraMap (CompletionIntegers₂ w) (Kw w)) AO
    rw [RingHom.mapMatrix_apply, hAO] at this
    exact this
  have hidx := index_A l AO n (by rw [hdet]; exact hv)
  let F := Fin D.N → CompletionIntegers₂ w
  let R : AddSubgroup F := (LinearMap.range (Matrix.toLin' AO)).toAddSubgroup
  let π : (Fin D.N → F) →+ (Fin D.N → F ⧸ R) :=
    AddMonoidHom.mk' (fun Z j => QuotientAddGroup.mk (Z j)) fun a b => rfl
  have hπ : Function.Surjective π := fun x => by
    choose Z hZ using fun j => QuotientAddGroup.mk_surjective (x j)
    exact ⟨Z, funext hZ⟩
  let G' : (Fin D.N → F) →+ Q := AddMonoidHom.mk' (fun Z => G (l.ι (B * toE Z))) fun a b => by
    rw [matrixOfIntegers_add, Matrix.mul_add, map_add, map_add]
  have hker : G'.ker = π.ker := by
    ext Z
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    show G (l.ι (B * toE Z)) = 0 ↔ π Z = 0
    rw [hG, l.ι_mem]
    have hπ0 : π Z = 0 ↔ ∀ j, Z j ∈ R := by
      rw [funext_iff]
      exact forall_congr' fun j => QuotientAddGroup.eq_zero_iff _
    rw [hπ0]
    have hlin : ∀ (z : F) (i : Fin D.N), ((Matrix.toLin' AO z i : CompletionIntegers₂ w) : Kw w) =
        (A *ᵥ fun a => ((z a : CompletionIntegers₂ w) : Kw w)) i := fun z i => by
      have := RingHom.map_mulVec (algebraMap (CompletionIntegers₂ w) (Kw w)) AO z i
      rw [hAO] at this
      exact this
    constructor
    · intro hi j
      refine ⟨fun i => ⟨(B * toE Z) i j, hi i j⟩, ?_⟩
      funext i
      apply Subtype.ext
      rw [hlin]
      have h3 : A * (B * toE Z) = toE Z := by rw [← mul_assoc, hAB, one_mul]
      exact congrFun (congrFun h3 i) j
    · intro hj
      choose z hz using hj
      have h3 : toE Z = A * toE z := by
        funext i j
        have h4 : ((Matrix.toLin' AO (z j) i : CompletionIntegers₂ w) : Kw w) = _ := hlin (z j) i
        have h5 : Matrix.toLin' AO (z j) = Z j := hz j
        rw [h5] at h4
        exact h4
      rw [h3, ← mul_assoc, hBA, one_mul]
      exact isIntegralMatrix_matrixOfIntegers z
  have hrange : ∀ x, x ∈ G'.range ↔ S₁ x := fun x => by
    constructor
    · rintro ⟨Z, rfl⟩
      refine h1 _ ?_
      show IsIntegralMatrix₅ (A * (B * toE Z))
      rw [← mul_assoc, hAB, one_mul]
      exact isIntegralMatrix_matrixOfIntegers Z
    · intro hx
      obtain ⟨Y, hY, rfl⟩ := h2 x hx
      refine ⟨fun j i => ⟨(A * Y) i j, hY i j⟩, ?_⟩
      show G (l.ι (B * toE _)) = _
      have : toE (fun j i => (⟨(A * Y) i j, hY i j⟩ : CompletionIntegers₂ w)) = A * Y := by
        funext i j
        rfl
      rw [this, ← mul_assoc, hBA, one_mul]
  have e1 : Nat.card {x // S₁ x} = Nat.card G'.range := Nat.card_congr (Equiv.subtypeEquivRight fun x => (hrange x).symm)
  have e2 : Nat.card G'.range = Nat.card ((Fin D.N → F) ⧸ G'.ker) :=
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivRange G').toEquiv).symm
  have e3 : Nat.card ((Fin D.N → F) ⧸ π.ker) = Nat.card (Fin D.N → F ⧸ R) :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  have hidx' : Nat.card (F ⧸ R) = Nat.card (CompletionResidueField w) ^ n := hidx
  rw [e1, e2, hker, e3, Nat.card_fun, hidx', Nat.card_fin, ← pow_mul]

end SpecialisationMapLemmas
end UnitaryShimuraModels
end
end
