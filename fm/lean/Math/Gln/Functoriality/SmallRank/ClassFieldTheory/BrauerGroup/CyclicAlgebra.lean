import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.ForMathlib.Compatibility.Statements
import Gln.Functoriality.SmallRank.TraceFormula.ConjugationCharts.DeterminantBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section
open scoped TensorProduct
open Matrix DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.Aux
variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L] {n : ℕ}
  {σ : L ≃ₐ[E] L}

open Classical in
theorem modelG (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : E) :
    ∃ (j : L →+* Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) (AlgebraicClosure L))
    (U : Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) (AlgebraicClosure L)), (∀ x, U * j x = j (σ x) * U) ∧
    U ^ n = j (algebraMap E L a) ∧
      (∀ e, j (algebraMap E L e) = algebraMap E (Matrix _ _ (AlgebraicClosure L)) e) := by
  let Ω := AlgebraicClosure L
  let ψ : L →ₐ[E] Ω := IsScalarTower.toAlgHom E L Ω
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E Ω a) h0
  let j : L →+* Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) Ω :=
    (diagonalRingHom _ _).comp (RingHom.pi fun g => (ψ : L →+* Ω).comp (g : L →+* L))
  have hj : ∀ x, j x = diagonal fun g => ψ (g x) := fun x => rfl
  have hs : ∀ e, j (algebraMap E L e) = algebraMap E (Matrix _ _ Ω) e := fun e => by
    rw [hj, Matrix.algebraMap_eq_diagonal]
    congr 1
    funext g
    simp only [AlgEquiv.commutes, AlgHom.commutes]; rfl
  let U : Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) Ω := of fun g h => if h = g * σ then α else 0
  have hU : ∀ m, U ^ m = of fun g h => if h = g * σ ^ m then α ^ m else 0 := fun m => by
    induction m with
    | zero => ext g h; simp [one_apply, eq_comm]
    | succ m ih =>
      ext g h
      rw [pow_succ, ih, mul_apply, Finset.sum_eq_single (g * σ ^ m)] <;>
        simp +contextual [pow_succ, U, mul_assoc]
  refine ⟨j, U, fun x => ?_, ?_, hs⟩
  · ext g h
    rw [hj, hj, mul_diagonal, diagonal_mul]
    simp only [U, of_apply]
    split_ifs with e
    · rw [e, mul_comm]; rfl
    · simp
  · rw [hU, hs, hα, ← ord hn hσ, pow_orderOf_eq_one, Matrix.algebraMap_eq_diagonal]
    ext g h; simp [diagonal_apply, eq_comm]

open Classical in
theorem exists_cyc (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (a : E) :
    ∃ (B : Type) (_ : Ring B) (_ : Algebra E B) (_ : Nontrivial B) (ι : L →ₐ[E] B) (u : B),
      Pres n σ a ι u := by
  obtain ⟨j, U, h1, h2, h3⟩ := modelG hn hσ a
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  have mono : ∀ x k, j x * U ^ k ∈ (Phi n j U).range := fun x k => ⟨_, (mono_eq h0 h2 x k).symm⟩
  let B₀ : Subring (Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) (AlgebraicClosure L)) :=
    { (Phi n j U).range with
      one_mem' := by simpa using mono 1 0
      mul_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨_, (Phi_mul h1 h0 h2 f g).symm⟩ }
  have hj : ∀ x, j x ∈ B₀ := fun x => by simpa using! mono x 0
  let B : Subalgebra E (Matrix (L ≃ₐ[E] L) (L ≃ₐ[E] L) (AlgebraicClosure L)) :=
    { B₀ with
      algebraMap_mem' := fun e => by
        have := hj (algebraMap E L e)
        rw [h3] at this; exact this }
  let ι : L →ₐ[E] B := { j.codRestrict B hj with commutes' := fun e => Subtype.ext (h3 e) }
  let u : B := ⟨U, by simpa using! mono 1 1⟩
  refine ⟨B, inferInstance, inferInstance, inferInstance, ι, u,
    ⟨fun x => Subtype.ext (h1 x), Subtype.ext h2, ?_⟩⟩
  rintro ⟨_, f, rfl⟩
  refine ⟨f, Subtype.ext ?_⟩
  rw [Phi_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

section
variable {B : Type} [Ring B] [Algebra E B] [Nontrivial B] {a : E} {ι : L →ₐ[E] B} {u : B}
  {K C : Type} [Field K] [Algebra E K] [Ring C] [Nontrivial C] [Algebra K C]

theorem iso_of (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0)
    (h : Pres n σ a ι u) (hK : IsField (K ⊗[E] L)) [FiniteDimensional K C] (hC : Module.finrank K C = n ^ 2)
    (j : L →+* C) (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) {U : C}
    (hU : ∀ x, U * j x = j (σ x) * U) (hUn : U ^ n = j (algebraMap E L a)) :
    Nonempty (K ⊗[E] B ≃ₐ[K] C) := by
  obtain ⟨F, hF, -⟩ := h.lift hn hσ ha hU hUn
  letI : Algebra E C := Algebra.compHom C (algebraMap E K)
  haveI : IsScalarTower E K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F' : B →ₐ[E] C := { F with
    commutes' := fun e => by
      have := hF (algebraMap E L e)
      rw [AlgHom.commutes] at this
      exact this.trans (hj e) }
  let Θ : K ⊗[E] B →ₐ[K] C := Algebra.TensorProduct.lift (Algebra.ofId K C) F'
    fun k b => Algebra.commutes k _
  have := h.simple K hn hσ ha hK
  have inj : Function.Injective Θ := (RingHom.injective (Θ : K ⊗[E] B →+* C))
  obtain ⟨fd, hd⟩ := h.dim hn hσ ha
  have e : Module.finrank K (K ⊗[E] B) = Module.finrank K C := by
    rw [Module.finrank_baseChange, hd, hC]
  exact ⟨AlgEquiv.ofBijective Θ ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Θ.toLinearMap) e).1 inj⟩⟩

omit [Nontrivial C] [Algebra K C] [FiniteDimensional E L] [IsGalois E L] in
theorem mul_generator_pow_eq_prod_iterate_mul_pow {R : Type} [CommRing R] (s : R →+* R) (jR : R →+* C) {U : C}
    (hU : ∀ y, U * jR y = jR (s y) * U) (y : R) (m : ℕ) :
    (jR y * U) ^ m = jR (∏ i ∈ Finset.range m, s^[i] y) * U ^ m := by
  have hc : ∀ (i : ℕ) (y : R), U ^ i * jR y = jR (s^[i] y) * U ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro y
      rw [pow_succ, mul_assoc, hU, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, map_mul, pow_succ, mul_assoc, mul_assoc, ← mul_assoc (U ^ m),
      hc, mul_assoc]
end
end SimpleTraceFormula.Aux
end
section
open scoped TensorProduct
open Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.ConjugationCharts
theorem comm_poly {F : Type} [Field F] {n : ℕ} (hn : 0 < n) {G X : Matrix (Fin n) (Fin n) F} (hG : G.charpoly.Separable)
    (hX : X * G = G * X) : ∃ p : F[X], X = aeval G p := by
  obtain ⟨w, hw⟩ := SupercuspidalOrbitalVanishing.ex_cyc hn hG
  obtain ⟨p, hp⟩ := SupercuspidalOrbitalVanishing.intertwiner_eq_aeval_mul_cyclicBasis hn hw hX w
  exact ⟨p, ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hw)).mul_left_inj.1 hp⟩
variable {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] [FiniteDimensional K A] {n : ℕ}
theorem charpoly_psi_one_tmul (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {x : A} {q : K[X]}
    (h : DefiniteUnitaryGroup.IsPrd n K x q) : (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ x)).charpoly = q.map (algebraMap K (AlgebraicClosure K)) := by
  have e : (LinearMap.mulLeft (AlgebraicClosure K) ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)) = (LinearMap.mulLeft K x).baseChange (AlgebraicClosure K) :=
    TensorProduct.AlgebraTensorModule.ext fun a b => by simp [LinearMap.baseChange_tmul]
  have := DefiniteUnitaryGroup.charpoly_mulLeft_of_algEquiv_matrix ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] x)
  rw [e, LinearMap.charpoly_baseChange, ← h.2, Polynomial.map_pow] at this
  refine DefiniteUnitaryGroup.root_uniq (n := n) (by simpa using (IsUnit.mk0 (n : (AlgebraicClosure K)) (by exact_mod_cast hn.ne'))) (Matrix.charpoly_monic _)
    (h.1.map _) this.symm
theorem ex_phi : ∃ Φ : (AlgebraicClosure K) ⊗[K] A →ₗ[K] A, (∀ x, Φ ((1 : (AlgebraicClosure K)) ⊗ₜ x) = x) ∧ ∃ φ : (AlgebraicClosure K) →ₗ[K] K, ∀ c x, Φ (c ⊗ₜ x) = φ c • x := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := (AlgebraicClosure K)))
  refine ⟨TensorProduct.lid K A ∘ₗ φ.rTensor A, fun x => by simp [hφ], φ, fun c x => by simp⟩
theorem exists_aeval_eq_of_commute_of_separable (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {g : A} {q : K[X]}
    (h : DefiniteUnitaryGroup.IsPrd n K g q) (hq : q.Separable) (x : A) (hx : g * x = x * g) : ∃ p : K[X], x = aeval g p := by
  obtain ⟨Φ, h1, φ, h2⟩ := ex_phi (K := K) (A := A)
  have hG : (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ g)).charpoly.Separable := by rw [charpoly_psi_one_tmul hn ψ h]; exact hq.map
  obtain ⟨p, hp⟩ := comm_poly hn hG (X := ψ ((1 : (AlgebraicClosure K)) ⊗ₜ x)) (by
    rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hx])
  have e : (1 : (AlgebraicClosure K)) ⊗ₜ[K] x = aeval ((1 : (AlgebraicClosure K)) ⊗ₜ[K] g) p :=
    ψ.injective (hp.trans (by simpa using (aeval_algHom_apply ψ.toAlgHom ((1 : (AlgebraicClosure K)) ⊗ₜ[K] g) p)))
  refine ⟨∑ i ∈ p.support, monomial i (φ (p.coeff i)), ?_⟩
  rw [← h1 x, e, aeval_def, eval₂_eq_sum, Polynomial.sum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.TensorProduct.tmul_pow, h2, Algebra.smul_def]
theorem pow_der {g z : A} (hx : Commute (g * z - z * g) g) (k : ℕ) :
    g ^ (k + 1) * z - z * g ^ (k + 1) = (k + 1) • (g ^ k * (g * z - z * g)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : g ^ (k + 2) * z - z * g ^ (k + 2) = g * (g ^ (k + 1) * z - z * g ^ (k + 1)) + (g * z - z * g) * g ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ' g (k + 1)]; noncomm_ring
    rw [e, ih, (hx.pow_right (k + 1)).eq, mul_smul_comm, ← mul_assoc, ← pow_succ', succ_nsmul _ (k + 1)]
theorem der_poly {g z : A} (hx : Commute (g * z - z * g) g) (p : K[X]) :
    aeval g p * z - z * aeval g p = aeval g (derivative p) * (g * z - z * g) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, mul_add, derivative_add]; rw [← hp, ← hq]; abel
  | monomial k a =>
    rcases k with _ | k
    · simp [Algebra.commutes]
    rw [aeval_monomial, derivative_monomial, aeval_monomial, mul_assoc, ← mul_assoc z, ← Algebra.commutes a z, mul_assoc,
      ← mul_sub, pow_der hx k, Nat.add_sub_cancel, map_mul, map_natCast, nsmul_eq_mul]
    simp only [mul_assoc]
theorem alg_data (hn : 0 < n) (ψ : (AlgebraicClosure K) ⊗[K] A ≃ₐ[(AlgebraicClosure K)] Matrix (Fin n) (Fin n) (AlgebraicClosure K)) {L : Type} [CommRing L] [Algebra K L]
    [FiniteDimensional K L] (j : L →ₐ[K] A) (hj' : Function.Injective j) (y : L) (hy : ∀ l, ∃ p : K[X], l = aeval y p)
    (hL : Module.finrank K L = n) (hA : Module.finrank K A = n ^ 2) {q : K[X]} (h : DefiniteUnitaryGroup.IsPrd n K (j y) q)
    (hq : q.Separable) : ∃ π, Alg j y π ∧ ∀ x l, π (x * j l) = π x * l := by
  set g := j y
  obtain ⟨Φ, h1, -⟩ := ex_phi (K := K) (A := A)
  have q0 : aeval g q = 0 := by
    rw [← h1 (aeval g q)]
    have : ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] aeval g q) = 0 := by
      have h3 := (ψ ((1 : (AlgebraicClosure K)) ⊗ₜ[K] g)).aeval_self_charpoly
      rw [charpoly_psi_one_tmul hn ψ h, aeval_map_algebraMap] at h3
      rw [← h3, ← Algebra.TensorProduct.includeRight_apply, ← aeval_algHom_apply]
      exact (aeval_algHom_apply (ψ.toAlgHom.restrictScalars K) _ q).symm
    rw [ψ.map_eq_zero_iff.1 this, map_zero]
  obtain ⟨a, b, e⟩ := id hq
  have u : aeval g b * aeval g (derivative q) = 1 := by
    simpa [q0] using congrArg (aeval g) e
  have hj : Function.Injective j.toLinearMap := hj'
  have ker : ∀ x, g * x = x * g → ∃ l, j l = x := fun x hx => by
    obtain ⟨p, rfl⟩ := exists_aeval_eq_of_commute_of_separable hn ψ h hq x hx
    exact ⟨aeval y p, by rw [aeval_algHom_apply]⟩
  have dj : Disjoint (LinearMap.range j.toLinearMap) (LinearMap.range (ad K g)) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨l, rfl⟩ ⟨z, hz⟩
    have hc : Commute (g * z - z * g) g := by
      change ad K g z = _ at hz
      rw [show ad K g z = g * z - z * g from rfl] at hz
      rw [hz]; exact ((Commute.all l y).map j)
    have := der_poly (K := K) hc q
    rw [q0, zero_mul, mul_zero, sub_zero] at this
    have e2 : (g * z - z * g) = 0 := by
      have := congrArg (aeval g b * ·) this
      simpa [← mul_assoc, u] using this.symm
    change ad K g z = _ at hz
    rw [← hz]; exact e2
  have ek : LinearMap.ker (ad K g) = LinearMap.range j.toLinearMap := by
    ext x; constructor
    · intro hx
      obtain ⟨l, rfl⟩ := ker x (sub_eq_zero.1 hx)
      exact ⟨l, rfl⟩
    · rintro ⟨l, rfl⟩
      show g * j l - j l * g = 0
      rw [sub_eq_zero, ← map_mul, ← map_mul, mul_comm]
  have hc : IsCompl (LinearMap.range j.toLinearMap) (LinearMap.range (ad K g)) := by
    refine (Submodule.isCompl_iff_disjoint _ _ ?_).2 dj
    have := LinearMap.finrank_range_add_finrank_ker (ad K g)
    rw [ek] at this
    have h2 := LinearMap.finrank_range_of_inj hj
    omega
  refine ⟨LinearMap.linearProjOfIsCompl _ j.toLinearMap hj hc, ⟨?_, fun l x => ?_, fun z => ?_, fun x hx => ?_⟩, fun x l => ?_⟩
  · simpa using LinearMap.linearProjOfIsCompl_apply_left (LinearMap.range (ad K g)) j.toLinearMap hj hc 1
  · obtain ⟨_, ⟨a, rfl⟩, w, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have : j l * ad K g z = ad K g (j l * z) := by
      simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, g, mul_sub, ← mul_assoc,
        ← map_mul, mul_comm l y]
    rw [mul_add, this, map_add, map_add, show j l * j.toLinearMap a = j.toLinearMap (l * a) by simp,
      LinearMap.linearProjOfIsCompl_apply_left, LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ (LinearMap.mem_range_self _ _),
      LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ (LinearMap.mem_range_self _ _), LinearMap.linearProjOfIsCompl_apply_left]; simp
  · exact LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ ⟨z, rfl⟩
  · obtain ⟨l, rfl⟩ := ker x hx
    simpa using congrArg j (LinearMap.linearProjOfIsCompl_apply_left (LinearMap.range (ad K g)) j.toLinearMap hj hc l)
  · obtain ⟨_, ⟨a, rfl⟩, w, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have : ad K g z * j l = ad K g (z * j l) := by
      simp only [ad, LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, g, sub_mul, mul_assoc,
        ← map_mul, mul_comm l y]
    rw [add_mul, this, map_add, map_add, show j.toLinearMap a * j l = j.toLinearMap (a * l) by simp,
      LinearMap.linearProjOfIsCompl_apply_left, LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ (LinearMap.mem_range_self _ _),
      LinearMap.linearProjOfIsCompl_apply_right' _ _ _ _ _ (LinearMap.mem_range_self _ _), LinearMap.linearProjOfIsCompl_apply_left]; simp
end SimpleTraceFormula.ConjugationCharts
end
end
section
open scoped TensorProduct
open Polynomial DefiniteUnitaryGroup
namespace SimpleTraceFormula.Div
variable {K D : Type} [NontriviallyNormedField K] [CharZero K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {n : ℕ} (hn : 0 < n) (hd : Module.finrank K D = n ^ 2)
include hn hd

theorem exists_reducedCharpoly₂ (x : D) : ∃ q, IsPrd n K x q := by
  obtain ⟨q, h⟩ := exists_isReducedCharpoly hn hd ((1 : K) ⊗ₜ[K] x)
  exact ⟨q, h.1, by rw [h.2, charpoly_mulLeft_one_tmul]; simp⟩

theorem reducedNorm_mul_divisionAlgebra (x y : D) : reducedNorm₂ n K (x * y) = reducedNorm₂ n K x * reducedNorm₂ n K y := by
  have e := reducedNorm_mul_baseChange (A := K) hn hd ((1 : K) ⊗ₜ[K] x) ((1 : K) ⊗ₜ[K] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, reducedNorm_one_tmul hn hd, reducedNorm_one_tmul hn hd, reducedNorm_one_tmul hn hd] at e
  simpa using e

theorem nrd_algebraMap_eq_pow (a : K) : reducedNorm₂ n K (algebraMap K D a) = a ^ n := by
  have e := reducedNorm_algebraMap₃ (A := K) (B := D) hn hd a
  have e2 : a ⊗ₜ[K] (1 : D) = (1 : K) ⊗ₜ[K] algebraMap K D a := by
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
      mul_one]
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, e2,
    reducedNorm_one_tmul hn hd] at e
  simpa using e

omit hd [Algebra.IsCentral K D] in
theorem isPrd_unique {x : D} {q q' : K[X]} (h : IsPrd n K x q) (h' : IsPrd n K x q') : q = q' :=
  root_uniq (unit_n K K hn) h.1 h'.1 (h.2.trans h'.2.symm)

omit hd [Algebra.IsCentral K D] in
theorem reducedNorm_eq_neg_one_pow_mul_coeff_zero₂ {x : D} {q : K[X]} (h : IsPrd n K x q) : reducedNorm₂ n K x = (-1) ^ n * q.coeff 0 :=
  reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n K K hn) h

theorem nrd_pow_eq_algebraNorm (x : D) : reducedNorm₂ n K x ^ n = Algebra.norm K x := by
  obtain ⟨q, h⟩ := exists_reducedCharpoly₂ hn hd x
  rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₂ hn h, Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hd]
  change _ = _ * (LinearMap.mulLeft K x).charpoly.coeff 0
  rw [← h.2, coeff_zero_eq_eval_zero (q ^ n), eval_pow, ← coeff_zero_eq_eval_zero, mul_pow, ← pow_mul, sq]

theorem exists_isPrd_minpoly_pow (x : D) : ∃ j, IsPrd n K x (minpoly K x ^ j) ∧ j * (minpoly K x).natDegree = n := by
  classical
  obtain ⟨q, h⟩ := exists_reducedCharpoly₂ hn hd x
  have hx : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have pm := minpoly.monic hx
  have key : ∀ f ∈ UniqueFactorizationMonoid.normalizedFactors q, f = minpoly K x := by
    intro f hf
    have fi := UniqueFactorizationMonoid.irreducible_of_normalized_factor f hf
    have fn := UniqueFactorizationMonoid.normalize_normalized_factor f hf
    have fm : f.Monic := by rw [← fn]; exact Polynomial.monic_normalize fi.ne_zero
    obtain ⟨l, hl⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) f
      (degree_pos_of_irreducible fi).ne'
    have hq : aeval l q = 0 := by
      obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hf
      rw [hc, map_mul, hl, zero_mul]
    rw [minpoly.eq_of_irreducible_of_monic fi hl fm, minpoly_eq_of_isPrd_of_aeval_eq_zero hn h l hq]
  have hq := UniqueFactorizationMonoid.prod_normalizedFactors h.1.ne_zero
  rw [Multiset.eq_replicate_of_mem key, Multiset.prod_replicate] at hq
  have e := eq_of_monic_of_associated (pm.pow _) h.1 hq
  refine ⟨_, e ▸ h, ?_⟩
  have := natDegree_eq_of_isPrd hn hd h
  rwa [← e, pm.natDegree_pow] at this

end SimpleTraceFormula.Div
end
section
open scoped TensorProduct
open Polynomial DefiniteUnitaryGroup Matrix
namespace SimpleTraceFormula.Div
theorem mat_inter {n : ℕ} (hn : 0 < n) {L : Type} [Field L] [IsAlgClosed L] (A B : Matrix (Fin n) (Fin n) L)
    (h : A.charpoly = B.charpoly) : ∃ X : Matrix (Fin n) (Fin n) L, X ≠ 0 ∧ A * X = X * B := by
  have hdeg : A.charpoly.degree ≠ 0 := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact_mod_cast hn.ne'
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
  have h1 : (Matrix.scalar (Fin n) t - A).det = 0 := by rw [← Matrix.eval_charpoly]; exact ht
  have h2 : (Matrix.scalar (Fin n) t - B).det = 0 := by rw [← Matrix.eval_charpoly, ← h]; exact ht
  obtain ⟨u, u0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
  obtain ⟨w, w0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h2
  have hu' : A *ᵥ u = t • u := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hu; rw [← hu]; simp [Matrix.scalar_apply, Matrix.smul_mulVec]
  have hw' : w ᵥ* B = t • w := by
    rw [Matrix.vecMul_sub, sub_eq_zero] at hw; rw [← hw]; simp [Matrix.scalar_apply, Matrix.vecMul_smul]
  refine ⟨Matrix.vecMulVec u w, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 w0
    intro h0
    have := congrFun (congrFun h0 i) j
    simp [Matrix.vecMulVec_apply] at this
    tauto
  · ext i j
    have e1 := congrFun hu' i
    have e2 := congrFun hw' j
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMul, Pi.smul_apply, smul_eq_mul] at e1 e2
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k, A i k * (u k * w j) = (∑ k, A i k * u k) * w j := by rw [Finset.sum_mul]; simp [mul_assoc]
      _ = u i * (∑ k, w k * B k j) := by rw [e1, e2]; ring
      _ = _ := by rw [Finset.mul_sum]; simp [mul_assoc]

variable {K D : Type} [NontriviallyNormedField K] [CharZero K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D] {n : ℕ} (hn : 0 < n) (hd : Module.finrank K D = n ^ 2)
include hn hd

theorem sn {x y : D} {q : K[X]} (hx : IsPrd n K x q) (hy : IsPrd n K y q) :
    ∃ c : D, c ≠ 0 ∧ c * x = y * c := by
  let L := AlgebraicClosure K
  obtain ⟨ψ⟩ := nonempty_baseChange_algEquiv_matrix hd L
  have pr : ∀ z : D, IsPrd n K z q → (ψ ((1 : L) ⊗ₜ[K] z)).charpoly = q.map (algebraMap K L) := by
    intro z hz
    have h2 : IsPrd n L ((1 : L) ⊗ₜ[K] z) (q.map (algebraMap K L)) :=
      ⟨hz.1.map _, by rw [← Polynomial.map_pow, hz.2, charpoly_mulLeft_one_tmul]⟩
    exact root_uniq (unit_n K L hn) (isPrd_charpoly_and_reducedNorm_eq_det (unit_n K L hn) ψ _).1.1 h2.1
      ((isPrd_charpoly_and_reducedNorm_eq_det (unit_n K L hn) ψ _).1.2.trans h2.2.symm)
  obtain ⟨X, X0, hX⟩ := mat_inter hn (ψ ((1 : L) ⊗ₜ[K] y)) (ψ ((1 : L) ⊗ₜ[K] x)) (by rw [pr y hy, pr x hx])
  let Φ : D →ₗ[K] D := LinearMap.mulLeft K y - LinearMap.mulRight K x
  have hΦ : ∀ z, Φ.baseChange L z = (1 ⊗ₜ[K] y) * z - z * (1 ⊗ₜ[K] x) := by
    intro z
    induction z with
    | zero => simp
    | add a b ha hb => rw [map_add, ha, hb]; noncomm_ring
    | tmul a d =>
      simp [Φ, LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_sub]
  by_contra hc
  push_neg at hc
  have hk : LinearMap.ker Φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc0
    by_contra h0
    exact hc c h0 (by
      have : y * c - c * x = 0 := hc0
      rw [sub_eq_zero] at this; exact this.symm)
  have hdet : Φ.det ≠ 0 := fun h0 => (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' hk
  have hu : IsUnit (Φ.baseChange L) := by
    rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_baseChange]
    exact (IsUnit.mk0 _ hdet).map _
  have : Φ.baseChange L (ψ.symm X) = 0 := by
    rw [hΦ]
    apply ψ.injective
    rw [map_sub, map_mul, map_mul, ψ.apply_symm_apply, hX, map_zero, sub_self]
  exact X0 (by
    have := (Module.End.isUnit_iff _).1 hu |>.1 (this.trans (map_zero _).symm)
    rw [← ψ.apply_symm_apply X, this, map_zero])

end SimpleTraceFormula.Div
end
section
open scoped TensorProduct
open Matrix Polynomial
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {E : Type} [Field E] (B : Type) [Ring B] [Algebra E B]
def HasMatrixRepresentation (n : ℕ) {K : Type} [CommRing K] (φ : E →+* K) : Prop :=
  ∃ ρ : B →+* Matrix (Fin n) (Fin n) K, ∀ e, ρ (algebraMap E B e) = scalar _ (φ e)
variable {B} {n : ℕ} {K : Type}
theorem HasMatrixRepresentation.map [CommRing K] {K' : Type} [CommRing K'] {φ : E →+* K} (ψ : K →+* K') (h : HasMatrixRepresentation B n φ) :
    HasMatrixRepresentation B n (ψ.comp φ) := by
  obtain ⟨ρ, h⟩ := h
  refine ⟨ψ.mapMatrix.comp ρ, fun e => ?_⟩
  simp [h, Matrix.diagonal_map]
variable [Field K]
theorem of_mod {φ : E →+* K} {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : B →+* Module.End K V) (h : ∀ e v, ρ (algebraMap E B e) v = φ e • v) (hd : Module.finrank K V = n) :
    HasMatrixRepresentation B n φ := by
  let b := Module.finBasisOfFinrankEq K V hd
  refine ⟨(algEquivMatrix b).toRingEquiv.toRingHom.comp ρ, fun e => ?_⟩
  have : ρ (algebraMap E B e) = algebraMap K _ (φ e) := LinearMap.ext (h e)
  change algEquivMatrix b (ρ _) = _
  rw [this, AlgEquiv.commutes]; rfl
theorem of_sub {φ : E →+* K} {V : Type} [AddCommGroup V] [Module K V] [Module.Finite K V]
    (ρ : B →+* Module.End K V) (h : ∀ e v, ρ (algebraMap E B e) v = φ e • v) (W : Submodule K V)
    (hW : ∀ b, ∀ v ∈ W, ρ b v ∈ W) (hd : Module.finrank K W = n) : HasMatrixRepresentation B n φ := by
  refine of_mod (V := W) ⟨⟨⟨fun b => (ρ b).restrict (hW b), ?_⟩, ?_⟩, ?_, ?_⟩ ?_ hd
  · ext; simp
  · intros; ext; simp
  · ext; simp
  · intros; ext; simp
  · intro e v; ext; simpa using h e v
noncomputable def col (K : Type) [CommRing K] {M : Type} [CommRing M] [Algebra K M]
    (ρ : B →+* Matrix (Fin n) (Fin n) M) : B →+* Module.End K (Fin n → M) where
  toFun b := (toLin' (ρ b)).restrictScalars K
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
theorem col_apply (K : Type) [CommRing K] {M : Type} [CommRing M] [Algebra K M]
    (ρ : B →+* Matrix (Fin n) (Fin n) M) (b v) : col K ρ b v = ρ b *ᵥ v := rfl
theorem scal_mulVec {M : Type} [CommRing M] (a : M) (v : Fin n → M) : scalar (Fin n) a *ᵥ v = a • v := by
  ext; simp [mulVec_diagonal]
theorem HasMatrixRepresentation.res {φ : E →+* K} {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M]
    (h : HasMatrixRepresentation B n ((algebraMap K M).comp φ)) : HasMatrixRepresentation B (n * Module.finrank K M) φ := by
  obtain ⟨ρ, h⟩ := h
  refine of_mod (col K ρ) (fun e v => ?_) (by simp [Module.finrank_pi_fintype])
  rw [col_apply, h, scal_mulVec]; simp
theorem ext_rho {R : Type} [CommRing R] [Algebra E K] [Algebra K R] (ρ : B →+* Matrix (Fin n) (Fin n) R)
    (h : ∀ e, ρ (algebraMap E B e) = scalar _ (algebraMap K R (algebraMap E K e))) :
    ∃ ψ : K ⊗[E] B →ₐ[K] Matrix (Fin n) (Fin n) R, ∀ b, ψ (1 ⊗ₜ b) = ρ b := by
  letI : Algebra E R := ((algebraMap K R).comp (algebraMap E K)).toAlgebra
  haveI : IsScalarTower E K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let F : B →ₐ[E] Matrix (Fin n) (Fin n) R := { ρ with commutes' := h }
  exact ⟨F.liftEquiv E K B _, fun b => by simp [F]⟩
theorem of_alg [Algebra E K] (ψ : K ⊗[E] B →ₐ[K] Matrix (Fin n) (Fin n) K) : HasMatrixRepresentation B n (algebraMap E K) := by
  refine ⟨ψ.toRingHom.comp (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom, fun e => ?_⟩
  change ψ (1 ⊗ₜ algebraMap E B e) = _
  rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply E K, ψ.commutes]; rfl
theorem rp_finrank_of_baseChange_module [Algebra E K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V] [Module (K ⊗[E] B) V]
    [IsScalarTower K (K ⊗[E] B) V] : HasMatrixRepresentation B (Module.finrank K V) (algebraMap E K) :=
  of_alg ((algEquivMatrix (Module.finBasis K V)).toAlgHom.comp (Algebra.lsmul K K V))
theorem exists_linearEquiv_pi_simple (A V S : Type) [Ring A] [IsSimpleRing A] [IsArtinianRing A] [AddCommGroup V] [Module A V]
    [AddCommGroup S] [Module A S] [IsSimpleModule A S] [Module.Finite A V] : ∃ k, Nonempty (V ≃ₗ[A] Fin k → S) := by
  let e0 := LinearEquiv.ofInjective (LinearMap.inr A V S) LinearMap.inr_injective
  have := e0.symm.isSimpleModule_iff.2 ‹_›
  have t : IsIsotypicOfType A (V × S) S := (IsSimpleRing.isIsotypic A (V × S) _).of_linearEquiv_type e0.symm
  exact (t.of_injective (LinearMap.inl _ _ S) LinearMap.inl_injective).linearEquiv_fun
section div
variable {D : Type} [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D]
theorem iso [Algebra E K] (hn : 0 < n) (hd : Module.finrank E D = n ^ 2) (ρ : D →+* Matrix (Fin n) (Fin n) K)
    (h : ∀ e, ρ (algebraMap E D e) = scalar _ (algebraMap E K e)) :
    ∃ ψ : K ⊗[E] D ≃ₐ[K] Matrix (Fin n) (Fin n) K, ∀ b, ψ (1 ⊗ₜ b) = ρ b := by
  obtain ⟨G, hG⟩ := ext_rho (K := K) ρ h
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := E) (B := D) K
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hi : Function.Injective G := G.toRingHom.injective
  have hs : Function.Surjective G :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := G.toLinearMap) (by
      simp [Module.finrank_baseChange, hd, Module.finrank_matrix, sq])).1 hi
  exact ⟨AlgEquiv.ofBijective G ⟨hi, hs⟩, hG⟩
theorem index (D : Type) [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D] (φ : E →+* K) :
    ∃ s, ∀ m, HasMatrixRepresentation D m φ ↔ s ∣ m := by
  letI := φ.toAlgebra
  have := DefiniteUnitaryGroup.isSimpleRing_baseChange (E := E) (B := D) K
  have : IsArtinianRing (K ⊗[E] D) := IsArtinianRing.of_finite K _
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule (K ⊗[E] D) (K ⊗[E] D))
  have : IsSimpleModule (K ⊗[E] D) S := isSimpleModule_iff_isAtom.2 hS
  have : Module.Finite K S := Module.Finite.of_injective (S.subtype.restrictScalars K) S.injective_subtype
  refine ⟨Module.finrank K S, fun m => ⟨fun ⟨ρ, h⟩ => ?_, fun ⟨k, hk⟩ => ?_⟩⟩
  · obtain ⟨G, -⟩ := ext_rho (K := K) ρ h
    letI : Module (K ⊗[E] D) (Fin m → K) := Module.compHom _ G.toRingHom
    have : IsScalarTower K (K ⊗[E] D) (Fin m → K) := ⟨fun a x v => by
      change G (a • x) *ᵥ v = a • (G x *ᵥ v)
      rw [map_smul, smul_mulVec]⟩
    have : Module.Finite (K ⊗[E] D) (Fin m → K) := Module.Finite.of_restrictScalars_finite K _ _
    obtain ⟨k, ⟨e⟩⟩ := exists_linearEquiv_pi_simple (K ⊗[E] D) (Fin m → K) S
    have := (e.restrictScalars K).finrank_eq
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at this
    exact this ▸ Dvd.intro_left _ rfl
  · have := rp_finrank_of_baseChange_module (E := E) (B := D) (K := K) (Fin k → S)
    rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
      ← hk] at this
theorem gcd {φ : E →+* K} (h : ∀ p, p.Prime → ∃ m, ¬ p ∣ m ∧ HasMatrixRepresentation D (n * m) φ) (hn : 0 < n) : HasMatrixRepresentation D n φ := by
  obtain ⟨s, hs⟩ := index D φ
  rw [hs]
  obtain ⟨t, ht⟩ := Nat.gcd_dvd_left s n
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right s n
  have g0 : 0 < s.gcd n := Nat.gcd_pos_of_pos_right _ hn
  by_cases t1 : t = 1
  · rw [t1, mul_one] at ht; rw [ht]; exact Nat.gcd_dvd_right _ _
  obtain ⟨p, hp, hpt⟩ := Nat.exists_prime_and_dvd t1
  obtain ⟨m, h1, h2⟩ := h p hp
  have c : t.Coprime r := by
    have := Nat.coprime_div_gcd_div_gcd g0
    rwa [Nat.div_eq_of_eq_mul_right g0 ht, Nat.div_eq_of_eq_mul_right g0 hr] at this
  have h3 : s.gcd n * t ∣ s.gcd n * (r * m) := by rw [← ht, ← mul_assoc, ← hr]; exact (hs _).1 h2
  exact absurd (hpt.trans (c.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left g0 h3))) h1
theorem eigen [CharZero E] [Algebra E K] (hd : Module.finrank E D = n ^ 2) (x : K ⊗[E] D) (q : K[X])
    (hq : DefiniteUnitaryGroup.IsPrd n K x q) (hs : q.Separable) (α : K) (hα : q.IsRoot α) : HasMatrixRepresentation D n (algebraMap E K) := by
  classical
  let ρ : D →+* Module.End K (K ⊗[E] D) := (Algebra.lmul K _).toRingHom.comp
    (Algebra.TensorProduct.includeRight (R := E) (A := K)).toRingHom
  refine of_sub ρ (fun e v => ?_) (Module.End.maxGenEigenspace (LinearMap.mulRight K x) α) (fun b => ?_) ?_
  · change (1 ⊗ₜ algebraMap E D e) * v = _
    rw [← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply E K, Algebra.smul_def]
  · refine Module.End.mapsTo_maxGenEigenspace_of_comm ?_ α
    exact LinearMap.ext fun v => mul_assoc _ _ _
  · rw [LinearMap.finrank_maxGenEigenspace_eq, DefiniteUnitaryGroup.charpoly_mulRight_eq_charpoly_mulLeft hd, ← hq.2, ← count_roots, roots_pow, Multiset.count_nsmul,
      Multiset.count_eq_one_of_mem (nodup_roots hs) ((mem_roots hq.1.ne_zero).2 hα), mul_one]
end div
theorem comm {D V : Type} [DivisionRing D] [Algebra K D] [FiniteDimensional K D] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (ρ : D →+* Module.End K V) (h : ∀ e v, ρ (algebraMap K D e) v = e • v)
    (hd : Module.finrank K V = Module.finrank K D) {C : Type} [Ring C] (κ : C →+* Module.End K V)
    (hc : ∀ c d, κ c * ρ d = ρ d * κ c) :
    ∃ F : C →+* Dᵐᵒᵖ, ∀ c e, (∀ v, κ c v = e • v) → F c = algebraMap K _ e := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (hd ▸ Module.finrank_pos)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let f : D →ₗ[K] V := ⟨⟨fun d => ρ d v, by simp⟩, fun a d => by simp [Algebra.smul_def, h]⟩
  have hi : Function.Injective f := (injective_iff_map_eq_zero f).2 fun d h0 => by_contra fun d0 => hv (by
    have : ρ (d⁻¹ * d) v = 0 := by rw [map_mul]; exact (congrArg (ρ d⁻¹) h0).trans (map_zero _)
    simpa [d0] using this)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).1 hi
  choose g hg using fun c => hs (κ c v)
  have hg' : ∀ c, ρ (g c) v = κ c v := hg
  have ex : ∀ a b : D, ρ a v = ρ b v → a = b := fun a b e => hi e
  refine ⟨⟨⟨⟨fun c => .op (g c), ?_⟩, fun a b => ?_⟩, ?_, fun a b => ?_⟩, fun c e he => ?_⟩
  · exact congrArg _ (ex _ 1 (by simp [hg']))
  · refine congrArg MulOpposite.op (ex _ (g b * g a) ?_)
    rw [hg', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg' a, ← hg' b, ← Module.End.mul_apply, hc]; rfl
  · exact congrArg _ (ex _ 0 (by simp [hg']))
  · exact congrArg MulOpposite.op (ex _ (g a + g b) (by simp [hg']))
  · exact congrArg MulOpposite.op (ex _ (algebraMap K D e) (by rw [hg', he, h]))
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped TensorProduct
open Matrix Polynomial DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {n : ℕ}
theorem exists_skolemNoether_det_ne_zero {K R : Type} [CommRing K] [Field R] (c : K →+* R) (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) K →+* Matrix (Fin n) (Fin n) R) (z : Fin n) :
    ∃ X : Matrix (Fin n) (Fin n) R, (∑ j, φ (single j z 1) * X * single z j 1).det ≠ 0 := by
  have h1 : φ (single z z 1) ≠ 0 := fun h => by
    have : Nonempty (Fin n) := ⟨z⟩
    have e : (1 : Matrix (Fin n) (Fin n) K) = ∑ j, single j z 1 * single z z 1 * single z j 1 := by
      simp [single_mul_single_same, sum_single_one]
    have := congrArg φ e
    rw [map_one, map_sum] at this
    simp only [map_mul, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
    exact one_ne_zero this
  obtain ⟨i, k, hk⟩ : ∃ i k, φ (single z z 1) i k ≠ 0 := by
    by_contra! h; exact h1 (Matrix.ext h)
  refine ⟨single k z 1, fun h => ?_⟩
  obtain ⟨v, hv, h0⟩ := exists_mulVec_eq_zero_iff.2 h
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  have e := congrArg (φ (single z j 1) *ᵥ ·) h0
  simp only [mulVec_mulVec, mulVec_zero, Finset.mul_sum, ← mul_assoc, ← map_mul] at e
  rw [Finset.sum_eq_single j (fun b _ hb => by rw [single_mul_single_of_ne _ _ _ _ hb.symm]; simp) (by simp)] at e
  have := congrFun e i
  simp only [single_mul_single_same, mul_assoc, mul_one, ← mulVec_mulVec, single_mulVec, one_mul] at this
  simp [mulVec, dotProduct, Function.update_apply, hk] at this
  exact hj this
theorem sn {K R : Type} [CommRing K] [CommRing R] [Algebra K R] [Finite (MaximalSpectrum R)] (hn : 0 < n)
    (φ : Matrix (Fin n) (Fin n) K →ₐ[K] Matrix (Fin n) (Fin n) R) :
    ∃ g : (Matrix (Fin n) (Fin n) R)ˣ, ∀ A, g.val * A.map (algebraMap K R) = φ A * g.val := by
  let z : Fin n := ⟨0, hn⟩
  have h : ∀ m : MaximalSpectrum R, ∃ X : Matrix (Fin n) (Fin n) (R ⧸ m.1),
      (∑ j, (φ (single j z 1)).map (Ideal.Quotient.mk m.1) * X * single z j 1).det ≠ 0 := fun m => by
    have := m.2
    let := Ideal.Quotient.field m.1
    exact exists_skolemNoether_det_ne_zero ((Ideal.Quotient.mk m.1).comp (algebraMap K R)) hn
      ((Ideal.Quotient.mk m.1).mapMatrix.comp φ.toRingHom) z
  choose X hX using h
  have hc : Pairwise (Function.onFun IsCoprime fun m : MaximalSpectrum R => m.1) := fun a b h =>
    MaximalSpectrum.isCoprime_of_ne h
  choose Y hY using fun i j => Ideal.pi_quotient_surjective hc (fun m => X m i j)
  let g : Matrix (Fin n) (Fin n) R := ∑ j, φ (single j z 1) * Matrix.of Y * single z j 1
  have hg : IsUnit g := by
    rw [isUnit_iff_isUnit_det]
    by_contra hu
    obtain ⟨m, hm, h⟩ := exists_max_ideal_of_mem_nonunits hu
    refine hX ⟨m, hm⟩ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem.2 h, RingHom.map_det]
    congr 1
    simp only [g, map_sum, map_mul, RingHom.mapMatrix_apply, map_single, map_one]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2; ext a b; exact (hY a b ⟨m, hm⟩).symm
  refine ⟨hg.unit, fun A => ?_⟩
  rw [hg.unit_spec]
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add p q hp hq => simp [Matrix.map_add, mul_add, add_mul, hp, hq]
  | h_std_basis a b x =>
    simp only [g, Finset.sum_mul, Finset.mul_sum, ← mul_assoc, ← map_mul, map_single]
    rw [Finset.sum_eq_single a (fun c _ hb => by rw [mul_assoc, single_mul_single_of_ne _ _ _ _ hb]; simp) (by simp),
      Finset.sum_eq_single b (fun c _ hb => by rw [single_mul_single_of_ne _ _ _ _ hb.symm]; simp) (by simp),
      mul_assoc, single_mul_single_same, single_mul_single_same, one_mul, mul_one,
      show single a z x = x • single a z 1 by simp, map_smul, smul_mul_assoc, smul_mul_assoc, ← mul_smul_comm]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.smul_single x z b (1 : R)).symm
def cc {R : Type} [CommRing R] (s : R →+* R) (h : Matrix (Fin n) (Fin n) R) : ℕ → Matrix (Fin n) (Fin n) R
  | 0 => 1
  | i + 1 => h * (cc s h i).map s
section
variable {R R' : Type} [CommRing R] [CommRing R'] {s : R →+* R} {h : Matrix (Fin n) (Fin n) R}
theorem cc_map {s' : R' →+* R'} (ι : R →+* R') (e : ∀ x, ι (s x) = s' (ι x)) (i : ℕ) :
    cc s' (h.map ι) i = (cc s h i).map ι := by
  induction i with
  | zero => simp [cc]
  | succ i ih => simp only [cc, ih, Matrix.map_mul, map_map]; congr 2; exact funext fun x => (e x).symm
theorem cc_comm {A : Matrix (Fin n) (Fin n) R} (H : A * h = h * A.map s) (i : ℕ) :
    A * cc s h i = cc s h i * A.map (s ^ i) := by
  induction i with
  | zero => simp [cc]
  | succ i ih => simp only [cc]; rw [← mul_assoc, H, mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, mul_assoc,
      map_map, pow_succ']; rfl
theorem cc_succ (i : ℕ) : cc s h (i + 1) = cc s h i * h.map (s ^ i) := by
  induction i with
  | zero => simp [cc]
  | succ i ih => rw [cc, ih, Matrix.map_mul, ← mul_assoc, map_map, pow_succ' s]; rw [← cc, ih]; rfl
theorem cc_conj (g : (Matrix (Fin n) (Fin n) R)ˣ) (i : ℕ) :
    g.val * cc s (g⁻¹.val * h * g.val.map s) i = cc s h i * g.val.map (s ^ i) := by
  induction i with
  | zero => simp [cc]
  | succ i ih =>
    simp only [cc]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, g.mul_inv, one_mul, mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul,
      mul_assoc, map_map, pow_succ']; rfl
theorem cc_scal (y : R) (i : ℕ) : cc s (y • h) i = (∏ j ∈ Finset.range i, s^[j] y) • cc s h i := by
  induction i with
  | zero => simp [cc]
  | succ i ih =>
    rw [cc, ih, cc, show ((∏ j ∈ Finset.range i, s^[j] y) • cc s h i).map s =
      s (∏ j ∈ Finset.range i, s^[j] y) • (cc s h i).map s by ext; simp, mul_smul_comm, smul_mul_assoc, smul_smul,
      map_prod, Finset.prod_range_succ' (fun j => s^[j] y)]
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
theorem cc_one (i : ℕ) : cc s (1 : Matrix (Fin n) (Fin n) R) i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [cc, ih]
theorem cc_unit (H : IsUnit h) (i : ℕ) : IsUnit (cc s h i) := by
  induction i with
  | zero => exact isUnit_one
  | succ i ih => exact H.mul (ih.map s.mapMatrix)
variable (K : Type) [CommRing K] [Algebra K R]
noncomputable def SemilinearOperator (s : R →ₐ[K] R) (h : Matrix (Fin n) (Fin n) R) : Module.End K (Fin n → R) :=
  (toLin' h).restrictScalars K * s.toLinearMap.compLeft _
theorem UU_apply_eq_mulVec_comp (s : R →ₐ[K] R) (v) : SemilinearOperator K s h v = h *ᵥ (s ∘ v) := rfl
theorem UU_pow_apply_eq_mulVec_iterate (s : R →ₐ[K] R) (i v) : (SemilinearOperator K s h ^ i) v = cc (s : R →+* R) h i *ᵥ (s^[i] ∘ v) := by
  induction i with
  | zero => simp [cc]
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, ih, UU_apply_eq_mulVec_comp, cc, ← mulVec_mulVec, Function.iterate_succ']
    congr 1; ext j; exact (s : R →+* R).map_mulVec _ _ _
theorem semilinearOperator_mulVec_comm (s : R →ₐ[K] R) {A : Matrix (Fin n) (Fin n) R} (H : A * h = h * A.map s) (v) :
    SemilinearOperator K s h (A *ᵥ v) = A *ᵥ SemilinearOperator K s h v := by
  rw [UU_apply_eq_mulVec_comp, UU_apply_eq_mulVec_comp, mulVec_mulVec, H, ← mulVec_mulVec]
  congr 1; ext j; exact (s : R →+* R).map_mulVec _ _ _
theorem UU_smul_semilinear (s : R →ₐ[K] R) (x : R) (v) : SemilinearOperator K s h (x • v) = s x • SemilinearOperator K s h v := by
  rw [UU_apply_eq_mulVec_comp, UU_apply_eq_mulVec_comp, ← mulVec_smul]; congr 1; ext; simp
end
theorem schur {E K R B : Type} [Field E] [Field K] [CommRing R] [Ring B] [Algebra E B] [Algebra E K] [Algebra K R]
    (ψ : K ⊗[E] B ≃ₐ[K] Matrix (Fin n) (Fin n) K) (h : Matrix (Fin n) (Fin n) R)
    (H : ∀ b, (ψ (1 ⊗ₜ b)).map (algebraMap K R) * h = h * (ψ (1 ⊗ₜ b)).map (algebraMap K R)) :
    ∃ a, h = scalar _ a := by
  have : ∀ x, (ψ x).map (algebraMap K R) * h = h * (ψ x).map (algebraMap K R) := fun x => by
    induction x with
    | zero => simp
    | add x y hx hy => simp [Matrix.map_add, mul_add, add_mul, hx, hy]
    | tmul k b =>
      rw [show k ⊗ₜ[E] b = k • (1 ⊗ₜ b) by simp [TensorProduct.smul_tmul'], map_smul,
        Matrix.map_smul _ _ (fun _ => by simp [Algebra.smul_def]), smul_mul_assoc, H, mul_smul_comm]
  obtain ⟨a, ha⟩ := (mem_range_scalar_iff_commute_single' (M := h)).2 fun i j =>
    (by simpa using this (ψ.symm (single i j 1)) : single i j (1 : R) * h = h * single i j 1)
  exact ⟨a, ha.symm⟩
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped TensorProduct
open Matrix Polynomial DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {n : ℕ}
theorem desc {E K R B G : Type} [Field E] [Field K] [CharZero K] [CommRing R] [Ring B] [Algebra E B] [Algebra K R]
    [Module.Finite K R] {φ : E →+* K} (s : R →ₐ[K] R) {d : ℕ} (hd : Module.finrank K R = d) (d0 : 0 < d) [Fintype G]
    (c b : G → R) (hcb : ∀ i : Fin d, ∑ j, c j * s^[i] (b j) = if i = ⟨0, d0⟩ then 1 else 0) (hs : ∀ x, s^[d] x = x)
    (ρ : B →+* Matrix (Fin n) (Fin n) R) (hρ : ∀ e, ρ (algebraMap E B e) = scalar _ (algebraMap K R (φ e)))
    (h : Matrix (Fin n) (Fin n) R) (H : ∀ x, ρ x * h = h * (ρ x).map s) (h1 : cc (s : R →+* R) h d = 1) :
    HasMatrixRepresentation B n φ := by
  set U := SemilinearOperator K s h
  have Ud : U ^ d = 1 := LinearMap.ext fun v => by
    rw [UU_pow_apply_eq_mulVec_iterate, h1, one_mulVec]; ext; exact hs _
  have Us : ∀ i x v, (U ^ i) (x • v) = s^[i] x • (U ^ i) v := fun i x v => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', Module.End.mul_apply, ih, UU_smul_semilinear, Function.iterate_succ_apply']; rfl
  let ι : R → Module.End K (Fin n → R) := fun x => (LinearMap.lsmul R _ x).restrictScalars K
  have tr : ∀ i : Fin d, i ≠ ⟨0, d0⟩ → LinearMap.trace K _ (U ^ (i : ℕ)) = 0 := fun i hi => by
    have e1 : U ^ (i : ℕ) = ∑ j, ι (b j) * (ι (c j) * U ^ (i : ℕ)) := LinearMap.ext fun v => by
      have := hcb ⟨0, d0⟩
      simp only [Function.iterate_zero, id, if_true] at this
      simp [ι, smul_smul, ← Finset.sum_smul, mul_comm (b _), this]
    have hz : ∑ j, s^[i] (b j) * c j = 0 := by simpa [mul_comm, hi] using hcb i
    have e2 : ∑ j, ι (c j) * U ^ (i : ℕ) * ι (b j) = 0 := LinearMap.ext fun v => by
      simp [ι, Us, smul_smul, ← Finset.sum_smul, hz]
    rw [e1, map_sum]
    simp only [LinearMap.trace_mul_comm K (ι (b _))]
    rw [← map_sum, e2, map_zero]
  let T := ∑ i ∈ Finset.range d, U ^ i
  have UT : U * T = T := by
    have := mul_geom_sum U d
    rwa [Ud, sub_self, sub_mul, one_mul, sub_eq_zero] at this
  have d1 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
  let W := LinearMap.ker (U - 1)
  have mW : ∀ v, v ∈ W ↔ U v = v := fun v => by simp [W, sub_eq_zero]
  have pr : LinearMap.IsProj W ((d : K)⁻¹ • T) := ⟨fun v => W.smul_mem _ ((mW _).2 (DFunLike.congr_fun UT v)),
    fun v hv => by
      have : ∀ i, (U ^ i) v = v := fun i => by
        rw [Module.End.pow_apply]; exact Function.iterate_fixed ((mW v).1 hv) i
      simp [T, this, ← Nat.cast_smul_eq_nsmul K, smul_smul, d1]⟩
  refine of_sub (col K ρ) (fun e v => ?_) W (fun x v hv => ?_) ?_
  · rw [col_apply, hρ, scal_mulVec]; simp
  · rw [mW, col_apply, semilinearOperator_mulVec_comm K s (H x), (mW v).1 hv]
  · have := pr.trace
    rw [map_smul, show T = ∑ i : Fin d, U ^ (i : ℕ) from Finset.sum_range _, map_sum,
      Finset.sum_eq_single ⟨0, d0⟩ (fun i _ => tr i) (by simp)] at this
    simp only [pow_zero, LinearMap.trace_one, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hd, Nat.cast_mul] at this
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ d1, mul_one] at this
    exact Nat.cast_injective (R := K) this.symm
variable {E F M D : Type} [Field E] [Field F] [Field M] [Algebra F M] [FiniteDimensional F M] [IsGalois F M]
  [DivisionRing D] [Algebra E D] [FiniteDimensional E D] [Algebra.IsCentral E D] {φ : E →+* F}
  {σ : M ≃ₐ[F] M} (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (hn : 0 < n) (hd : Module.finrank E D = n ^ 2)
include hσ hn hd
theorem dat (ρ : D →+* Matrix (Fin n) (Fin n) M) (hρ : ∀ e, ρ (algebraMap E D e) = scalar _ (algebraMap F M (φ e))) :
    ∃ (h : Matrix (Fin n) (Fin n) M) (a : F), a ≠ 0 ∧ (∀ x, ρ x * h = h * (ρ x).map σ) ∧
      cc (σ : M →+* M) h (Module.finrank F M) = scalar _ (algebraMap F M a) := by
  let : Algebra E M := ((algebraMap F M).comp φ).toAlgebra
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ψ, hψ⟩ := iso (K := M) hn hd ρ hρ
  obtain ⟨ψ', hψ'⟩ := ext_rho (E := E) (K := M) (R := M) ((σ : M →+* M).mapMatrix.comp ρ) fun e => by
    rw [RingHom.comp_apply, RingHom.mapMatrix_apply, hρ, scalar_apply, diagonal_map (map_zero _)]
    simp only [RingHom.coe_coe, AlgEquiv.commutes]; rfl
  obtain ⟨g, hg⟩ := sn hn (ψ'.comp ψ.symm.toAlgHom)
  have H : ∀ x, ρ x * g⁻¹.val = g⁻¹.val * (ρ x).map σ := fun x => by
    have := hg (ψ (1 ⊗ₜ x))
    rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply, hψ', hψ] at this
    have t : g.val * ρ x = (ρ x).map σ * g.val := by simpa using this
    calc ρ x * g⁻¹.val = g⁻¹.val * (g.val * ρ x) * g⁻¹.val := by simp [← mul_assoc]
      _ = g⁻¹.val * (ρ x).map σ := by rw [t]; simp [mul_assoc]
  have sd : (σ : M →+* M) ^ Module.finrank F M = 1 := by
    ext x
    rw [RingHom.coe_pow, ← ord rfl hσ]
    change (σ : M → M)^[_] x = x
    rw [← AlgEquiv.coe_pow, pow_orderOf_eq_one]; rfl
  obtain ⟨a, ha⟩ := schur (R := M) ψ (cc (σ : M →+* M) g⁻¹.val (Module.finrank F M)) fun x => by
    have := cc_comm (s := (σ : M →+* M)) (H x) (Module.finrank F M)
    rw [sd] at this
    simpa [hψ] using this
  have e : σ a = a := by
    have := cc_succ (s := (σ : M →+* M)) (h := g⁻¹.val) (Module.finrank F M)
    rw [cc, sd, ha, RingHom.coe_one, Matrix.map_id, scalar_commute a (Commute.all a) g⁻¹.val, Units.mul_right_inj] at this
    simpa using congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩
  obtain ⟨a, rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := F) a).2 fun τ => by
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer _ a)).2 e (hσ τ)
  refine ⟨_, a, fun a0 => ?_, H, ha⟩
  have := cc_unit (s := (σ : M →+* M)) (h := g⁻¹.val) g⁻¹.isUnit (Module.finrank F M)
  rw [ha, a0, map_zero, map_zero] at this
  exact not_isUnit_zero this
theorem key (h : HasMatrixRepresentation D n ((algebraMap F M).comp φ)) : ∃ a : F, a ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] [Algebra F K],
    (HasMatrixRepresentation D n ((algebraMap F K).comp φ) ↔ ∃ y : K ⊗[F] M, Algebra.norm K y = algebraMap F K a) := by
  obtain ⟨ρ, hρ⟩ := h
  obtain ⟨h, a, a0, H, ha⟩ := dat hσ hn hd ρ hρ
  refine ⟨a, a0, fun K _ _ _ => ?_⟩
  let ι : M →+* K ⊗[F] M := Algebra.TensorProduct.includeRight.toRingHom
  let s := T K σ
  have ιs : ∀ x, ι ((σ : M →+* M) x) = (s : K ⊗[F] M →+* K ⊗[F] M) (ι x) := fun _ => rfl
  have ιa : ∀ x, ι (algebraMap F M x) = algebraMap K _ (algebraMap F K x) := fun x => by
    rw [← IsScalarTower.algebraMap_apply]; exact (Algebra.TensorProduct.includeRight (R := F)).commutes x
  let ρ' := ι.mapMatrix.comp ρ
  have hρ' : ∀ e, ρ' (algebraMap E D e) = scalar _ (algebraMap K _ (((algebraMap F K).comp φ) e)) := fun e => by
    simp [ρ', hρ, Matrix.diagonal_map, ιa]
  have H' : ∀ x, ρ' x * h.map ι = h.map ι * (ρ' x).map s := fun x => by
    change (ρ x).map ι * _ = _ * ((ρ x).map ι).map s
    rw [← Matrix.map_mul, H, Matrix.map_mul]; rfl
  have ha' : cc (s : K ⊗[F] M →+* K ⊗[F] M) (h.map ι) (Module.finrank F M) = scalar _ (algebraMap K _ (algebraMap F K a)) := by
    rw [cc_map ι ιs, ha]; simp [Matrix.diagonal_map, ιa]
  have hs : ∀ x, s^[Module.finrank F M] x = x := fun x => by
    rw [T_pow, ← ord rfl hσ, pow_orderOf_eq_one, ← pow_zero σ, ← T_pow]; rfl
  constructor
  · rintro ⟨τ, hτ⟩
    let : Algebra E K := ((algebraMap F K).comp φ).toAlgebra
    obtain ⟨ψ, hψ⟩ := iso (K := K) hn hd τ hτ
    obtain ⟨ψ', hψ'⟩ := ext_rho (K := K) ρ' hρ'
    have : IsArtinianRing (K ⊗[F] M) := IsArtinianRing.of_finite K _
    obtain ⟨g, hg⟩ := sn hn (ψ'.comp ψ.symm.toAlgHom)
    have hg' : ∀ x, g.val * (ψ (1 ⊗ₜ x)).map (algebraMap K _) = ρ' x * g.val := fun x => by simpa [hψ'] using hg (ψ (1 ⊗ₜ x))
    obtain ⟨y, hy⟩ := schur ψ (g⁻¹.val * h.map ι * g.val.map (s : K ⊗[F] M →+* K ⊗[F] M)) fun x => by
      have e : ((ψ (1 ⊗ₜ x)).map (algebraMap K _)).map (s : K ⊗[F] M →+* K ⊗[F] M) = (ψ (1 ⊗ₜ x)).map (algebraMap K _) := by
        ext i j; exact s.commutes _
      rw [mul_assoc, mul_assoc, mul_assoc, Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, hg', mul_assoc,
        Units.mul_inv_cancel_left, ← mul_assoc, H', mul_assoc, ← e, ← Matrix.map_mul, hg', Matrix.map_mul]; rfl
    have := cc_conj (s := (s : K ⊗[F] M →+* K ⊗[F] M)) (h := h.map ι) g (Module.finrank F M)
    rw [hy, ha', show g.val.map ((s : K ⊗[F] M →+* K ⊗[F] M) ^ Module.finrank F M) = g.val by
      ext i j; rw [map_apply, RingHom.coe_pow]; exact hs _, scalar_commute _ (Commute.all _) g.val,
      Units.mul_right_inj, show scalar (Fin n) y = y • 1 by simp [smul_one_eq_diagonal], cc_scal, cc_one] at this
    refine ⟨y, (algebraMap K (K ⊗[F] M)).injective ?_⟩
    rw [norm_eq' K rfl hσ]
    simpa using congrFun (congrFun this ⟨0, hn⟩) ⟨0, hn⟩
  · rintro ⟨y, hy⟩
    have e := norm_eq' K rfl hσ y
    rw [hy] at e
    have d0 : 0 < Module.finrank F M := Module.finrank_pos
    have u : IsUnit y := by
      have := (IsUnit.mk0 _ ((map_ne_zero (algebraMap F K)).2 a0)).map (algebraMap K (K ⊗[F] M))
      rw [e, IsUnit.prod_iff] at this
      exact this 0 (Finset.mem_range.2 d0)
    obtain ⟨z, hz⟩ := u.exists_left_inv
    obtain ⟨c, b, hcb⟩ := exists_sum_mul_iterate_eq_ite K rfl hσ ⟨0, d0⟩
    refine desc s (Module.finrank_baseChange) d0 c b hcb hs ρ' hρ' (z • h.map ι) (fun x => by
      rw [mul_smul_comm, H', smul_mul_assoc]) ?_
    rw [cc_scal, ha', e, show ∀ y, scalar (Fin n) y = y • 1 by simp [smul_one_eq_diagonal], smul_smul,
      ← Finset.prod_mul_distrib, Finset.prod_eq_one, one_smul]
    intro i _
    change s^[i] z * s^[i] y = 1
    rw [← iterate_map_mul, hz, iterate_map_one]
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped TensorProduct IntermediateField
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.Aux
section
variable {E L : Type} [Field E] [Field L] [Algebra E L] {n : ℕ}
  {K C : Type} [Field K] [Algebra E K] [Ring C] [Algebra K C]

noncomputable def lt (j : L →+* C) (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) :
    K ⊗[E] L →ₐ[K] C :=
  letI : Algebra E C := Algebra.compHom C (algebraMap E K)
  haveI : IsScalarTower E K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Algebra.TensorProduct.lift (Algebra.ofId K C) { j with commutes' := hj } fun k _ => Algebra.commutes k _

theorem lt_tmul (j : L →+* C) (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) (k : K) (x : L) :
    lt j hj (k ⊗ₜ x) = algebraMap K C k * j x := by
  letI : Algebra E C := Algebra.compHom C (algebraMap E K)
  haveI : IsScalarTower E K C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift_tmul _ _ _ k x

theorem lt_one (j : L →+* C) (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) (x : L) :
    lt j hj (1 ⊗ₜ x) = j x := by
  simp [lt_tmul]
end

variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] {n : ℕ}
  {K D : Type} [Field K] [Algebra E K] [DivisionRing D] [Algebra K D]

theorem field_of' (hn : Module.finrank E L = n) (j : L →+* D)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K D (algebraMap E K e)) (ζ : L)
    (li : LinearIndependent K fun i : Fin n => j ζ ^ (i : ℕ)) :
    Function.Injective (lt j hj) ∧ IsField (K ⊗[E] L) := by
  let Θ := (lt j hj).toLinearMap
  have hr : n ≤ Module.finrank K (LinearMap.range Θ) := by
    let v : Fin n → LinearMap.range Θ := fun i =>
      ⟨j ζ ^ (i : ℕ), (1 ⊗ₜ ζ) ^ (i : ℕ), by
        simp only [Θ, AlgHom.toLinearMap_apply, map_pow, lt_one]⟩
    have : LinearIndependent K v := LinearIndependent.of_comp (LinearMap.range Θ).subtype li
    simpa using this.fintype_card_le_finrank
  have e := LinearMap.finrank_range_add_finrank_ker Θ
  rw [Module.finrank_baseChange, hn] at e
  have h0 : Module.finrank K (LinearMap.ker Θ) = 0 := by omega
  have inj : Function.Injective (lt j hj) := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h0)
  refine ⟨inj, ?_⟩
  have : IsDomain (K ⊗[E] L) := inj.isDomain (lt j hj : K ⊗[E] L →+* D)
  exact isField_of_isIntegral_of_isField' (R := K) (Field.toIsField K)

theorem field_of (hn : Module.finrank E L = n) (j : L →+* D)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K D (algebraMap E K e)) (ζ : L) [FiniteDimensional K D]
    (hz : (minpoly K (j ζ)).natDegree = n) :
    Function.Injective (lt j hj) ∧ IsField (K ⊗[E] L) :=
  field_of' hn j hj ζ (by subst hz; exact linearIndependent_pow (K := K) (j ζ))

variable [IsGalois E L] {σ : L ≃ₐ[E] L}
theorem same_min (hn : Module.finrank E L = n) (j : L →+* D)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K D (algebraMap E K e)) (ζ : L) [FiniteDimensional K D]
    (hgen : E⟮ζ⟯ = ⊤) (hz : (minpoly K (j ζ)).natDegree = n) (ρ : L →ₐ[E] L) :
    minpoly K (j (ρ ζ)) = minpoly K (j ζ) := by
  obtain ⟨inj, hF⟩ := field_of hn j hj ζ hz
  letI : Field (K ⊗[E] L) := hF.toField
  have hdeg : (minpoly E ζ).natDegree = n := by
    have ie : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
    rw [← IntermediateField.adjoin.finrank ie, hgen, IntermediateField.finrank_top', hn]
  have ie : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
  let f := (minpoly E ζ).map (algebraMap E K)
  have fm : f.Monic := (minpoly.monic ie).map _
  have root : ∀ ρ : L →ₐ[E] L, aeval ((1 : K) ⊗ₜ[E] ρ ζ) f = 0 := fun ρ => by
    have e1 : aeval ((1 : K) ⊗ₜ[E] ρ ζ) f = aeval ((1 : K) ⊗ₜ[E] ρ ζ) (minpoly E ζ) := aeval_map_algebraMap K _ _
    rw [e1]
    have e2 : ((1 : K) ⊗ₜ[E] ρ ζ) = (Algebra.TensorProduct.includeRight : L →ₐ[E] K ⊗[E] L) (ρ ζ) := rfl
    rw [e2, aeval_algHom_apply, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  have e0 : minpoly K ((1 : K) ⊗ₜ[E] ζ) = f := by
    have ii : IsIntegral K ((1 : K) ⊗ₜ[E] ζ) := Algebra.IsIntegral.isIntegral _
    refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic ii) fm (minpoly.dvd _ _ (root (AlgHom.id E L))) ?_).symm
    have := minpoly.algHom_eq (lt j hj) inj ((1 : K) ⊗ₜ[E] ζ)
    rw [lt_one] at this
    rw [← this, hz, natDegree_map, hdeg]
  have fi : Irreducible f := by
    rw [← e0]; exact minpoly.irreducible (Algebra.IsIntegral.isIntegral _)
  have e1 : minpoly K ((1 : K) ⊗ₜ[E] ρ ζ) = f := (minpoly.eq_of_irreducible_of_monic fi (root ρ) fm).symm
  have a1 := minpoly.algHom_eq (lt j hj) inj ((1 : K) ⊗ₜ[E] ρ ζ)
  have a2 := minpoly.algHom_eq (lt j hj) inj ((1 : K) ⊗ₜ[E] ζ)
  rw [lt_one] at a1 a2
  rw [a1, a2, e0, e1]
end SimpleTraceFormula.Aux
end
section
open scoped TensorProduct IntermediateField
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.Aux
variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] {n : ℕ}
  {K D : Type} [NontriviallyNormedField K] [CharZero K] [Algebra E K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]
  [IsGalois E L] {σ : L ≃ₐ[E] L}

theorem pi_ex (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (hd : Module.finrank K D = n ^ 2) (j : L →+* D)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K D (algebraMap E K e)) (ζ : L)
    (hgen : E⟮ζ⟯ = ⊤) (hz : (minpoly K (j ζ)).natDegree = n) :
    IsField (K ⊗[E] L) ∧ ∃ (c : D) (a : K), c ≠ 0 ∧ a ≠ 0 ∧ (∀ x, c * j x = j (σ x) * c) ∧
      (∀ y, c * lt j hj y = lt j hj (T K σ y) * c) ∧ c ^ n = algebraMap K D a := by
  have h0 : 0 < n := hn ▸ Module.finrank_pos
  obtain ⟨inj, hF⟩ := field_of hn j hj ζ hz
  refine ⟨hF, ?_⟩
  have prd : ∀ w : D, (minpoly K w).natDegree = n → IsPrd n K w (minpoly K w) := fun w hw => by
    obtain ⟨i, h1, h2⟩ := Div.exists_isPrd_minpoly_pow h0 hd w
    rw [hw] at h2
    have : i = 1 := Nat.eq_of_mul_eq_mul_right h0 (by omega)
    simpa [this] using h1
  have e := same_min hn j hj ζ hgen hz (σ : L →ₐ[E] L)
  obtain ⟨c, c0, hc⟩ := Div.sn h0 hd (prd _ hz)
    (by have := prd (j (σ ζ)) (by rw [show j (σ ζ) = j ((σ : L →ₐ[E] L) ζ) from rfl, e, hz])
        rwa [show j (σ ζ) = j ((σ : L →ₐ[E] L) ζ) from rfl, e] at this)
  have hx : ∀ x, c * j x = j (σ x) * c := fun x => by
    have hm : x ∈ Algebra.adjoin E {ζ} := by
      have ie : IsIntegral E ζ := Algebra.IsIntegral.isIntegral ζ
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ie.isAlgebraic, hgen]
      trivial
    induction hm using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact hc
    | algebraMap e =>
      rw [AlgEquiv.commutes, hj, Algebra.commutes]
    | add x y _ _ h1 h2 => rw [map_add, map_add, map_add, mul_add, add_mul, h1, h2]
    | mul x y _ _ h1 h2 =>
      rw [map_mul, map_mul, map_mul, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  have hy : ∀ y, c * (lt j hj : K ⊗[E] L →+* D) y = (lt j hj : K ⊗[E] L →+* D) (T K σ y) * c := fun y => by
    induction y with
    | zero => simp
    | add x y h1 h2 => rw [map_add, map_add, map_add, mul_add, add_mul, h1, h2]
    | tmul k x =>
      simp only [RingHom.coe_coe, T_tmul, lt_tmul]
      rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hx, mul_assoc]
  have cu : IsUnit c := IsUnit.mk0 c c0
  let Φ : (Fin n → K ⊗[E] L) →ₗ[K] D :=
    { toFun := Phi n (lt j hj : K ⊗[E] L →+* D) c
      map_add' := map_add _
      map_smul' := fun k f => by
        simp [Phi_apply, Finset.smul_sum] }
  have injΦ : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun f hf =>
    (ideal_case (s := T K σ) hy hF cu (exists_sum_mul_iterate_eq_ite K hn hσ) ⊥ (by change Phi n (lt j hj : K ⊗[E] L →+* D) c f = 0 at hf; simpa using hf)).resolve_right bot_ne_top
  have e2 : Module.finrank K (Fin n → K ⊗[E] L) = Module.finrank K D := by
    simp [Module.finrank_pi_fintype, Module.finrank_baseChange, hn, hd, sq]
  have surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e2).1 injΦ
  have hs : ∀ y, (T K σ)^[n] y = y := fun y => by
    rw [T_pow, ← ord hn hσ, pow_orderOf_eq_one, ← pow_zero σ, ← T_pow]; rfl
  have descentField1 : c ^ n ∈ Subalgebra.center K D := by
    rw [Subalgebra.mem_center_iff]
    intro d
    obtain ⟨f, rfl⟩ := surj d
    change Phi n (lt j hj : K ⊗[E] L →+* D) c f * _ = _ * Phi n (lt j hj : K ⊗[E] L →+* D) c f
    rw [Phi_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, pow_comm hy, hs, mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_comm]
  obtain ⟨a, ha⟩ := Algebra.mem_bot.1 (Algebra.IsCentral.out descentField1)
  refine ⟨c, a, c0, ?_, hx, hy, ha.symm⟩
  rintro rfl
  rw [map_zero] at ha
  exact pow_ne_zero n c0 ha.symm
end SimpleTraceFormula.Aux
end
section
open scoped TensorProduct IntermediateField
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction
namespace SimpleTraceFormula.Aux

theorem fin_of_equiv {K K' V : Type} [Field K] [Field K'] [AddCommGroup V] [Module K V] [Module K' V]
    (c : K' ≃+* K) (h : ∀ (k : K') (v : V), k • v = c k • v) [FiniteDimensional K V] :
    FiniteDimensional K' V ∧ Module.finrank K' V = Module.finrank K V := by
  have e : Module.rank K' V = Module.rank K V := by
    have := rank_eq_of_equiv_equiv (R := K') (R' := K) (M := V) (M₁ := V) c (AddEquiv.refl V) c.bijective
      (fun k v => h k v)
    simpa using this
  refine ⟨?_, by rw [Module.finrank, e]; rfl⟩
  change Module.Finite K' V
  rw [← Module.rank_lt_aleph0_iff, e]
  exact Module.rank_lt_aleph0 K V

section
variable {E L : Type} [Field E] [Field L] [Algebra E L] {K C : Type} [Field K] [Algebra E K] [Ring C]
  [Algebra K C] {σ : L ≃ₐ[E] L}
theorem lt_comm' (j : L →+* C) (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) {U : C}
    (hU : ∀ x, U * j x = j (σ x) * U) (y : K ⊗[E] L) :
    U * (lt j hj : K ⊗[E] L →+* C) y = (lt j hj : K ⊗[E] L →+* C) (T K σ y) * U := by
  induction y with
  | zero => simp
  | add x y h1 h2 => rw [map_add, map_add, map_add, mul_add, add_mul, h1, h2]
  | tmul k x =>
    simp only [RingHom.coe_coe, T_tmul, lt_tmul]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc, hU, mul_assoc]
end

variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L] {n : ℕ}
  {σ : L ≃ₐ[E] L} {B : Type} [Ring B] [Algebra E B] [Nontrivial B] {a : E} {ι : L →ₐ[E] B} {u : B}

theorem iso_norm {K C : Type} [Field K] [Algebra E K] [Ring C] [Nontrivial C] [Algebra K C]
    (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ) (ha : a ≠ 0) (h : Pres n σ a ι u)
    (hK : IsField (K ⊗[E] L)) [FiniteDimensional K C] (hC : Module.finrank K C = n ^ 2) (j : L →+* C)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K C (algebraMap E K e)) {U : C}
    (hU : ∀ x, U * j x = j (σ x) * U) {κ : K} (hκ : U ^ n = algebraMap K C κ) {y : K ⊗[E] L}
    (hy : algebraMap E K a = κ * Algebra.norm K y) : Nonempty (K ⊗[E] B ≃ₐ[K] C) := by
  let J : K ⊗[E] L →+* C := lt j hj
  have hJ := fun y => lt_comm' (σ := σ) j hj hU y
  have hJ1 : ∀ x, J (1 ⊗ₜ x) = j x := lt_one j hj
  have hJa : ∀ k, J (algebraMap K _ k) = algebraMap K C k := fun k => (lt j hj).commutes k
  refine iso_of hn hσ ha h hK hC j hj (U := J y * U) (fun x => ?_) ?_
  · rw [mul_assoc, hU, ← mul_assoc, ← mul_assoc, ← hJ1 (σ x), ← map_mul, ← map_mul, mul_comm y]
  · have hs : ((T K σ : K ⊗[E] L →ₐ[K] _) : K ⊗[E] L →+* K ⊗[E] L) = _ := rfl
    rw [mul_generator_pow_eq_prod_iterate_mul_pow (s := ((T K σ : K ⊗[E] L →ₐ[K] _) : K ⊗[E] L →+* K ⊗[E] L)) J hJ y n]
    have e1 : ∏ i ∈ Finset.range n, (((T K σ : K ⊗[E] L →ₐ[K] _) : K ⊗[E] L →+* K ⊗[E] L))^[i] y =
        algebraMap K _ (Algebra.norm K y) := (norm_eq' K hn hσ y).symm
    rw [e1, hJa, hκ, hj, hy, map_mul, Algebra.commutes]
end SimpleTraceFormula.Aux
end
section
open scoped TensorProduct IntermediateField
open Polynomial DefiniteUnitaryGroup DefiniteUnitaryGroup.CyclicAlgebraConstruction MulOpposite
namespace SimpleTraceFormula.Aux
variable {E L : Type} [Field E] [Field L] [Algebra E L] [FiniteDimensional E L] [IsGalois E L] {n : ℕ}
  {σ : L ≃ₐ[E] L} {K₁ K₂ D : Type} [NontriviallyNormedField K₁] [CharZero K₁] [Algebra E K₁] [Field K₂]
  [Algebra E K₂] [DivisionRing D] [Algebra K₁ D] [FiniteDimensional K₁ D] [Algebra.IsCentral K₁ D]

theorem core (hn : Module.finrank E L = n) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    (hd : Module.finrank K₁ D = n ^ 2) (T : L ≃+* L) (t : E ≃+* E)
    (hT : ∀ e, T (algebraMap E L e) = algebraMap E L (t e)) (hTσ : ∀ x, T (σ x) = σ (T x))
    (c₂ : K₁ ≃+* K₂) (hc₂ : ∀ e, c₂ (algebraMap E K₁ e) = algebraMap E K₂ (t e)) (j : L →+* D)
    (hj : ∀ e, j (algebraMap E L e) = algebraMap K₁ D (algebraMap E K₁ e)) (ζ : L)
    (hgen : E⟮ζ⟯ = ⊤) (hz : (minpoly K₁ (j ζ)).natDegree = n) :
    ∃ a₁ : K₁, a₁ ≠ 0 ∧ ∀ (B : Type) [Ring B] [Algebra E B] [Nontrivial B] (ι : L →ₐ[E] B) (u : B) (a : E),
      a ≠ 0 → Pres n σ a ι u → ∀ (y₁ : K₁ ⊗[E] L) (y₂ : K₂ ⊗[E] L),
      algebraMap E K₁ a = a₁ * Algebra.norm K₁ y₁ → algebraMap E K₂ a = (c₂ a₁)⁻¹ * Algebra.norm K₂ y₂ →
      Nonempty (K₁ ⊗[E] B ≃ₐ[K₁] D) ∧ ∀ x : K₂ ⊗[E] B, x ≠ 0 → IsUnit x := by
  obtain ⟨hF, c, a₁, c0, a0, hx, hy, hcn⟩ := pi_ex hn hσ hd j hj ζ hgen hz
  refine ⟨a₁, a0, fun B _ _ _ ι u a ha h y₁ y₂ e₁ e₂ => ⟨iso_norm hn hσ ha h hF hd j hj hx hcn e₁, ?_⟩⟩
  have hTi : ∀ e, T.symm (algebraMap E L e) = algebraMap E L (t.symm e) := fun e => by
    rw [RingEquiv.symm_apply_eq, hT, RingEquiv.apply_symm_apply]
  have hTσ' : ∀ x, T.symm (σ x) = σ (T.symm x) := fun x => by
    rw [RingEquiv.symm_apply_eq, hTσ, RingEquiv.apply_symm_apply]
  let f : L →+* D := j.comp (T.symm : L →+* L)
  let jC : L →+* Dᵐᵒᵖ := f.toOpposite fun x y => by
    change f x * f y = f y * f x
    rw [← map_mul, ← map_mul, mul_comm]
  have hjC : ∀ x, jC x = op (j (T.symm x)) := fun _ => rfl
  letI : Algebra K₂ Dᵐᵒᵖ := Algebra.compHom _ (c₂.symm : K₂ →+* K₁)
  have halg : ∀ k, algebraMap K₂ Dᵐᵒᵖ k = op (algebraMap K₁ D (c₂.symm k)) := fun _ => rfl
  have hcs : ∀ e, c₂.symm (algebraMap E K₂ e) = algebraMap E K₁ (t.symm e) := fun e => by
    rw [RingEquiv.symm_apply_eq, hc₂, RingEquiv.apply_symm_apply]
  have hjC' : ∀ e, jC (algebraMap E L e) = algebraMap K₂ _ (algebraMap E K₂ e) := fun e => by
    rw [hjC, hTi, hj, halg, hcs]
  have : FiniteDimensional K₁ Dᵐᵒᵖ := (opLinearEquiv K₁ : D ≃ₗ[K₁] Dᵐᵒᵖ).finiteDimensional
  obtain ⟨fd, fr⟩ := fin_of_equiv (K := K₁) (K' := K₂) (V := Dᵐᵒᵖ) c₂.symm fun k v => rfl
  have hC : Module.finrank K₂ Dᵐᵒᵖ = n ^ 2 := by
    rw [fr, ← (opLinearEquiv K₁ : D ≃ₗ[K₁] Dᵐᵒᵖ).finrank_eq, hd]
  have hU : ∀ x, op c⁻¹ * jC x = jC (σ x) * op c⁻¹ := fun x => by
    rw [hjC, hjC, ← op_mul, ← op_mul, hTσ']
    congr 1
    have := hx (T.symm x)
    calc j (T.symm x) * c⁻¹ = c⁻¹ * (c * j (T.symm x)) * c⁻¹ := by simp [c0]
      _ = _ := by rw [this, mul_assoc, mul_assoc, mul_inv_cancel₀ c0, mul_one]
  have hκ : (op c⁻¹) ^ n = algebraMap K₂ Dᵐᵒᵖ (c₂ a₁)⁻¹ := by
    rw [halg, map_inv₀, RingEquiv.symm_apply_apply, map_inv₀, ← hcn, ← op_pow, inv_pow]
  have li : LinearIndependent K₂ fun i : Fin n => jC (T ζ) ^ (i : ℕ) := by
    have l₁ : LinearIndependent K₁ fun i : Fin n => j ζ ^ (i : ℕ) := by
      subst hz; exact linearIndependent_pow (K := K₁) (j ζ)
    rw [Fintype.linearIndependent_iff] at l₁ ⊢
    intro g hg i
    have := l₁ (fun i => c₂.symm (g i)) (by
      have e := congrArg (opAddEquiv (α := D)).symm hg
      rw [map_sum, map_zero] at e
      have e2 : ∀ i : Fin n, unop (g i • jC (T ζ) ^ (i : ℕ)) = c₂.symm (g i) • j ζ ^ (i : ℕ) := fun i => by
        have : jC (T ζ) = op (j ζ) := by rw [hjC, RingEquiv.symm_apply_apply]
        rw [this, ← op_pow]; rfl
      exact (Finset.sum_congr rfl fun i _ => (e2 i).symm).trans e) i
    simpa using this
  obtain ⟨-, hF₂⟩ := field_of' hn jC hjC' (T ζ) li
  obtain ⟨ψ⟩ := iso_norm hn hσ ha h hF₂ hC jC hjC' hU hκ e₂
  intro x hx0
  have : ψ x ≠ 0 := (map_ne_zero_iff ψ ψ.injective).2 hx0
  exact (isUnit_map_iff ψ x).1 (IsUnit.mk0 _ this)
end SimpleTraceFormula.Aux
end
