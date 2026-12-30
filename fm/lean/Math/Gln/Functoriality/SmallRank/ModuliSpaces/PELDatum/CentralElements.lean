import Gln.Functoriality.SmallRank.ModuliSpaces.PELDatum.Statements
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem mul_alg (a : k) (x : Ad k ⊗[k] B) :
    x * (1 ⊗ₜ[k] algebraMap k B a) = algebraMap k (Ad k) a • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, smul_add, hx, hy]
  | tmul a' c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.smul_tmul', ← Algebra.commutes, ← Algebra.smul_def,
      TensorProduct.tmul_smul, smul_eq_mul, TensorProduct.smul_tmul', Algebra.smul_def]

theorem bez {p M : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M) (n : ℕ) : ∃ s t : ℤ, s * M + t * (p : ℤ) ^ n = 1 := by
  have : IsCoprime (M : ℤ) ((p : ℤ) ^ n) := by
    apply IsCoprime.pow_right
    exact ((Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2
      (by exact_mod_cast hpM)).symm
  exact this

variable (b : Br (B := B) D C E₀ φ₀)

theorem cen_ex (hS : Sat b) (a : k) (ha : algebraMap k (Ad k) a ∈ LatticeStabilisingAdeles b) : ∃ z : D.Z, ((D.τ z : 𝓞 k) : k) = a := by
  obtain ⟨o, ho⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS (algebraMap k B a) fun x hx => by
    rw [mul_alg]; exact ha x hx
  have hc : o ∈ Subring.center D.O := Subring.mem_center_iff.2 fun g => by
    apply b.integersEquivInjective
    apply MulOpposite.unop_injective
    rw [map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul, ho, Algebra.commutes]
  refine ⟨⟨o, hc⟩, ?_⟩
  have := b.orderEmbedding_center ⟨o, hc⟩
  rw [show (b.eO ((⟨o, hc⟩ : D.Z) : D.O)).unop = algebraMap k B a from ho] at this
  exact ((algebraMap k B).injective this).symm

theorem eV_cen (z : D.Z) (y : D.V) : b.eV ((z : D.O) • y) = algebraMap k (Ad k) ((D.τ z : 𝓞 k) : k) • b.eV y := by
  rw [b.eV_lin, b.orderEmbedding_center, mul_alg]

section
variable {M : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ LatticeStabilisingAdeles b) (hS : Sat b)
include hM hS

theorem exists_tau_eq_mul (x : 𝓞 k) : ∃ z : D.Z, D.τ z = M * x := by
  have hx : algebraMap k (Ad k) (x : k) ∈ finiteIntegralAdeles k := (algebraMap_mem_finiteIntegralAdeles_iff _).2 (RingOfIntegers.isIntegral_coe x)
  obtain ⟨z, hz⟩ := cen_ex b hS ((M * x : 𝓞 k) : k) (by
    have := hM _ hx
    convert this using 1
    have e : ((M * x : 𝓞 k) : k) = (M : k) * (x : k) := by push_cast; rfl
    rw [nsmul_eq_mul, e, map_mul, map_natCast])
  exact ⟨z, RingOfIntegers.ext hz⟩

variable {p : ℕ} (hp : p.Prime) (hpM : ¬ p ∣ M)
include hp hpM

variable {w : Pl k} (hpw : (p : 𝓞 k) ∈ w.asIdeal)
include hpw

theorem tau_surj (n : ℕ) (x : 𝓞 k) : ∃ z : D.Z, D.τ z - x ∈ w.asIdeal ^ n := by
  obtain ⟨s, t, e⟩ := bez hp hpM n
  have e' : (s : 𝓞 k) * M + t * (p : 𝓞 k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
  obtain ⟨z, hz⟩ := exists_tau_eq_mul b hM hS (s * x)
  refine ⟨z, ?_⟩
  have : D.τ z - x = (p : 𝓞 k) ^ n * (-t * x) := by rw [hz]; linear_combination x * e'
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpw n)

theorem tau_pow {b₀ : D.Z} (hb : D.τ b₀ ∈ w.asIdeal)
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (n : ℕ) (z : D.Z) :
    D.τ z ∈ w.asIdeal ^ n ↔ ∃ z₁ z₂ : D.Z, z = b₀ ^ n * z₁ + (p : D.Z) ^ n * z₂ := by
  constructor
  · intro hz
    obtain ⟨h, y, x, e1, e2, e3⟩ := H n
    obtain ⟨g, hg⟩ := e3 _ hz
    obtain ⟨s, t, e⟩ := bez hp hpM n
    have e' : (s : 𝓞 k) * M + t * (p : 𝓞 k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) e
    obtain ⟨z₁, h₁⟩ := exists_tau_eq_mul b hM hS (s * g)
    obtain ⟨z₂, h₂⟩ := exists_tau_eq_mul b hM hS (s * (y * D.τ z))
    refine ⟨z₁, z₂ + t * z, D.τ_inj ?_⟩
    have hk : (D.τ b₀) ^ n * g = h * D.τ z := by
      apply RingOfIntegers.ext
      have : ((D.τ b₀ : 𝓞 k) : k) ^ n * (g : k) = (h : k) * ((D.τ z : 𝓞 k) : k) := by
        rw [← hg, ← e2]; ring
      exact_mod_cast this
    rw [map_add, map_mul, map_mul, map_add, map_mul, map_pow, map_pow, h₁, h₂, map_natCast, map_intCast]
    linear_combination (-(D.τ z)) * e' + (-(M : 𝓞 k) * s) * hk + (-(M : 𝓞 k) * s * D.τ z) * e1
  · rintro ⟨z₁, z₂, rfl⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
    exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hb n))
      (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpw n))
end

def rho {w : Pl k} (ψ : Spl B D.N w) : D.O →+* (Matrix (Fin D.N) (Fin D.N) (Ew k w))ᵐᵒᵖ :=
  ((ψ.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := Ew k w) (B := B)).toRingHom).op).comp b.eO

theorem rho_apply {w : Pl k} (ψ : Spl B D.N w) (o : D.O) :
    (rho b ψ o).unop = ψ (1 ⊗ₜ[k] (b.eO o).unop) := rfl

section loc
variable {w : Pl k} {ψ : Spl B D.N w} {c : Ew k w}

theorem rho_cen (z : D.Z) : (rho b ψ (z : D.O)).unop = Matrix.scalar _ (integersToCompletion w (D.τ z)) := by
  rw [rho_apply, b.orderEmbedding_center]
  have : (1 : Ew k w) ⊗ₜ[k] algebraMap k B ((D.τ z : 𝓞 k) : k) = algebraMap (Ew k w) (LocalAlgebraAt B w) (integersToCompletion w (D.τ z)) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self_apply, integersToCompletion]
    simp [TensorProduct.tmul_smul, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul']
  rw [this, AlgEquiv.commutes]
  rfl

theorem rho_int (hc : c ≠ 0) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y)) (o : D.O) :
    IsIntegralMatrix₅ (rho b ψ o).unop := by
  have h0 : singleAdelicAlgebra w (ψ.symm (c⁻¹ • 1)) ∈ DatumAdelicLattice b := by
    rw [mem_datumAdelicLattice, hl]
    simp only [AlgEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]
    intro i j
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h1 := datumAdelicLattice_mul_eO_mem b o h0
  rw [singleAdelicAlgebra_mul, mem_datumAdelicLattice, hl, map_mul, AlgEquiv.apply_symm_apply, smul_mul_assoc, localComponent_tmul] at h1
  have e1 : (1 : Ad k) w = 1 := rfl
  rw [e1] at h1
  rw [rho_apply]
  simpa [smul_smul, mul_inv_cancel₀ hc] using h1
end loc
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem le_of_mul {a x : WithZero (Multiplicative ℤ)} {n : ℤ} (ha : a = WithZero.exp n) (h : a * x ≤ 1) :
    x ≤ WithZero.exp (-n) := by
  subst ha
  rw [WithZero.exp_neg]
  calc x = (WithZero.exp n)⁻¹ * (WithZero.exp n * x) := (inv_mul_cancel_left₀ WithZero.exp_ne_zero _).symm
    _ ≤ (WithZero.exp n)⁻¹ * 1 := mul_le_mul_right h _
    _ = _ := mul_one _

theorem exp_pow (n : ℕ) : (WithZero.exp (-1 : ℤ)) ^ n = WithZero.exp (-(n : ℤ)) := by
  rw [← WithZero.exp_nsmul]; simp

theorem alg_apply (u : Pl k) (x : k) : algebraMap k (Ad k) x u = algebraMap k (Ew k u) x := (ev u).commutes x

theorem valuation_intCast_le_one₂ (u : Pl k) (s : ℤ) : Valued.v (s : Ew k u) ≤ 1 :=
  (intCast_mem (Valued.v : Valuation (Ew k u) _).integer s :)

theorem E_fin {w : Pl k} {x : k} (s : ℤ) (hx : ∀ u, u ≠ w → Valued.v (algebraMap k (Ew k u) x) ≤ 1) :
    (s : Ad k) * (1 - singleTerm₂ w 1) * algebraMap k (Ad k) x ∈ finiteIntegralAdeles k := fun u => by
  have e1 : (s : Ad k) u = (s : Ew k u) := map_intCast (ev u) s
  have e2 : (1 : Ad k) u = 1 := rfl
  rw [ad_mul, ad_mul, ad_sub, e1, e2, alg_apply]
  by_cases e : u = w
  · subst e; rw [singleAdele_apply_self]; simp
  · rw [singleAdele_apply_of_ne e, sub_zero, mul_one, map_mul]
    exact mul_le_one' (valuation_intCast_le_one₂ u s) (hx u e)

variable (b : Br (B := B) D C E₀ φ₀)

section loc
variable {w : Pl k} {ψ : Spl B D.N w} {c : Ew k w}
variable (hS : Sat b) (hst : PELDatumExistence.Stab b w) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y))
include hS hst hl

theorem rho_surj (n : ℕ) (Y : Matrix (Fin D.N) (Fin D.N) (Kw w)) (hY : IsIntegralMatrix₅ Y) :
    ∃ o, ∀ i j, Valued.v (((rho b ψ o).unop - Y) i j) ≤ WithZero.exp (-n : ℤ) := by
  have hopen : IsOpen ((fun q : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => q.1 * q.2) ⁻¹' (DatumAdelicLattice b : Set (Ad k ⊗[k] B))) :=
    (isOpen_datumAdelicLattice b).preimage continuous_mul
  obtain ⟨U, V, -, hV, hLU, h0V, hUV⟩ := generalized_tube_lemma (isCompact_datumAdelicLattice b)
    (isCompact_singleton (x := (0 : Ad k ⊗[k] B))) hopen (by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      have : y = 0 := hy
      subst this
      simp)
  obtain ⟨t, ht⟩ : ∃ t : Ew k w, Valued.v t = WithZero.exp (n : ℤ) :=
    HeightOneSpectrum.valuedAdicCompletion_surjective k w _
  have ht0 : t ≠ 0 := fun e => by rw [e, map_zero] at ht; exact WithZero.exp_ne_zero ht.symm
  set W : Set (Ad k ⊗[k] B) := (fun x => algebraMap (Ew k w) (LocalAlgebraAt B w) t * pr B w x) ⁻¹' ordOf B ψ with hW
  have hWo : IsOpen W := (ord_top ψ).1.preimage (continuous_const.mul (continuous_auxiliary w))
  have h0W : (0 : Ad k ⊗[k] B) ∈ W := by
    intro i j
    simp
  set x₀ : Ad k ⊗[k] B := singleAdelicAlgebra w (ψ.symm Y)
  have hO : IsOpen ((fun x => x - x₀) ⁻¹' (V ∩ W)) := (hV.inter hWo).preimage (continuous_id.sub continuous_const)
  obtain ⟨β, hβ⟩ := (dense_B (E := k) (B := B)).exists_mem_open hO ⟨x₀, by
    simpa using ⟨h0V rfl, h0W⟩⟩
  obtain ⟨o, ho⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS β fun x hx => by
    have e : x * (1 ⊗ₜ[k] β) = x * ((1 ⊗ₜ[k] β) - x₀) + x * x₀ := by rw [← mul_add]; simp
    rw [e]
    refine add_mem (hUV (Set.mk_mem_prod (hLU hx) hβ.1)) (right_loc b hst hl ?_ hx)
    simpa using hY
  refine ⟨o, fun i j => ?_⟩
  have h1 := hβ.2 i j
  have e2 : (rho b ψ o).unop - Y = ψ (pr B w ((1 ⊗ₜ[k] β) - x₀)) := by
    rw [rho_apply, ho, map_sub, map_sub, localComponent_tmul, pr_singleAdelicAlgebra, AlgEquiv.apply_symm_apply]
    rfl
  rw [e2]
  rw [map_mul, AlgEquiv.commutes, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, map_mul] at h1
  exact le_of_mul ht h1
end loc

theorem eO_central_mul (z : D.Z) (o : D.O) :
    (b.eO ((z : D.O) * o)).unop = ((D.τ z : 𝓞 k) : k) • (b.eO o).unop := by
  rw [map_mul, MulOpposite.unop_mul, b.orderEmbedding_center, Algebra.smul_def, Algebra.commutes]

theorem rho_central_mul {w : Pl k} (ψ : Spl B D.N w) (z : D.Z) (o : D.O) (i j) :
    (rho b ψ ((z : D.O) * o)).unop i j = (rho b ψ o).unop i j * integersToCompletion w (D.τ z) := by
  rw [map_mul, MulOpposite.unop_mul, rho_cen]
  simp [Matrix.scalar_apply, Matrix.mul_diagonal]

section ker
variable {w : Pl k} {ψ : Spl B D.N w} {c : Ew k w}
variable (hS : Sat b) (hst : PELDatumExistence.Stab b w) (hc : c ≠ 0)
  (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y))
include hc hl

theorem rho_small {n : ℕ} {z : D.Z} (hz : D.τ z ∈ w.asIdeal ^ n) (o : D.O) (i j) :
    Valued.v ((rho b ψ ((z : D.O) * o)).unop i j) ≤ WithZero.exp (-n : ℤ) := by
  rw [rho_central_mul, map_mul]
  exact mul_le_of_le_one_of_le (rho_int b hc hl o i j) (v_pow hz)

include hS hst
theorem rho_ker {M p : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ LatticeStabilisingAdeles b) (hp : p.Prime) (hpM : ¬ p ∣ M)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) {b₀ : D.Z} (hbv : Valued.v (integersToCompletion w (D.τ b₀)) = WithZero.exp (-1 : ℤ))
    (hb : D.τ b₀ ∈ w.asIdeal)
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (n : ℕ) (o : D.O) :
    (∀ i j, Valued.v ((rho b ψ o).unop i j) ≤ WithZero.exp (-n : ℤ)) ↔
      ∃ o₁ o₂ : D.O, o = (b₀ : D.O) ^ n * o₁ + (p : D.O) ^ n * o₂ := by
  have c1 : (b₀ : D.O) ^ n = ((b₀ ^ n : D.Z) : D.O) := by simp
  have c2 : (p : D.O) ^ n = (((p : D.Z) ^ n : D.Z) : D.O) := by simp
  constructor
  · intro hz
    obtain ⟨h, y, x, e1, e2, e3⟩ := H n
    obtain ⟨s, t, e⟩ := bez hp hpM n
    have e' : (s : k) * M + t * (p : k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → k) e
    have e1k : (h : k) + (p : k) ^ n * (y : k) = 1 := by exact_mod_cast congrArg (fun q : 𝓞 k => (q : k)) e1
    have hxu : ∀ u, u ≠ w → Valued.v (algebraMap k (Ew k u) x) ≤ 1 := fun u hu => x_val hu e3
    have hxw : Valued.v (algebraMap k (Ew k w) x) ≤ WithZero.exp (n : ℤ) := by
      have h1 := v_le w h
      rw [← e2, map_mul, map_mul, map_pow, map_pow] at h1
      have h2 : Valued.v (algebraMap k (Ew k w) ((D.τ b₀ : 𝓞 k) : k)) = WithZero.exp (-1 : ℤ) := hbv
      rw [h2, exp_pow] at h1
      simpa using le_of_mul rfl h1
    set a₁ : k := s * M * x with ha₁
    set zh : Ad k := (s : Ad k) * (1 - singleTerm₂ w 1) * algebraMap k (Ad k) x with hzh
    set aw : Ew k w := algebraMap k (Ew k w) a₁ with haw
    have hsplit : algebraMap k (Ad k) a₁ = M • zh + singleTerm₂ w aw := by
      have : singleTerm₂ w aw = singleTerm₂ w 1 * algebraMap k (Ad k) a₁ := by rw [single_adele_mul_eq, alg_apply, one_mul]
      rw [this, nsmul_eq_mul, hzh, ha₁, map_mul, map_mul, map_natCast, map_intCast]
      ring
    have hawv : Valued.v aw ≤ WithZero.exp (n : ℤ) := by
      rw [haw, ha₁, map_mul, map_mul, map_mul, map_mul, map_natCast, map_intCast]
      exact mul_le_of_le_one_of_le (mul_le_one' (valuation_intCast_le_one₂ w s) (v_nat w M)) hxw
    obtain ⟨o₁, ho₁⟩ := exists_eO_of_stabilises_datumAdelicLattice b hS (a₁ • (b.eO o).unop) fun X hX => by
      have e3 : (1 : Ad k) ⊗ₜ[k] (a₁ • (b.eO o).unop) = algebraMap k (Ad k) a₁ • ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) := by
        rw [TensorProduct.tmul_smul, algebraMap_smul]
      have e4 : singleAdelicAlgebra w (aw • ((1 : Ew k w) ⊗ₜ[k] (b.eO o).unop)) = singleTerm₂ w aw • ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) := by
        simp [singleAdelicAlgebra, TensorProduct.smul_tmul', TensorProduct.map_tmul]
      have e5 : X * ((1 : Ad k) ⊗ₜ[k] (a₁ • (b.eO o).unop)) = ((M • zh) • X) * ((1 : Ad k) ⊗ₜ[k] (b.eO o).unop) +
          X * singleAdelicAlgebra w (aw • ((1 : Ew k w) ⊗ₜ[k] (b.eO o).unop)) := by
        rw [e3, e4, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← add_smul, hsplit]
      rw [e5]
      refine add_mem (datumAdelicLattice_mul_eO_mem b o (hM zh (E_fin s hxu) X hX)) (right_loc b hst hl (fun i j => ?_) hX)
      rw [map_smul, Matrix.smul_apply, smul_eq_mul, map_mul]
      have := hz i j
      rw [rho_apply] at this
      calc _ ≤ WithZero.exp (n : ℤ) * WithZero.exp (-n : ℤ) := mul_le_mul' hawv this
        _ = 1 := by rw [← WithZero.exp_add]; simp
    obtain ⟨z₂, hz₂⟩ := exists_tau_eq_mul b hM hS (s * y)
    refine ⟨o₁, ((z₂ + (t : D.Z) : D.Z) : D.O) * o, ?_⟩
    apply b.integersEquivInjective
    apply MulOpposite.unop_injective
    rw [c1, c2, map_add, MulOpposite.unop_add, eO_central_mul, eO_central_mul, eO_central_mul, ho₁, smul_smul, smul_smul, ← add_smul]
    have : (((D.τ (b₀ ^ n) : 𝓞 k) : k) * a₁ + ((D.τ ((p : D.Z) ^ n) : 𝓞 k) : k) * ((D.τ (z₂ + (t : D.Z)) : 𝓞 k) : k)) = 1 := by
      have e6 : ((D.τ (t : D.Z) : 𝓞 k) : k) = (t : k) := by rw [map_intCast]; simp
      have e7 : ((D.τ z₂ : 𝓞 k) : k) = (M : k) * ((s : k) * (y : k)) := by rw [hz₂]; simp
      have e8 : ((D.τ (z₂ + (t : D.Z)) : 𝓞 k) : k) = ((D.τ z₂ : 𝓞 k) : k) + ((D.τ (t : D.Z) : 𝓞 k) : k) := by
        rw [map_add]; simp
      have e9 : ((D.τ (b₀ ^ n) : 𝓞 k) : k) = ((D.τ b₀ : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
      have e10 : ((D.τ ((p : D.Z) ^ n) : 𝓞 k) : k) = (p : k) ^ n := by rw [map_pow, map_natCast]; simp
      rw [e8, e9, e10, e6, e7, ha₁]
      linear_combination ((s : k) * M) * e2 + ((s : k) * M) * e1k + e'
    rw [this, one_smul]
  · rintro ⟨o₁, o₂, rfl⟩ i j
    rw [c1, c2, map_add, MulOpposite.unop_add, Matrix.add_apply]
    refine (Valuation.map_add_le _ (rho_small b hc hl ?_ o₁ i j) (rho_small b hc hl ?_ o₂ i j))
    · rw [map_pow]; exact Ideal.pow_mem_pow hb n
    · rw [map_pow, map_natCast]; exact Ideal.pow_mem_pow hpw n
end ker
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
variable (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (ψ : Spl B D.N w) (c : Ew k w)

def iota : Matrix (Fin D.N) (Fin D.N) (Kw w) →+ D.V :=
  AddMonoidHom.mk' (fun Y => b.eV.symm (singleAdelicAlgebra w (ψ.symm (c⁻¹ • Y)))) fun x y => by
    simp only [smul_add, map_add]

theorem eV_iota (Y) : b.eV (iota b ψ c Y) = singleAdelicAlgebra w (ψ.symm (c⁻¹ • Y)) := by
  simp [iota]

theorem iota_lin (Y) (o : D.O) : iota b ψ c (Y * (rho b ψ o).unop) = o • iota b ψ c Y := by
  apply b.eV.injective
  rw [b.eV_lin, eV_iota, eV_iota, singleAdelicAlgebra_mul]
  congr 1
  apply ψ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, rho_apply, localComponent_tmul, smul_mul_assoc]
  rfl

theorem iota_mem {c} (hc : c ≠ 0) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y)) (Y) :
    iota b ψ c Y ∈ D.Λ ↔ IsIntegralMatrix₅ Y := by
  have : iota b ψ c Y = b.eV.symm (singleAdelicAlgebra w (ψ.symm (c⁻¹ • Y))) := rfl
  rw [this, hl]
  simp [smul_smul, mul_inv_cancel₀ hc]

def localMatrixHom : D.G →* Matrix (Fin D.N) (Fin D.N) (Kw w) where
  toFun δ := UnitarySimilitudeShimura.cw ψ (b.eG δ)
  map_one' := by simp [UnitarySimilitudeShimura.cw]
  map_mul' x y := by simp [UnitarySimilitudeShimura.cw]

theorem localMatrixHom_apply (δ : D.G) : localMatrixHom b ψ δ = ψ (pr B w ((b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val) := rfl

theorem smul_embedding_eq_localMatrix_mul (hc : c ≠ 0) (δ : D.G) (Y) : δ • iota b ψ c Y = iota b ψ c (localMatrixHom b ψ δ * Y) := by
  apply b.eV.injective
  rw [b.groupEquiv_smul, eV_iota, eV_iota, mul_singleAdelicAlgebra]
  congr 1
  apply ψ.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, mul_smul_comm]
  rfl

theorem iota_range {c} (hc : c ≠ 0) (hS : Sat b) (hst : PELDatumExistence.Stab b w)
    {M p : ℕ} (hM : ∀ z ∈ finiteIntegralAdeles k, M • z ∈ LatticeStabilisingAdeles b) (hp : p.Prime) (hpM : ¬ p ∣ M) {b₀ : D.Z}
    (H : ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ ((D.τ b₀ : 𝓞 k) : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) (y : D.V)
    (hy : ∃ n : ℕ, (b₀ : D.O) ^ n • y ∈ D.Λ ∧ p ^ n • y ∈ D.Λ) : ∃ Y, y - iota b ψ c Y ∈ D.Λ := by
  obtain ⟨n, h1, h2⟩ := hy
  obtain ⟨h, y', x, e1, e2, e3⟩ := H n
  obtain ⟨s, t, e⟩ := bez hp hpM n
  have e' : (s : k) * M + t * (p : k) ^ n = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → k) e
  have e1k : (h : k) + (p : k) ^ n * (y' : k) = 1 := by exact_mod_cast congrArg (fun q : 𝓞 k => (q : k)) e1
  set X := b.eV y
  have hxu : ∀ u, u ≠ w → Valued.v (algebraMap k (Ew k u) x) ≤ 1 := fun u hu => x_val hu e3
  have hyu : ∀ u, Valued.v (algebraMap k (Ew k u) (y' : k)) ≤ 1 := fun u => v_le u y'
  set Em : Ad k := 1 - singleTerm₂ w 1
  have hEm : Em ∈ LatticeStabilisingAdeles b := sub_mem (one_mem _) (stab_R b hst (by simp))
  have hX1 : algebraMap k (Ad k) (((D.τ b₀ : 𝓞 k) : k) ^ n) • X ∈ DatumAdelicLattice b := by
    have c1 : (b₀ : D.O) ^ n = ((b₀ ^ n : D.Z) : D.O) := by simp
    rw [c1] at h1
    have := (eV_mem b).2 h1
    rw [eV_cen] at this
    have e9 : ((D.τ (b₀ ^ n) : 𝓞 k) : k) = ((D.τ b₀ : 𝓞 k) : k) ^ n := by rw [map_pow]; simp
    rwa [e9] at this
  have hX2 : (p ^ n) • X ∈ DatumAdelicLattice b := by
    have := (eV_mem b).2 h2
    rwa [map_nsmul] at this
  set z₁ : Ad k := (s : Ad k) * Em * algebraMap k (Ad k) x
  set z₂ : Ad k := (s : Ad k) * Em * algebraMap k (Ad k) (y' : k)
  have hz₁ : M • z₁ ∈ LatticeStabilisingAdeles b := hM _ (E_fin s hxu)
  have hz₂ : M • z₂ ∈ LatticeStabilisingAdeles b := hM _ (E_fin s fun u _ => hyu u)
  have key : Em • X = (M • z₁) • (algebraMap k (Ad k) (((D.τ b₀ : 𝓞 k) : k) ^ n) • X) +
      (M • z₂ + (t : Ad k) * Em) • ((p ^ n) • X) := by
    have hk : (s : k) * M * x * ((D.τ b₀ : 𝓞 k) : k) ^ n + (p : k) ^ n * ((s : k) * M * (y' : k) + t) = 1 := by
      linear_combination ((s : k) * M) * e2 + ((s : k) * M) * e1k + e'
    have hk' := congrArg (algebraMap k (Ad k)) hk
    simp only [map_add, map_mul, map_pow, map_natCast, map_intCast, map_one] at hk'
    rw [← Nat.cast_smul_eq_nsmul (Ad k) (p ^ n) X, smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [nsmul_eq_mul, z₁, z₂]
    rw [map_pow]
    push_cast
    linear_combination (-Em) * hk'
  refine ⟨c • ψ (pr B w X), ?_⟩
  have e4 : iota b ψ c (c • ψ (pr B w X)) = b.eV.symm (singleTerm₂ w 1 • X) := by
    apply b.eV.injective
    rw [eV_iota, smul_smul, inv_mul_cancel₀ hc, one_smul, AlgEquiv.symm_apply_apply, singleAdelicAlgebra_eq]
    simp
  have e5 : y - iota b ψ c (c • ψ (pr B w X)) = b.eV.symm (Em • X) := by
    apply b.eV.injective
    rw [map_sub, e4]
    simp [Em, sub_smul, X]
  rw [e5, ← mem_datumAdelicLattice, key]
  exact add_mem (hz₁ _ hX1) (add_mem hz₂ (mul_mem (intCast_mem _ t) hEm) _ hX2)
end UnitaryShimuraModels.PELDatumLattice
end
end
