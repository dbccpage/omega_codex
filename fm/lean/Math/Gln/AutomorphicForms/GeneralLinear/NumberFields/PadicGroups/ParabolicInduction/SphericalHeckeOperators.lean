import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection.SatakeLc
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' : ℕ}

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ (GLv v n) V)
def op (y : GLv v n) (x : V) : V := ∑ᶠ c ∈ MulAction.orbit (KO v n) (y : GLv v n ⧸ KO v n), ρ c.out x
def Eigenvalues (β : Multiset ℂ) (x : V) : Prop := ∀ ϖ, Unif v ϖ → ∀ i ≤ n, op ρ (blockScalarDiagonal i ϖ) x = (((√(q v) : ℝ) : ℂ) ^ (i * (n - i)) * β.esymm i) • x
variable {ρ} {σ : Representation ℂ (GLv v n) W} {x : V} {β β' : Multiset ℂ}
theorem apply_op (f : V →ₗ[ℂ] W) (y : GLv v n) (x : V) : f (op ρ y x) = ∑ᶠ c ∈ MulAction.orbit (KO v n) (y : GLv v n ⧸ KO v n), f (ρ c.out x) :=
  f.toAddMonoidHom.map_finsum_mem _ (Main.Top.s_EigenvectorFromZeros_doubleCosetFiniteUnion K v n y)
theorem map_op (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (y : GLv v n) (x : V) : f (op ρ y x) = op σ y (f x) := by
  simp only [apply_op, hf]; rfl
theorem out_apply (h : Fixed ρ (KO v n) x) (g : GLv v n) : ρ (g : GLv v n ⧸ KO v n).out x = ρ g x := by
  obtain ⟨κ, e⟩ := QuotientGroup.mk_out_eq_mul (KO v n) g
  rw [e, rep_mul, h _ κ.2]
theorem op_fixed (h : Fixed ρ (KO v n) x) (y : GLv v n) : Fixed ρ (KO v n) (op ρ y x) := fun κ a => by
  rw [apply_op]
  refine finsum_mem_eq_of_bijOn ((⟨κ, a⟩ : KO v n) • ·) ⟨fun c hc => MulAction.mem_orbit_of_mem_orbit _ hc, (MulAction.injective _).injOn, fun c hc =>
    ⟨_, MulAction.mem_orbit_of_mem_orbit (⟨κ, a⟩ : KO v n)⁻¹ hc, smul_inv_smul _ _⟩⟩ fun c _ => ?_
  have : (⟨κ, a⟩ : KO v n) • c = ((κ * c.out : GLv v n) : _ ⧸ KO v n) := (MulAction.Quotient.mk_smul_out (KO v n) κ c).symm
  rw [this, out_apply h, rep_mul]
theorem Eigenvalues.map (h : Eigenvalues ρ β x) (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) : Eigenvalues σ β (f x) := fun ϖ u i hi => by
  rw [← map_op f hf, h ϖ u i hi, map_smul]
theorem Eigenvalues.of_injective (f : V →ₗ[ℂ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) (inj : Function.Injective f) (h : Eigenvalues σ β (f x)) : Eigenvalues ρ β x := fun ϖ u i hi =>
  inj (by rw [map_op f hf, h ϖ u i hi, map_smul])
theorem sqrt_ne : ((√(q v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 q_pos).ne'
theorem Eigenvalues.unique (h : Eigenvalues ρ β x) (h' : Eigenvalues ρ β' x) (hx : x ≠ 0) (c : β.card = n) (c' : β'.card = n) : β = β' := by
  obtain ⟨ϖ, u⟩ := exists_unif v
  have e : ∀ i ≤ n, β.esymm i = β'.esymm i := fun i hi =>
    mul_left_cancel₀ (pow_ne_zero _ sqrt_ne) (smul_left_injective ℂ hx ((h ϖ u i hi).symm.trans (h' ϖ u i hi)))
  rw [← Polynomial.roots_multiset_prod_X_sub_C β, ← Polynomial.roots_multiset_prod_X_sub_C β', Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, c, c']
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [e i (Nat.le_of_lt_succ (Finset.mem_range.1 hi))])

variable (ρ) in
structure Borel (s : Fin n → ℂ) (l : Module.Dual ℂ V) : Prop where
  uni u x : Uni u → l (ρ u x) = l x
  torus (t : Fin n → (kv v)ˣ) x : l (ρ (dg t) x) = (∏ j, absPow (s j + (n - 1 - 2 * j.val) / 2) (t j)) * l x
  sep x : (∀ g, l (ρ g x) = 0) → x = 0
variable (v) in
def roots (s : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map fun j => qs v (s j)
theorem card_roots (s : Fin n → ℂ) : (roots v s).card = n := by simp [roots]

variable {s : Fin n → ℂ} {l : Module.Dual ℂ V}
theorem Borel.eq_zero (B : Borel ρ s l) (h : Fixed ρ (KO v n) x) (e : l x = 0) : x = 0 := B.sep x fun g => by
  obtain ⟨ϖ, u⟩ := exists_unif v
  obtain ⟨u, k, κ, a, b, rfl⟩ := iwasawa u g
  rw [rep_mul, h _ a, rep_mul, B.uni _ _ b, diagPow, B.torus, e, mul_zero]
theorem Borel.finrank (B : Borel ρ s l) : Set.finrank ℂ {x | Fixed ρ (KO v n) x} ≤ 1 := by
  have e : Submodule.span ℂ {x | Fixed ρ (KO v n) x} = fixedBy ρ (KO v n) := Submodule.span_eq (fixedBy ρ (KO v n))
  rw [Set.finrank, e, ← Module.finrank_self ℂ]
  exact LinearMap.finrank_le_finrank_of_injective (f := l.domRestrict _) ((injective_iff_map_eq_zero _).2 fun x a => Subtype.ext (B.eq_zero x.2 a))
theorem absPow_half {ϖ : (kv v)ˣ} (u : Unif v ϖ) (k : ℤ) : absPow (k / 2) ϖ = ((√(q v) : ℝ) : ℂ) ^ (-k) := by
  rw [absPow_unif u, Real.sqrt_eq_rpow, ofReal_cpow q_pos.le, ← cpow_int_mul]
  congr 1; push_cast; ring
theorem Borel.eigen (B : Borel ρ s l) (h : Fixed ρ (KO v n) x) : Eigenvalues ρ (roots v s) x := fun ϖ hϖ i hi => by
  refine sub_eq_zero.1 (B.eq_zero ((fixedBy ρ (KO v n)).sub_mem (op_fixed h _) ((fixedBy ρ (KO v n)).smul_mem _ h)) ?_)
  obtain ⟨U, hU, hb⟩ := Main.Top.symmetric_functions_aux_one K v n i ϖ hϖ hi
  let r : Finset (Finset (Fin n) × GLv v n) := ((Finset.powersetCard i Finset.univ) ×ˢ (Finset.univ.biUnion U)).filter fun x => x.2 ∈ U x.1
  have hr : ∀ p : Finset (Fin n) × GLv v n, p ∈ r ↔ p.1 ∈ Finset.powersetCard i Finset.univ ∧ p.2 ∈ U p.1 := fun p => by
    simp only [r, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, p.1, h.2⟩, h.2⟩⟩
  have hS : {x : Finset (Fin n) × GLv v n | x.1.card = i ∧ x.2 ∈ U x.1} = ↑r := by
    ext p
    simp [hr, Finset.mem_powersetCard]
  rw [map_sub, sub_eq_zero, apply_op, ← finsum_mem_eq_of_bijOn _ hb (f := fun y => l (ρ (dg fun j => if j ∈ y.1 then ϖ else 1) x))
    (fun y a => by rw [out_apply h, rep_mul, B.uni _ _ ((hU _).2 _ a.2).2]), hS, finsum_mem_coe_finset, Finset.sum_finset_product r _ _ hr, map_smul, roots, Finset.esymm_map_val, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have e := Proofs₂.ShintaniRecursionProof.comb J
  have Q2 : ((√(q v) : ℝ) : ℂ) ^ 2 = ((q v : ℝ) : ℂ) := by rw [← ofReal_pow, Real.sq_sqrt q_pos.le]
  have z (j : Fin n) : absPow (s j + (n - 1 - 2 * j.val) / 2) (if j ∈ J then ϖ else 1) =
      (if j ∈ J then qs v (s j) else 1) * ((√(q v) : ℝ) : ℂ) ^ (-(((n : ℤ) - 1 - 2 * j.val) * if j ∈ J then 1 else 0)) := by
    split_ifs
    · rw [absPow_add, absPow_unif hϖ, ← absPow_half hϖ]; simp [qs]
    · simp [absPow_one]
  have w (k : Fin n → ℤ) (S : Finset (Fin n)) : ∏ j ∈ S, ((√(q v) : ℝ) : ℂ) ^ k j = ((√(q v) : ℝ) : ℂ) ^ ∑ j ∈ S, k j := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S c d => rw [Finset.prod_insert c, Finset.sum_insert c, d, zpow_add₀ sqrt_ne]
  rw [(Finset.mem_powersetCard.1 hJ).2, twoRhoPairing] at e
  simp only [B.torus, z]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.prod_mul_distrib, w, Finset.prod_ite_mem, Finset.univ_inter, mul_left_comm, mul_comm (∏ _ ∈ _, _),
    ← ofReal_natCast, (hU J).1, ofReal_pow, ← Q2, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ sqrt_ne, Finset.sum_neg_distrib]
  congr 3
  push_cast [Nat.cast_sub hi]
  exact eq_sub_iff_add_eq.1 (e.trans (sub_neg_eq_add _ _).symm)
end

end GeneralLinearForms.LocalBijection.SatakeLc
