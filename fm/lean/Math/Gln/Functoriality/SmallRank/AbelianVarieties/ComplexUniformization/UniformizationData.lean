import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.AdelicLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticesComplexStructure
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.LocallyIsomorphicOnBase.IffIsoOverField
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
variable (c : UnitaryAlgebraSetting)
instance instCharZeroB : CharZero c.B := (RingHom.charZero_iff (algebraMap c.k c.B).injective).1 inferInstance
def a0 : c.k := c.D.τ c.D.a
abbrev f0 : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb)
theorem a'_eq : ((c.D.τ c.D.a' : 𝓞 c.k) : c.k) = c.D.t₀ - a0 c := by simp [Dat.a', a0]
theorem star_alg (x : c.k) : star (algebraMap c.k c.B x) = algebraMap c.k c.B (star x) := by
  simp [Algebra.algebraMap_eq_smul_one]
theorem eO_generator_unop : (c.b.eO c.D.a).unop = algebraMap c.k c.B (a0 c) := c.b.orderEmbedding_center _
theorem star_a0 : star (a0 c) = c.D.t₀ - a0 c := by
  apply (algebraMap c.k c.B).injective
  rw [← star_alg, ← eO_generator_unop, ← c.b.orderEquiv_star, eq_sub_iff_add_eq'.2 c.D.a_tr, map_sub, map_sub, ← eO_generator_unop]
  simp
theorem generator_mul_star : a0 c * star (a0 c) = c.D.m₀ := by
  apply (algebraMap c.k c.B).injective
  have := congrArg (fun o => (c.b.eO o).unop) c.D.a_mul_star
  simp only [map_mul, MulOpposite.unop_mul, c.b.orderEquiv_star, eO_generator_unop, star_alg, map_intCast, MulOpposite.unop_intCast] at this
  rw [mul_comm, map_mul, this, map_intCast]
theorem a0_ne : star (a0 c) ≠ a0 c := fun h => c.D.a_ne (Subtype.ext (by
  have := a'_eq c
  rw [← star_a0, h] at this
  exact this.symm))
variable {c}
theorem arch_star {φ : c.k →+* ℂ} {ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ} (h : UnitarySimilitudeShimura.IsArch φ ψ) (x : c.k) :
    φ (star x) = conj (φ x) := by
  have := h.2 (algebraMap _ _ x)
  rw [star_alg, h.1, h.1] at this
  simpa using congrFun (congrFun this 0) 0
theorem arch_smul {φ : c.k →+* ℂ} {ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ} (h : UnitarySimilitudeShimura.IsArch φ ψ) (x : c.k) :
    ψ (algebraMap _ _ x) = φ x • 1 := by rw [h.1]; simp [Matrix.smul_one_eq_diagonal]
theorem arch_im {φ : c.k →+* ℂ} {ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ} (h : UnitarySimilitudeShimura.IsArch φ ψ) :
    (φ (a0 c)).im ≠ 0 := fun e => a0_ne c (φ.injective (by rw [arch_star h, Complex.conj_eq_iff_im.2 e]))
theorem arch_span {φ : c.k →+* ℂ} {ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ} (h : UnitarySimilitudeShimura.IsArch φ ψ) :
    Submodule.span ℂ (Set.range ψ) = ⊤ := by
  have := c.dat.central
  exact UniformisationSurjectivity.span_top c.dat.dim φ ψ h.1
variable (c) in
theorem s_a' : sC c.k c.I.φ (c.D.τ c.D.a') = conj (f0 c (a0 c)) := by
  rw [← arch_star c.I.arch, star_a0, ← a'_eq]; rfl
def et (p : c.ComplexInfiniteLevelPoint) : Ad c.k ⊗[c.k] c.B →+ p.X.P ℂ := p.μ.η.comp c.b.eV.symm.toAddMonoidHom
theorem et_zero (p : c.ComplexInfiniteLevelPoint) {y} : et p y = 0 ↔ y ∈ Bd.ComapAdelicLattice c.b := p.μ.ker _
theorem et_eV (p : c.ComplexInfiniteLevelPoint) (y) : et p (c.b.eV y) = p.μ.η y := by simp [et]
theorem et_lin (p : c.ComplexInfiniteLevelPoint) (o : c.D.O) (y) : et p (y * 1 ⊗ₜ (c.b.eO o).unop) = orderActionOnPoints p.i o (et p y) := by
  obtain ⟨y, rfl⟩ := c.b.eV.surjective y
  rw [← c.b.eV_lin, et_eV, et_eV, p.μ.lin]
variable (c) in
def rB : c.B →+* Ad c.k ⊗[c.k] c.B := (Algebra.TensorProduct.includeRight (R := c.k) (A := Ad c.k)).toRingHom
theorem diagonalEmbedding_apply (y : c.B) : rB c y = 1 ⊗ₜ y := rfl
theorem ad_inj : Function.Injective (algebraMap c.k (Ad c.k)) := by
  obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField c.k)
  have := (ev (E := c.k) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
  exact RingHom.injective _
theorem diagonalEmbedding_injective : Function.Injective (rB c) := Algebra.TensorProduct.includeRight_injective ad_inj
theorem eq_zero_of_forall_mul_inv_mem_lattice {w : Ad c.k ⊗[c.k] c.B} (h : ∀ n : ℕ, 0 < n → w * rB c (n : c.B)⁻¹ ∈ Bd.ComapAdelicLattice c.b) : w = 0 :=
  Bd.eq_zero_of_divisible_comapAdelicLattice c.b fun n hn => ⟨_, h n hn, by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc, ← map_natCast (rB c), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, mul_one]⟩
theorem torsion_exists_nsmul_mem_adelicLattice₂ (w : Ad c.k ⊗[c.k] c.B) : ∃ n : ℕ, 0 < n ∧ n • w ∈ Bd.ComapAdelicLattice c.b := by
  obtain ⟨n, hn, h⟩ := c.D.tors (c.b.eV.symm w)
  exact ⟨n, hn, by simpa [map_nsmul] using (Bd.mem_comapAdelicLattice c.b _).2 h⟩
def fm (β y y' : c.B) : ℚ := trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * β * y'))
structure UniformisationData₂ (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri) where
  Γ : Submodule ℤ (Fin c.D.g → ℂ)
  e : SchemeHomOver (𝟙 (Sp ℂ)) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)
  h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e
  A : Module.End ℂ (Fin c.D.g → ℂ)
  ind : Ind h h A (End.h (p.i c.D.a))
  j : c.B →+ (Fin c.D.g → ℂ)
  E : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ
  q : ℚ
  κ : (Fin c.D.N → ℂ) →ₗ[ℂ] (Fin c.D.g → ℂ)
  surj : ∀ z ∈ Γ, ∃ y, j y = z
  eta : ∀ y, et p ((τ.x⁻¹).val * rB c y) = pt h (j y)
  rf : UnitarySimilitudeShimura.RForm Γ E
  pe : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg p.X.f p.X.L Γ e p.L E
  form : ∀ y y', E (j y) (j y') = (q * fm τ.β y y' : ℚ)
  inj : Function.Injective κ
  kap : ∀ y, A (j y) - conj (f0 c (a0 c)) • j y = κ (star τ.v ᵥ* (c.I.ψ τ.β * c.I.ψ y))
theorem complexUniformisation_iff_nonempty (un0 : DifferentialInducesHom) (p : c.ComplexInfiniteLevelPoint) (τ : c.Tri) : c.Un p τ ↔ Nonempty (UniformisationData₂ p τ) := by
  constructor
  · rintro ⟨Γ, e, d, ℓ, Da, j, E, q, κ, h, l, hD, -, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨Γ, e, h, _, ind_of h h un0 l l hD, j, E, q, κ, h2, fun y => Subtype.ext ((h3 y).trans (pt_val h _).symm),
      h4, h5, h6, h7, fun y => by rw [← h8, s_a']; rfl⟩⟩
  · rintro ⟨u⟩
    obtain ⟨⟨d⟩, -⟩ := lieEx_holds ℂ _ p.X
    obtain ⟨ℓ, l⟩ := un0.1 _ p.X d u.Γ u.e u.h
    obtain ⟨Da, hD, -⟩ := lieD_holds ℂ _ _ p.X p.X d d (End.h (p.i c.D.a))
    refine ⟨u.Γ, u.e, d, ℓ, Da, u.j, u.E, u.q, u.κ, u.h, l, hD, fun y => ?_, u.surj,
      fun y => (congrArg Subtype.val (u.eta y)).trans (pt_val u.h _), u.rf, u.pe, u.form, u.inj, fun y => ?_⟩
    · rw [← pt_zero u.h, ← u.eta, et_zero]; rfl
    · rw [← u.kap, s_a', u.ind.uniq (ind_of u.h u.h un0 l l hD)]; rfl
theorem addHom_mul_inv_natCast {g : ℕ} (j : c.B →+ (Fin g → ℂ)) {n : ℕ} (hn : 0 < n) (y : c.B) :
    j (y * (n : c.B)⁻¹) = (n : ℂ)⁻¹ • j y := by
  have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [eq_inv_smul_iff₀ h, Nat.cast_smul_eq_nsmul, ← map_nsmul, nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), mul_one]
namespace UniformisationData₂
variable {p p' : c.ComplexInfiniteLevelPoint} {τ τ' : c.Tri} (u : UniformisationData₂ p τ) (u' : UniformisationData₂ p' τ')
theorem mem {y} : u.j y ∈ u.Γ ↔ (τ.x⁻¹).val * rB c y ∈ Bd.ComapAdelicLattice c.b := by rw [← pt_zero u.h, ← u.eta, et_zero]
theorem tor (y) : ∃ n : ℕ, 0 < n ∧ n • u.j y ∈ u.Γ := by
  obtain ⟨n, hn, h⟩ := torsion_exists_nsmul_mem_adelicLattice₂ ((τ.x⁻¹).val * rB c y)
  exact ⟨n, hn, by rw [← map_nsmul, mem, map_nsmul, mul_smul_comm]; exact h⟩
theorem sat {z} {n : ℕ} (hn : 0 < n) (h : n • z ∈ u.Γ) : ∃ y, u.j y = z := by
  obtain ⟨y, hy⟩ := u.surj _ h
  refine ⟨y * (n : c.B)⁻¹, ?_⟩
  rw [addHom_mul_inv_natCast _ hn, hy, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
theorem span {S : Submodule ℝ (Fin c.D.g → ℂ)} (h : ∀ y, u.j y ∈ S) (z) : z ∈ S :=
  lat_span u.h.lat (fun z hz => by obtain ⟨y, rfl⟩ := u.surj z hz; exact h y) z
theorem ext {M : Type} [AddCommGroup M] [Module ℝ M] {f f' : (Fin c.D.g → ℂ) →ₗ[ℝ] M}
    (h : ∀ y, f (u.j y) = f' (u.j y)) (z) : f z = f' z := u.span (S := LinearMap.eqLocus f f') h z
theorem A_j (y) : u.A (u.j y) = u.j (y * algebraMap c.k c.B (a0 c)) := by
  rw [← sub_eq_zero]
  refine add_zero u.h.lat (u.A.toAddMonoidHom.comp u.j - u.j.comp (AddMonoidHom.mulRight _)) (fun y => ?_) y
  refine (pt_eq_iff u.h).1 ((u.ind _).symm.trans ?_)
  change _ = pt u.h (u.j (y * _))
  rw [← u.eta, ← u.eta, map_mul (rB c), ← mul_assoc, ← eO_generator_unop, diagonalEmbedding_apply (MulOpposite.unop _), et_lin]
theorem j_inj : Function.Injective u.j := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => diagonalEmbedding_injective ?_
  have : (τ.x⁻¹).val * rB c y = 0 := eq_zero_of_forall_mul_inv_mem_lattice fun n hn => by
    rw [mul_assoc, ← map_mul, ← mem, addHom_mul_inv_natCast _ hn, hy, smul_zero]; exact zero_mem _
  rw [map_zero]; exact (Units.mul_right_eq_zero _).1 this
theorem trans {φ : Hom p'.X p.X} {T} (i : Ind u'.h u.h T φ) {w : Ad c.k ⊗[c.k] c.B}
    (hw : ∀ y, Hom.app φ _ (et p' y) = et p (w * y)) :
    ∃ g : c.B, (τ.x⁻¹).val * rB c g = w * (τ'.x⁻¹).val ∧ ∀ y, T (u'.j y) = u.j (g * y) := by
  obtain ⟨n, hn, h⟩ := u'.tor 1
  obtain ⟨g, hg⟩ := u.sat (z := T (u'.j 1)) hn (by rw [← map_nsmul]; exact i.mem h)
  have k : ∀ y, pt u.h (T (u'.j y)) = et p (w * (τ'.x⁻¹).val * rB c y) := fun y => by
    rw [← i, ← u'.eta, hw, mul_assoc]
  have e : (τ.x⁻¹).val * rB c g = w * (τ'.x⁻¹).val := by
    rw [← sub_eq_zero]
    refine eq_zero_of_forall_mul_inv_mem_lattice fun m hm => ?_
    rw [← et_zero p, sub_mul, map_sub, mul_assoc, ← map_mul, u.eta, ← k, addHom_mul_inv_natCast _ hm, hg, ← T.map_smul, ← addHom_mul_inv_natCast _ hm,
      one_mul, sub_self]
  refine ⟨g, e, fun y => ?_⟩
  rw [← sub_eq_zero]
  refine add_zero u.h.lat (T.toAddMonoidHom.comp u'.j - u.j.comp (AddMonoidHom.mulLeft _)) (fun y => ?_) y
  refine (pt_eq_iff u.h).1 ((k y).trans ?_)
  change _ = pt u.h (u.j (g * y))
  rw [← u.eta, ← e, map_mul (rB c), mul_assoc]
end UniformisationData₂
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Ui
open AbS Un
variable {c : UnitaryAlgebraSetting}
abbrev rq (c : UnitaryAlgebraSetting) (r : ℚ) : c.B := algebraMap c.k c.B (r : c.k)
theorem ratTrace_eq (y : c.B) : trQ c.k y = Algebra.trace ℚ c.k
    ((LinearMap.trace c.k c.B ∘ₗ LinearMap.mul c.k c.B) y) := rfl
theorem ratTrace_sub₂ (y y' : c.B) : trQ c.k (y - y') = trQ c.k y - trQ c.k y' := by simp only [ratTrace_eq, map_sub]
theorem ratTrace_rat_mul₂ (r : ℚ) (y : c.B) : trQ c.k (rq c r * y) = r * trQ c.k y := by
  rw [← Algebra.smul_def, ratTrace_eq, ratTrace_eq, map_smul, smul_eq_mul, ← Rat.smul_def, map_smul, smul_eq_mul]
theorem ratTrace_one_ne_zero₂ : trQ c.k (1 : c.B) ≠ 0 := by
  have : LinearMap.mulLeft c.k (1 : c.B) = LinearMap.id := LinearMap.mulLeft_one _ _
  rw [trQ, this, LinearMap.trace_id, ← map_natCast (algebraMap ℚ c.k), Algebra.trace_algebraMap]
  simp [Module.finrank_pos.ne']
theorem traceForm_rat_mul (r : ℚ) (β y y' : c.B) : fm (rq c r * β) y y' = r * fm β y y' := by
  rw [fm, fm, ← ratTrace_rat_mul₂]; congr 1
  simp only [← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
theorem traceForm_star_mul_mul (β g y y' : c.B) : fm (star g * β * g) y y' = fm β (g * y) (g * y') := by
  simp only [fm, star_mul, mul_assoc]
theorem eq_of_traceForm_eq {β β' : c.B} (h : ∀ y, fm β 1 y = fm β' 1 y) : β = β' := by
  by_contra n
  have n' := sub_ne_zero.2 n
  have x : algebraMap c.k c.B c.b.ξ ≠ 0 := (map_ne_zero _).2 c.b.ξ_ne
  have := h ((β - β')⁻¹ * (algebraMap c.k c.B c.b.ξ)⁻¹)
  rw [fm, fm, ← sub_eq_zero, ← ratTrace_sub₂, ← mul_sub, ← sub_mul, star_one, one_mul, one_mul, mul_inv_cancel_left₀ n',
    mul_inv_cancel₀ x] at this
  exact ratTrace_one_ne_zero₂ this
theorem traceForm_generator_adjoint (β y y' : c.B) : fm β (y * algebraMap c.k c.B (a0 c)) y' =
    c.D.t₀ * fm β y y' - fm β y (y' * algebraMap c.k c.B (a0 c)) := by
  have := traceForm_rat_mul (c.D.t₀ : ℚ) β y y'
  rw [← this, fm, fm, fm, ← ratTrace_sub₂, star_mul, star_alg, star_a0]; congr 1
  simp only [← Algebra.commutes (a0 c), rq, Rat.cast_intCast, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← sub_smul]
  congr 1; ring
theorem re_a : 2 * (f0 c (a0 c)).re = c.D.t₀ := by
  have := arch_star c.I.arch (a0 c)
  rw [star_a0, map_sub, map_intCast] at this
  have := congrArg Complex.re this
  simp only [Complex.sub_re, Complex.intCast_re, Complex.conj_re] at this
  linarith
theorem normSq_generator₂ : Complex.normSq (f0 c (a0 c)) = c.D.m₀ := by
  have := congrArg (f0 c) (generator_mul_star c)
  rw [map_mul, arch_star c.I.arch, Complex.mul_conj, map_intCast] at this
  exact_mod_cast this
def row (τ : c.Tri) : Fin c.D.N → ℂ := star τ.v ᵥ* c.I.ψ τ.β
theorem row_v (τ : c.Tri) : 0 < (row τ ⬝ᵥ τ.v).re := by rw [row, ← Matrix.dotProduct_mulVec]; exact τ.line
theorem v_ne (τ : c.Tri) : τ.v ≠ 0 := fun h => by simpa [h] using row_v τ
theorem row_mul {τ τ' : c.Tri} {γ : c.B} {r : ℚ} (h : (τ.β : c.B) = rq c r * (star γ * τ'.β * γ)) :
    row τ = (r : ℂ) • (star (c.I.ψ γ *ᵥ τ.v) ᵥ* c.I.ψ τ'.β ᵥ* c.I.ψ γ) := by
  rw [row, h, map_mul, arch_smul c.I.arch, map_mul, map_mul, c.I.arch.2, Matrix.star_mulVec, map_ratCast]
  simp [Matrix.vecMul_smul, Matrix.vecMul_vecMul, mul_assoc]
theorem row_hom {τ τ' : c.Tri} {γ : c.B} {r : ℚ} {l : ℂ} (h : (τ.β : c.B) = rq c r * (star γ * τ'.β * γ))
    (hl : c.I.ψ γ *ᵥ τ.v = l • τ'.v) : row τ = (r * conj l) • (row τ' ᵥ* c.I.ψ γ) := by
  rw [row_mul h, hl, star_smul, Matrix.smul_vecMul, Matrix.smul_vecMul, smul_smul]; rfl
theorem row_norm {τ τ' : c.Tri} {γ : c.B} {r : ℚ} {l : ℂ} (h : (τ.β : c.B) = rq c r * (star γ * τ'.β * γ))
    (hl : c.I.ψ γ *ᵥ τ.v = l • τ'.v) : row τ ⬝ᵥ τ.v = (r * conj l * l) * (row τ' ⬝ᵥ τ'.v) := by
  rw [row_hom h hl, smul_dotProduct, ← Matrix.dotProduct_mulVec, hl, dotProduct_smul]
  simp only [smul_eq_mul]; ring
theorem coef_ne {τ τ' : c.Tri} {γ : c.B} {r : ℚ} {l : ℂ} (h : (τ.β : c.B) = rq c r * (star γ * τ'.β * γ))
    (hl : c.I.ψ γ *ᵥ τ.v = l • τ'.v) : (r * conj l : ℂ) ≠ 0 := fun e => by
  simpa [row_norm h hl, e] using row_v τ
variable {p p' : c.ComplexInfiniteLevelPoint} {τ τ' : c.Tri} (u : UniformisationData₂ p τ) (u' : UniformisationData₂ p' τ')
theorem kap (y) : u.A (u.j y) - conj (f0 c (a0 c)) • u.j y = u.κ (row τ ᵥ* c.I.ψ y) := by
  rw [u.kap, row, Matrix.vecMul_vecMul]
theorem ex_lin {M : Type} [AddCommGroup M] [Module ℝ M] (f : c.B →+ M) :
    ∃ T : (Fin c.D.g → ℂ) →ₗ[ℝ] M, ∀ y, T (u.j y) = f y := by
  obtain ⟨b, hb⟩ := u.h.lat
  choose y hy using fun i => u.surj (b i) (hb ▸ Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨b.constr ℝ fun i => f (y i), fun x => ?_⟩
  have k : ∀ z ∈ Submodule.span ℤ (Set.range b), ∃ x, u.j x = z ∧ b.constr ℝ (fun i => f (y i)) z = f x := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z h => obtain ⟨i, rfl⟩ := h; exact ⟨y i, hy i, by simp⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add z w _ _ h h' =>
      obtain ⟨x, rfl, h⟩ := h; obtain ⟨x', rfl, h'⟩ := h'
      exact ⟨x + x', by simp, by rw [map_add, map_add, h, h']⟩
    | smul a z _ h =>
      obtain ⟨x, rfl, h⟩ := h
      exact ⟨a • x, map_zsmul _ _ _, by rw [map_zsmul, map_zsmul, h]⟩
  obtain ⟨n, hn, h⟩ := u.tor x
  obtain ⟨x', e, h'⟩ := k _ (hb ▸ h)
  rw [← map_nsmul] at e
  rw [u.j_inj e, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h'
  exact smul_right_injective _ (Nat.cast_ne_zero.2 hn.ne') h'
theorem ext₂ {F F' : (Fin c.D.g → ℂ) →ₗ[ℝ] (Fin c.D.g → ℂ) →ₗ[ℝ] ℝ}
    (h : ∀ y y', F (u.j y) (u.j y') = F' (u.j y) (u.j y')) (z w) : F z w = F' z w :=
  LinearMap.congr_fun (u.ext (f := F) (f' := F') (fun y => LinearMap.ext (u.ext (h y))) z) w
theorem A_sq (z) : u.A (u.A z) = (2 * (f0 c (a0 c)).re) • u.A z - (Complex.normSq (f0 c (a0 c))) • z := by
  rw [re_a, normSq_generator₂]
  refine u.ext (f := (u.A * u.A).restrictScalars ℝ)
    (f' := (c.D.t₀ : ℝ) • u.A.restrictScalars ℝ - (c.D.m₀ : ℝ) • LinearMap.id) (fun y => ?_) z
  change u.A (u.A _) = (c.D.t₀ : ℝ) • u.A _ - (c.D.m₀ : ℝ) • u.j y
  rw [u.A_j, u.A_j, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_sub]
  congr 1
  have := generator_mul_star c
  rw [star_a0] at this
  have e : a0 c * a0 c = c.D.t₀ * a0 c - c.D.m₀ := by linear_combination -this
  rw [mul_assoc, ← map_mul, e, map_sub, map_mul, map_intCast, map_intCast, mul_sub, zsmul_eq_mul, zsmul_eq_mul,
    ← mul_assoc, ← Int.cast_comm, ← Int.cast_comm, mul_assoc]
theorem adj (z w) : u.E (u.A z) w = 2 * (f0 c (a0 c)).re * u.E z w - u.E z (u.A w) := by
  rw [re_a]
  refine ext₂ u (F := u.E ∘ₗ u.A.restrictScalars ℝ)
    (F' := (c.D.t₀ : ℝ) • u.E - u.E.compl₂ (u.A.restrictScalars ℝ)) (fun y y' => ?_) z w
  change u.E (u.A _) _ = (c.D.t₀ : ℝ) * u.E _ _ - u.E _ (u.A _)
  rw [u.A_j, u.A_j, u.form, u.form, u.form, traceForm_generator_adjoint]
  push_cast; ring
theorem one_ne : (1 : Fin c.D.g → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, c.D.g_pos⟩)
theorem q_ne : u.q ≠ 0 := fun h => one_ne (nondeg u.rf fun w =>
  ext₂ u (F := u.E) (F' := 0) (fun y y' => by rw [u.form, h]; simp) w 1)
end UnitaryShimuraModels.Ui
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
open MulOpposite
def RowVectorModuleUniqueness : Prop := ∀ (c : UnitaryAlgebraSetting) (V : Type) [AddCommGroup V] [Module ℂ V], Module.finrank ℂ V = c.D.N →
  ∀ ρ : c.Bᵐᵒᵖ →+* Module.End ℂ V, (∀ a v, ρ (op (algebraMap c.k c.B a)) v = f0 c a • v) →
  ∃ κ : (Fin c.D.N → ℂ) ≃ₗ[ℂ] V, ∀ r y, ρ (op y) (κ r) = κ (r ᵥ* c.I.ψ y)
def LeftMulTraceFormula₂ : Prop := ∀ (c : UnitaryAlgebraSetting) (φ : c.k →+* ℂ) (ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
  ∀ y : c.B, φ (LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y)) = c.D.N * (ψ y).trace
def RealTensorIdempotents₂ : Prop := ∀ (c : UnitaryAlgebraSetting) (φ : c.k →+* ℂ) (l : ℂ), ∃ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → c.k),
  ∑ i, (r i : ℂ) * φ (a i) = l ∧ ∀ φ' : c.k →+* ℂ, InfinitePlace.mk φ' ≠ InfinitePlace.mk φ →
    ∑ i, (r i : ℂ) * φ' (a i) = 0
def LatticeSpanFreeRankOne : Prop := ∀ (c : UnitaryAlgebraSetting) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)),
  UnitarySimilitudeShimura.IsLat Γ → (∀ o, ∀ z ∈ Γ, T o z ∈ Γ) → ∃ (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (Fin c.D.g → ℂ)) (z₀ : Fin c.D.g → ℂ),
    (∀ o, ρ (c.b.eO o) = T o) ∧ z₀ ∈ Γ ∧ ∀ z ∈ Γ, ∃ y, ρ (op y) z₀ = z
def InvariantSkewFormRepresentation : Prop := ∀ (c : UnitaryAlgebraSetting) (F : c.B →+ c.B →+ ℚ), (∀ y y' b, F (y * b) y' = F y (y' * star b)) →
  (∀ y y', F y y' = -F y' y) → ∃ β : c.B, star β = β ∧ ∀ y y', F y y' = fm β y y'
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
open MulOpposite Complex Matrix
open scoped ComplexOrder
variable {c : UnitaryAlgebraSetting}
abbrev Mx (c : UnitaryAlgebraSetting) : Type := Matrix (Fin c.D.N) (Fin c.D.N) ℂ
abbrev ComplexLieSpace₂ (c : UnitaryAlgebraSetting) : Type := Fin c.D.g → ℂ
theorem emb_star (φ : c.k →+* ℂ) (x : c.k) : φ (star x) = conj (φ x) := by
  obtain ⟨ψ, h⟩ := c.dat.definite φ
  exact arch_star (ψ := ψ) h x
theorem emb_im (φ : c.k →+* ℂ) : (φ (a0 c)).im ≠ 0 := by
  obtain ⟨ψ, h⟩ := c.dat.definite φ
  exact arch_im (ψ := ψ) h
theorem xi_re (φ : c.k →+* ℂ) : (φ c.b.ξ).re = 0 := by
  have := congrArg Complex.re (emb_star φ c.b.ξ)
  rw [c.b.ξ_star, map_neg] at this
  simp at this; linarith
theorem xi_im (φ : c.k →+* ℂ) : (φ c.b.ξ).im ≠ 0 := fun h =>
  c.b.ξ_ne (φ.injective (by rw [map_zero]; exact Complex.ext (xi_re φ) h))
structure Eps (φ : c.k →+* ℂ) (l : ℂ) where
  n : ℕ
  r : Fin n → ℝ
  a : Fin n → c.k
  h1 : ∑ i, (r i : ℂ) * φ (a i) = l
  h0 : ∀ φ' : c.k →+* ℂ, InfinitePlace.mk φ' ≠ InfinitePlace.mk φ → ∑ i, (r i : ℂ) * φ' (a i) = 0
theorem ex_eps (id : RealTensorIdempotents₂) (φ : c.k →+* ℂ) (l : ℂ) : Nonempty (Eps φ l) := by
  obtain ⟨n, r, a, h1, h0⟩ := id c φ l
  exact ⟨⟨n, r, a, h1, h0⟩⟩
theorem Eps.tr {φ : c.k →+* ℂ} {l : ℂ} (ε : Eps φ l) (t : c.k) :
    ∑ i, ε.r i * (Algebra.trace ℚ c.k (star (ε.a i) * t) : ℚ) = 2 * (conj l * φ t).re := by
  classical
  have e1 : ∀ x : c.k, ((Algebra.trace ℚ c.k x : ℚ) : ℂ) = ∑ σ : c.k →+* ℂ, σ x := fun x => by
    have := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x)
    rw [eq_ratCast] at this
    rw [this]
    exact (Fintype.sum_equiv (RingHom.equivRatAlgHom _ _) _ _ fun σ => rfl).symm
  have ne : ComplexEmbedding.conjugate φ ≠ φ := fun h => emb_im φ (Complex.conj_eq_iff_im.1 (by
    conv_rhs => rw [← h]
    rfl))
  apply Complex.ofReal_injective
  have e2 : ((∑ i, ε.r i * (Algebra.trace ℚ c.k (star (ε.a i) * t) : ℚ) : ℝ) : ℂ) =
      ∑ σ : c.k →+* ℂ, conj (∑ i, (ε.r i : ℂ) * σ (ε.a i)) * σ t := by
    push_cast
    simp only [e1, Finset.mul_sum, map_sum, Finset.sum_mul, map_mul, emb_star, conj_ofReal, mul_assoc]
    exact Finset.sum_comm
  rw [e2, Finset.sum_eq_add_of_mem φ (ComplexEmbedding.conjugate φ) (Finset.mem_univ _) (Finset.mem_univ _) ne.symm
    fun σ _ h => by
      rw [ε.h0 σ fun e => ?_, map_zero, zero_mul]
      rcases InfinitePlace.mk_eq_iff.1 e.symm with e | e
      exacts [h.1 e.symm, h.2 e.symm]]
  have : ∑ i, (ε.r i : ℂ) * ComplexEmbedding.conjugate φ (ε.a i) = conj l := by simp [← ε.h1]
  rw [this, ε.h1, ← Complex.add_conj]; simp
theorem traceForm_mul_central (β y y' : c.B) (a : c.k) : fm β (y * algebraMap _ _ a) y' = Algebra.trace ℚ c.k
    (star a * (c.b.ξ * LinearMap.trace c.k c.B (LinearMap.mulLeft c.k (star y * β * y')))) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star (y * algebraMap _ _ a) * β * y')) =
      star a • c.b.ξ • LinearMap.mulLeft c.k (star y * β * y') := LinearMap.ext fun x => by
    simp [← Algebra.commutes, ← Algebra.smul_def, mul_assoc]
  rw [fm, trQ, this]; simp
variable (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace₂ c)) (z₀ : ComplexLieSpace₂ c)
abbrev rk (a : c.k) : Module.End ℂ (ComplexLieSpace₂ c) := ρ (op (algebraMap c.k c.B a))
theorem rk_comm (a : c.k) (y : c.B) (z) : rk ρ a (ρ (op y) z) = ρ (op y) (rk ρ a z) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← op_mul, ← op_mul, Algebra.commutes]
def Eps.op {φ : c.k →+* ℂ} {l : ℂ} (ε : Eps φ l) : Module.End ℂ (ComplexLieSpace₂ c) := ∑ i, (ε.r i : ℂ) • rk ρ (ε.a i)
theorem Eps.comm {φ : c.k →+* ℂ} {l : ℂ} (ε : Eps φ l) (a : c.k) (z) : rk ρ a (ε.op ρ z) = ε.op ρ (rk ρ a z) := by
  simp [Eps.op, rk_comm ρ a]
def RealGraphSpan (ψ : c.B →+* Mx c) : Submodule ℝ (ComplexLieSpace₂ c × Mx c) := Submodule.span ℝ (Set.range fun y => (ρ (op y) z₀, ψ y))
variable {ρ z₀} {φ : c.k →+* ℂ} {ψ : c.B →+* Mx c}
theorem RealGraphSpan.act {x} (h : x ∈ RealGraphSpan ρ z₀ ψ) (b : c.B) : (ρ (op b) x.1, x.2 * ψ b) ∈ RealGraphSpan ρ z₀ ψ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y, rfl⟩ := h
    exact Submodule.subset_span ⟨y * b, by simp⟩
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul]; exact (RealGraphSpan ρ z₀ ψ).zero_mem
  | add x y _ _ h h' => simpa [add_mul] using add_mem h h'
  | smul r x _ h => simpa using Submodule.smul_mem _ r h
theorem RealGraphSpan.cen (A : UnitarySimilitudeShimura.IsArch φ ψ) {z Y} (h : (z, Y) ∈ RealGraphSpan ρ z₀ ψ) (a : c.k) : (rk ρ a z, φ a • Y) ∈ RealGraphSpan ρ z₀ ψ := by
  simpa [arch_smul A] using RealGraphSpan.act h (algebraMap _ _ a)
theorem RealGraphSpan.eps (A : UnitarySimilitudeShimura.IsArch φ ψ) {l} (ε : Eps φ l) {z Y} (h : (z, Y) ∈ RealGraphSpan ρ z₀ ψ) :
    (ε.op ρ z, l • Y) ∈ RealGraphSpan ρ z₀ ψ := by
  have := Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (ε.r i) (RealGraphSpan.cen A h (ε.a i))
  convert this using 1
  rw [show l • Y = _ from congrArg (· • Y) ε.h1.symm]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Eps.op, Finset.sum_smul, mul_smul]
theorem RealGraphSpan.snd (id : RealTensorIdempotents₂) (A : UnitarySimilitudeShimura.IsArch φ ψ) (Y : Mx c) : ∃ z, (z, Y) ∈ RealGraphSpan ρ z₀ ψ := by
  have : Y ∈ Submodule.span ℂ (Set.range ψ) := by rw [arch_span A]; trivial
  induction this using Submodule.span_induction with
  | mem x h => obtain ⟨y, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ h h' => obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'; exact ⟨_, add_mem h h'⟩
  | smul l x _ h => obtain ⟨_, h⟩ := h; obtain ⟨ε⟩ := ex_eps id φ l; exact ⟨_, RealGraphSpan.eps A ε h⟩
theorem RealGraphSpan.fst (sp : ∀ S : Submodule ℝ (ComplexLieSpace₂ c), (∀ y, ρ (op y) z₀ ∈ S) → ∀ z, z ∈ S) (z) :
    ∃ Y, (z, Y) ∈ RealGraphSpan ρ z₀ ψ := by
  obtain ⟨x, hx, rfl⟩ := sp ((RealGraphSpan ρ z₀ ψ).map (LinearMap.fst _ _ _))
    (fun y => ⟨_, Submodule.subset_span ⟨y, rfl⟩, rfl⟩) z
  exact ⟨x.2, hx⟩
variable {E : ComplexLieSpace₂ c →ₗ[ℝ] ComplexLieSpace₂ c →ₗ[ℝ] ℝ} {q : ℚ} {β : c.B}
theorem RealGraphSpan.form (tr : LeftMulTraceFormula₂) (A : UnitarySimilitudeShimura.IsArch φ ψ) (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ))
    {l} (ε : Eps φ l) {x x'} (h : x ∈ RealGraphSpan ρ z₀ ψ) (h' : x' ∈ RealGraphSpan ρ z₀ ψ) :
    E (ε.op ρ x.1) x'.1 = q * (2 * (c.D.N * (conj l * (φ c.b.ξ * (x.2ᴴ * ψ β * x'.2).trace)).re)) := by
  induction h using Submodule.span_induction with
  | zero => simp
  | add x y _ _ h h' => simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, h, h', conjTranspose_add,
      add_mul, trace_add, mul_add, add_re]
  | smul r x _ h =>
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.map_smul_of_tower, map_smul, LinearMap.smul_apply, h,
      conjTranspose_smul, star_trivial, smul_mul_assoc, trace_smul, mul_smul_comm, smul_re, smul_eq_mul]
    ring
  | mem x h =>
    obtain ⟨y, rfl⟩ := h
    induction h' using Submodule.span_induction with
    | zero => simp
    | add x y _ _ h h' => simp only [Prod.fst_add, Prod.snd_add, map_add, h, h', trace_add, mul_add, add_re]
    | smul r x _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, h, trace_smul, mul_smul_comm, smul_re, smul_eq_mul]
      ring
    | mem x h =>
      obtain ⟨y', rfl⟩ := h
      have e1 : ε.op ρ (ρ (op y) z₀) = ∑ i, ε.r i • ρ (op (y * algebraMap _ _ (ε.a i))) z₀ := by simp [Eps.op]
      have e2 := ε.tr (c.b.ξ * LinearMap.trace c.k c.B (LinearMap.mulLeft c.k (star y * β * y')))
      rw [map_mul, tr c φ ψ A, map_mul, map_mul, A.2] at e2
      simp only [e1, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, F, traceForm_mul_central, smul_eq_mul]
      push_cast
      simp only [mul_left_comm _ (q : ℝ), ← Finset.mul_sum, e2]
      simp; left; ring
theorem RealGraphSpan.sgn (id : RealTensorIdempotents₂) (tr : LeftMulTraceFormula₂) (A : UnitarySimilitudeShimura.IsArch φ ψ)
    (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ)) (pos : ∀ v, v ≠ 0 → 0 < E (I • v) v) (hβ : β ≠ 0)
    (hq : q ≠ 0) (ε : Eps φ 1) {z Y} (h : (z, Y) ∈ RealGraphSpan ρ z₀ ψ) (hY : Y ≠ 0) {γ : ℂ} (hγ : γ.re = (φ (a0 c)).re)
    (e : rk ρ (a0 c) (ε.op ρ z) = γ • ε.op ρ z) :
    ∃ t : ℝ, 0 < t ∧ γ.im * t = (φ (a0 c)).im * (q * (φ c.b.ξ).im) * (Yᴴ * ψ β * Y).trace.re := by
  have hN : (0 : ℝ) < c.D.N := Nat.cast_pos.2 (NeZero.pos _)
  have hw := RealGraphSpan.eps A ε h
  rw [one_smul] at hw
  have w0 : ε.op ρ z ≠ 0 := fun c0 => by
    rw [c0] at hw
    obtain ⟨z', hz'⟩ := RealGraphSpan.snd (ρ := ρ) (z₀ := z₀) id A (φ c.b.ξ • (ψ β * Y))
    have f := RealGraphSpan.form tr A F ε hz' hw
    set Z := φ c.b.ξ • (ψ β * Y) with hZ
    have : φ c.b.ξ * (Zᴴ * ψ β * Y).trace = (Zᴴ * Z).trace := by
      conv_rhs => enter [1, 2]; rw [hZ]
      rw [mul_smul_comm, trace_smul, mul_assoc, smul_eq_mul]
    simp only [map_zero, map_one, one_mul, this] at f
    have f1 : (Zᴴ * Z).trace.re = 0 := by simpa [hq, hN.ne'] using f
    have f2 := (Complex.nonneg_iff.1 (posSemidef_conjTranspose_mul_self Z).trace_nonneg).2
    have := trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext f1 f2.symm)
    rw [hZ, smul_eq_zero, map_eq_zero] at this
    have e3 := congrArg (ψ β⁻¹ * ·) (this.resolve_left c.b.ξ_ne)
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hβ, map_one, one_mul, mul_zero] at e3
    exact hY e3
  have f := RealGraphSpan.form tr A F ε (sub_mem (RealGraphSpan.cen A h (a0 c)) (Submodule.smul_mem _ γ.re h)) hw
  have e1 : ε.op ρ (rk ρ (a0 c) z - γ.re • z) = γ.im • I • ε.op ρ z := by
    rw [map_sub, ← ε.comm, e, LinearMap.map_smul_of_tower, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← sub_smul]
    congr 1; apply Complex.ext <;> simp
  have e2 : φ (a0 c) • Y - γ.re • Y = ((φ (a0 c)).im * I) • Y := by
    rw [← Complex.coe_smul, ← sub_smul]
    congr 1; apply Complex.ext <;> simp [hγ]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, e1, e2, map_smul, LinearMap.smul_apply,
    conjTranspose_smul, smul_mul_assoc, trace_smul, smul_eq_mul] at f
  refine ⟨E (I • ε.op ρ z) (ε.op ρ z) / (2 * c.D.N), div_pos (pos _ w0) (by positivity), ?_⟩
  rw [← mul_div_assoc, f]
  simp [xi_re φ]
  field_simp
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
open Cl Lvc Complex Multiplicative
variable {c : UnitaryAlgebraSetting} (p : c.ComplexInfiniteLevelPoint) {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
  {e : SchemeHomOver (𝟙 (Sp ℂ)) p.X.f ≃ ((Fin c.D.g → ℂ) ⧸ Γ.toAddSubgroup)} (h : UnitarySimilitudeShimura.Unif p.X.f p.X.L c.D.g Γ e)
include h in
theorem ex_form (un0 : DifferentialInducesHom) (ent : Entry) : ∃ E, UnitarySimilitudeShimura.RForm Γ E ∧ UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg p.X.f p.X.L Γ e p.L E := by
  obtain ⟨E, h1, h2, -⟩ := c.un1 _ _ _ _ _ h p.L p.inv
  refine ⟨E, ⟨h1, fun z hz => ?_⟩, h2⟩
  obtain ⟨u, θ, iso, -, li, -⟩ := ent c.k c.D ℂ _ ⟨3, 4, 0, 1, Fin.elim0, le_rfl, le_rfl, one_pos, fun s => s.elim0⟩ p
  obtain ⟨Γ', e', h'⟩ := ex_unif u.X
  obtain ⟨E', -, h3, h4⟩ := c.un1 _ _ _ _ _ h' u.u.pol u.u.pol_isInvertible
  obtain ⟨T, hT⟩ := ex_ind h h' un0 θ
  have hi := invertible_pullback (Hom.m θ) u.u.pol_isInvertible
  have cl : SameCl p.X (tp (pb (Hom.m θ) u.u.pol) 1) (tp p.L 4) := by
    rw [sameCl_iff_mum_cl_eq (invertible_tensorPower hi 1) (invertible_tensorPower p.inv 4), cl_tensorPower hi, one_nsmul,
      cl_eq.2 ((Polarisation.locIsoOnBase_iff_nonempty_iso_of_field _ _ _).1 li)]
  have f := form_of_cl h c.hsg p.inv hi h2 (pairing_pullback u.u.pol_isInvertible h3 hT) (by norm_num) one_pos cl (I • z) z
  have T0 : T z ≠ 0 := fun c0 => hz (add_zero h.lat (LinearMap.ker T).subtype.toAddMonoidHom (fun y => by
    rw [← pt_zero h]
    have : Hom.app θ _ (pt h y.1) = Hom.app θ _ 0 := by rw [hT, y.2, map_zero, map_zero]
    exact Subtype.ext ((cancel_mono (Hom.m θ)).1 (congrArg Subtype.val this))) ⟨z, c0⟩)
  have := (h4 u.u.pol_veryAmple).2 _ T0
  simp only [LinearMap.compl₁₂_apply, LinearMap.coe_restrictScalars, map_smul] at f
  push_cast at f
  linarith
theorem nsmul_mul_diagonalEmbedding_inv (w : Ad c.k ⊗[c.k] c.B) {n : ℕ} (hn : 0 < n) : n • (w * rB c (n : c.B)⁻¹) = w := by
  rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc, ← map_natCast (rB c), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, mul_one]
theorem ex_w (f : c.B →+ p.X.P ℂ) (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • f y = 0)
    (lin : ∀ o y, f (y * (c.b.eO o).unop) = orderActionOnPoints p.i o (f y)) : ∃ w, ∀ y, et p (w * rB c y) = f y := by
  have sj : ∀ y, ∃ w, et p w = f y := fun y => by
    obtain ⟨n, hn, h⟩ := tor y
    obtain ⟨w, hw⟩ := p.μ.surj _ n hn h
    exact ⟨_, (et_eV p w).trans hw⟩
  choose s hs using sj
  obtain ⟨w, -, hw⟩ := lim (Bd.isCompact_comapAdelicLattice c.b) (fun m => m • s (m : c.B)⁻¹) fun m n hm hn =>
    ⟨n • s ((m * n : ℕ) : c.B)⁻¹ - s (m : c.B)⁻¹, (et_zero p).1 (by
      have : (m : c.B) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
      have : (n : c.B) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [map_sub, map_nsmul, hs, hs, ← map_nsmul, Nat.cast_mul, mul_inv_rev, nsmul_eq_mul, mul_inv_cancel_left₀ this,
        sub_self]), by rw [smul_sub, mul_smul]; abel⟩
  refine ⟨w, fun y => ?_⟩
  obtain ⟨n, o, hn, ho⟩ := c.b.orderEmbedding_span y
  obtain ⟨z, hz, e⟩ := hw n hn
  have e1 : w * rB c (n : c.B)⁻¹ = s (n : c.B)⁻¹ + z := by
    rw [← sub_eq_zero]
    refine Bd.nsmul_cancel hn ?_
    rw [smul_sub, nsmul_mul_diagonalEmbedding_inv _ hn, smul_add, sub_eq_zero]; exact e
  have e2 : y = (n : c.B)⁻¹ * (c.b.eO o).unop := by
    rw [← ho, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  rw [e2, lin, map_mul (rB c), ← mul_assoc, diagonalEmbedding_apply (MulOpposite.unop _), et_lin, e1, map_add, hs, (et_zero p).2 hz,
    _root_.add_zero]
theorem Ps_rat (ν : Ad c.k) (y y' : c.B) : Bd.TransportedAdelicForm₂ c.b (1 ⊗ₜ y) (ν • rB c y') = c.b.χ (ν * algebraMap c.k _
    (LinearMap.trace c.k c.B (LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * y'))))) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * y')) = c.b.ξ • LinearMap.mulLeft c.k (star y * y') :=
    LinearMap.ext fun x => by simp [Algebra.smul_def]
  rw [Bd.Ps_eq, mul_smul_comm, Bd.adelicTrace_smul, dagger_tmul₂, map_one, diagonalEmbedding_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    Bd.adelicTrace_one_tmul, this, map_smul, smul_eq_mul, map_mul (algebraMap c.k (Ad c.k))]
  congr 1; ring
theorem sim_of (w : Ad c.k ⊗[c.k] c.B) (β : c.Bˣ) (ζ : Multiplicative RatModInt →* ℂˣ) (hζ : Function.Injective ζ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm₂ c.b (w * rB c y) (w * rB c y'))) : ℂ) =
      exp (2 * Real.pi * I * (s * (fm β.1 y y' : ℚ) : ℝ))) :
    ∃ x : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B, (x⁻¹).val = w ∧ ∃ ν, UnitarySimilitudeShimura.Sim c.C β.1 x ν := by
  obtain ⟨ζ', hζ', h'⟩ := ex_std hs
  obtain ⟨ν, n1, h1⟩ := ex_nu c.b ζ ζ' hζ
  obtain ⟨ν', n2, h2⟩ := ex_nu c.b ζ' ζ hζ'
  have z : ∀ Z : Ad c.k ⊗[c.k] c.B, (∀ y y', Bd.TransportedAdelicForm₂ c.b (1 ⊗ₜ y) (Z * rB c y') = 0) → Z = 0 := fun Z hZ =>
    eq_zero_of_forall_mul_inv_mem_lattice fun n _ => Bd.mem_comapAdelicLattice_of_orthogonal c.b fun y => hZ y _
  have e1 : ν * ν' = 1 := by
    have : (ν * ν' - 1) • (1 : Ad c.k ⊗[c.k] c.B) = 0 := z _ fun y y' => by
      rw [smul_mul_assoc, one_mul, Ps_rat, sub_mul, map_sub, one_mul, sub_eq_zero, mul_assoc]
      exact ofAdd.injective (hζ ((h1 _).trans (h2 _)))
    rw [← sub_eq_zero]
    apply Algebra.TensorProduct.includeLeft_injective (S := c.k) (B := c.B) (algebraMap c.k c.B).injective
    simpa [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] using this
  have e2 : dag c.B (adc c.C) w * w = ν • rB c β := by
    rw [← sub_eq_zero]
    refine z _ fun y y' => ?_
    rw [sub_mul, map_sub, sub_eq_zero, mul_assoc, ← Bd.Ps_adj, smul_mul_assoc, ← map_mul, Ps_rat]
    refine ofAdd.injective (hζ (Units.ext ?_))
    rw [h1, c.b.χ_rat, h', ← diagonalEmbedding_apply, H, fm, mul_assoc (star y)]; rfl
  have e3 : (ν' • rB c (β⁻¹ : c.Bˣ) * dag c.B (adc c.C) w) * w = 1 := by
    rw [mul_assoc, e2, smul_mul_smul_comm, ← map_mul, Units.inv_mul, map_one, mul_comm, e1, one_smul]
  set w' := ν' • rB c (β⁻¹ : c.Bˣ) * dag c.B (adc c.C) w
  have e4 : w * w' = 1 := by
    have := OrzechProperty.injective_of_surjective_endomorphism (LinearMap.mulLeft (Ad c.k) w') fun y =>
      ⟨w * y, by simp [← mul_assoc, e3]⟩
    apply this; simp [← mul_assoc, e3]
  refine ⟨⟨w', w, e3, e4⟩, rfl, ⟨⟨ν', n2⟩, ⟨ν, n1⟩, Subtype.ext (by simpa [mul_comm] using e1), Subtype.ext e1⟩, ?_⟩
  change dag c.B (adc c.C) w' * rB c β * w' = ν' ⊗ₜ 1
  have : rB c β = ν' • (dag c.B (adc c.C) w * w) := by rw [e2, smul_smul, mul_comm, e1, one_smul]
  clear_value w'
  rw [this, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← adjointInvolution_mul, e4, dagger_one, one_mul, e4]
  simp [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
theorem weil_eq {E} (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg p.X.f p.X.L Γ e p.L E) : ∃ ζ : Multiplicative RatModInt →* ℂˣ, Function.Injective ζ ∧
    ∀ a a' z z', et p a = pt h z → et p a' = pt h z' → ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (Bd.TransportedAdelicForm₂ c.b (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (c.sg * (n * E z z') : ℝ)) := by
  obtain ⟨ζ, h1, h2⟩ := p.μ.weil
  refine ⟨ζ, h1, fun a a' z z' ha ha' n hn hz hz' => ?_⟩
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have k : ∀ z : Fin c.D.g → ℂ, (n : ℂ)⁻¹ • n • z = z := fun z => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have t : ∀ {z}, n • z ∈ Γ → n • pt h z = 0 := fun hz => by rw [← map_nsmul, pt_zero]; exact hz
  have w1 := pair_W h pe hn hz hz'
  rw [k, k] at w1
  have w2 : W p.X p.L n (et p a) (et p a') _ := h2 n (c.b.eV.symm a) (c.b.eV.symm a') hn
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha).trans (t hz))
    (by rw [← p.μ.ker, map_nsmul]; exact (congrArg _ ha').trans (t hz'))
  rw [ha, ha'] at w2
  have := (W.existsUnique_weilPairing_value p.inv hn (t hz) (t hz')).unique w2 w1
  rw [one_mul, ← map_nsmul] at this
  refine this.trans ?_
  congr 3
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul]
  field_simp
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open NumberField
open scoped Matrix TensorProduct ComplexConjugate
open Matrix MulOpposite
noncomputable section
namespace UnitaryShimuraModels.Un
namespace ArchimedeanEmbeddingAlgebra
section gen
variable {N : ℕ} {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]

theorem psi_smul {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (a : k) (y : B) : ψ (a • y) = φ a • ψ y := by
  rw [Algebra.smul_def, map_mul, h]
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_mul]

theorem psi_sum {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) {ι : Type} [Fintype ι] (b : Module.Basis ι k B) (x : B) :
    ψ x = ∑ i, φ (b.repr x i) • ψ (b i) := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => psi_smul h _ _

theorem exists_w (hd : Module.finrank k B = N ^ 2) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (hs : Submodule.span ℂ (Set.range ψ) = ⊤) :
    ∃ w : Module.Basis (Fin (Module.finrank k B)) ℂ (Matrix (Fin N) (Fin N) ℂ),
      ∀ i, w i = ψ (Module.finBasis k B i) := by
  have le : ⊤ ≤ Submodule.span ℂ (Set.range fun i => ψ (Module.finBasis k B i)) := by
    rw [← hs, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    rw [psi_sum h (Module.finBasis k B) y]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have card : Fintype.card (Fin (Module.finrank k B)) = Module.finrank ℂ (Matrix (Fin N) (Fin N) ℂ) := by
    rw [Fintype.card_fin, hd, Module.finrank_matrix]; simp [sq]
  exact ⟨basisOfTopLeSpanOfCardEqFinrank _ le card, fun i => by simp⟩

theorem exists_R (hd : Module.finrank k B = N ^ 2) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (hs : Submodule.span ℂ (Set.range ψ) = ⊤)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Bᵐᵒᵖ →+* Module.End ℂ V)
    (hρ : ∀ a v, ρ (op (algebraMap k B a)) v = φ a • v) :
    ∃ R : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Module.End ℂ V, (∀ y, R (ψ y) = ρ (op y)) ∧
      ∀ m m', R (m * m') = R m' * R m := by
  obtain ⟨w, hw⟩ := exists_w hd h hs
  set b := Module.finBasis k B with hb
  let R := w.constr ℂ (fun i => ρ (op (b i)))
  have hsm : ∀ (a : k) (y : B), ρ (op (a • y)) = φ a • ρ (op y) := fun a y => by
    rw [Algebra.smul_def, op_mul, map_mul]
    ext v
    simp [hρ]
  have hR : ∀ y, R (ψ y) = ρ (op y) := fun y => by
    have e1 : ∀ i, R (ψ (b i)) = ρ (op (b i)) := fun i => by
      rw [← hw i]; exact w.constr_basis ℂ _ i
    rw [psi_sum h b y, map_sum]
    have e2 : ρ (op y) = ∑ i, ρ (op (b.repr y i • b i)) := by
      conv_lhs => rw [← b.sum_repr y]
      exact map_sum (ρ.toAddMonoidHom.comp (opAddEquiv (α := B)).toAddMonoidHom) _ _
    rw [e2]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, e1, hsm]
  have h1 : ∀ m' y, R (ψ y * m') = R m' * R (ψ y) := fun m' y => by
    have hm : m' ∈ Submodule.span ℂ (Set.range ψ) := by rw [hs]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z, rfl⟩ := hx
      rw [← map_mul, hR, hR, hR, op_mul, map_mul]
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add, map_add, hx, hz, map_add, add_mul]
    | smul c x _ hx => rw [mul_smul_comm, map_smul, hx, map_smul, smul_mul_assoc]
  refine ⟨R, hR, fun m m' => ?_⟩
  have hm : m ∈ Submodule.span ℂ (Set.range ψ) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    exact h1 _ _
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul, map_add, hx, hz, map_add, mul_add]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, hx, map_smul, mul_smul_comm]

theorem kap (hN : N ≠ 0) (hd : Module.finrank k B = N ^ 2) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (hs : Submodule.span ℂ (Set.range ψ) = ⊤)
    {V : Type} [AddCommGroup V] [Module ℂ V] (hV : Module.finrank ℂ V = N) (ρ : Bᵐᵒᵖ →+* Module.End ℂ V)
    (hρ : ∀ a v, ρ (op (algebraMap k B a)) v = φ a • v) :
    ∃ κ : (Fin N → ℂ) ≃ₗ[ℂ] V, ∀ r y, ρ (op y) (κ r) = κ (r ᵥ* ψ y) := by
  classical
  obtain ⟨R, hR, hm⟩ := exists_R hd h hs ρ hρ
  have : NeZero N := ⟨hN⟩
  have hV0 : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  have hV1 : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  let e : Fin N → Fin N → ℂ := fun i => Pi.single i 1
  let P : (Fin N → ℂ) →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := fun r => vecMulVec (e 0) r
      map_add' := fun r s => by ext i j; simp [vecMulVec_apply, mul_add]
      map_smul' := fun c r => by ext i j; simp [vecMulVec_apply]; ring }
  have hP : ∀ r m, P r * m = P (r ᵥ* m) := fun r m => by
    ext i j
    simp [P, vecMulVec_apply, Matrix.mul_apply, vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) = ∑ i, vecMulVec (e i) (e 0) * P (e i) := by
    ext a b
    simp [P, e, Matrix.sum_apply, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, Matrix.one_apply]
  have hR1 : R 1 = 1 := by
    have := hR 1
    rwa [map_one ψ, op_one, map_one ρ] at this
  obtain ⟨i, z₀, hz⟩ : ∃ i z₀, R (P (e i)) z₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    have : (1 : Module.End ℂ V) = 0 := by
      rw [← hR1, h1, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hm]
      ext v
      exact hc i _
    exact one_ne_zero this
  let κ₀ : (Fin N → ℂ) →ₗ[ℂ] V := (LinearMap.applyₗ z₀) ∘ₗ R ∘ₗ P
  have hκ : ∀ r m, R m (κ₀ r) = κ₀ (r ᵥ* m) := fun r m => by
    simp only [κ₀, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
    rw [← hP, hm]
    rfl
  have inj : Function.Injective κ₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro r hr
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
    have hj' : r j ≠ 0 := hj
    have : r ᵥ* vecMulVec (Pi.single j (r j)⁻¹) (e i) = e i := by
      ext t
      simp [vecMul, dotProduct, vecMulVec_apply, Pi.single_apply, hj', ← mul_assoc]
    have h0 := hκ r (vecMulVec (Pi.single j (r j)⁻¹) (e i))
    rw [hr, map_zero, this] at h0
    exact hz h0.symm
  refine ⟨LinearMap.linearEquivOfInjective κ₀ inj (by simp [hV]), fun r y => ?_⟩
  simp only [LinearMap.linearEquivOfInjective_apply]
  rw [← hR, hκ]

theorem trace_mulLeft_matrix (m : Matrix (Fin N) (Fin N) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ m) = N * m.trace := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin N) (Fin N))]
  have hr : ∀ z (p : Fin N × Fin N), (Matrix.stdBasis ℂ (Fin N) (Fin N)).repr z p = z p.1 p.2 := fun z p => by
    have : (Finsupp.lapply p) ∘ₗ (Matrix.stdBasis ℂ (Fin N) (Fin N)).repr.toLinearMap =
        Matrix.entryLinearMap ℂ ℂ p.1 p.2 := (Matrix.stdBasis ℂ (Fin N) (Fin N)).ext fun q => by
      obtain ⟨a, b⟩ := q
      obtain ⟨c, d⟩ := p
      rw [LinearMap.comp_apply]
      simp only [LinearEquiv.coe_coe, Module.Basis.repr_self]
      simp [Matrix.stdBasis_eq_single, Finsupp.single_apply, Matrix.single_apply]
    exact LinearMap.congr_fun this z
  simp [Matrix.trace, Fintype.sum_prod_type, Algebra.leftMulMatrix_eq_repr_mul, hr, Matrix.stdBasis_eq_single, Finset.mul_sum]

theorem tr (hd : Module.finrank k B = N ^ 2) {φ : k →+* ℂ} {ψ : B →+* Matrix (Fin N) (Fin N) ℂ}
    (h : ∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) (hs : Submodule.span ℂ (Set.range ψ) = ⊤) (y : B) :
    φ (LinearMap.trace k B (LinearMap.mulLeft k y)) = N * (ψ y).trace := by
  obtain ⟨w, hw⟩ := exists_w hd h hs
  set b := Module.finBasis k B with hb
  have hrep : ∀ x i, w.repr (ψ x) i = φ (b.repr x i) := fun x i => by
    rw [psi_sum h b x]
    simp only [← hw]
    rw [w.repr_sum_self]
  rw [← trace_mulLeft_matrix, LinearMap.trace_eq_matrix_trace k b, LinearMap.trace_eq_matrix_trace ℂ w]
  simp only [Matrix.trace, Matrix.diag_apply, map_sum, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw, ← map_mul, hrep]

theorem idem_gen {K : Type} [Field K] [NumberField K] (hc : ∀ φ : K →+* ℂ, (InfinitePlace.mk φ).IsComplex)
    (φ : K →+* ℂ) (l : ℂ) : ∃ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → K),
    ∑ i, (r i : ℂ) * φ (a i) = l ∧ ∀ φ' : K →+* ℂ, InfinitePlace.mk φ' ≠ InfinitePlace.mk φ →
      ∑ i, (r i : ℂ) * φ' (a i) = 0 := by
  classical
  let x : mixedEmbedding.mixedSpace K := (0, fun w =>
    if w.1 = InfinitePlace.mk φ then (if w.1.embedding = φ then l else conj l) else 0)
  let b := mixedEmbedding.latticeBasis K
  have hx : x = ∑ i, b.repr x i • mixedEmbedding K (integralBasis K i) := by
    conv_lhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ => by rw [mixedEmbedding.latticeBasis_apply]
  have key : ∀ w : {w : InfinitePlace K // w.IsComplex},
      x.2 w = ∑ i, (b.repr x i : ℂ) * w.1.embedding (integralBasis K i) := fun w => by
    conv_lhs => rw [hx]
    simp [Prod.snd_sum, Finset.sum_apply]
  have main : ∀ φ' : K →+* ℂ, ∑ i, (b.repr x i : ℂ) * φ' (integralBasis K i) =
      if (InfinitePlace.mk φ').embedding = φ' then x.2 ⟨_, hc φ'⟩ else conj (x.2 ⟨_, hc φ'⟩) := fun φ' => by
    rw [key]
    split_ifs with h
    · simp only [h]
    · have h' := (InfinitePlace.embedding_mk_eq φ').resolve_left h
      simp only [h', map_sum, map_mul, Complex.conj_ofReal, ComplexEmbedding.conjugate_coe_eq, Complex.conj_conj]
  let e := Fintype.equivFin (Module.Free.ChooseBasisIndex ℤ (𝓞 K))
  refine ⟨_, fun i => b.repr x (e.symm i), fun i => integralBasis K (e.symm i), ?_, fun φ' hne => ?_⟩
  · rw [Equiv.sum_comp e.symm (fun i => (b.repr x i : ℂ) * φ (integralBasis K i)), main]
    by_cases h : (InfinitePlace.mk φ).embedding = φ
    · rw [if_pos h]
      change (if InfinitePlace.mk φ = InfinitePlace.mk φ then (if (InfinitePlace.mk φ).embedding = φ then l else conj l) else 0) = l
      rw [if_pos rfl, if_pos h]
    · rw [if_neg h]
      change conj (if InfinitePlace.mk φ = InfinitePlace.mk φ then (if (InfinitePlace.mk φ).embedding = φ then l else conj l) else 0) = l
      rw [if_pos rfl, if_neg h, Complex.conj_conj]
  · rw [Equiv.sum_comp e.symm (fun i => (b.repr x i : ℂ) * φ' (integralBasis K i)), main]
    simp [x, hne]
end gen
end ArchimedeanEmbeddingAlgebra

theorem rowVectorModuleUniqueness_holds : RowVectorModuleUniqueness := fun c V _ _ hV ρ hρ => by
  have := c.dat.central
  exact ArchimedeanEmbeddingAlgebra.kap (NeZero.ne _) c.dat.dim c.I.arch.1 (arch_span c.I.arch) hV ρ hρ
theorem leftMulTraceFormula_holds₂ : LeftMulTraceFormula₂ := fun c φ ψ h y => by
  have := c.dat.central
  exact ArchimedeanEmbeddingAlgebra.tr c.dat.dim h.1 (arch_span h) y
theorem realTensorIdempotents_holds₂ : RealTensorIdempotents₂ := fun _ φ l =>
  ArchimedeanEmbeddingAlgebra.idem_gen (fun _ => IsTotallyComplex.isComplex _) φ l
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open scoped Matrix TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Un
namespace UniformisationLinearAlgebra
open MulOpposite
section
variable {O A R : Type} [Ring O] [Ring A] [Ring R] [Algebra ℂ R]
def Q (e : O →+* A) (T : O →+* R) (x : A) (r : R) : Prop :=
  ∃ (n : ℕ) (o : O), 0 < n ∧ n • x = e o ∧ r = (n : ℂ)⁻¹ • T o
variable {e : O →+* A} {T : O →+* R}
theorem Q_uniq (he : Function.Injective e) {x : A} {r r' : R} (h : Q e T x r) (h' : Q e T x r') : r = r' := by
  obtain ⟨n, o, hn, hx, rfl⟩ := h
  obtain ⟨m, o', hm, hx', rfl⟩ := h'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have e1 : m • o = n • o' := he (by rw [map_nsmul, map_nsmul, ← hx, ← hx', smul_comm])
  have e2 : (m : ℂ) • T o = (n : ℂ) • T o' := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, e1]
  rw [inv_smul_eq_iff₀ hn', smul_comm, eq_inv_smul_iff₀ hm', e2]
theorem Q_add {x x' : A} {r r' : R} (h : Q e T x r) (h' : Q e T x' r') : Q e T (x + x') (r + r') := by
  obtain ⟨n, o, hn, hx, rfl⟩ := h
  obtain ⟨m, o', hm, hx', rfl⟩ := h'
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  refine ⟨n * m, m • o + n • o', Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [map_add, map_nsmul, map_nsmul, ← hx, ← hx', smul_add, mul_smul, mul_comm, mul_smul, smul_comm n m x']
    simp only [smul_comm n m]
  · rw [map_add, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ m, ← Nat.cast_smul_eq_nsmul ℂ n, smul_add,
      smul_smul, smul_smul]
    push_cast
    congr 2 <;> field_simp
theorem Q_mul {x x' : A} {r r' : R} (h : Q e T x r) (h' : Q e T x' r') : Q e T (x * x') (r * r') := by
  obtain ⟨n, o, hn, hx, rfl⟩ := h
  obtain ⟨m, o', hm, hx', rfl⟩ := h'
  refine ⟨n * m, o * o', Nat.mul_pos hn hm, ?_, ?_⟩
  · rw [map_mul, ← hx, ← hx', smul_mul_smul_comm]
  · rw [map_mul, smul_mul_smul_comm]; push_cast; rw [mul_inv]
theorem Q_e (o : O) : Q e T (e o) (T o) := ⟨1, o, one_pos, by simp, by simp⟩
theorem ext_hom (he : Function.Injective e) (hs : ∀ x, ∃ (n : ℕ) (o : O), 0 < n ∧ n • x = e o) (T : O →+* R) :
    ∃ ρ : A →+* R, ∀ o, ρ (e o) = T o := by
  have ex : ∀ x, ∃ r, Q e T x r := fun x => by
    obtain ⟨n, o, hn, h⟩ := hs x
    exact ⟨_, n, o, hn, h, rfl⟩
  choose f hf using ex
  have u : ∀ {x r}, Q e T x r → f x = r := fun h => Q_uniq he (hf _) h
  exact ⟨{ toFun := f
           map_one' := u (by simpa using Q_e (e := e) (T := T) 1)
           map_mul' := fun x y => u (Q_mul (hf x) (hf y))
           map_zero' := u (by simpa using Q_e (e := e) (T := T) 0)
           map_add' := fun x y => u (Q_add (hf x) (hf y)) }, fun o => u (Q_e o)⟩
end
theorem span_eq {V : Type} [AddCommGroup V] [Module ℚ V] {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → V} {w : κ → V}
    (hv : LinearIndependent ℚ v) (hc : Fintype.card κ ≤ Fintype.card ι)
    (h : ∀ i, v i ∈ Submodule.span ℚ (Set.range w)) :
    Submodule.span ℚ (Set.range v) = Submodule.span ℚ (Set.range w) := by
  have : FiniteDimensional ℚ (Submodule.span ℚ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨i, rfl⟩; exact h i
  · rw [finrank_span_eq_card hv]
    exact (finrank_range_le_card w).trans hc
end UniformisationLinearAlgebra
open UniformisationLinearAlgebra MulOpposite
theorem latticeSpanFreeRankOne_holds : LatticeSpanFreeRankOne := by
  intro c Γ T hΓ hT
  obtain ⟨ρ, hρ⟩ := ext_hom (e := c.b.eO) (R := Module.End ℂ (Fin c.D.g → ℂ)) c.b.integersEquivInjective (fun x => by
    obtain ⟨n, o, hn, h⟩ := c.b.orderEmbedding_span x.unop
    exact ⟨n, o, hn, unop_injective (by rw [unop_smul]; exact h)⟩) T
  obtain ⟨b₀, rfl⟩ := hΓ
  have g0 := c.D.g_pos
  let i₀ : Fin (2 * c.D.g) := ⟨0, by omega⟩
  let z₀ := b₀ i₀
  have hz₀ : z₀ ∈ Submodule.span ℤ (Set.range b₀) := Submodule.subset_span ⟨i₀, rfl⟩
  have nz : ∀ x : c.Bᵐᵒᵖ, x ≠ 0 → ρ x z₀ ≠ 0 := fun x hx h => by
    have e : ρ (x⁻¹ * x) z₀ = 0 := by rw [map_mul, Module.End.mul_apply, h, map_zero]
    rw [inv_mul_cancel₀ hx, map_one] at e
    exact b₀.ne_zero i₀ e
  let fo : c.D.O →ₗ[ℤ] (Fin c.D.g → ℂ) :=
    (AddMonoidHom.mk' (fun o => T o z₀) fun a b => by rw [map_add]; rfl).toIntLinearMap
  have fo_inj : Function.Injective fo := (injective_iff_map_eq_zero fo).2 fun o ho => by
    by_contra n
    refine nz (c.b.eO o) ((map_ne_zero_iff _ c.b.integersEquivInjective).2 n) ?_
    rw [hρ]; exact ho
  let e := Module.Free.chooseBasis ℤ c.D.O
  have li : LinearIndependent ℚ (fo ∘ e) := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (e.linearIndependent.map' fo (LinearMap.ker_eq_bot.2 fo_inj))
  have card : Fintype.card (Fin (2 * c.D.g)) ≤ Fintype.card (Module.Free.ChooseBasisIndex ℤ c.D.O) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, c.D.rk]; simp
  have le : ∀ z ∈ Submodule.span ℤ (Set.range b₀), z ∈ Submodule.span ℚ (Set.range b₀) := fun z hz =>
    Submodule.span_le_restrictScalars ℤ ℚ _ hz
  have sp := span_eq li card fun i => le _ (hT _ _ hz₀)
  let L : c.B →+ (Fin c.D.g → ℂ) := AddMonoidHom.mk' (fun y => ρ (op y) z₀) fun a b => by
    rw [op_add, map_add]; rfl
  have sub : Submodule.span ℚ (Set.range (fo ∘ e)) ≤ LinearMap.range L.toRatLinearMap := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    refine ⟨(c.b.eO (e i)).unop, ?_⟩
    change ρ (op (c.b.eO (e i)).unop) z₀ = T (e i) z₀
    rw [op_unop, hρ])
  refine ⟨ρ, z₀, hρ, hz₀, fun z hz => ?_⟩
  obtain ⟨y, hy⟩ := sub (sp ▸ le z hz)
  exact ⟨y, hy⟩
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct
noncomputable section
namespace UnitaryShimuraModels.Un
namespace UniformisationLinearAlgebra
open Ui
variable {c : UnitaryAlgebraSetting}
variable (c) in
theorem fd : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
def tA : c.B →+ ℚ := AddMonoidHom.mk' (trQ c.k) fun a b => by simp only [ratTrace_eq, map_add]
theorem ratTrace_mul_comm₂ (x y : c.B) : trQ c.k (x * y) = trQ c.k (y * x) := by
  simp only [trQ, LinearMap.mulLeft_mul]
  exact congrArg _ (LinearMap.trace_mul_comm c.k _ _)
theorem ex_rep (G : c.B →+ ℚ) : ∃ γ, ∀ x, G x = trQ c.k (γ * x) := by
  have := fd c
  let Φ₀ : c.B →+ Module.Dual ℚ c.B := AddMonoidHom.mk'
    (fun γ => ((tA (c := c)).comp (AddMonoidHom.mulLeft γ)).toRatLinearMap) fun a b => by
      ext x
      change tA ((a + b) * x) = tA (a * x) + tA (b * x)
      rw [add_mul, map_add]
  let Φ := Φ₀.toRatLinearMap
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun γ h => by
    by_contra n
    have e : trQ c.k (γ * γ⁻¹) = 0 := LinearMap.congr_fun h γ⁻¹
    rw [mul_inv_cancel₀ n] at e
    exact ratTrace_one_ne_zero₂ e
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := c.B)).symm).1 inj
  obtain ⟨γ, hγ⟩ := sur G.toRatLinearMap
  exact ⟨γ, fun x => (LinearMap.congr_fun hγ x).symm⟩
theorem Ps_one (y y' : c.B) : Bd.TransportedAdelicForm₂ c.b (1 ⊗ₜ y) (1 ⊗ₜ y') =
    ((trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * y')) : ℚ) : RatModInt) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * y')) =
      c.b.ξ • LinearMap.mulLeft c.k (star y * y') :=
    LinearMap.ext fun x => by simp [Algebra.smul_def]
  rw [Bd.Ps_eq, dagger_tmul₂, map_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, Bd.adelicTrace_one_tmul, ← map_mul, c.b.χ_rat,
    trQ, this, map_smul, smul_eq_mul]
def SymmetrisedTwistedTrace (c : UnitaryAlgebraSetting) : c.B →+ ℚ := AddMonoidHom.mk'
  (fun z => trQ c.k (algebraMap c.k c.B c.b.ξ * z) + trQ c.k (algebraMap c.k c.B c.b.ξ * star z)) fun a b => by
    have e := fun x y : c.B => map_add (tA (c := c)) x y
    change ∀ x y : c.B, trQ c.k (x + y) = trQ c.k x + trQ c.k y at e
    simp only [star_add, mul_add, e]; ring
theorem exists_int_symmetrisedTwistedTrace (z : c.B) : ∃ m : ℤ, SymmetrisedTwistedTrace c z = m := by
  have e : Bd.TransportedAdelicForm₂ c.b (1 ⊗ₜ 1) (1 ⊗ₜ z) = -Bd.TransportedAdelicForm₂ c.b (1 ⊗ₜ z) (1 ⊗ₜ 1) := c.D.ψ_skew _ _
  rw [Ps_one, Ps_one, star_one, one_mul, mul_one, eq_neg_iff_add_eq_zero, ← AddCircle.coe_add,
    AddCircle.coe_eq_zero_iff] at e
  obtain ⟨m, hm⟩ := e
  exact ⟨m, by simpa [SymmetrisedTwistedTrace] using hm.symm⟩
theorem tr_skew (z : c.B) : trQ c.k (algebraMap c.k c.B c.b.ξ * star z) = -trQ c.k (algebraMap c.k c.B c.b.ξ * z) := by
  have : ((SymmetrisedTwistedTrace c z : ℚ) : ℝ) = 0 := real_zero fun n hn => by
    have hn' : (n : c.B) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    obtain ⟨m, hm⟩ := exists_int_symmetrisedTwistedTrace ((n : c.B)⁻¹ * z)
    have e : n • ((n : c.B)⁻¹ * z) = z := by rw [nsmul_eq_mul, mul_inv_cancel_left₀ hn']
    refine ⟨m, ?_⟩
    rw [← e, map_nsmul, hm]; simp
  have h0 : SymmetrisedTwistedTrace c z = 0 := by exact_mod_cast this
  have h1 : trQ c.k (algebraMap c.k c.B c.b.ξ * z) + trQ c.k (algebraMap c.k c.B c.b.ξ * star z) = 0 := h0
  linarith
end UniformisationLinearAlgebra
open UniformisationLinearAlgebra Ui
theorem invariantSkewFormRepresentation_holds : InvariantSkewFormRepresentation := by
  intro c F h1 h2
  obtain ⟨γ, hγ⟩ := ex_rep (F 1)
  have hx : algebraMap c.k c.B c.b.ξ ≠ 0 := (map_ne_zero _).2 c.b.ξ_ne
  have cx : ∀ w : c.B, algebraMap c.k c.B c.b.ξ * w = w * algebraMap c.k c.B c.b.ξ := Algebra.commutes _
  have hF : ∀ y y', F y y' = fm ((algebraMap c.k c.B c.b.ξ)⁻¹ * γ) y y' := fun y y' => by
    have e : F y y' = F 1 (y' * star y) := by simpa using h1 1 y' y
    rw [e, hγ, fm, ← mul_assoc, ratTrace_mul_comm₂]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc _ (star y), cx (star y), mul_assoc, mul_inv_cancel_left₀ hx]
  refine ⟨_, eq_of_traceForm_eq fun y => ?_, hF⟩
  have e := h2 1 y
  rw [hF, hF] at e
  have s := tr_skew (star ((algebraMap c.k c.B c.b.ξ)⁻¹ * γ) * y)
  rw [star_mul, star_star] at s
  rw [e]
  simp only [fm, star_one, one_mul, mul_one]
  rw [s, neg_neg]
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
open MulOpposite Complex Matrix
open scoped ComplexOrder
theorem tr_cols {n : Type} [Fintype n] (Q Y : Matrix n n ℂ) :
    (Yᴴ * Q * Y).trace = ∑ j, star (Yᵀ j) ⬝ᵥ (Q *ᵥ Yᵀ j) := by
  rw [Matrix.mul_assoc]
  simp only [trace, diag, Matrix.mul_apply, dotProduct, mulVec, conjTranspose_apply, transpose_apply,
    Pi.star_apply]
theorem tr_rep {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) :
    ((of fun i (_ : Fin N) => y i)ᴴ * Q * (of fun i (_ : Fin N) => y i)).trace.re = N * (star y ⬝ᵥ (Q *ᵥ y)).re := by
  rw [tr_cols, re_sum]
  exact (Finset.sum_const (star y ⬝ᵥ (Q *ᵥ y)).re).trans (by simp)
theorem line_of {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℂ} (h : Q.IsHermitian) {v y : Fin N → ℂ} (hv : v ≠ 0)
    (perp : ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (Q *ᵥ y) = 0 → (star y ⬝ᵥ (Q *ᵥ y)).re < 0)
    (hy : 0 < (star y ⬝ᵥ (Q *ᵥ y)).re) : 0 < (star v ⬝ᵥ (Q *ᵥ v)).re := by
  change ∀ y, _ → UniformisationSurjectivity.bf Q v y = 0 → (UniformisationSurjectivity.bf Q y y).re < 0 at perp
  change 0 < (UniformisationSurjectivity.bf Q y y).re at hy
  change 0 < (UniformisationSurjectivity.bf Q v v).re
  by_contra c
  have b0 : UniformisationSurjectivity.bf Q v v ≠ 0 := fun e => by simpa [e] using perp v hv e
  set t := UniformisationSurjectivity.bf Q v y / UniformisationSurjectivity.bf Q v v
  have e : UniformisationSurjectivity.bf Q v (y + (-t) • v) = 0 := by
    rw [UniformisationSurjectivity.sesqForm_add_right₂, UniformisationSurjectivity.sesqForm_smul_right₂]; simp only [t]; field_simp; ring
  set y' := y + (-t) • v with hy'
  have e' : UniformisationSurjectivity.bf Q y' v = 0 := by rw [← UniformisationSurjectivity.conj_hermitianForm₂ h, e, map_zero]
  have l : (UniformisationSurjectivity.bf Q y' y').re ≤ 0 := by
    by_cases z : y' = 0
    · simp [z, UniformisationSurjectivity.bf]
    · exact (perp _ z e).le
  have : y = y' + t • v := by simp [hy']
  rw [this] at hy
  simp only [UniformisationSurjectivity.sesqForm_add_left₂, UniformisationSurjectivity.sesqForm_add_right₂, UniformisationSurjectivity.sesqForm_smul_left₂, UniformisationSurjectivity.sesqForm_smul_right₂, e, e', mul_zero, _root_.add_zero,
    zero_add, add_re] at hy
  rw [← mul_assoc, mul_conj, re_ofReal_mul] at hy
  nlinarith [normSq_nonneg t, not_lt.1 c]
variable {c : UnitaryAlgebraSetting} {ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace₂ c)} {z₀ : ComplexLieSpace₂ c} {E : ComplexLieSpace₂ c →ₗ[ℝ] ComplexLieSpace₂ c →ₗ[ℝ] ℝ} {q : ℚ} {β : c.B}
theorem herm {φ ψ} (A : UnitarySimilitudeShimura.IsArch (k := c.k) (N := c.D.N) φ ψ) (hs : star β = β) : (ψ β).IsHermitian := by
  rw [IsHermitian, ← A.2, hs]
theorem signs (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ))
    (pos : ∀ v, v ≠ 0 → 0 < E (I • v) v) (hβ : β ≠ 0) (hs : star β = β) (hq : 0 < q * (f0 c c.b.ξ).im)
    (sp : ∀ S : Submodule ℝ (ComplexLieSpace₂ c), (∀ y, ρ (op y) z₀ ∈ S) → ∀ z, z ∈ S)
    (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] ComplexLieSpace₂ c) (inj : Function.Injective κ) (cen : ∀ a r, rk ρ a (κ r) = f0 c a • κ r)
    (v : Fin c.D.N → ℂ) (kap : ∀ y, rk ρ (a0 c) (ρ (op y) z₀) - conj (f0 c (a0 c)) • ρ (op y) z₀ =
      κ (star v ᵥ* (c.I.ψ β * c.I.ψ y))) :
    0 < (star v ⬝ᵥ (c.I.ψ β *ᵥ v)).re ∧
    (∀ y : Fin c.D.N → ℂ, y ≠ 0 → star v ⬝ᵥ (c.I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (c.I.ψ β *ᵥ y)).re < 0) ∧
    ∀ (φ : c.k →+* ℂ) (ψ : c.B →+* Mx c), UnitarySimilitudeShimura.IsArch φ ψ → InfinitePlace.mk φ ≠ InfinitePlace.mk (f0 c) →
      (ψ β).PosDef := by
  have hN : (0 : ℝ) < c.D.N := Nat.cast_pos.2 (NeZero.pos _)
  have q0 : q ≠ 0 := fun h => by simp [h] at hq
  have A := c.I.arch
  have im := emb_im (f0 c)
  have K : ∀ x ∈ RealGraphSpan ρ z₀ c.I.ψ, rk ρ (a0 c) x.1 - conj (f0 c (a0 c)) • x.1 = κ (star v ᵥ* (c.I.ψ β * x.2)) := by
    intro x h
    induction h using Submodule.span_induction with
    | mem x h => obtain ⟨y, rfl⟩ := h; exact kap y
    | zero => simp
    | add x y _ _ h h' =>
      simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, vecMul_add, ← h, ← h', smul_add]; abel
    | smul r x _ h =>
      simp only [Prod.smul_fst, Prod.smul_snd, ← Complex.coe_smul, mul_smul_comm, vecMul_smul, map_smul, ← h, smul_sub]
      rw [smul_comm]
  have ek : ∀ {φ l} (ε : Eps φ l) r, ε.op ρ (κ r) = (∑ i, (ε.r i : ℂ) * f0 c (ε.a i)) • κ r := fun ε r => by
    simp [Eps.op, cen, Finset.sum_smul, mul_smul]
  have rep0 : ∀ y : Fin c.D.N → ℂ, y ≠ 0 → (of fun i (_ : Fin c.D.N) => y i) ≠ 0 := fun y hy h =>
    hy (funext fun i => congrFun (congrFun h i) 0)
  obtain ⟨ε⟩ := ex_eps realTensorIdempotents_holds₂ (f0 c) 1
  have perp : ∀ y : Fin c.D.N → ℂ, y ≠ 0 → star v ⬝ᵥ (c.I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (c.I.ψ β *ᵥ y)).re < 0 := by
    intro y hy h
    obtain ⟨z, hz⟩ := RealGraphSpan.snd (ρ := ρ) (z₀ := z₀) realTensorIdempotents_holds₂ A (of fun i _ => y i)
    have k := K _ (RealGraphSpan.eps A ε hz)
    have : star v ᵥ* (c.I.ψ β * (1 : ℂ) • of fun i (_ : Fin c.D.N) => y i) = 0 := by
      rw [one_smul]; exact funext fun j => h
    rw [this, map_zero, sub_eq_zero] at k
    obtain ⟨t, ht, e⟩ := RealGraphSpan.sgn realTensorIdempotents_holds₂ leftMulTraceFormula_holds₂ A F pos hβ q0 ε hz (rep0 y hy) (conj_re _) k
    rw [tr_rep, conj_im, neg_mul, mul_assoc, ← mul_neg, mul_right_inj' im] at e
    by_contra c0
    have := mul_nonneg hq.le (mul_nonneg hN.le (not_lt.1 c0))
    linarith
  refine ⟨?_, perp, fun φ ψ Aφ ne => PosDef.of_dotProduct_mulVec_pos (herm Aφ hs) fun y hy => ?_⟩
  · obtain ⟨Y, hY⟩ := RealGraphSpan.fst (ψ := c.I.ψ) sp (κ 1)
    have k := K _ hY
    have n0 : star v ᵥ* (c.I.ψ β * Y) ≠ 0 := fun h => by
      rw [h, map_zero, cen, ← sub_smul, smul_eq_zero, sub_eq_zero, map_eq_zero_iff _ inj] at k
      exact k.elim (fun h => im (conj_eq_iff_im.1 h.symm)) one_ne_zero
    obtain ⟨t, ht, e⟩ := RealGraphSpan.sgn realTensorIdempotents_holds₂ leftMulTraceFormula_holds₂ A F pos hβ q0 ε hY (fun h => n0 (by simp [h])) rfl
      (by rw [ek, ε.h1, one_smul, cen])
    rw [mul_assoc, mul_right_inj' im, tr_cols, re_sum] at e
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (s := Finset.univ)
      (g := fun j => (star (Yᵀ j) ⬝ᵥ c.I.ψ β *ᵥ Yᵀ j).re)
      (by rw [Finset.sum_const_zero]; exact (mul_pos_iff_of_pos_left hq).1 (ht.trans_eq e))
    exact line_of (herm A hs) (fun h => n0 (by simp [h])) perp hj
  · obtain ⟨ε⟩ := ex_eps realTensorIdempotents_holds₂ φ 1
    obtain ⟨z, hz⟩ := RealGraphSpan.snd (ρ := ρ) (z₀ := z₀) realTensorIdempotents_holds₂ Aφ (of fun i _ => y i)
    obtain ⟨Y, hY⟩ := RealGraphSpan.fst (ψ := c.I.ψ) sp z
    have k := congrArg (ε.op ρ) (K _ hY)
    rw [ek, ε.h0 _ ne.symm, zero_smul, map_sub, map_smul, ← ε.comm, sub_eq_zero] at k
    have re : ∀ φ : c.k →+* ℂ, 2 * (φ (a0 c)).re = c.D.t₀ := fun φ => by
      have := congrArg Complex.re (emb_star φ (a0 c))
      rw [star_a0] at this; simp at this; linarith
    have nm : ∀ φ : c.k →+* ℂ, normSq (φ (a0 c)) = c.D.m₀ := fun φ => by
      have := congrArg φ (generator_mul_star c)
      rw [map_mul, emb_star, mul_conj, map_intCast] at this; exact_mod_cast this
    have r1 : (f0 c (a0 c)).re = (φ (a0 c)).re := by linarith [re φ, re (f0 c)]
    obtain ⟨t, ht, e⟩ := RealGraphSpan.sgn realTensorIdempotents_holds₂ leftMulTraceFormula_holds₂ Aφ F pos hβ q0 ε hz (rep0 y hy) ((conj_re _).trans r1) k
    rw [tr_rep, conj_im] at e
    have s2 : (φ (a0 c)).im ^ 2 = (f0 c (a0 c)).im ^ 2 := by
      have := (nm φ).trans (nm (f0 c)).symm
      rw [normSq_apply, normSq_apply, r1] at this; linarith
    have key : ∀ a b : ℝ, a * b < 0 → 0 < q * b → q * a < 0 := fun a b h1 h2 => by
      by_contra c0
      have := mul_nonneg (not_lt.1 c0) h2.le
      have h3 : (0 : ℝ) < q * q := mul_self_pos.2 (by exact_mod_cast q0)
      nlinarith
    have fin : ∀ a : ℝ, a < 0 → -t = a * (c.D.N * (star y ⬝ᵥ (ψ β *ᵥ y)).re) → 0 < star y ⬝ᵥ (ψ β *ᵥ y) := fun a h1 h2 => by
      refine Complex.pos_iff.2 ⟨?_, (conj_eq_iff_im.1 (UniformisationSurjectivity.conj_hermitianForm₂ (herm Aφ hs) y y)).symm⟩
      by_contra c0
      have := mul_nonneg_of_nonpos_of_nonpos h1.le (mul_nonpos_of_nonneg_of_nonpos hN.le (not_lt.1 c0))
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 s2 with s | s
    · refine fin _ (key _ _ (c.b.ξ_sign φ (Complex.ext r1.symm s) fun h => ne (by rw [h])) hq) ?_
      rw [s, neg_mul, mul_assoc, ← mul_neg, mul_right_inj' im] at e; exact e
    · have := key _ _ (c.b.ξ_sign (ComplexEmbedding.conjugate φ) (Complex.ext r1.symm (by
        change -(φ (a0 c)).im = (f0 c (a0 c)).im; rw [s, neg_neg]))
        fun h => ne (by rw [← InfinitePlace.mk_conjugate_eq, h])) hq
      refine fin _ this ?_
      rw [s, mul_assoc, mul_right_inj' (neg_ne_zero.2 im)] at e
      rw [e]; simp
end UnitaryShimuraModels.Un
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Un
open AbS
open MulOpposite Complex Matrix Multiplicative
variable {c : UnitaryAlgebraSetting}
theorem exists_nsmul_eq_of_pos₂ {n : ℕ} (hn : 0 < n) (y : c.B) : ∃ y₁, n • y₁ = y :=
  ⟨(n : c.B)⁻¹ * y, by rw [nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]⟩
theorem Ps_O (o : c.D.O) (x x') : Bd.TransportedAdelicForm₂ c.b (x * rB c (c.b.eO o).unop) x' =
    Bd.TransportedAdelicForm₂ c.b x (x' * rB c (star (c.b.eO o).unop)) := by
  obtain ⟨y, rfl⟩ := c.b.eV.surjective x
  obtain ⟨y', rfl⟩ := c.b.eV.surjective x'
  rw [← c.b.orderEquiv_star, diagonalEmbedding_apply, diagonalEmbedding_apply, ← c.b.eV_lin, ← c.b.eV_lin]
  simp [Bd.Ps_def, c.D.ψ_adj]
theorem traceForm_neg (β y y' : c.B) : fm (-β) y y' = -fm β y y' := by
  have : ∀ a : c.B, LinearMap.mulLeft c.k (-a) = -LinearMap.mulLeft c.k a := fun a => LinearMap.ext fun x => by simp
  simp [fm, trQ, this]
theorem ex_beta {Γ : Submodule ℤ (ComplexLieSpace₂ c)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {E} (rf : UnitarySimilitudeShimura.RForm Γ E) (j : c.B →+ ComplexLieSpace₂ c)
    (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ) (sj : ∀ z ∈ Γ, ∃ y, j y = z) (w : Ad c.k ⊗[c.k] c.B)
    (ζ : Multiplicative RatModInt →* ℂˣ) (H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm₂ c.b (w * rB c y) (w * rB c y'))) : ℂ) =
      exp (2 * Real.pi * I * (c.sg * E (j y) (j y') : ℝ))) :
    ∃ (q : ℚ) (β : c.B), (q = 1 ∨ q = -1) ∧ β ≠ 0 ∧ star β = β ∧ 0 < q * (f0 c c.b.ξ).im ∧
      ∀ y y', E (j y) (j y') = (q * fm β y y' : ℚ) := by
  have rat : ∀ y y', ∃ r : ℚ, (r : ℝ) = E (j y) (j y') := fun y y' => by
    obtain ⟨n, hn, h⟩ := tor y
    obtain ⟨m, hm, h'⟩ := tor y'
    obtain ⟨i, hi⟩ := rf.1.int _ h _ h'
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hi
    exact ⟨i / (m * n), by push_cast; rw [← hi]; field_simp⟩
  choose f hf using rat
  let F : c.B →+ c.B →+ ℚ := AddMonoidHom.mk' (fun y => AddMonoidHom.mk' (f y) fun a b =>
    Rat.cast_injective (α := ℝ) (by simp [hf])) fun a b => AddMonoidHom.ext fun y =>
      Rat.cast_injective (α := ℝ) (by simp [hf])
  have hF : ∀ y y', (F y y' : ℝ) = E (j y) (j y') := hf
  have a1 : ∀ (o : c.D.O) y y', E (j (y * (c.b.eO o).unop)) (j y') = E (j y) (j (y' * star (c.b.eO o).unop)) := by
    intro o y y'
    rw [← sub_eq_zero]
    refine real_zero fun n hn => ?_
    obtain ⟨y, rfl⟩ := exists_nsmul_eq_of_pos₂ hn y
    have := (H (y * (c.b.eO o).unop) y').symm
    rw [map_mul (rB c), ← mul_assoc, Ps_O, mul_assoc w, ← map_mul (rB c), H] at this
    obtain ⟨m, hm⟩ := exp_eq this
    simp only [smul_mul_assoc, map_nsmul, LinearMap.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    rcases c.hsg with s | s <;> rw [s] at hm
    · exact ⟨m, by rw [← hm]; ring⟩
    · exact ⟨-m, by push_cast; rw [← hm]; ring⟩
  obtain ⟨β, h1, h2⟩ := invariantSkewFormRepresentation_holds c F (fun y y' b => Rat.cast_injective (α := ℝ) (by
    obtain ⟨n, o, hn, ho⟩ := c.b.orderEmbedding_span b
    have := a1 o y y'
    rw [← ho, star_nsmul] at this
    simp only [mul_smul_comm, map_nsmul, LinearMap.smul_apply] at this
    rw [nsmul_eq_mul, nsmul_eq_mul] at this
    rw [hF, hF]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hn.ne') this)) fun y y' => Rat.cast_injective (α := ℝ) (by
      push_cast; rw [hF, hF]; exact skew rf.1.alt _ _)
  have b0 : β ≠ 0 := by
    rintro rfl
    have : E = 0 := lat_ext₂ hΓ fun z hz z' hz' => by
      obtain ⟨y, rfl⟩ := sj z hz
      obtain ⟨y', rfl⟩ := sj z' hz'
      rw [← hF, h2]; simp [fm, trQ]
    have : Nonempty (Fin c.D.g) := ⟨⟨0, c.D.g_pos⟩⟩
    have := rf.2 1 one_ne_zero
    simp_all
  rcases (xi_im (f0 c)).lt_or_gt with s | s
  · exact ⟨-1, -β, .inr rfl, neg_ne_zero.2 b0, by rw [star_neg, h1], by simpa using s,
      fun y y' => by rw [← hF, h2, traceForm_neg]; simp⟩
  · exact ⟨1, β, .inl rfl, b0, h1, by simpa using s, fun y y' => by rw [← hF, h2]; simp⟩
theorem cen_O (x : c.k) : ∃ (n : ℕ) (z : c.D.Z), 0 < n ∧ (c.D.τ z : c.k) = n • x := by
  obtain ⟨n, o, hn, ho⟩ := c.b.orderEmbedding_span (algebraMap c.k c.B x)
  rw [← map_nsmul] at ho
  refine ⟨n, ⟨o, Subring.mem_center_iff.2 fun b => c.b.integersEquivInjective (unop_injective ?_)⟩, hn, (algebraMap c.k c.B).injective ?_⟩
  · rw [map_mul, map_mul, unop_mul, unop_mul, ← ho, Algebra.commutes]
  · exact (c.b.orderEmbedding_center _).symm.trans ho.symm
theorem quad (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace₂ c)) (z) : rk ρ (a0 c) (rk ρ (a0 c) z - conj (f0 c (a0 c)) • z) =
    f0 c (a0 c) • (rk ρ (a0 c) z - conj (f0 c (a0 c)) • z) := by
  let g : c.k →+* Module.End ℂ (ComplexLieSpace₂ c) := ρ.comp ((algebraMap c.k c.B).toOpposite fun x y => (Commute.all x y).map _)
  have e : a0 c * a0 c = c.D.t₀ * a0 c - c.D.m₀ := by rw [← generator_mul_star, star_a0]; ring
  have e1 := LinearMap.congr_fun (congrArg g e) z
  rw [map_mul, map_sub, map_mul, map_intCast, map_intCast] at e1
  have e2 : rk ρ (a0 c) (rk ρ (a0 c) z) = (c.D.t₀ : ℂ) • rk ρ (a0 c) z - (c.D.m₀ : ℂ) • z := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]; exact e1
  have t : (c.D.t₀ : ℂ) = f0 c (a0 c) + conj (f0 c (a0 c)) := by rw [← emb_star, star_a0]; simp
  have m : (c.D.m₀ : ℂ) = f0 c (a0 c) * conj (f0 c (a0 c)) := by rw [← emb_star, ← map_mul, generator_mul_star, map_intCast]
  rw [map_sub, e2, map_smul, t, m]; module
end UnitaryShimuraModels.Un
namespace UnitaryShimuraModels
open Un AbS MulOpposite Complex Matrix Multiplicative
set_option maxHeartbeats 1000000 in
theorem uniformisationExists_holds₃ (un0 : DifferentialInducesHom) (ent : Entry) : UniformisationExists₂ := by
  intro c p
  obtain ⟨Γ, e, h⟩ := ex_unif p.X
  obtain ⟨d, Dv, hD, hc, hr⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e h
  let T : c.D.O →+* Module.End ℂ (ComplexLieSpace₂ c) := ℓ.conjRingEquiv.toRingHom.comp Dv
  have hT : ∀ o z, T o (ℓ z) = ℓ (Dv o z) := fun o z => by simp [T]
  have ind : ∀ o, Ind h h (T o) (End.h (p.i o)) := fun o z => ind_of h h un0 l l (hD o) z
  obtain ⟨ρ, z₀, h1, h2, h3⟩ := latticeSpanFreeRankOne_holds c Γ T h.lat fun o z hz => (ind o).mem hz
  let j : c.B →+ ComplexLieSpace₂ c := AddMonoidHom.mk' (fun y => ρ (op y) z₀) fun a b => by simp
  have hj : ∀ y, j y = ρ (op y) z₀ := fun _ => rfl
  have tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ := fun y => by
    obtain ⟨n, o, hn, ho⟩ := c.b.orderEmbedding_span y
    exact ⟨n, hn, by rw [← map_nsmul, ho, hj, op_unop, h1]; exact (ind o).mem h2⟩
  obtain ⟨w, hw⟩ := ex_w p ((pt h).comp j) (fun y => by
    obtain ⟨n, hn, k⟩ := tor y
    exact ⟨n, hn, by rw [AddMonoidHom.comp_apply, ← map_nsmul, pt_zero]; exact k⟩) fun o y => by
      refine Eq.trans ?_ (ind o (j y)).symm
      simp [hj, h1]
  obtain ⟨E, rf, pe⟩ := ex_form p h un0 ent
  obtain ⟨ζ, hζ, hz⟩ := weil_eq p h pe
  have H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm₂ c.b (w * rB c y) (w * rB c y'))) : ℂ) =
      exp (2 * Real.pi * I * (c.sg * E (j y) (j y') : ℝ)) := fun y y' => by
    obtain ⟨n, hn, k⟩ := tor y
    obtain ⟨n', hn', k'⟩ := tor y'
    have hm := Nat.mul_pos hn hn'
    replace k : (n * n') • j y ∈ Γ := by rw [mul_comm, mul_smul]; exact nsmul_mem k _
    replace k' : (n * n') • j y' ∈ Γ := by rw [mul_smul]; exact nsmul_mem k' _
    generalize n * n' = m at *
    obtain ⟨y, rfl⟩ := exists_nsmul_eq_of_pos₂ hm y
    obtain ⟨y', rfl⟩ := exists_nsmul_eq_of_pos₂ hm y'
    rw [map_nsmul, ← mul_smul] at k k'
    have := hz _ _ _ _ (hw y) (hw y') _ (Nat.mul_pos hm hm) k k'
    simp only [map_nsmul, mul_smul_comm, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
    rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
  obtain ⟨q, β, hq, b0, bs, qp, F⟩ := ex_beta h.lat rf j tor h3 w ζ H
  obtain ⟨x, hx, sim⟩ := sim_of w (Units.mk0 β b0) ζ hζ (s := c.sg * q)
    (by rcases c.hsg with s | s <;> rcases hq with s' | s' <;> simp [s, s'])
    fun y y' => by rw [H, F]; simp [mul_assoc]
  have Ta : T c.D.a = rk ρ (a0 c) := by rw [← h1, rk, ← eO_generator_unop, op_unop]
  let V := LinearMap.ker (rk ρ (a0 c) - f0 c (a0 c) • (1 : Module.End ℂ (ComplexLieSpace₂ c)))
  have mV : ∀ z, z ∈ V ↔ rk ρ (a0 c) z = f0 c (a0 c) • z := fun z => by simp [V, sub_eq_zero]
  have mV' : ∀ z, ℓ z ∈ V ↔ Dv c.D.a z = f0 c (a0 c) • z := fun z => by
    rw [mV, ← Ta, hT, ← map_smul, ℓ.injective.eq_iff]
  have rV : Module.finrank ℂ V = c.D.N := by
    have : V = (LinearMap.ker (Dv c.D.a - f0 c (a0 c) • (1 : Module.End ℂ d.V))).map ℓ.toLinearMap := by
      ext z
      obtain ⟨z, rfl⟩ := ℓ.surjective z
      simp [mV', sub_eq_zero]
    rw [this, LinearEquiv.finrank_map_eq]
    have := hr ⟨⊥, Ideal.isPrime_bot⟩
    rwa [Module.rankAtStalk_eq_finrank_of_free] at this
  have cen : ∀ a, ∀ z ∈ V, rk ρ a z = f0 c a • z := fun a z hz => by
    obtain ⟨z, rfl⟩ := ℓ.surjective z
    obtain ⟨n, o, hn, ho⟩ := cen_O a
    have k : T o (ℓ z) = f0 c (c.D.τ o : c.k) • ℓ z := by rw [hT, hc o z ((mV' z).1 hz), map_smul]; rfl
    rw [← h1, ← op_unop (c.b.eO _), c.b.orderEmbedding_center, ho, map_nsmul, op_smul, map_nsmul, map_nsmul, smul_assoc,
      LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at k
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hn.ne') k
  have st : ∀ b, ∀ z ∈ V, ρ b z ∈ V := fun b z hz => by
    rw [mV, ← op_unop b, rk_comm, (mV z).1 hz, map_smul]
  let ρV : c.Bᵐᵒᵖ →+* Module.End ℂ V :=
    { toFun b := (ρ b).restrict (st b)
      map_one' := by ext; simp
      map_mul' a b := by ext; simp
      map_zero' := by ext; simp
      map_add' a b := by ext; simp }
  obtain ⟨κ₀, hκ⟩ := rowVectorModuleUniqueness_holds c V rV ρV fun a v => Subtype.ext (cen a v.1 v.2)
  obtain ⟨u, hu⟩ := κ₀.surjective ⟨_, (mV _).2 (quad ρ z₀)⟩
  let κ := V.subtype ∘ₗ κ₀.toLinearMap
  have inj : Function.Injective κ := V.subtype_injective.comp κ₀.injective
  have kap : ∀ y, rk ρ (a0 c) (ρ (op y) z₀) - conj (f0 c (a0 c)) • ρ (op y) z₀ =
      κ (star (star (u ᵥ* c.I.ψ β⁻¹)) ᵥ* (c.I.ψ β * c.I.ψ y)) := fun y => by
    rw [star_star, vecMul_vecMul, ← map_mul, ← map_mul, inv_mul_cancel_left₀ b0, rk_comm, ← map_smul, ← map_sub]
    have := congrArg Subtype.val (hκ u y)
    rw [hu] at this
    exact this
  obtain ⟨s1, s2, s3⟩ := signs F rf.2 b0 bs qp (fun S hS => lat_span h.lat fun z hz => by
    obtain ⟨y, rfl⟩ := h3 z hz; exact hS y) κ inj (fun a r => cen a _ (κ₀ r).2) _ kap
  exact ⟨⟨Units.mk0 β b0, _, x, bs, s1, s2, s3, sim⟩, (complexUniformisation_iff_nonempty un0 p _).2 ⟨⟨Γ, e, h, _, ind _, j, E, q, κ, h3,
    fun y => by rw [hx]; exact hw y, rf, pe, F, inj, fun y => by rw [Ta]; exact kap y⟩⟩⟩
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Ui
open AbS Un
variable {c : UnitaryAlgebraSetting} {p p' : c.ComplexInfiniteLevelPoint} {τ τ' : c.Tri}
theorem xinv {γ : c.Bˣ} {δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x = τ'.x * δ) :
    (τ.x⁻¹).val * rB c (γ⁻¹ : c.Bˣ) = (δ⁻¹).val * (τ'.x⁻¹).val := by
  have := congrArg (fun x : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B => (x⁻¹).val) h
  simp only [mul_inv_rev, Units.val_mul, ← map_inv] at this
  exact this
theorem traceForm_inv_mul {γ : c.Bˣ} {r : ℚ} (h : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ)) (y y' : c.B) :
    fm (τ.β : c.B) ((γ⁻¹ : c.Bˣ) * y) ((γ⁻¹ : c.Bˣ) * y') = r * fm (τ'.β : c.B) y y' := by
  rw [h, traceForm_rat_mul, traceForm_star_mul_mul, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left]
theorem row_inv {γ : c.Bˣ} {r : ℚ} {l : ℂ} (h : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ))
    (hl : c.I.ψ γ *ᵥ τ.v = l • τ'.v) (y : c.B) :
    row τ ᵥ* c.I.ψ ((γ⁻¹ : c.Bˣ) * y) = (r * conj l) • (row τ' ᵥ* c.I.ψ y) := by
  rw [row_hom h hl, Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← map_mul, Units.mul_inv_cancel_left]
theorem cl2 (u : UniformisationData₂ p τ) {γ lam} (h : τ.Hom τ' γ lam 1) : Nonempty (UniformisationData₂ p τ') := by
  obtain ⟨⟨r, -, hr⟩, hl, hx⟩ := h
  refine ⟨⟨u.Γ, u.e, u.h, u.A, u.ind, u.j.comp (AddMonoidHom.mulLeft (γ⁻¹ : c.Bˣ)), u.E, u.q * r,
    (r * conj lam : ℂ) • u.κ, fun z hz => ?_, fun y => ?_, u.rf, u.pe, fun y y' => ?_, fun a b e => ?_, fun y => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := u.surj z hz
    exact ⟨γ * y, by simp⟩
  · change _ = pt u.h (u.j (_ * y))
    rw [← u.eta, map_mul (rB c), ← mul_assoc, xinv hx]; simp
  · change u.E (u.j (_ * y)) (u.j (_ * y')) = _
    rw [u.form, traceForm_inv_mul hr, mul_assoc]
  · exact u.inj (smul_right_injective _ (coef_ne hr hl) e)
  · change u.A (u.j (_ * y)) - _ • u.j (_ * y) = _
    rw [kap, row_inv hr hl, map_smul, row, Matrix.vecMul_vecMul]; rfl
theorem et_rel {φ : Hom p'.X p.X} {δ : c.D.G} {m : ℕ}
    (h : ∀ y, Hom.app φ _ (p'.μ.η (δ • y)) = p.μ.η (m • y)) (y) :
    Hom.app φ _ (et p' y) = et p ((m • (((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹).val) * y) := by
  have := h (c.b.eV.symm ((((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹).val * y))
  rw [← et_eV, ← et_eV, c.b.groupEquiv_smul, map_nsmul c.b.eV, c.b.eV.apply_symm_apply, Units.mul_inv_cancel_left] at this
  rw [this, smul_mul_assoc]
theorem ind_comp {g g' g'' : ℕ} {X : AbS ℂ g} {Y : AbS ℂ g'} {Z : AbS ℂ g''} {Γ Γ' Γ'' e e' e''}
    {h : UnitarySimilitudeShimura.Unif X.f X.L g Γ e} {h' : UnitarySimilitudeShimura.Unif Y.f Y.L g' Γ' e'} {h'' : UnitarySimilitudeShimura.Unif Z.f Z.L g'' Γ'' e''} {T T' φ φ'}
    (i : Ind h h' T φ) (i' : Ind h' h'' T' φ') : Ind h h'' (T' ∘ₗ T) (Hom.comp φ' φ) := fun z => by
  rw [Hom.comp_app, i, i']; rfl
theorem cl4 (un0 : DifferentialInducesHom) (u : UniformisationData₂ p τ) {γ lam} {δ : c.D.G} {m : ℕ} {φ : Hom p.X p.X} {μ : ℂ}
    (h : τ.Hom τ γ lam (c.b.eG δ).1) (hφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p.μ.η (m • y))
    (hμ : LieScal p φ μ) : μ * lam = m := by
  obtain ⟨⟨r, -, hr⟩, hl, hx⟩ := h
  obtain ⟨d, Da, Dφ, h1, h2, h3⟩ := hμ
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X d u.Γ u.e u.h
  have i := ind_of u.h u.h un0 l l h2
  have hA := u.ind.uniq (ind_of u.h u.h un0 l l h1)
  set T := ℓ.toLinearMap ∘ₗ Dφ ∘ₗ ℓ.symm.toLinearMap with hT
  have k : ∀ z, u.A z = f0 c (a0 c) • z → T z = μ • z := fun z hz => by
    have : Da (ℓ.symm z) = f0 c (a0 c) • ℓ.symm z := by
      apply ℓ.injective; rw [map_smul, ℓ.apply_symm_apply, ← hz, hA]; rfl
    change ℓ (Dφ (ℓ.symm z)) = _
    rw [h3 _ this, map_smul, ℓ.apply_symm_apply]
  obtain ⟨g, hg, hj⟩ := u.trans u i (et_rel hφ)
  have eg : g = m • ((γ⁻¹ : c.Bˣ) : c.B) := by
    rw [smul_mul_assoc, ← xinv hx, ← mul_smul_comm, ← map_nsmul] at hg
    exact diagonalEmbedding_injective ((Units.mul_right_inj _).1 hg)
  have a := k (u.A (u.j γ) - conj (f0 c (a0 c)) • u.j γ) (by
    rw [map_sub, A_sq, map_smul, smul_sub, smul_smul, Complex.mul_conj, ← Complex.coe_smul, ← Complex.coe_smul]
    have := Complex.add_conj (f0 c (a0 c))
    rw [← this]; module)
  rw [map_sub, map_smul, u.A_j, hj, hj, ← mul_assoc, ← u.A_j, ← u.A_j, kap, kap, ← map_smul, eg, smul_mul_assoc,
    Units.inv_mul, nsmul_one, map_natCast] at a
  have b := congrArg (· ⬝ᵥ τ.v) (u.inj a)
  simp only [smul_dotProduct, ← Matrix.dotProduct_mulVec, hl, dotProduct_smul, Matrix.natCast_mulVec, smul_eq_mul] at b
  have n : row τ ⬝ᵥ τ.v ≠ 0 := fun e => by simpa [e] using row_v τ
  apply mul_right_cancel₀ n
  rw [mul_assoc, ← b]
theorem cl3 (un0 : DifferentialInducesHom) (u : UniformisationData₂ p τ) (h : Rel 1 p p') : Nonempty (UniformisationData₂ p' τ) := by
  obtain ⟨m, n, n', φ, hm, hn, hn', ol, cl, hφ⟩ := h
  obtain ⟨Γ, e, h⟩ := ex_unif p'.X
  obtain ⟨T, i⟩ := ex_ind u.h h un0 φ
  obtain ⟨A, iA⟩ := ex_ind h h un0 (End.h (p'.i c.D.a))
  obtain ⟨E, ns, pe, -⟩ := c.un1 _ _ _ _ _ h p'.L p'.inv
  have hE : ∀ z w, n' * E (T z) (T w) = n * u.E z w :=
    form_of_cl u.h c.hsg p.inv (Cl.invertible_pullback _ p'.inv) u.pe (pairing_pullback p'.inv pe i) hn hn' cl
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have n0' : (0 : ℝ) < n' := Nat.cast_pos.2 hn'
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun z hz => nondeg u.rf fun w => by
    have := hE w z
    rw [hz, map_zero, mul_zero, eq_comm] at this
    exact (mul_eq_zero.1 this).resolve_left n0.ne'
  have sur : Function.Surjective T := LinearMap.injective_iff_surjective.1 inj
  have TA : T ∘ₗ u.A = A ∘ₗ T := (ind_comp u.ind i).uniq (by rw [ol]; exact ind_comp i iA)
  have jj : ∀ y, T (u.j (y * (m : c.B)⁻¹)) = (m : ℂ)⁻¹ • T (u.j y) := fun y => by rw [addHom_mul_inv_natCast _ hm, map_smul]
  refine ⟨⟨Γ, e, h, A, iA, T.toAddMonoidHom.comp (u.j.comp (AddMonoidHom.mulRight (m : c.B)⁻¹)), E,
    u.q * n / (n' * m ^ 2), (m : ℂ)⁻¹ • (T ∘ₗ u.κ), fun z hz => ?_, fun y => ?_, ⟨ns, fun z hz => ?_⟩, pe,
    fun y y' => ?_, fun a b e => ?_, fun y => ?_⟩⟩
  · obtain ⟨z, rfl⟩ := sur z
    have := HeckeRelationCalculus.ker_of_sameCl φ p.inv p'.inv 1 n n' p.ker cl ℂ (pt u.h z) (by rw [i, pt_zero]; exact hz)
    rw [one_mul, ← map_nsmul, pt_zero] at this
    obtain ⟨y, rfl⟩ := u.sat hn this
    exact ⟨y * m, congrArg (fun x => T (u.j x)) (mul_inv_cancel_right₀ (Nat.cast_ne_zero.2 hm.ne') y)⟩
  · change _ = pt h (T (u.j (y * _)))
    rw [← i, ← u.eta, et_rel hφ, map_one, OneMemClass.coe_one, inv_one, Units.val_one, smul_mul_assoc, one_mul,
      ← mul_smul_comm, ← map_nsmul, ← mul_smul_comm, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), mul_one]
  · obtain ⟨z, rfl⟩ := sur z
    have := u.rf.2 z (fun e => hz (by rw [e, map_zero]))
    have a := hE (Complex.I • z) z
    rw [map_smul] at a
    exact pos_of_mul_pos_right (a ▸ mul_pos n0 this) n0'.le
  · change E (T (u.j (y * _))) (T (u.j (y' * _))) = _
    have a := hE (u.j y) (u.j y')
    rw [jj, jj, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.coe_smul, Complex.coe_smul]
    rw [u.form] at a
    have : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    push_cast at a ⊢
    field_simp
    linear_combination a
  · exact u.inj (inj (smul_right_injective _ (inv_ne_zero m0) e))
  · change A (T (u.j (y * _))) - _ • T (u.j (y * _)) = (m : ℂ)⁻¹ • T (u.κ _)
    rw [jj, ← u.kap, map_sub, map_smul, map_smul, smul_sub, smul_comm]
    congr 2
    exact (LinearMap.congr_fun TA _).symm
end UnitaryShimuraModels.Ui
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace UnitaryShimuraModels.Ui
open AbS Un
variable {c : UnitaryAlgebraSetting} {p p' : c.ComplexInfiniteLevelPoint} {τ τ' : c.Tri}
theorem fwd (un0 : DifferentialInducesHom) (u : UniformisationData₂ p τ) (u' : UniformisationData₂ p' τ') {δ : c.D.G} (h : Rel δ p' p) :
    ∃ γ lam, τ.Hom τ' γ lam (c.b.eG δ).1 := by
  obtain ⟨m, n, n', φ, hm, hn, hn', ol, cl, hφ⟩ := h
  obtain ⟨T, i⟩ := ex_ind u'.h u.h un0 φ
  have hE : ∀ z w, n' * u.E (T z) (T w) = n * u'.E z w :=
    form_of_cl u'.h c.hsg p'.inv (Cl.invertible_pullback _ p.inv) u'.pe (pairing_pullback p.inv u.pe i) hn hn' cl
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have m0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have mB : (m : c.B) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun z hz => nondeg u'.rf fun w => by
    have := hE w z
    rw [hz, map_zero, mul_zero, eq_comm] at this
    exact (mul_eq_zero.1 this).resolve_left n0.ne'
  have TA : T ∘ₗ u'.A = u.A ∘ₗ T := (ind_comp u'.ind i).uniq (by rw [ol]; exact ind_comp i u.ind)
  obtain ⟨g, hg, hj⟩ := u.trans u' i (et_rel hφ)
  have g0 : g ≠ 0 := fun e => one_ne_zero (u'.j_inj (inj (by rw [hj, e, zero_mul, map_zero, map_zero, map_zero])))
  obtain ⟨γ, hγ⟩ : ∃ γ : c.Bˣ, g * γ = m :=
    ⟨Units.mk0 (g⁻¹ * m) (mul_ne_zero (inv_ne_zero g0) mB), mul_inv_cancel_left₀ g0 _⟩
  have hj' : ∀ y, T (u'.j (γ * y)) = m • u.j y := fun y => by rw [hj, ← mul_assoc, hγ, ← nsmul_eq_mul, map_nsmul]
  set r : ℚ := n * u'.q / (n' * u.q * m ^ 2) with hr
  have q0 := q_ne u
  have r0 : r ≠ 0 := by have := q_ne u'; positivity
  have hβ : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ) := eq_of_traceForm_eq fun y => by
    have a := hE (u'.j (γ * 1)) (u'.j (γ * y))
    rw [hj', hj', map_nsmul, map_nsmul, LinearMap.smul_apply, u.form, u'.form, nsmul_eq_mul, nsmul_eq_mul] at a
    have a' : (n' : ℚ) * (m * (m * (u.q * fm (τ.β : c.B) 1 y))) = n * (u'.q * fm (τ'.β : c.B) (γ * 1) (γ * y)) := by
      exact_mod_cast a
    rw [traceForm_rat_mul, traceForm_star_mul_mul, hr]
    field_simp
    linear_combination a'
  have K : ∀ M : Matrix (Fin c.D.N) (Fin c.D.N) ℂ,
      T (u'.κ ((row τ' ᵥ* c.I.ψ γ) ᵥ* M)) = (m : ℂ) • u.κ (row τ ᵥ* M) := fun M => by
    have hM : M ∈ Submodule.span ℂ (Set.range c.I.ψ) := by rw [arch_span c.I.arch]; trivial
    induction hM using Submodule.span_induction with
    | mem M h =>
      obtain ⟨y, rfl⟩ := h
      have : T (u'.A (u'.j (γ * y))) = u.A (T (u'.j (γ * y))) := LinearMap.congr_fun TA _
      rw [Matrix.vecMul_vecMul, ← map_mul, ← kap, ← kap, map_sub, map_smul, this, hj', ← Nat.cast_smul_eq_nsmul ℂ,
        map_smul, smul_sub, smul_comm]
    | zero => simp
    | add M M' _ _ h h' => simp only [Matrix.vecMul_add, map_add, h, h', smul_add]
    | smul a M _ h => simp only [Matrix.vecMul_smul, map_smul, h]; rw [smul_comm]
  obtain ⟨l, hl⟩ := prop_of (a := c.I.ψ γ *ᵥ τ.v) (v_ne τ') fun y hy => by
    set y₀ := c.I.ψ ((τ'.β * γ)⁻¹ : c.Bˣ) *ᵥ y with h0
    have e : ∀ a : Fin c.D.N → ℂ, (a ᵥ* c.I.ψ τ'.β ᵥ* c.I.ψ γ) ⬝ᵥ y₀ = a ⬝ᵥ y := fun a => by
      rw [Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, h0, Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
        ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, Matrix.one_mulVec]
    have a := K (Matrix.vecMulVec y₀ 1)
    rw [Matrix.vecMul_vecMulVec, Matrix.vecMul_vecMulVec, row, e, hy, zero_smul, map_zero, map_zero, eq_comm,
      smul_eq_zero, or_iff_right m0, map_eq_zero_iff _ u.inj, row_mul hβ, smul_dotProduct, e] at a
    have b := congrFun a 0
    simpa [r0] using b
  refine ⟨γ, l, ⟨r, ?_, hβ⟩, hl, ?_⟩
  · have a := row_v τ
    rw [row_norm hβ hl, mul_assoc (r : ℂ), Complex.conj_mul', ← Complex.ofReal_ratCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.re_ofReal_mul] at a
    have b := pos_of_mul_pos_left a (row_v τ').le
    exact_mod_cast pos_of_mul_pos_left b (sq_nonneg _)
  · have a := congrArg (· * rB c γ) hg
    simp only [mul_assoc, ← map_mul, hγ, smul_mul_assoc, map_natCast] at a
    rw [← Nat.cast_comm, ← nsmul_eq_mul, ← sub_eq_zero, ← smul_sub] at a
    have b : τ.x⁻¹ = ((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹ * (τ'.x⁻¹ * UnitaryTraceComparison.rationalToFiniteAdelicUnits γ) :=
      Units.ext (sub_eq_zero.1 (Bd.nsmul_cancel hm a))
    rw [← inv_inv τ.x, b]; group
theorem approx (u : UniformisationData₂ p τ) {n : ℕ} (hn : 0 < n) (w : Ad c.k ⊗[c.k] c.B) :
    ∃ y, ∃ l ∈ Bd.ComapAdelicLattice c.b, w = (τ.x⁻¹).val * rB c y + n • l := by
  have nB : (n : c.B) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨z, hz⟩ := pt_surj u.h (et p (w * rB c (n : c.B)⁻¹))
  obtain ⟨a, ha, h⟩ := torsion_exists_nsmul_mem_adelicLattice₂ (w * rB c (n : c.B)⁻¹)
  obtain ⟨y, rfl⟩ := u.sat (z := z) ha (by rw [← pt_zero u.h, map_nsmul, hz, ← map_nsmul, et_zero]; exact h)
  refine ⟨n • y, w * rB c (n : c.B)⁻¹ - (τ.x⁻¹).val * rB c y, by rw [← et_zero p, map_sub, u.eta, hz, sub_self], ?_⟩
  rw [smul_sub, map_nsmul, mul_smul_comm, add_sub_cancel, ← mul_smul_comm, ← map_nsmul, nsmul_eq_mul,
    mul_inv_cancel₀ nB, map_one, mul_one]
theorem bwd (u : UniformisationData₂ p τ) (u' : UniformisationData₂ p' τ') {δ : c.D.G} {γ lam} (h : τ.Hom τ' γ lam (c.b.eG δ).1) : Rel δ p' p := by
  obtain ⟨⟨r, -, hr⟩, hl, hx⟩ := h
  obtain ⟨T, hT⟩ := ex_lin u' (u.j.comp (AddMonoidHom.mulLeft ((γ⁻¹ : c.Bˣ) : c.B)))
  obtain ⟨T', hT'⟩ := ex_lin u (u'.j.comp (AddMonoidHom.mulLeft (γ : c.B)))
  obtain ⟨R, hR⟩ := ex_lin u' (M := Fin c.D.N → ℂ) (AddMonoidHom.mk' (fun y => row τ' ᵥ* c.I.ψ y) fun a b => by
    rw [map_add, Matrix.vecMul_add])
  replace hT : ∀ y, T (u'.j y) = u.j ((γ⁻¹ : c.Bˣ) * y) := hT
  replace hT' : ∀ y, T' (u.j y) = u'.j (γ * y) := hT'
  replace hR : ∀ y, R (u'.j y) = row τ' ᵥ* c.I.ψ y := hR
  have q0 := q_ne u
  have q0' := q_ne u'
  have r0 : r ≠ 0 := fun e => coef_ne hr hl (by simp [e])
  set ρ : ℚ := u.q * r / u'.q with hρ
  have hE : ∀ z w, u.E (T z) (T w) = ρ * u'.E z w :=
    ext₂ u' (F := u.E.compl₁₂ T T) (F' := (ρ : ℝ) • u'.E) fun y y' => by
      change u.E (T _) (T _) = ρ * u'.E _ _
      rw [hT, hT, u.form, u'.form, traceForm_inv_mul hr, ← Rat.cast_mul, hρ]; congr 1; field_simp
  have h2 : ∀ z, T' (T z) = z := u'.ext (f := T' ∘ₗ T) (f' := LinearMap.id) fun y => by simp [hT, hT']
  let P : ∀ A : Module.End ℂ (Fin c.D.g → ℂ), Module.End ℝ (Fin c.D.g → ℂ) := fun A =>
    (A - conj (f0 c (a0 c)) • 1).restrictScalars ℝ
  have k1 := u'.ext (f := P u'.A) (f' := u'.κ.restrictScalars ℝ ∘ₗ R) fun y => by
    change _ = u'.κ (R _); rw [hR, ← kap]; rfl
  have k2 := u'.ext (f := P u.A ∘ₗ T) (f' := ((r * conj lam : ℂ) • u.κ).restrictScalars ℝ ∘ₗ R) fun y => by
    change P u.A (T _) = (r * conj lam : ℂ) • u.κ (R _); rw [hR, hT, ← map_smul, ← row_inv hr hl, ← kap]; rfl
  obtain ⟨T₀, h₀⟩ := cplx T T' (u.ext (f := T ∘ₗ T') (f' := LinearMap.id) fun y => by simp [hT, hT']) h2 u.A u'.A _
    (arch_im c.I.arch) (A_sq u')
    (u'.ext (f := T ∘ₗ u'.A.restrictScalars ℝ) (f' := u.A.restrictScalars ℝ ∘ₗ T) fun y => by
      change T (u'.A _) = u.A (T _); rw [u'.A_j, hT, hT, u.A_j, mul_assoc])
    u.E u'.E u.rf.1.J u'.rf.1.J (fun z => nondeg u'.rf) ρ (by have : ρ ≠ 0 := by positivity
                                                              exact_mod_cast this) hE (adj u')
    (fun z => by
      change P u'.A z = 0 ↔ (P u.A ∘ₗ T) z = 0
      rw [k1, k2]
      change u'.κ (R z) = 0 ↔ (r * conj lam : ℂ) • u.κ (R z) = 0
      rw [smul_eq_zero, or_iff_right (coef_ne hr hl), map_eq_zero_iff _ u.inj, map_eq_zero_iff _ u'.inj])
  have ρ0 : 0 < ρ := by
    have a := u.rf.2 (T 1) fun e => one_ne (by rw [← h2 1, e, map_zero])
    rw [← h₀, ← map_smul, h₀, h₀, hE] at a
    exact_mod_cast pos_of_mul_pos_left a (u'.rf.2 1 one_ne).le
  obtain ⟨m, hm, hΛ⟩ := c.D.G_commensurable δ⁻¹
  obtain ⟨n, hn, hΛ'⟩ := c.D.G_commensurable δ
  have eδ : ∀ y, c.b.eV (δ⁻¹ • y) = (((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹).val * c.b.eV y := fun y => by
    rw [c.b.groupEquiv_smul, map_inv]; rfl
  obtain ⟨φ, i⟩ := ex_hom u'.h u.h (m • T₀) fun z hz => by
    obtain ⟨y, rfl⟩ := u'.surj z hz
    rw [u'.mem] at hz
    rw [LinearMap.smul_apply, h₀, hT, ← map_nsmul, u.mem, map_nsmul, map_mul, mul_smul_comm, ← mul_assoc, xinv hx,
      mul_assoc, ← c.b.eV.apply_symm_apply (_ * rB c y), ← eδ, ← map_nsmul, Bd.mem_comapAdelicLattice]
    exact hΛ _ hz
  have hφ : ∀ y, Hom.app φ _ (p'.μ.η (δ • y)) = p.μ.η (m • y) := fun w => by
    obtain ⟨y, l, hl, e⟩ := approx u hn (c.b.eV w)
    obtain ⟨l, rfl⟩ := c.b.eV.surjective l
    rw [Bd.mem_comapAdelicLattice] at hl
    have e1 : et p' (((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * (n • c.b.eV l)) = 0 := by
      rw [mul_smul_comm, ← c.b.groupEquiv_smul, ← map_nsmul, et_zero, Bd.mem_comapAdelicLattice]; exact hΛ' l hl
    have e2 : et p (n • c.b.eV l) = 0 := by rw [map_nsmul, (et_zero p).2 ((Bd.mem_comapAdelicLattice _ _).2 hl), smul_zero]
    have e3 : ((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * ((τ.x⁻¹).val * rB c y) = (τ'.x⁻¹).val * rB c (γ * y) := by
      rw [← Units.mul_inv_cancel_left ((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) (_ * rB c (γ * y)), ← mul_assoc _ (τ'.x⁻¹).val,
        ← xinv hx, mul_assoc, ← map_mul, Units.inv_mul_cancel_left]
    rw [map_nsmul, ← et_eV, ← et_eV, c.b.groupEquiv_smul, e, mul_add, map_add, map_add (et p), e1, e2, _root_.add_zero, _root_.add_zero, e3,
      u'.eta, u.eta, i, LinearMap.smul_apply, h₀, hT, Units.inv_mul_cancel_left, map_nsmul]
  refine ⟨m, m ^ 2 * ρ.num.toNat, ρ.den, φ, hm, mul_pos (pow_pos hm 2) (by have := Rat.num_pos.2 ρ0; omega),
    ρ.den_pos, fun b => HeckeRelationCalculus.ptDet rigid_holds₂ _ _ fun x a ha hx => ?_,
    cl_of_form u'.h p'.inv (Cl.invertible_pullback _ p.inv) u'.pe (pairing_pullback p.inv u.pe i)
      (mul_pos (pow_pos hm 2) (by have := Rat.num_pos.2 ρ0; omega)) ρ.den_pos fun z w => ?_, hφ⟩
  · obtain ⟨y, rfl⟩ := p'.μ.surj x a ha hx
    rw [Hom.comp_app, Hom.comp_app, ← smul_inv_smul δ y]
    generalize δ⁻¹ • y = y
    have a1 := p'.μ.lin b (δ • y)
    have a2 := p.μ.lin b (m • y)
    rw [orderActionOnPoints] at a1 a2
    rw [← a1, hφ, ← a2, ← c.D.G_lin, hφ, smul_comm]
  · change _ * u.E (m • T₀ z) (m • T₀ w) = _
    have a : ((ρ.num.toNat : ℕ) : ℝ) = ρ * ρ.den := by
      have : ((ρ.num.toNat : ℕ) : ℤ) = ρ.num := Int.toNat_of_nonneg (Rat.num_pos.2 ρ0).le
      rw [← Int.cast_natCast, this]
      exact_mod_cast (Rat.mul_den_eq_num ρ).symm
    rw [map_nsmul, map_nsmul, LinearMap.smul_apply, h₀, h₀, hE, nsmul_eq_mul, nsmul_eq_mul]
    push_cast; rw [a]; ring
end UnitaryShimuraModels.Ui
theorem UnitaryShimuraModels.uniformisationRelIff_holds (un0 : UnitaryShimuraModels.DifferentialInducesHom) : UnitaryShimuraModels.UnIff := fun c => by
  refine ⟨fun p p' τ τ' δ h h' => ?_, fun p τ τ' γ lam h H => ?_, fun p p' τ h H => ?_,
    fun p τ γ lam δ m φ μ h H hφ hμ => ?_⟩ <;> obtain ⟨u⟩ := (UnitaryShimuraModels.Un.complexUniformisation_iff_nonempty un0 _ _).1 h
  · obtain ⟨u'⟩ := (UnitaryShimuraModels.Un.complexUniformisation_iff_nonempty un0 _ _).1 h'
    exact ⟨UnitaryShimuraModels.Ui.fwd un0 u u', fun ⟨_, _, H⟩ => UnitaryShimuraModels.Ui.bwd u u' H⟩
  · exact (UnitaryShimuraModels.Un.complexUniformisation_iff_nonempty un0 _ _).2 (UnitaryShimuraModels.Ui.cl2 u H)
  · exact (UnitaryShimuraModels.Un.complexUniformisation_iff_nonempty un0 _ _).2 (UnitaryShimuraModels.Ui.cl3 un0 u H)
  · exact UnitaryShimuraModels.Ui.cl4 un0 u H hφ hμ
end
end
