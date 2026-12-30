import Gln.Functoriality.SmallRank.ModuliSpaces.TwistedShimuraVariety.TwistedForm
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.LatticesComplexStructure
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RiemannForms
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.UniformizationData
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.AdelicLemmas
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.ComplexStructures
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyRelation
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.UniformizationSurjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.Surjectivity
import Gln.Functoriality.SmallRank.AbelianVarieties.ComplexUniformization.RealApproximation
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
open scoped NumberField TensorProduct Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (ad_div lim ratModInt_dvd_of_zsmul_inv_eq_zero ratModInt_nsmul_inv zeta_cmp)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)
namespace Bd
open _root_.UnitaryShimuraModels.Un.Bd
export _root_.UnitaryShimuraModels.Un.Bd (nsmul_cancel)
def AdelicLatticeSubgroup : AddSubgroup (Ad k ⊗[k] B) := D.Λ.toAddSubgroup.comap b.eV.symm.toAddMonoidHom
theorem mem_adelicLatticeSubgroup_iff (y : D.V) : b.eV y ∈ AdelicLatticeSubgroup b ↔ y ∈ D.Λ := by
  change b.eV.symm (b.eV y) ∈ D.Λ ↔ _; simp
theorem coe_adelicLatticeSubgroup : (AdelicLatticeSubgroup b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x; constructor
  · intro h; exact ⟨b.eV.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (mem_adelicLatticeSubgroup_iff b y).2 hy
theorem isOpen_adelicLatticeSubgroup : IsOpen (AdelicLatticeSubgroup b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLatticeSubgroup]; exact b.Λ_open
theorem isCompact_adelicLatticeSubgroup : IsCompact (AdelicLatticeSubgroup b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLatticeSubgroup]; exact b.Λ_cpt
theorem eq_zero_of_divisible_adelicLatticeSubgroup {x : Ad k ⊗[k] B} (h : ∀ n : ℕ, 0 < n → ∃ y ∈ AdelicLatticeSubgroup b, x = n • y) : x = 0 := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hMs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_adelicLatticeSubgroup b)
  refine nsmul_cancel hM ((e.baseChange (Ad k)).ext_elem fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  refine ad_div fun n hn => ?_
  obtain ⟨y, hy, rfl⟩ := h n hn
  exact ⟨_, hMs y hy i, by rw [smul_comm, map_nsmul, Finsupp.smul_apply]⟩
def TransportedAdelicForm : Ad k ⊗[k] B →+ Ad k ⊗[k] B →+ RatModInt := (D.ψ.comp b.eV.symm.toAddMonoidHom).compl₂ b.eV.symm.toAddMonoidHom
theorem Ps_def (x x') : TransportedAdelicForm b x x' = D.ψ (b.eV.symm x) (b.eV.symm x') := rfl
theorem Ps_eq (x x') : TransportedAdelicForm b x x' =
    b.χ (algebraMap k (Ad k) b.ξ * trA (dag B (adc C.toAdConj) x * (1 ⊗ₜ[k] (C.b0 : B)) * x')) := by
  rw [Ps_def, b.ψ_eq, b.eV.apply_symm_apply, b.eV.apply_symm_apply, dag_mul_b0_eq_b0_mul_dg]
theorem Ps_adj (h x x' : Ad k ⊗[k] B) : TransportedAdelicForm b (h * x) x' = TransportedAdelicForm b x (dg C h * x') := by
  simp only [Ps_eq, adjointInvolution_mul, mul_assoc, dag_mul_b0_eq_b0_mul_dg C h]
theorem Ps_zero {x x'} (h : x ∈ AdelicLatticeSubgroup b) (h' : x' ∈ AdelicLatticeSubgroup b) : TransportedAdelicForm b x x' = 0 := (D.perf _).1 h _ h'
theorem mem_adelicLatticeSubgroup_of_orthogonal {x : Ad k ⊗[k] B} (h : ∀ y : B, TransportedAdelicForm b (1 ⊗ₜ y) x = 0) : x ∈ AdelicLatticeSubgroup b := by
  refine (D.perf _).2 fun y' hy' => ?_
  obtain ⟨n, hn, hx⟩ := D.tors (b.eV.symm x)
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨y, hy⟩ := (dense_B (E := k) (B := B)).exists_mem_open ((isOpen_adelicLatticeSubgroup b).preimage
    (continuous_sub_left ((n : k)⁻¹ • b.eV y'))) ⟨(n : k)⁻¹ • b.eV y', by simp⟩
  have e : b.eV y' = n • ((n : k)⁻¹ • b.eV y' - 1 ⊗ₜ y) + n • 1 ⊗ₜ y := by
    rw [← nsmul_add, sub_add_cancel, ← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ hn', one_smul]
  have : TransportedAdelicForm b (b.eV y') x = 0 := by
    rw [e, map_add, map_nsmul, map_nsmul, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply,
      h, nsmul_zero, _root_.add_zero, ← map_nsmul]
    exact Ps_zero b hy (by rw [← map_nsmul] at hx; exact hx)
  rw [D.ψ_skew, neg_eq_zero]; simpa [Ps_def] using this
end Bd
open Multiplicative in
theorem ex_nu (ζ ζ' : Multiplicative RatModInt →* ℂˣ) (h : Function.Injective ζ) :
    ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k, ∀ a, ζ (ofAdd (b.χ (ν * a))) = ζ' (ofAdd (b.χ a)) := by
  classical
  choose! n hn using fun (m : ℕ) (hm : 0 < m) => zeta_cmp ζ ζ' h hm
  obtain ⟨ν, h1, h2⟩ := lim (hat_cpt (E := k)) (fun m => (n m : Ad k)) fun m l hm hl => by
    have e := h ((hn (m * l) (Nat.mul_pos hm hl) _ (by rw [mul_comm, mul_smul, ratModInt_nsmul_inv hm, smul_zero])).trans
      (hn m hm _ (ratModInt_nsmul_inv hm)).symm)
    obtain ⟨d, hd⟩ := ratModInt_dvd_of_zsmul_inv_eq_zero hm (i := n (m * l) - n m) (by rw [sub_smul, ofAdd.injective e, sub_self])
    exact ⟨d, intCast_mem (finiteIntegralAdeles k) d, by rw [sub_eq_iff_eq_add'.1 hd]; simp⟩
  refine ⟨ν, closure_mono ?_ h1, fun a => ?_⟩
  · rintro _ ⟨m, rfl⟩; exact intCast_mem (RingHom.range _) _
  obtain ⟨m, hm, ha⟩ := den_ad a
  obtain ⟨r, hr, rfl⟩ := h2 m hm
  rw [← hn m hm _ (by rw [← map_nsmul]; exact b.χ_int _ ha), add_mul, map_add, smul_mul_assoc, ← mul_smul_comm,
    b.χ_int _ (mul_mem (show r ∈ finiteIntegralAdeles k from hr) ha), _root_.add_zero, ← zsmul_eq_mul, map_zsmul]
end TwistedShimuraGeometry.Un

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (Ind add_zero ind_of lat_span pt pt_eq_iff pt_val pt_zero)
open AbS
variable (c : TwistedCommonSetting)
instance instCharZeroB : CharZero c.B := (RingHom.charZero_iff (algebraMap c.k c.B).injective).1 inferInstance
def a0 : c.k := c.D.τ c.D.a
abbrev f0 : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb)
theorem a'_eq : ((c.D.τ c.D.a' : 𝓞 c.k) : c.k) = c.D.t₀ - a0 c := by simp [Dat.a', a0]
theorem star_alg (x : c.k) : star (algebraMap c.k c.B x) = algebraMap c.k c.B (star x) := by
  simp [Algebra.algebraMap_eq_smul_one]
theorem unop_order_generator_eq_algebraMap : (c.b.eO c.D.a).unop = algebraMap c.k c.B (a0 c) := c.b.orderEmbedding_center _
theorem star_a0 : star (a0 c) = c.D.t₀ - a0 c := by
  apply (algebraMap c.k c.B).injective
  rw [← star_alg, ← unop_order_generator_eq_algebraMap, ← c.b.orderEquiv_star, eq_sub_iff_add_eq'.2 c.D.a_tr, map_sub, map_sub, ← unop_order_generator_eq_algebraMap]
  simp
theorem generator_mul_star_generator : a0 c * star (a0 c) = c.D.m₀ := by
  apply (algebraMap c.k c.B).injective
  have := congrArg (fun o => (c.b.eO o).unop) c.D.a_mul_star
  simp only [map_mul, MulOpposite.unop_mul, c.b.orderEquiv_star, unop_order_generator_eq_algebraMap, star_alg, map_intCast, MulOpposite.unop_intCast] at this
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
def et (p : c.ComplexTowerPoint) : Ad c.k ⊗[c.k] c.B →+ p.X.P ℂ := p.μ.η.comp c.b.eV.symm.toAddMonoidHom
theorem et_zero (p : c.ComplexTowerPoint) {y} : et p y = 0 ↔ y ∈ Bd.AdelicLatticeSubgroup c.b := p.μ.ker _
theorem et_eV (p : c.ComplexTowerPoint) (y) : et p (c.b.eV y) = p.μ.η y := by simp [et]
theorem et_lin (p : c.ComplexTowerPoint) (o : c.D.O) (y) : et p (y * 1 ⊗ₜ (c.b.eO o).unop) = orderActionOnPoints p.i o (et p y) := by
  obtain ⟨y, rfl⟩ := c.b.eV.surjective y
  rw [← c.b.eV_lin, et_eV, et_eV, p.μ.lin]
variable (c) in
def rB : c.B →+* Ad c.k ⊗[c.k] c.B := (Algebra.TensorProduct.includeRight (R := c.k) (A := Ad c.k)).toRingHom
theorem rationalEmbedding_apply (y : c.B) : rB c y = 1 ⊗ₜ y := rfl
theorem ad_inj : Function.Injective (algebraMap c.k (Ad c.k)) := by
  obtain ⟨P, h1, h2⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField c.k)
  have := (ev (E := c.k) ⟨P, h2, h1⟩).toRingHom.domain_nontrivial
  exact RingHom.injective _
theorem rationalEmbedding_injective₂ : Function.Injective (rB c) := Algebra.TensorProduct.includeRight_injective ad_inj
theorem eq_zero_of_forall_mul_inv_natCast_mem_lattice {w : Ad c.k ⊗[c.k] c.B} (h : ∀ n : ℕ, 0 < n → w * rB c (n : c.B)⁻¹ ∈ Bd.AdelicLatticeSubgroup c.b) : w = 0 :=
  Bd.eq_zero_of_divisible_adelicLatticeSubgroup c.b fun n hn => ⟨_, h n hn, by
    rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc, ← map_natCast (rB c), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, mul_one]⟩
theorem torsion_exists_nsmul_mem_adelicLattice (w : Ad c.k ⊗[c.k] c.B) : ∃ n : ℕ, 0 < n ∧ n • w ∈ Bd.AdelicLatticeSubgroup c.b := by
  obtain ⟨n, hn, h⟩ := c.D.tors (c.b.eV.symm w)
  exact ⟨n, hn, by simpa [map_nsmul] using (Bd.mem_adelicLatticeSubgroup_iff c.b _).2 h⟩
def fm (β y y' : c.B) : ℚ := trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * β * y'))
structure UniformisationData (p : c.ComplexTowerPoint) (τ : c.Tri) where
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
theorem twistedUniformisation_iff_nonempty (un0 : DifferentialInducesHom) (p : c.ComplexTowerPoint) (τ : c.Tri) : c.Un p τ ↔ Nonempty (UniformisationData p τ) := by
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
namespace UniformisationData
open _root_.UnitaryShimuraModels.Un.UniformisationData₂
variable {p p' : c.ComplexTowerPoint} {τ τ' : c.Tri} (u : UniformisationData p τ) (u' : UniformisationData p' τ')
theorem mem {y} : u.j y ∈ u.Γ ↔ (τ.x⁻¹).val * rB c y ∈ Bd.AdelicLatticeSubgroup c.b := by rw [← pt_zero u.h, ← u.eta, et_zero]
theorem tor (y) : ∃ n : ℕ, 0 < n ∧ n • u.j y ∈ u.Γ := by
  obtain ⟨n, hn, h⟩ := torsion_exists_nsmul_mem_adelicLattice ((τ.x⁻¹).val * rB c y)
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
  rw [← u.eta, ← u.eta, map_mul (rB c), ← mul_assoc, ← unop_order_generator_eq_algebraMap, rationalEmbedding_apply (MulOpposite.unop _), et_lin]
theorem j_inj : Function.Injective u.j := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => rationalEmbedding_injective₂ ?_
  have : (τ.x⁻¹).val * rB c y = 0 := eq_zero_of_forall_mul_inv_natCast_mem_lattice fun n hn => by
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
    refine eq_zero_of_forall_mul_inv_natCast_mem_lattice fun m hm => ?_
    rw [← et_zero p, sub_mul, map_sub, mul_assoc, ← map_mul, u.eta, ← k, addHom_mul_inv_natCast _ hm, hg, ← T.map_smul, ← addHom_mul_inv_natCast _ hm,
      one_mul, sub_self]
  refine ⟨g, e, fun y => ?_⟩
  rw [← sub_eq_zero]
  refine add_zero u.h.lat (T.toAddMonoidHom.comp u'.j - u.j.comp (AddMonoidHom.mulLeft _)) (fun y => ?_) y
  refine (pt_eq_iff u.h).1 ((k y).trans ?_)
  change _ = pt u.h (u.j (g * y))
  rw [← u.eta, ← e, map_mul (rB c), mul_assoc]
end UniformisationData
end TwistedShimuraGeometry.Un

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (skew)
open AbS
open MulOpposite
def RightModuleIsRowVectors : Prop := ∀ (c : TwistedCommonSetting) (V : Type) [AddCommGroup V] [Module ℂ V], Module.finrank ℂ V = c.D.N →
  ∀ ρ : c.Bᵐᵒᵖ →+* Module.End ℂ V, (∀ a v, ρ (op (algebraMap c.k c.B a)) v = f0 c a • v) →
  ∃ κ : (Fin c.D.N → ℂ) ≃ₗ[ℂ] V, ∀ r y, ρ (op y) (κ r) = κ (r ᵥ* c.I.ψ y)
def LeftMulTraceFormula : Prop := ∀ (c : TwistedCommonSetting) (φ : c.k →+* ℂ) (ψ : c.B →+* Matrix (Fin c.D.N) (Fin c.D.N) ℂ), UnitarySimilitudeShimura.IsArch φ ψ →
  ∀ y : c.B, φ (LinearMap.trace c.k c.B (LinearMap.mulLeft c.k y)) = c.D.N * (ψ y).trace
def RealTensorIdempotents : Prop := ∀ (c : TwistedCommonSetting) (φ : c.k →+* ℂ) (l : ℂ), ∃ (n : ℕ) (r : Fin n → ℝ) (a : Fin n → c.k),
  ∑ i, (r i : ℂ) * φ (a i) = l ∧ ∀ φ' : c.k →+* ℂ, InfinitePlace.mk φ' ≠ InfinitePlace.mk φ →
    ∑ i, (r i : ℂ) * φ' (a i) = 0
def RationalSpanFreeRankOne : Prop := ∀ (c : TwistedCommonSetting) (Γ : Submodule ℤ (Fin c.D.g → ℂ)) (T : c.D.O →+* Module.End ℂ (Fin c.D.g → ℂ)),
  UnitarySimilitudeShimura.IsLat Γ → (∀ o, ∀ z ∈ Γ, T o z ∈ Γ) → ∃ (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (Fin c.D.g → ℂ)) (z₀ : Fin c.D.g → ℂ),
    (∀ o, ρ (c.b.eO o) = T o) ∧ z₀ ∈ Γ ∧ ∀ z ∈ Γ, ∃ y, ρ (op y) z₀ = z
def InvariantSkewFormsClassified : Prop := ∀ (c : TwistedCommonSetting) (F : c.B →+ c.B →+ ℚ), (∀ y y' b, F (y * b) y' = F y (y' * star b)) →
  (∀ y y', F y y' = -F y' y) → ∃ β : c.B, star β = β ∧ ∀ y y', F y y' = fm β y y'
end TwistedShimuraGeometry.Un

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (add_zero ex_ind ex_std ex_unif form_of_cl lim pair_W pairing_pullback pt pt_zero)
open AbS
open Cl Lvc Complex Multiplicative
variable {c : TwistedCommonSetting} (p : c.ComplexTowerPoint) {Γ : Submodule ℤ (Fin c.D.g → ℂ)}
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
theorem nsmul_mul_rationalEmbedding_inv_natCast (w : Ad c.k ⊗[c.k] c.B) {n : ℕ} (hn : 0 < n) : n • (w * rB c (n : c.B)⁻¹) = w := by
  rw [nsmul_eq_mul, ← mul_assoc, Nat.cast_comm, mul_assoc, ← map_natCast (rB c), ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), map_one, mul_one]
theorem ex_w (f : c.B →+ p.X.P ℂ) (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • f y = 0)
    (lin : ∀ o y, f (y * (c.b.eO o).unop) = orderActionOnPoints p.i o (f y)) : ∃ w, ∀ y, et p (w * rB c y) = f y := by
  have sj : ∀ y, ∃ w, et p w = f y := fun y => by
    obtain ⟨n, hn, h⟩ := tor y
    obtain ⟨w, hw⟩ := p.μ.surj _ n hn h
    exact ⟨_, (et_eV p w).trans hw⟩
  choose s hs using sj
  obtain ⟨w, -, hw⟩ := lim (Bd.isCompact_adelicLatticeSubgroup c.b) (fun m => m • s (m : c.B)⁻¹) fun m n hm hn =>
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
    rw [smul_sub, nsmul_mul_rationalEmbedding_inv_natCast _ hn, smul_add, sub_eq_zero]; exact e
  have e2 : y = (n : c.B)⁻¹ * (c.b.eO o).unop := by
    rw [← ho, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  rw [e2, lin, map_mul (rB c), ← mul_assoc, rationalEmbedding_apply (MulOpposite.unop _), et_lin, e1, map_add, hs, (et_zero p).2 hz,
    _root_.add_zero]
theorem Ps_rat (ν : Ad c.k) (y y' : c.B) : Bd.TransportedAdelicForm c.b (1 ⊗ₜ y) (ν • rB c y') = c.b.χ (ν * algebraMap c.k _
    (LinearMap.trace c.k c.B (LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * c.C.b0 * y'))))) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * c.C.b0 * y')) =
      c.b.ξ • LinearMap.mulLeft c.k (star y * c.C.b0 * y') :=
    LinearMap.ext fun x => by simp [Algebra.smul_def]
  rw [Bd.Ps_eq, mul_smul_comm, Bd.adelicTrace_smul, dagger_tmul₂, map_one, rationalEmbedding_apply, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one,
    Bd.adelicTrace_one_tmul, this, map_smul, smul_eq_mul, map_mul (algebraMap c.k (Ad c.k))]
  congr 1; ring
theorem sim_of (w : Ad c.k ⊗[c.k] c.B) (β : c.Bˣ) (ζ : Multiplicative RatModInt →* ℂˣ) (hζ : Function.Injective ζ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) (H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm c.b (w * rB c y) (w * rB c y'))) : ℂ) =
      exp (2 * Real.pi * I * (s * (fm β.1 y y' : ℚ) : ℝ))) :
    ∃ x : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B, (x⁻¹).val = w ∧ ∃ ν, TwistedShimuraCohomology.Sim c.C β.1 x ν := by
  obtain ⟨ζ', hζ', h'⟩ := ex_std hs
  obtain ⟨ν, n1, h1⟩ := ex_nu c.b ζ ζ' hζ
  obtain ⟨ν', n2, h2⟩ := ex_nu c.b ζ' ζ hζ'
  have z : ∀ Z : Ad c.k ⊗[c.k] c.B, (∀ y y', Bd.TransportedAdelicForm c.b (1 ⊗ₜ y) (Z * rB c y') = 0) → Z = 0 := fun Z hZ =>
    eq_zero_of_forall_mul_inv_natCast_mem_lattice fun n _ => Bd.mem_adelicLatticeSubgroup_of_orthogonal c.b fun y => hZ y _
  have e1 : ν * ν' = 1 := by
    have : (ν * ν' - 1) • (1 : Ad c.k ⊗[c.k] c.B) = 0 := z _ fun y y' => by
      rw [smul_mul_assoc, one_mul, Ps_rat, sub_mul, map_sub, one_mul, sub_eq_zero, mul_assoc]
      exact ofAdd.injective (hζ ((h1 _).trans (h2 _)))
    rw [← sub_eq_zero]
    apply Algebra.TensorProduct.includeLeft_injective (S := c.k) (B := c.B) (algebraMap c.k c.B).injective
    simpa [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul'] using this
  set β₁ : c.Bˣ := c.C.b0⁻¹ * β with hβ₁
  have eβ : ∀ y y' : c.B, star y * c.C.b0 * ((β₁ : c.B) * y') = star y * β.1 * y' := fun y y' => by
    simp [hβ₁, mul_assoc]
  have e2 : dg c.C w * w = ν • rB c β₁ := by
    rw [← sub_eq_zero]
    refine z _ fun y y' => ?_
    rw [sub_mul, map_sub, sub_eq_zero, mul_assoc, ← Bd.Ps_adj, smul_mul_assoc, ← map_mul, Ps_rat, eβ]
    refine ofAdd.injective (hζ (Units.ext ?_))
    rw [h1, c.b.χ_rat, h', ← rationalEmbedding_apply, H, fm, mul_assoc (star y)]; rfl
  have e3 : (ν' • rB c (β₁⁻¹ : c.Bˣ) * dg c.C w) * w = 1 := by
    rw [mul_assoc, e2, smul_mul_smul_comm, ← map_mul, Units.inv_mul, map_one, mul_comm, e1, one_smul]
  set w' := ν' • rB c (β₁⁻¹ : c.Bˣ) * dg c.C w
  have e4 : w * w' = 1 := by
    have := OrzechProperty.injective_of_surjective_endomorphism (LinearMap.mulLeft (Ad c.k) w') fun y =>
      ⟨w * y, by simp [← mul_assoc, e3]⟩
    apply this; simp [← mul_assoc, e3]
  refine ⟨⟨w', w, e3, e4⟩, rfl, ⟨⟨ν', n2⟩, ⟨ν, n1⟩, Subtype.ext (by simpa [mul_comm] using e1), Subtype.ext e1⟩, ?_⟩
  change dag c.B (adc c.C.toAdConj) w' * rB c β * w' = ν' ⊗ₜ (c.C.b0 : c.B)
  have hb : rB c β = rB c c.C.b0 * rB c β₁ := by rw [← map_mul]; simp [hβ₁]
  have : rB c β = ν' • (dag c.B (adc c.C.toAdConj) w * rB c c.C.b0 * w) := by
    have hd : dag c.B (adc c.C.toAdConj) w * rB c c.C.b0 = rB c c.C.b0 * dg c.C w := dag_mul_b0_eq_b0_mul_dg c.C w
    rw [hb, hd, mul_assoc, e2, mul_smul_comm, smul_smul, mul_comm ν', e1, one_smul]
  clear_value w'
  have k : dag c.B (adc c.C.toAdConj) w' * (dag c.B (adc c.C.toAdConj) w * rB c c.C.b0 * w) * w' = rB c c.C.b0 := by
    calc _ = dag c.B (adc c.C.toAdConj) (w * w') * rB c c.C.b0 * (w * w') := by rw [adjointInvolution_mul]; simp only [mul_assoc]
      _ = _ := by rw [e4, dagger_one, one_mul, mul_one]
  rw [this, mul_smul_comm, smul_mul_assoc, k, rationalEmbedding_apply]
  simp [TensorProduct.smul_tmul']






























theorem weil_eq {E} (pe : UnitarySimilitudeShimura.HasWeilPairingOfForm c.sg p.X.f p.X.L Γ e p.L E) : ∃ ζ : Multiplicative RatModInt →* ℂˣ, Function.Injective ζ ∧
    ∀ a a' z z', et p a = pt h z → et p a' = pt h z' → ∀ n : ℕ, 0 < n → n • z ∈ Γ → n • z' ∈ Γ →
      (ζ (ofAdd (Bd.TransportedAdelicForm c.b (n • a) a')) : ℂ) = exp (2 * Real.pi * I * (c.sg * (n * E z z') : ℝ)) := by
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
end TwistedShimuraGeometry.Un

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
open AbS
open MulOpposite Complex Matrix
open scoped ComplexOrder
variable {c : TwistedCommonSetting}
abbrev Mx (c : TwistedCommonSetting) : Type := Matrix (Fin c.D.N) (Fin c.D.N) ℂ
abbrev ComplexLieSpace (c : TwistedCommonSetting) : Type := Fin c.D.g → ℂ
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
theorem ex_eps (id : RealTensorIdempotents) (φ : c.k →+* ℂ) (l : ℂ) : Nonempty (Eps φ l) := by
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
theorem skewForm_mul_algebraMap_left (β y y' : c.B) (a : c.k) : fm β (y * algebraMap _ _ a) y' = Algebra.trace ℚ c.k
    (star a * (c.b.ξ * LinearMap.trace c.k c.B (LinearMap.mulLeft c.k (star y * β * y')))) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star (y * algebraMap _ _ a) * β * y')) =
      star a • c.b.ξ • LinearMap.mulLeft c.k (star y * β * y') := LinearMap.ext fun x => by
    simp [← Algebra.commutes, ← Algebra.smul_def, mul_assoc]
  rw [fm, trQ, this]; simp
variable (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace c)) (z₀ : ComplexLieSpace c)
abbrev rk (a : c.k) : Module.End ℂ (ComplexLieSpace c) := ρ (op (algebraMap c.k c.B a))
theorem rk_comm (a : c.k) (y : c.B) (z) : rk ρ a (ρ (op y) z) = ρ (op y) (rk ρ a z) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← op_mul, ← op_mul, Algebra.commutes]
def Eps.op {φ : c.k →+* ℂ} {l : ℂ} (ε : Eps φ l) : Module.End ℂ (ComplexLieSpace c) := ∑ i, (ε.r i : ℂ) • rk ρ (ε.a i)
theorem Eps.comm {φ : c.k →+* ℂ} {l : ℂ} (ε : Eps φ l) (a : c.k) (z) : rk ρ a (ε.op ρ z) = ε.op ρ (rk ρ a z) := by
  simp [Eps.op, rk_comm ρ a]
def GraphRealSpan (ψ : c.B →+* Mx c) : Submodule ℝ (ComplexLieSpace c × Mx c) := Submodule.span ℝ (Set.range fun y => (ρ (op y) z₀, ψ y))
variable {ρ z₀} {φ : c.k →+* ℂ} {ψ : c.B →+* Mx c}
theorem GraphRealSpan.act {x} (h : x ∈ GraphRealSpan ρ z₀ ψ) (b : c.B) : (ρ (op b) x.1, x.2 * ψ b) ∈ GraphRealSpan ρ z₀ ψ := by
  induction h using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y, rfl⟩ := h
    exact Submodule.subset_span ⟨y * b, by simp⟩
  | zero => simp only [Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul]; exact (GraphRealSpan ρ z₀ ψ).zero_mem
  | add x y _ _ h h' => simpa [add_mul] using add_mem h h'
  | smul r x _ h => simpa using Submodule.smul_mem _ r h
theorem GraphRealSpan.cen (A : UnitarySimilitudeShimura.IsArch φ ψ) {z Y} (h : (z, Y) ∈ GraphRealSpan ρ z₀ ψ) (a : c.k) : (rk ρ a z, φ a • Y) ∈ GraphRealSpan ρ z₀ ψ := by
  simpa [arch_smul A] using GraphRealSpan.act h (algebraMap _ _ a)
theorem GraphRealSpan.eps (A : UnitarySimilitudeShimura.IsArch φ ψ) {l} (ε : Eps φ l) {z Y} (h : (z, Y) ∈ GraphRealSpan ρ z₀ ψ) :
    (ε.op ρ z, l • Y) ∈ GraphRealSpan ρ z₀ ψ := by
  have := Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => Submodule.smul_mem _ (ε.r i) (GraphRealSpan.cen A h (ε.a i))
  convert this using 1
  rw [show l • Y = _ from congrArg (· • Y) ε.h1.symm]
  simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Eps.op, Finset.sum_smul, mul_smul]
theorem GraphRealSpan.snd (id : RealTensorIdempotents) (A : UnitarySimilitudeShimura.IsArch φ ψ) (Y : Mx c) : ∃ z, (z, Y) ∈ GraphRealSpan ρ z₀ ψ := by
  have : Y ∈ Submodule.span ℂ (Set.range ψ) := by rw [arch_span A]; trivial
  induction this using Submodule.span_induction with
  | mem x h => obtain ⟨y, rfl⟩ := h; exact ⟨_, Submodule.subset_span ⟨y, rfl⟩⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ h h' => obtain ⟨_, h⟩ := h; obtain ⟨_, h'⟩ := h'; exact ⟨_, add_mem h h'⟩
  | smul l x _ h => obtain ⟨_, h⟩ := h; obtain ⟨ε⟩ := ex_eps id φ l; exact ⟨_, GraphRealSpan.eps A ε h⟩
theorem GraphRealSpan.fst (sp : ∀ S : Submodule ℝ (ComplexLieSpace c), (∀ y, ρ (op y) z₀ ∈ S) → ∀ z, z ∈ S) (z) :
    ∃ Y, (z, Y) ∈ GraphRealSpan ρ z₀ ψ := by
  obtain ⟨x, hx, rfl⟩ := sp ((GraphRealSpan ρ z₀ ψ).map (LinearMap.fst _ _ _))
    (fun y => ⟨_, Submodule.subset_span ⟨y, rfl⟩, rfl⟩) z
  exact ⟨x.2, hx⟩
variable {E : ComplexLieSpace c →ₗ[ℝ] ComplexLieSpace c →ₗ[ℝ] ℝ} {q : ℚ} {β : c.B}
theorem GraphRealSpan.form (tr : LeftMulTraceFormula) (A : UnitarySimilitudeShimura.IsArch φ ψ) (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ))
    {l} (ε : Eps φ l) {x x'} (h : x ∈ GraphRealSpan ρ z₀ ψ) (h' : x' ∈ GraphRealSpan ρ z₀ ψ) :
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
      simp only [e1, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, F, skewForm_mul_algebraMap_left, smul_eq_mul]
      push_cast
      simp only [mul_left_comm _ (q : ℝ), ← Finset.mul_sum, e2]
      simp; left; ring
theorem GraphRealSpan.sgn (id : RealTensorIdempotents) (tr : LeftMulTraceFormula) (A : UnitarySimilitudeShimura.IsArch φ ψ)
    (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ)) (pos : ∀ v, v ≠ 0 → 0 < E (I • v) v) (hβ : β ≠ 0)
    (hq : q ≠ 0) (ε : Eps φ 1) {z Y} (h : (z, Y) ∈ GraphRealSpan ρ z₀ ψ) (hY : Y ≠ 0) {γ : ℂ} (hγ : γ.re = (φ (a0 c)).re)
    (e : rk ρ (a0 c) (ε.op ρ z) = γ • ε.op ρ z) :
    ∃ t : ℝ, 0 < t ∧ γ.im * t = (φ (a0 c)).im * (q * (φ c.b.ξ).im) * (Yᴴ * ψ β * Y).trace.re := by
  have hN : (0 : ℝ) < c.D.N := Nat.cast_pos.2 (NeZero.pos _)
  have hw := GraphRealSpan.eps A ε h
  rw [one_smul] at hw
  have w0 : ε.op ρ z ≠ 0 := fun c0 => by
    rw [c0] at hw
    obtain ⟨z', hz'⟩ := GraphRealSpan.snd (ρ := ρ) (z₀ := z₀) id A (φ c.b.ξ • (ψ β * Y))
    have f := GraphRealSpan.form tr A F ε hz' hw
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
  have f := GraphRealSpan.form tr A F ε (sub_mem (GraphRealSpan.cen A h (a0 c)) (Submodule.smul_mem _ γ.re h)) hw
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
end TwistedShimuraGeometry.Un

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField
open scoped Matrix TensorProduct ComplexConjugate
open Matrix MulOpposite
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
namespace TwistedUniformisationLemmas
open _root_.UnitaryShimuraModels.Un.ArchimedeanEmbeddingAlgebra
section gen
variable {N : ℕ} {k B : Type} [Field k] [DivisionRing B] [Algebra k B] [FiniteDimensional k B]








end gen
end TwistedUniformisationLemmas

theorem rightModuleIsRowVectors_holds : RightModuleIsRowVectors := fun c V _ _ hV ρ hρ => by
  have := c.dat.central
  exact ArchimedeanEmbeddingAlgebra.kap (NeZero.ne _) c.dat.dim c.I.arch.1 (arch_span c.I.arch) hV ρ hρ
theorem leftMulTraceFormula_holds : LeftMulTraceFormula := fun c φ ψ h y => by
  have := c.dat.central
  exact ArchimedeanEmbeddingAlgebra.tr c.dat.dim h.1 (arch_span h) y
theorem realTensorIdempotents_holds : RealTensorIdempotents := fun _ φ l =>
  ArchimedeanEmbeddingAlgebra.idem_gen (fun _ => IsTotallyComplex.isComplex _) φ l
end TwistedShimuraGeometry.Un

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix TensorProduct
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
namespace UniformisationRepresentatives
open _root_.UnitaryShimuraModels.Un.UniformisationLinearAlgebra
export _root_.UnitaryShimuraModels.Un.UniformisationLinearAlgebra (ext_hom span_eq)
open MulOpposite
section
variable {O A R : Type} [Ring O] [Ring A] [Ring R] [Algebra ℂ R]
variable {e : O →+* A} {T : O →+* R}
end
end UniformisationRepresentatives
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.UniformisationRepresentatives
open _root_.UnitaryShimuraModels.Un.UniformisationLinearAlgebra
open MulOpposite
theorem rationalSpanFreeRankOne_holds : RationalSpanFreeRankOne := by
  intro c Γ T hΓ hT
  obtain ⟨ρ, hρ⟩ := ext_hom (e := c.b.eO) (R := Module.End ℂ (Fin c.D.g → ℂ)) c.b.twistedIntegersEquivInjective (fun x => by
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
    refine nz (c.b.eO o) ((map_ne_zero_iff _ c.b.twistedIntegersEquivInjective).2 n) ?_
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
end TwistedShimuraGeometry.Un

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Ui
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Ui
open AbS Un
variable {c : TwistedCommonSetting}
abbrev rq (c : TwistedCommonSetting) (r : ℚ) : c.B := algebraMap c.k c.B (r : c.k)
theorem ratTrace_eq_trace_trace_mul (y : c.B) : trQ c.k y = Algebra.trace ℚ c.k
    ((LinearMap.trace c.k c.B ∘ₗ LinearMap.mul c.k c.B) y) := rfl
theorem ratTrace_sub (y y' : c.B) : trQ c.k (y - y') = trQ c.k y - trQ c.k y' := by simp only [ratTrace_eq_trace_trace_mul, map_sub]
theorem ratTrace_rat_mul (r : ℚ) (y : c.B) : trQ c.k (rq c r * y) = r * trQ c.k y := by
  rw [← Algebra.smul_def, ratTrace_eq_trace_trace_mul, ratTrace_eq_trace_trace_mul, map_smul, smul_eq_mul, ← Rat.smul_def, map_smul, smul_eq_mul]
theorem ratTrace_one_ne : trQ c.k (1 : c.B) ≠ 0 := by
  have : LinearMap.mulLeft c.k (1 : c.B) = LinearMap.id := LinearMap.mulLeft_one _ _
  rw [trQ, this, LinearMap.trace_id, ← map_natCast (algebraMap ℚ c.k), Algebra.trace_algebraMap]
  simp [Module.finrank_pos.ne']
theorem skewForm_rat_mul (r : ℚ) (β y y' : c.B) : fm (rq c r * β) y y' = r * fm β y y' := by
  rw [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, ← ratTrace_rat_mul]; congr 1
  simp only [← Algebra.smul_def, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]
theorem skewForm_star_mul_mul (β g y y' : c.B) : fm (star g * β * g) y y' = fm β (g * y) (g * y') := by
  simp only [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, star_mul, mul_assoc]
theorem eq_of_skewForm_one_eq {β β' : c.B} (h : ∀ y, fm β 1 y = fm β' 1 y) : β = β' := by
  by_contra n
  have n' := sub_ne_zero.2 n
  have x : algebraMap c.k c.B c.b.ξ ≠ 0 := (map_ne_zero _).2 c.b.ξ_ne
  have := h ((β - β')⁻¹ * (algebraMap c.k c.B c.b.ξ)⁻¹)
  rw [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, ← sub_eq_zero, ← ratTrace_sub, ← mul_sub, ← sub_mul, star_one, one_mul, one_mul, mul_inv_cancel_left₀ n',
    mul_inv_cancel₀ x] at this
  exact ratTrace_one_ne this
theorem skewForm_mul_generator_left (β y y' : c.B) : fm β (y * algebraMap c.k c.B (a0 c)) y' =
    c.D.t₀ * fm β y y' - fm β y (y' * algebraMap c.k c.B (a0 c)) := by
  have := skewForm_rat_mul (c.D.t₀ : ℚ) β y y'
  rw [← this, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.fm, ← ratTrace_sub, star_mul, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.star_alg, HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.star_a0]; congr 1
  simp only [← Algebra.commutes (a0 c), rq, Rat.cast_intCast, ← Algebra.smul_def, smul_mul_assoc, mul_smul_comm,
    smul_smul, ← sub_smul]
  congr 1; ring
theorem re_a : 2 * (f0 c (a0 c)).re = c.D.t₀ := by
  have := arch_star c.I.arch (a0 c)
  rw [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.star_a0, map_sub, map_intCast] at this
  have := congrArg Complex.re this
  simp only [Complex.sub_re, Complex.intCast_re, Complex.conj_re] at this
  linarith
theorem normSq_generator : Complex.normSq (f0 c (a0 c)) = c.D.m₀ := by
  have := congrArg (f0 c) (generator_mul_star_generator c)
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
variable {p p' : c.ComplexTowerPoint} {τ τ' : c.Tri} (u : UniformisationData p τ) (u' : UniformisationData p' τ')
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
  rw [re_a, normSq_generator]
  refine u.ext (f := (u.A * u.A).restrictScalars ℝ)
    (f' := (c.D.t₀ : ℝ) • u.A.restrictScalars ℝ - (c.D.m₀ : ℝ) • LinearMap.id) (fun y => ?_) z
  change u.A (u.A _) = (c.D.t₀ : ℝ) • u.A _ - (c.D.m₀ : ℝ) • u.j y
  rw [u.A_j, u.A_j, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_sub]
  congr 1
  have := generator_mul_star_generator c
  rw [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.star_a0] at this
  have e : a0 c * a0 c = c.D.t₀ * a0 c - c.D.m₀ := by linear_combination -this
  rw [mul_assoc, ← map_mul, e, map_sub, map_mul, map_intCast, map_intCast, mul_sub, zsmul_eq_mul, zsmul_eq_mul,
    ← mul_assoc, ← Int.cast_comm, ← Int.cast_comm, mul_assoc]
theorem adj (z w) : u.E (u.A z) w = 2 * (f0 c (a0 c)).re * u.E z w - u.E z (u.A w) := by
  rw [re_a]
  refine ext₂ u (F := u.E ∘ₗ u.A.restrictScalars ℝ)
    (F' := (c.D.t₀ : ℝ) • u.E - u.E.compl₂ (u.A.restrictScalars ℝ)) (fun y y' => ?_) z w
  change u.E (u.A _) _ = (c.D.t₀ : ℝ) * u.E _ _ - u.E _ (u.A _)
  rw [u.A_j, u.A_j, u.form, u.form, u.form, skewForm_mul_generator_left]
  push_cast; ring
theorem one_ne : (1 : Fin c.D.g → ℂ) ≠ 0 := fun h => one_ne_zero (congrFun h ⟨0, c.D.g_pos⟩)
theorem q_ne : u.q ≠ 0 := fun h => one_ne (nondeg u.rf fun w =>
  ext₂ u (F := u.E) (F' := 0) (fun y y' => by rw [u.form, h]; simp) w 1)
end TwistedShimuraGeometry.Ui

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Ui
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Ui
export _root_.UnitaryShimuraModels.Ui (ind_comp)
open AbS Un
variable {c : TwistedCommonSetting} {p p' : c.ComplexTowerPoint} {τ τ' : c.Tri}
theorem xinv {γ : c.Bˣ} {δ : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B} (h : UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x = τ'.x * δ) :
    (τ.x⁻¹).val * rB c (γ⁻¹ : c.Bˣ) = (δ⁻¹).val * (τ'.x⁻¹).val := by
  have := congrArg (fun x : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B => (x⁻¹).val) h
  simp only [mul_inv_rev, Units.val_mul, ← map_inv] at this
  exact this
theorem skewForm_inv_mul_inv_mul_of_eq {γ : c.Bˣ} {r : ℚ} (h : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ)) (y y' : c.B) :
    fm (τ.β : c.B) ((γ⁻¹ : c.Bˣ) * y) ((γ⁻¹ : c.Bˣ) * y') = r * fm (τ'.β : c.B) y y' := by
  rw [h, skewForm_rat_mul, skewForm_star_mul_mul, Units.mul_inv_cancel_left, Units.mul_inv_cancel_left]
theorem row_inv {γ : c.Bˣ} {r : ℚ} {l : ℂ} (h : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ))
    (hl : c.I.ψ γ *ᵥ τ.v = l • τ'.v) (y : c.B) :
    row τ ᵥ* c.I.ψ ((γ⁻¹ : c.Bˣ) * y) = (r * conj l) • (row τ' ᵥ* c.I.ψ y) := by
  rw [row_hom h hl, Matrix.smul_vecMul, Matrix.vecMul_vecMul, ← map_mul, Units.mul_inv_cancel_left]
theorem cl2 (u : UniformisationData p τ) {γ lam} (h : τ.Hom τ' γ lam 1) : Nonempty (UniformisationData p τ') := by
  obtain ⟨⟨r, -, hr⟩, hl, hx⟩ := h
  refine ⟨⟨u.Γ, u.e, u.h, u.A, u.ind, u.j.comp (AddMonoidHom.mulLeft (γ⁻¹ : c.Bˣ)), u.E, u.q * r,
    (r * conj lam : ℂ) • u.κ, fun z hz => ?_, fun y => ?_, u.rf, u.pe, fun y y' => ?_, fun a b e => ?_, fun y => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := u.surj z hz
    exact ⟨γ * y, by simp⟩
  · change _ = pt u.h (u.j (_ * y))
    rw [← u.eta, map_mul (rB c), ← mul_assoc, xinv hx]; simp
  · change u.E (u.j (_ * y)) (u.j (_ * y')) = _
    rw [u.form, skewForm_inv_mul_inv_mul_of_eq hr, mul_assoc]
  · exact u.inj (smul_right_injective _ (coef_ne hr hl) e)
  · change u.A (u.j (_ * y)) - _ • u.j (_ * y) = _
    rw [kap, row_inv hr hl, map_smul, row, Matrix.vecMul_vecMul]; rfl
theorem et_rel {φ : Hom p'.X p.X} {δ : c.D.G} {m : ℕ}
    (h : ∀ y, Hom.app φ _ (p'.μ.η (δ • y)) = p.μ.η (m • y)) (y) :
    Hom.app φ _ (et p' y) = et p ((m • (((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹).val) * y) := by
  have := h (c.b.eV.symm ((((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B)⁻¹).val * y))
  rw [← HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.et_eV, ← HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.et_eV, c.b.groupEquiv_smul, map_nsmul c.b.eV, c.b.eV.apply_symm_apply, Units.mul_inv_cancel_left] at this
  rw [this, smul_mul_assoc]
theorem cl4 (un0 : DifferentialInducesHom) (u : UniformisationData p τ) {γ lam} {δ : c.D.G} {m : ℕ} {φ : Hom p.X p.X} {μ : ℂ}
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
    exact rationalEmbedding_injective₂ ((Units.mul_right_inj _).1 hg)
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
theorem cl3 (un0 : DifferentialInducesHom) (u : UniformisationData p τ) (h : Rel 1 p p') : Nonempty (UniformisationData p' τ) := by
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
  have jj : ∀ y, T (u.j (y * (m : c.B)⁻¹)) = (m : ℂ)⁻¹ • T (u.j y) := fun y => by rw [HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.addHom_mul_inv_natCast _ hm, map_smul]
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
end TwistedShimuraGeometry.Ui

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Ui
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Ui
export _root_.UnitaryShimuraModels.Ui (cplx ind_comp prop_of)
open AbS Un
variable {c : TwistedCommonSetting} {p p' : c.ComplexTowerPoint} {τ τ' : c.Tri}
theorem fwd (un0 : DifferentialInducesHom) (u : UniformisationData p τ) (u' : UniformisationData p' τ') {δ : c.D.G} (h : Rel δ p' p) :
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
  have hβ : (τ.β : c.B) = rq c r * (star (γ : c.B) * τ'.β * γ) := eq_of_skewForm_one_eq fun y => by
    have a := hE (u'.j (γ * 1)) (u'.j (γ * y))
    rw [hj', hj', map_nsmul, map_nsmul, LinearMap.smul_apply, u.form, u'.form, nsmul_eq_mul, nsmul_eq_mul] at a
    have a' : (n' : ℚ) * (m * (m * (u.q * fm (τ.β : c.B) 1 y))) = n * (u'.q * fm (τ'.β : c.B) (γ * 1) (γ * y)) := by
      exact_mod_cast a
    rw [skewForm_rat_mul, skewForm_star_mul_mul, hr]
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
theorem approx (u : UniformisationData p τ) {n : ℕ} (hn : 0 < n) (w : Ad c.k ⊗[c.k] c.B) :
    ∃ y, ∃ l ∈ Bd.AdelicLatticeSubgroup c.b, w = (τ.x⁻¹).val * rB c y + n • l := by
  have nB : (n : c.B) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  obtain ⟨z, hz⟩ := pt_surj u.h (et p (w * rB c (n : c.B)⁻¹))
  obtain ⟨a, ha, h⟩ := torsion_exists_nsmul_mem_adelicLattice (w * rB c (n : c.B)⁻¹)
  obtain ⟨y, rfl⟩ := u.sat (z := z) ha (by rw [← pt_zero u.h, map_nsmul, hz, ← map_nsmul, Un.et_zero]; exact h)
  refine ⟨n • y, w * rB c (n : c.B)⁻¹ - (τ.x⁻¹).val * rB c y, by rw [← Un.et_zero p, map_sub, u.eta, hz, sub_self], ?_⟩
  rw [smul_sub, map_nsmul, mul_smul_comm, add_sub_cancel, ← mul_smul_comm, ← map_nsmul, nsmul_eq_mul,
    mul_inv_cancel₀ nB, map_one, mul_one]
theorem bwd (u : UniformisationData p τ) (u' : UniformisationData p' τ') {δ : c.D.G} {γ lam} (h : τ.Hom τ' γ lam (c.b.eG δ).1) : Rel δ p' p := by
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
      rw [hT, hT, u.form, u'.form, skewForm_inv_mul_inv_mul_of_eq hr, ← Rat.cast_mul, hρ]; congr 1; field_simp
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
      mul_assoc, ← c.b.eV.apply_symm_apply (_ * rB c y), ← eδ, ← map_nsmul, Un.Bd.mem_adelicLatticeSubgroup_iff]
    exact hΛ _ hz
  have hφ : ∀ y, Hom.app φ _ (p'.μ.η (δ • y)) = p.μ.η (m • y) := fun w => by
    obtain ⟨y, l, hl, e⟩ := approx u hn (c.b.eV w)
    obtain ⟨l, rfl⟩ := c.b.eV.surjective l
    rw [Un.Bd.mem_adelicLatticeSubgroup_iff] at hl
    have e1 : et p' (((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * (n • c.b.eV l)) = 0 := by
      rw [mul_smul_comm, ← c.b.groupEquiv_smul, ← map_nsmul, Un.et_zero, Un.Bd.mem_adelicLatticeSubgroup_iff]; exact hΛ' l hl
    have e2 : et p (n • c.b.eV l) = 0 := by rw [map_nsmul, (Un.et_zero p).2 ((Un.Bd.mem_adelicLatticeSubgroup_iff _ _).2 hl), smul_zero]
    have e3 : ((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B).val * ((τ.x⁻¹).val * rB c y) = (τ'.x⁻¹).val * rB c (γ * y) := by
      rw [← Units.mul_inv_cancel_left ((c.b.eG δ).1 : UnitaryTraceComparison.FiniteAdelicUnits c.k c.B) (_ * rB c (γ * y)), ← mul_assoc _ (τ'.x⁻¹).val,
        ← xinv hx, mul_assoc, ← map_mul, Units.inv_mul_cancel_left]
    rw [map_nsmul, ← Un.et_eV, ← Un.et_eV, c.b.groupEquiv_smul, e, mul_add, map_add, map_add (et p), e1, e2, _root_.add_zero, _root_.add_zero, e3,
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
end TwistedShimuraGeometry.Ui
theorem TwistedShimuraGeometry.uniformisationRelIffHom_of (un0 : UnitaryShimuraModels.DifferentialInducesHom) : TwistedShimuraGeometry.UniformisationRelIffHom := fun c => by
  refine ⟨fun p p' τ τ' δ h h' => ?_, fun p τ τ' γ lam h H => ?_, fun p p' τ h H => ?_,
    fun p τ γ lam δ m φ μ h H hφ hμ => ?_⟩ <;> obtain ⟨u⟩ := (TwistedShimuraGeometry.Un.twistedUniformisation_iff_nonempty un0 _ _).1 h
  · obtain ⟨u'⟩ := (TwistedShimuraGeometry.Un.twistedUniformisation_iff_nonempty un0 _ _).1 h'
    exact ⟨TwistedShimuraGeometry.Ui.fwd un0 u u', fun ⟨_, _, H⟩ => TwistedShimuraGeometry.Ui.bwd u u' H⟩
  · exact (TwistedShimuraGeometry.Un.twistedUniformisation_iff_nonempty un0 _ _).2 (TwistedShimuraGeometry.Ui.cl2 u H)
  · exact (TwistedShimuraGeometry.Un.twistedUniformisation_iff_nonempty un0 _ _).2 (TwistedShimuraGeometry.Ui.cl3 un0 u H)
  · exact TwistedShimuraGeometry.Ui.cl4 un0 u H hφ hμ

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (real_zero skew)
namespace UniformisationRepresentatives
open _root_.UnitaryShimuraModels.Un.UniformisationLinearAlgebra
open Ui
variable {c : TwistedCommonSetting}
variable (c) in
theorem fd : FiniteDimensional ℚ c.B := Module.Finite.trans c.k c.B
def tA : c.B →+ ℚ := AddMonoidHom.mk' (trQ c.k) fun a b => by simp only [_root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.Ui.ratTrace_eq_trace_trace_mul, map_add]
theorem ratTrace_mul_comm (x y : c.B) : trQ c.k (x * y) = trQ c.k (y * x) := by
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
    exact ratTrace_one_ne e
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := c.B)).symm).1 inj
  obtain ⟨γ, hγ⟩ := sur G.toRatLinearMap
  exact ⟨γ, fun x => (LinearMap.congr_fun hγ x).symm⟩
theorem Ps_one (y y' : c.B) : Bd.TransportedAdelicForm c.b (1 ⊗ₜ y) (1 ⊗ₜ y') =
    ((trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * c.C.b0 * y')) : ℚ) : RatModInt) := by
  have : LinearMap.mulLeft c.k (algebraMap c.k c.B c.b.ξ * (star y * c.C.b0 * y')) =
      c.b.ξ • LinearMap.mulLeft c.k (star y * c.C.b0 * y') :=
    LinearMap.ext fun x => by simp [Algebra.smul_def]
  rw [Bd.Ps_eq, dagger_tmul₂, map_one, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    mul_one, Bd.adelicTrace_one_tmul, ← map_mul, c.b.χ_rat, trQ, this, map_smul, smul_eq_mul]
def SymmetrisedTrace (c : TwistedCommonSetting) : c.B →+ ℚ := AddMonoidHom.mk'
  (fun z => trQ c.k (algebraMap c.k c.B c.b.ξ * z) + trQ c.k (algebraMap c.k c.B c.b.ξ * star z)) fun a b => by
    have e := fun x y : c.B => map_add (tA (c := c)) x y
    change ∀ x y : c.B, trQ c.k (x + y) = trQ c.k x + trQ c.k y at e
    simp only [star_add, mul_add, e]; ring
theorem exists_int_eq_symmetrisedTrace (z : c.B) : ∃ m : ℤ, SymmetrisedTrace c z = m := by
  have e : Bd.TransportedAdelicForm c.b (1 ⊗ₜ 1) (1 ⊗ₜ (((c.C.b0⁻¹ : c.Bˣ) : c.B) * z)) =
      -Bd.TransportedAdelicForm c.b (1 ⊗ₜ (((c.C.b0⁻¹ : c.Bˣ) : c.B) * z)) (1 ⊗ₜ 1) := c.D.ψ_skew _ _
  rw [Ps_one, Ps_one, star_one, one_mul, mul_one, star_mul, herm_inv, Units.mul_inv_cancel_left,
    Units.inv_mul_cancel_right, eq_neg_iff_add_eq_zero, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff] at e
  obtain ⟨m, hm⟩ := e
  exact ⟨m, by simpa [SymmetrisedTrace] using hm.symm⟩
theorem tr_skew (z : c.B) : trQ c.k (algebraMap c.k c.B c.b.ξ * star z) = -trQ c.k (algebraMap c.k c.B c.b.ξ * z) := by
  have : ((SymmetrisedTrace c z : ℚ) : ℝ) = 0 := real_zero fun n hn => by
    have hn' : (n : c.B) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    obtain ⟨m, hm⟩ := exists_int_eq_symmetrisedTrace ((n : c.B)⁻¹ * z)
    have e : n • ((n : c.B)⁻¹ * z) = z := by rw [nsmul_eq_mul, mul_inv_cancel_left₀ hn']
    refine ⟨m, ?_⟩
    rw [← e, map_nsmul, hm]; simp
  have h0 : SymmetrisedTrace c z = 0 := by exact_mod_cast this
  have h1 : trQ c.k (algebraMap c.k c.B c.b.ξ * z) + trQ c.k (algebraMap c.k c.B c.b.ξ * star z) = 0 := h0
  linarith
end UniformisationRepresentatives
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.Un.UniformisationRepresentatives
open _root_.UnitaryShimuraModels.Un.UniformisationLinearAlgebra hiding Ps_one SymmetrisedTwistedTrace exists_int_symmetrisedTwistedTrace ex_rep fd tA ratTrace_mul_comm₂ tr_skew
open Ui
theorem invariantSkewFormsClassified_holds : InvariantSkewFormsClassified := by
  intro c F h1 h2
  obtain ⟨γ, hγ⟩ := ex_rep (F 1)
  have hx : algebraMap c.k c.B c.b.ξ ≠ 0 := (map_ne_zero _).2 c.b.ξ_ne
  have cx : ∀ w : c.B, algebraMap c.k c.B c.b.ξ * w = w * algebraMap c.k c.B c.b.ξ := Algebra.commutes _
  have hF : ∀ y y', F y y' = fm ((algebraMap c.k c.B c.b.ξ)⁻¹ * γ) y y' := fun y y' => by
    have e : F y y' = F 1 (y' * star y) := by simpa using h1 1 y' y
    rw [e, hγ, fm, ← mul_assoc, ratTrace_mul_comm]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc _ (star y), cx (star y), mul_assoc, mul_inv_cancel_left₀ hx]
  refine ⟨_, eq_of_skewForm_one_eq fun y => ?_, hF⟩
  have e := h2 1 y
  rw [hF, hF] at e
  have s := tr_skew (star ((algebraMap c.k c.B c.b.ξ)⁻¹ * γ) * y)
  rw [star_mul, star_star] at s
  rw [e]
  simp only [fm, star_one, one_mul, mul_one]
  rw [s, neg_neg]
end TwistedShimuraGeometry.Un

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (line_of tr_cols tr_rep)
open AbS
open MulOpposite Complex Matrix
open scoped ComplexOrder
variable {c : TwistedCommonSetting} {ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace c)} {z₀ : ComplexLieSpace c} {E : ComplexLieSpace c →ₗ[ℝ] ComplexLieSpace c →ₗ[ℝ] ℝ} {q : ℚ} {β : c.B}
theorem herm {φ ψ} (A : UnitarySimilitudeShimura.IsArch (k := c.k) (N := c.D.N) φ ψ) (hs : star β = β) : (ψ β).IsHermitian := by
  rw [IsHermitian, ← A.2, hs]
theorem signs (F : ∀ y y', E (ρ (op y) z₀) (ρ (op y') z₀) = (q * fm β y y' : ℚ))
    (pos : ∀ v, v ≠ 0 → 0 < E (I • v) v) (hβ : β ≠ 0) (hs : star β = β) (hq : 0 < q * (f0 c c.b.ξ).im)
    (sp : ∀ S : Submodule ℝ (ComplexLieSpace c), (∀ y, ρ (op y) z₀ ∈ S) → ∀ z, z ∈ S)
    (κ : (Fin c.D.N → ℂ) →ₗ[ℂ] ComplexLieSpace c) (inj : Function.Injective κ) (cen : ∀ a r, rk ρ a (κ r) = f0 c a • κ r)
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
  have K : ∀ x ∈ GraphRealSpan ρ z₀ c.I.ψ, rk ρ (a0 c) x.1 - conj (f0 c (a0 c)) • x.1 = κ (star v ᵥ* (c.I.ψ β * x.2)) := by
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
  obtain ⟨ε⟩ := ex_eps realTensorIdempotents_holds (f0 c) 1
  have perp : ∀ y : Fin c.D.N → ℂ, y ≠ 0 → star v ⬝ᵥ (c.I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (c.I.ψ β *ᵥ y)).re < 0 := by
    intro y hy h
    obtain ⟨z, hz⟩ := GraphRealSpan.snd (ρ := ρ) (z₀ := z₀) realTensorIdempotents_holds A (of fun i _ => y i)
    have k := K _ (GraphRealSpan.eps A ε hz)
    have : star v ᵥ* (c.I.ψ β * (1 : ℂ) • of fun i (_ : Fin c.D.N) => y i) = 0 := by
      rw [one_smul]; exact funext fun j => h
    rw [this, map_zero, sub_eq_zero] at k
    obtain ⟨t, ht, e⟩ := GraphRealSpan.sgn realTensorIdempotents_holds leftMulTraceFormula_holds A F pos hβ q0 ε hz (rep0 y hy) (conj_re _) k
    rw [tr_rep, conj_im, neg_mul, mul_assoc, ← mul_neg, mul_right_inj' im] at e
    by_contra c0
    have := mul_nonneg hq.le (mul_nonneg hN.le (not_lt.1 c0))
    linarith
  refine ⟨?_, perp, fun φ ψ Aφ ne => PosDef.of_dotProduct_mulVec_pos (herm Aφ hs) fun y hy => ?_⟩
  · obtain ⟨Y, hY⟩ := GraphRealSpan.fst (ψ := c.I.ψ) sp (κ 1)
    have k := K _ hY
    have n0 : star v ᵥ* (c.I.ψ β * Y) ≠ 0 := fun h => by
      rw [h, map_zero, cen, ← sub_smul, smul_eq_zero, sub_eq_zero, map_eq_zero_iff _ inj] at k
      exact k.elim (fun h => im (conj_eq_iff_im.1 h.symm)) one_ne_zero
    obtain ⟨t, ht, e⟩ := GraphRealSpan.sgn realTensorIdempotents_holds leftMulTraceFormula_holds A F pos hβ q0 ε hY (fun h => n0 (by simp [h])) rfl
      (by rw [ek, ε.h1, one_smul, cen])
    rw [mul_assoc, mul_right_inj' im, tr_cols, re_sum] at e
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) (s := Finset.univ)
      (g := fun j => (star (Yᵀ j) ⬝ᵥ c.I.ψ β *ᵥ Yᵀ j).re)
      (by rw [Finset.sum_const_zero]; exact (mul_pos_iff_of_pos_left hq).1 (ht.trans_eq e))
    exact line_of (herm A hs) (fun h => n0 (by simp [h])) perp hj
  · obtain ⟨ε⟩ := ex_eps realTensorIdempotents_holds φ 1
    obtain ⟨z, hz⟩ := GraphRealSpan.snd (ρ := ρ) (z₀ := z₀) realTensorIdempotents_holds Aφ (of fun i _ => y i)
    obtain ⟨Y, hY⟩ := GraphRealSpan.fst (ψ := c.I.ψ) sp z
    have k := congrArg (ε.op ρ) (K _ hY)
    rw [ek, ε.h0 _ ne.symm, zero_smul, map_sub, map_smul, ← ε.comm, sub_eq_zero] at k
    have re : ∀ φ : c.k →+* ℂ, 2 * (φ (a0 c)).re = c.D.t₀ := fun φ => by
      have := congrArg Complex.re (emb_star φ (a0 c))
      rw [star_a0] at this; simp at this; linarith
    have nm : ∀ φ : c.k →+* ℂ, normSq (φ (a0 c)) = c.D.m₀ := fun φ => by
      have := congrArg φ (generator_mul_star_generator c)
      rw [map_mul, emb_star, mul_conj, map_intCast] at this; exact_mod_cast this
    have r1 : (f0 c (a0 c)).re = (φ (a0 c)).re := by linarith [re φ, re (f0 c)]
    obtain ⟨t, ht, e⟩ := GraphRealSpan.sgn realTensorIdempotents_holds leftMulTraceFormula_holds Aφ F pos hβ q0 ε hz (rep0 y hy) ((conj_re _).trans r1) k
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
end TwistedShimuraGeometry.Un

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
noncomputable section
namespace TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Un
export _root_.UnitaryShimuraModels.Un (Ind ex_unif exp_eq ind_of lat_ext₂ lat_span pt pt_zero real_zero skew)
open AbS
open MulOpposite Complex Matrix Multiplicative
variable {c : TwistedCommonSetting}
theorem exists_nsmul_eq_of_pos {n : ℕ} (hn : 0 < n) (y : c.B) : ∃ y₁, n • y₁ = y :=
  ⟨(n : c.B)⁻¹ * y, by rw [nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]⟩
theorem Ps_O (o : c.D.O) (x x') : Bd.TransportedAdelicForm c.b (x * rB c (c.b.eO o).unop) x' =
    Bd.TransportedAdelicForm c.b x (x' * rB c (star (c.b.eO o).unop)) := by
  obtain ⟨y, rfl⟩ := c.b.eV.surjective x
  obtain ⟨y', rfl⟩ := c.b.eV.surjective x'
  rw [← c.b.orderEquiv_star, rationalEmbedding_apply, rationalEmbedding_apply, ← c.b.eV_lin, ← c.b.eV_lin]
  simp [Bd.Ps_def, c.D.ψ_adj]
theorem skewForm_neg (β y y' : c.B) : fm (-β) y y' = -fm β y y' := by
  have : ∀ a : c.B, LinearMap.mulLeft c.k (-a) = -LinearMap.mulLeft c.k a := fun a => LinearMap.ext fun x => by simp
  simp [fm, trQ, this]
theorem ex_beta {Γ : Submodule ℤ (ComplexLieSpace c)} (hΓ : UnitarySimilitudeShimura.IsLat Γ) {E} (rf : UnitarySimilitudeShimura.RForm Γ E) (j : c.B →+ ComplexLieSpace c)
    (tor : ∀ y, ∃ n : ℕ, 0 < n ∧ n • j y ∈ Γ) (sj : ∀ z ∈ Γ, ∃ y, j y = z) (w : Ad c.k ⊗[c.k] c.B)
    (ζ : Multiplicative RatModInt →* ℂˣ) (H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm c.b (w * rB c y) (w * rB c y'))) : ℂ) =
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
    obtain ⟨y, rfl⟩ := exists_nsmul_eq_of_pos hn y
    have := (H (y * (c.b.eO o).unop) y').symm
    rw [map_mul (rB c), ← mul_assoc, Ps_O, mul_assoc w, ← map_mul (rB c), H] at this
    obtain ⟨m, hm⟩ := exp_eq this
    simp only [smul_mul_assoc, map_nsmul, LinearMap.smul_apply]
    rw [nsmul_eq_mul, nsmul_eq_mul]
    rcases c.hsg with s | s <;> rw [s] at hm
    · exact ⟨m, by rw [← hm]; ring⟩
    · exact ⟨-m, by push_cast; rw [← hm]; ring⟩
  obtain ⟨β, h1, h2⟩ := invariantSkewFormsClassified_holds c F (fun y y' b => Rat.cast_injective (α := ℝ) (by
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
      fun y y' => by rw [← hF, h2, skewForm_neg]; simp⟩
  · exact ⟨1, β, .inl rfl, b0, h1, by simpa using s, fun y y' => by rw [← hF, h2]; simp⟩
theorem cen_O (x : c.k) : ∃ (n : ℕ) (z : c.D.Z), 0 < n ∧ (c.D.τ z : c.k) = n • x := by
  obtain ⟨n, o, hn, ho⟩ := c.b.orderEmbedding_span (algebraMap c.k c.B x)
  rw [← map_nsmul] at ho
  refine ⟨n, ⟨o, Subring.mem_center_iff.2 fun b => c.b.twistedIntegersEquivInjective (unop_injective ?_)⟩, hn, (algebraMap c.k c.B).injective ?_⟩
  · rw [map_mul, map_mul, unop_mul, unop_mul, ← ho, Algebra.commutes]
  · exact (c.b.orderEmbedding_center _).symm.trans ho.symm
theorem quad (ρ : c.Bᵐᵒᵖ →+* Module.End ℂ (ComplexLieSpace c)) (z) : rk ρ (a0 c) (rk ρ (a0 c) z - conj (f0 c (a0 c)) • z) =
    f0 c (a0 c) • (rk ρ (a0 c) z - conj (f0 c (a0 c)) • z) := by
  let g : c.k →+* Module.End ℂ (ComplexLieSpace c) := ρ.comp ((algebraMap c.k c.B).toOpposite fun x y => (Commute.all x y).map _)
  have e : a0 c * a0 c = c.D.t₀ * a0 c - c.D.m₀ := by rw [← generator_mul_star_generator, star_a0]; ring
  have e1 := LinearMap.congr_fun (congrArg g e) z
  rw [map_mul, map_sub, map_mul, map_intCast, map_intCast] at e1
  have e2 : rk ρ (a0 c) (rk ρ (a0 c) z) = (c.D.t₀ : ℂ) • rk ρ (a0 c) z - (c.D.m₀ : ℂ) • z := by
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]; exact e1
  have t : (c.D.t₀ : ℂ) = f0 c (a0 c) + conj (f0 c (a0 c)) := by rw [← emb_star, star_a0]; simp
  have m : (c.D.m₀ : ℂ) = f0 c (a0 c) * conj (f0 c (a0 c)) := by rw [← emb_star, ← map_mul, generator_mul_star_generator, map_intCast]
  rw [map_sub, e2, map_smul, t, m]; module
end TwistedShimuraGeometry.Un
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS Entry RatModInt DifferentialInducesHom trQ)
open _root_.HilbertGaloisRepresentation.TwistedShimuraGeometry.Un
open _root_.UnitaryShimuraModels.Un hiding Eps InvariantSkewFormRepresentation invariantSkewFormRepresentation_holds RealGraphSpan ComplexLieSpace₂ RealTensorIdempotents₂ realTensorIdempotents_holds₂ RowVectorModuleUniqueness rowVectorModuleUniqueness_holds torsion_exists_nsmul_mem_adelicLattice₂ Mx Ps_O Ps_rat LatticeSpanFreeRankOne latticeSpanFreeRankOne_holds LeftMulTraceFormula₂ leftMulTraceFormula_holds₂ UniformisationData₂ a'_eq a0 a0_ne generator_mul_star ad_inj arch_im arch_smul arch_span arch_star cen_O exists_nsmul_eq_of_pos₂ eO_generator_unop emb_im emb_star et et_eV et_lin et_zero ex_beta ex_eps ex_form ex_nu ex_w f0 fm traceForm_mul_central traceForm_neg herm instCharZeroB eq_zero_of_forall_mul_inv_mem_lattice quad rB diagonalEmbedding_apply diagonalEmbedding_injective nsmul_mul_diagonalEmbedding_inv addHom_mul_inv_natCast rk rk_comm s_a' signs sim_of star_a0 star_alg complexUniformisation_iff_nonempty weil_eq xi_im xi_re
open AbS MulOpposite Complex Matrix Multiplicative
set_option maxHeartbeats 1000000 in
theorem uniformisationExists_of (un0 : DifferentialInducesHom) (ent : Entry) : UniformisationExists := by
  intro c p
  obtain ⟨Γ, e, h⟩ := ex_unif p.X
  obtain ⟨d, Dv, hD, hc, hr⟩ := p.kott
  obtain ⟨ℓ, l⟩ := un0.1 _ p.X d Γ e h
  let T : c.D.O →+* Module.End ℂ (ComplexLieSpace c) := ℓ.conjRingEquiv.toRingHom.comp Dv
  have hT : ∀ o z, T o (ℓ z) = ℓ (Dv o z) := fun o z => by simp [T]
  have ind : ∀ o, Ind h h (T o) (End.h (p.i o)) := fun o z => ind_of h h un0 l l (hD o) z
  obtain ⟨ρ, z₀, h1, h2, h3⟩ := rationalSpanFreeRankOne_holds c Γ T h.lat fun o z hz => (ind o).mem hz
  let j : c.B →+ ComplexLieSpace c := AddMonoidHom.mk' (fun y => ρ (op y) z₀) fun a b => by simp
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
  have H : ∀ y y', (ζ (ofAdd (Bd.TransportedAdelicForm c.b (w * rB c y) (w * rB c y'))) : ℂ) =
      exp (2 * Real.pi * I * (c.sg * E (j y) (j y') : ℝ)) := fun y y' => by
    obtain ⟨n, hn, k⟩ := tor y
    obtain ⟨n', hn', k'⟩ := tor y'
    have hm := Nat.mul_pos hn hn'
    replace k : (n * n') • j y ∈ Γ := by rw [mul_comm, mul_smul]; exact nsmul_mem k _
    replace k' : (n * n') • j y' ∈ Γ := by rw [mul_smul]; exact nsmul_mem k' _
    generalize n * n' = m at *
    obtain ⟨y, rfl⟩ := exists_nsmul_eq_of_pos hm y
    obtain ⟨y', rfl⟩ := exists_nsmul_eq_of_pos hm y'
    rw [map_nsmul, ← mul_smul] at k k'
    have := hz _ _ _ _ (hw y) (hw y') _ (Nat.mul_pos hm hm) k k'
    simp only [map_nsmul, mul_smul_comm, AddMonoidHom.nsmul_apply, LinearMap.smul_apply, mul_smul] at this ⊢
    rw [this]; congr 1; simp only [nsmul_eq_mul]; push_cast; ring
  obtain ⟨q, β, hq, b0, bs, qp, F⟩ := ex_beta h.lat rf j tor h3 w ζ H
  obtain ⟨x, hx, sim⟩ := sim_of w (Units.mk0 β b0) ζ hζ (s := c.sg * q)
    (by rcases c.hsg with s | s <;> rcases hq with s' | s' <;> simp [s, s'])
    fun y y' => by rw [H, F]; simp [mul_assoc]
  have Ta : T c.D.a = rk ρ (a0 c) := by rw [← h1, rk, ← unop_order_generator_eq_algebraMap, op_unop]
  let V := LinearMap.ker (rk ρ (a0 c) - f0 c (a0 c) • (1 : Module.End ℂ (ComplexLieSpace c)))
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
  obtain ⟨κ₀, hκ⟩ := rightModuleIsRowVectors_holds c V rV ρV fun a v => Subtype.ext (cen a v.1 v.2)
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
  exact ⟨⟨Units.mk0 β b0, _, x, bs, s1, s2, s3, sim⟩, (twistedUniformisation_iff_nonempty un0 p _).2 ⟨⟨Γ, e, h, _, ind _, j, E, q, κ, h3,
    fun y => by rw [hx]; exact hw y, rf, pe, F, inj, fun y => by rw [Ta]; exact kap y⟩⟩⟩
end TwistedShimuraGeometry

end
end
end HilbertGaloisRepresentation
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS RatModInt trQ)
open AbS
def ComplexUniformization.TripleIntegralLattice (c : TwistedCommonSetting) (τ : c.Tri) : Submodule ℤ c.B where
  carrier := {y | c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) ∈ c.D.Λ}
  zero_mem' := by simp [TensorProduct.tmul_zero]
  add_mem' := fun {a b} ha hb => by
    have := c.D.Λ.add_mem ha hb
    simpa [TensorProduct.tmul_add, mul_add] using this
  smul_mem' := fun n y hy => by
    have h : ∀ y : c.D.V, y ∈ c.D.Λ → n • y ∈ c.D.Λ := fun y hy => by
      induction n using Int.induction_on with
      | zero => simpa using c.D.Λ.zero_mem
      | succ i ih => rw [add_smul, one_smul]; exact c.D.Λ.add_mem ih hy
      | pred i ih => rw [sub_smul, one_smul]; exact c.D.Λ.sub_mem ih hy
    have e : (τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y)) = n • ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) := by
      rw [TensorProduct.tmul_smul, mul_smul_comm]
    change c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y))) ∈ c.D.Λ
    rw [e, map_zsmul]
    exact h _ hy
def ExistsCMTypeSplitting : Prop := ∀ (c : TwistedCommonSetting) (τ : c.Tri), ∃ (S : UniformisationSurjectivity.Sys c.k c.B c.D.N) (w₀ : S.W),
  S.ph w₀ = c.I.φ.comp (algebraMap c.k Qb) ∧ S.ps w₀ = c.I.ψ ∧
  (∀ w, S.ph w (c.D.τ c.D.a : c.k) = S.ph w₀ (c.D.τ c.D.a : c.k)) ∧
  S.Pt w₀ (τ.β : c.B) τ.v c.b.ξ ∧ Module.finrank ℝ S.H = 2 * c.D.g
def LatticeFGAndDense : Prop := ∀ (c : TwistedCommonSetting) (τ : c.Tri), (ComplexUniformization.TripleIntegralLattice c τ).FG ∧ (∀ y : c.B, ∃ n : ℕ, 0 < n ∧ n • y ∈ ComplexUniformization.TripleIntegralLattice c τ) ∧
  ∀ z : Ad c.k ⊗[c.k] c.B, ∃ y : c.B, c.b.eV.symm (z - (τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)) ∈ c.D.Λ
def FormScaledByRational : Prop := ∀ (c : TwistedCommonSetting) (τ : c.Tri) (e : ℝ), e ≠ 0 → ∃ (q : ℚ) (u : RatModInt ≃+ RatModInt), 0 < q * e ∧ ∀ y y' : c.B,
  c.D.ψ (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y))) (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y'))) =
    u ((q * trQ c.k (algebraMap c.k c.B c.b.ξ * (star y * (τ.β : c.B) * y')) : ℚ) : RatModInt)
end TwistedShimuraGeometry
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.RationalLatticeDensity
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ProfiniteIntegerUnits
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem lat_fg (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (L : Submodule ℤ B) (h : ∀ y ∈ L, (x⁻¹).val * (1 ⊗ₜ[k] y) ∈ Un.Bd.AdelicLatticeSubgroup b) : L.FG := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e ((Un.Bd.isCompact_adelicLatticeSubgroup b).image (continuous_const_mul x.val))
  refine fg_of_nsmul_mem_adelicBasisLattice e M hM L fun y hy => hs _ ⟨_, h y hy, ?_⟩
  change x.val * ((x⁻¹).val * _) = _
  rw [← mul_assoc, Units.mul_inv, one_mul]

theorem lat_dense (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (z : Ad k ⊗[k] B) :
    ∃ y : B, z - (x⁻¹).val * (1 ⊗ₜ[k] y) ∈ Un.Bd.AdelicLatticeSubgroup b := by
  have hc : Continuous fun w : Ad k ⊗[k] B => z - (x⁻¹).val * w :=
    continuous_const.sub (continuous_const_mul _)
  obtain ⟨y, hy⟩ := (dense_B (E := k) (B := B)).exists_mem_open ((Un.Bd.isOpen_adelicLatticeSubgroup b).preimage hc)
    ⟨x.val * z, by
      change z - (x⁻¹).val * (x.val * z) ∈ (Un.Bd.AdelicLatticeSubgroup b : Set _)
      rw [← mul_assoc, Units.inv_mul, one_mul, sub_self]
      exact zero_mem _⟩
  exact ⟨y, hy⟩
end TwistedShimuraGeometry.RationalLatticeDensity
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Dat)
theorem latticeFGAndDense_holds : LatticeFGAndDense := fun c τ => by
  refine ⟨RationalLatticeDensity.lat_fg c.b τ.x _ fun y hy => hy, fun y => ?_, fun z => RationalLatticeDensity.lat_dense c.b τ.x z⟩
  obtain ⟨n, hn, h⟩ := c.D.tors (c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] y)))
  refine ⟨n, hn, ?_⟩
  change c.b.eV.symm ((τ.x⁻¹).val * (1 ⊗ₜ[c.k] (n • y))) ∈ c.D.Λ
  rwa [TensorProduct.tmul_smul, mul_smul_comm, map_nsmul]
end TwistedShimuraGeometry
end
end
section
open scoped NumberField TensorProduct Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
noncomputable section
namespace TwistedShimuraGeometry.RationalLatticeDensity
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.ProfiniteIntegerUnits
export _root_.UnitaryShimuraModels.ProfiniteIntegerUnits (IsAdelicIntegerLimit)
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdelicConjHermitianUnit k B} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)
theorem chi_surj : Function.Surjective b.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap k (Ad k) (algebraMap ℚ k (r / Module.finrank ℚ k)), ?_⟩
  rw [b.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]
theorem character_profiniteInt_mul_eq_zero {ε : Ad k} (hε : IsAdelicIntegerLimit ε) {a : Ad k} (ha : b.χ a = 0) : b.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : Ad k) + (N : Ad k) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact b.χ_int _ (mul_mem hr hNa)
theorem exists_F {ε : Ad k} (hε : IsAdelicIntegerLimit ε) : ∃ F : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt, ∀ a, F (b.χ a) = b.χ (ε * a) := by
  let s := Function.surjInv (chi_surj b)
  have hs : ∀ x, b.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a c, b.χ a = b.χ c → b.χ (ε * a) = b.χ (ε * c) := fun a c h => by
    have := character_profiniteInt_mul_eq_zero b hε (a := a - c) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => b.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])
theorem exists_u {ε ε' : Ad k} (hε : IsAdelicIntegerLimit ε) (hε' : IsAdelicIntegerLimit ε') (h : ε * ε' = 1) :
    ∃ u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt, ∀ a, b.χ (ε * a) = u (b.χ a) := by
  obtain ⟨F, hF⟩ := exists_F b hε
  obtain ⟨F', hF'⟩ := exists_F b hε'
  refine ⟨{ toFun := F, invFun := F', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add F },
    fun a => (hF a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF, hF', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF', hF, ← mul_assoc, h, one_mul]
export _root_.UnitaryShimuraModels.ProfiniteIntegerUnits (split rat_mul_ratTrace)
theorem form_mul_t {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {β : B} {n n' : Ad k} (h : n * n' = 1)
    (hs : dag B (adc C.toAdConj) x.val * (1 ⊗ₜ[k] β) * x.val = n ⊗ₜ[k] (C.b0 : B)) (y y' : B) :
    (1 ⊗ₜ[k] (C.b0 : B)) * dg C ((x⁻¹).val * (1 ⊗ₜ[k] y)) * ((x⁻¹).val * (1 ⊗ₜ[k] y')) =
      n' • ((1 : Ad k) ⊗ₜ[k] (star y * β * y')) := by
  set d := dag B (adc C.toAdConj) with hd
  have e : d ((1 : Ad k) ⊗ₜ[k] y) = 1 ⊗ₜ[k] star y := by
    rw [hd, dagger_tmul₂]; congr 1; exact map_one (C.c)
  have d1 : d (x⁻¹).val * d x.val = 1 := by rw [hd, ← adjointInvolution_mul, Units.mul_inv, dagger_one]
  have h12 : (n' ⊗ₜ[k] (1 : B)) * (n ⊗ₜ[k] (C.b0 : B)) = (1 : Ad k) ⊗ₜ[k] (C.b0 : B) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_comm n', h, one_mul]
  have key : d (x⁻¹).val * (1 ⊗ₜ[k] (C.b0 : B)) * (x⁻¹).val = n' ⊗ₜ[k] β := by
    rw [← h12, ← hs]
    calc _ = (d (x⁻¹).val * (n' ⊗ₜ[k] (1 : B))) * (d x.val * (1 ⊗ₜ[k] β) * x.val) * (x⁻¹).val := by
          simp only [mul_assoc]
      _ = (n' ⊗ₜ[k] (1 : B)) * ((d (x⁻¹).val * d x.val) * (1 ⊗ₜ[k] β) * (x.val * (x⁻¹).val)) := by
          rw [← UnitarySimilitudeShimura.cen n' (d (x⁻¹).val)]; simp only [mul_assoc]
      _ = _ := by
          rw [d1, Units.mul_inv, one_mul, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [← dag_mul_b0_eq_b0_mul_dg, adjointInvolution_mul, ← hd, e]
  calc _ = (1 ⊗ₜ[k] star y) * (d (x⁻¹).val * (1 ⊗ₜ[k] (C.b0 : B)) * (x⁻¹).val) * (1 ⊗ₜ[k] y') := by
        simp only [mul_assoc]
    _ = _ := by
        rw [key, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.smul_tmul', smul_eq_mul, one_mul, mul_one]
theorem form_gen (x : UnitaryTraceComparison.FiniteAdelicUnits k B) (β : B) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hs : TwistedShimuraCohomology.Sim C β x ν) {e : ℝ} (he : e ≠ 0) :
    ∃ (q : ℚ) (u : RatModInt ≃+ RatModInt), 0 < q * e ∧ ∀ y y' : B,
      D.ψ (b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[k] y))) (b.eV.symm ((x⁻¹).val * (1 ⊗ₜ[k] y'))) =
        u ((q * trQ k (algebraMap k B b.ξ * (star y * β * y')) : ℚ) : RatModInt) := by
  set n : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn
  set n' : Ad k := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn'
  have h : n * n' = 1 := by
    rw [hn, hn', ← Subring.coe_mul, Units.mul_inv]; rfl
  obtain ⟨q, ε, ε', hq, h1, h2, h3, h4⟩ := split n' n (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k)).2 (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2
    (by rw [mul_comm]; exact h) he
  obtain ⟨u, hu⟩ := exists_u b h1 h2 h3
  refine ⟨q, u, hq, fun y y' => ?_⟩
  rw [b.ψ_eq, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, form_mul_t h hs, Un.Bd.adelicTrace_smul, Un.Bd.adelicTrace_one_tmul,
    rat_mul_ratTrace, ← b.χ_rat, ← hu]
  congr 1
  rw [h4, map_mul, map_mul]
  ring
end TwistedShimuraGeometry.RationalLatticeDensity
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Dat RatModInt trQ)
theorem formScaledByRational_holds : FormScaledByRational := fun c τ e he => by
  obtain ⟨ν, hν⟩ := τ.sim
  exact RationalLatticeDensity.form_gen c.b τ.x τ.β ν hν he
end TwistedShimuraGeometry
end
end
section
open CategoryTheory NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Matrix TensorProduct ComplexConjugate
open Matrix
noncomputable section
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
theorem realApproximation_holds : RealApp := by
  intro c τ u hu w hw
  have hc := c.dat.central
  have hd := c.dat.dim
  have : CharZero c.B := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective c.k c.B)
  set φ : c.k →+* ℂ := c.I.φ.comp (algebraMap c.k Qb) with hφ
  have h1 : ∀ a, c.I.ψ (algebraMap c.k c.B a) = Matrix.scalar _ (φ a) := c.I.arch.1
  have h2 : ∀ b, c.I.ψ (star b) = (c.I.ψ b)ᴴ := c.I.arch.2
  have hN : 0 < c.D.N := by have := c.one_lt; omega
  have h3 : ∀ a, φ (star a) = conj (φ a) := fun a => by
    have e : star (algebraMap c.k c.B a) = algebraMap c.k c.B (star a) := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    have := h2 (algebraMap c.k c.B a)
    rw [e, h1, h1] at this
    have := congrFun (congrFun this ⟨0, hN⟩) ⟨0, hN⟩
    simpa [Matrix.scalar_apply, conjTranspose_apply] using this
  have h4 : (φ c.b.ξ).im ≠ 0 := fun e => by
    have e1 := h3 c.b.ξ
    rw [c.b.ξ_star, map_neg] at e1
    have e2 : conj (φ c.b.ξ) = φ c.b.ξ := Complex.conj_eq_iff_im.2 e
    rw [e2] at e1
    have e3 : φ c.b.ξ = 0 := by
      have : (2 : ℂ) * φ c.b.ξ = 0 := by linear_combination -e1
      simpa using this
    exact c.b.ξ_ne ((map_eq_zero φ).1 e3)
  have : CharZero c.k := inferInstance
  exact UniformisationSurjectivity.real_app hd c.I.ψ (UniformisationSurjectivity.dense_psi hd φ c.I.ψ h1 (UniformisationSurjectivity.dense_phi φ c.b.ξ h4)) h2 τ.β τ.herm u w hu hw
end TwistedShimuraGeometry
end
end
section
open NumberField Matrix
open scoped ComplexConjugate ComplexOrder
noncomputable section
namespace TwistedShimuraGeometry.UsS
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.UsS
export _root_.UnitaryShimuraModels.UsS (exists_sys lat_rank pair_iff)
open CharactersWithLocalConditions
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B] {N : ℕ}
end TwistedShimuraGeometry.UsS
namespace TwistedShimuraGeometry
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (Dat)
open CharactersWithLocalConditions UsS
theorem existsCMTypeSplitting_holds : ExistsCMTypeSplitting := fun c τ => by
  set α : c.k := ((c.D.τ c.D.a : 𝓞 c.k) : c.k) with hα
  set α' : c.k := ((c.D.τ c.D.a' : 𝓞 c.k) : c.k) with hα'
  have sa : star (c.D.a : c.D.O) = ((c.D.a' : c.D.Z) : c.D.O) := by
    have h := c.D.a_tr
    have e : ((c.D.a' : c.D.Z) : c.D.O) = (c.D.t₀ : c.D.O) - c.D.a := by simp [Dat.a']
    rw [e]
    exact eq_sub_of_add_eq' h
  have h1 : α + α' = (c.D.t₀ : c.k) := by
    have : c.D.a + c.D.a' = (c.D.t₀ : c.D.Z) := by simp [Dat.a']
    have := congrArg (fun z => ((c.D.τ z : 𝓞 c.k) : c.k)) this
    simpa [hα, hα'] using this
  have h2 : α * α' = (c.D.m₀ : c.k) := by
    have : c.D.a * c.D.a' = (c.D.m₀ : c.D.Z) := Subtype.ext (by
      have h := c.D.a_mul_star
      rw [sa] at h
      simpa using h)
    have := congrArg (fun z => ((c.D.τ z : 𝓞 c.k) : c.k)) this
    simpa [hα, hα'] using this
  have hs : star α = α' := by
    apply (algebraMap c.k c.B).injective
    rw [algebraMap_star_comm, hα, hα', ← c.b.orderEmbedding_center, ← c.b.orderEmbedding_center, ← c.b.orderEquiv_star, sa]
  have hne : α ≠ α' := fun e => c.D.a_ne (RingOfIntegers.coe_injective (by
    simpa [hα, hα', Dat.a'] using e))
  have hg : Module.finrank ℚ c.k * c.D.N ^ 2 = 2 * c.D.g := by
    have : CharZero c.B := charZero_of_injective_algebraMap (algebraMap c.k c.B).injective
    have h3 : Module.finrank ℤ c.D.O = Module.finrank ℚ c.B :=
      lat_rank (AddMonoidHom.mk' (fun o => (c.b.eO o).unop) fun a b => by simp)
        (fun a b e => c.b.twistedIntegersEquivInjective (MulOpposite.unop_injective e)) c.b.orderEmbedding_span
    rw [← c.dat.dim, ← c.D.rk, h3]
    exact Module.finrank_mul_finrank ℚ c.k c.B
  obtain ⟨S, w₀, e1, e2, e3, e4, e5⟩ := exists_sys (k := c.k) (B := c.B) (N := c.D.N)
    (c.I.φ.comp (algebraMap c.k Qb)) c.I.ψ α c.I.arch
    (fun φ => by
      obtain ⟨ψ, h⟩ := c.dat.definite φ
      exact ⟨ψ, h⟩)
    (pair_iff _ α α' c.D.t₀ c.D.m₀ h1 h2 hs hne) c.b.ξ c.b.ξ_star c.b.ξ_ne
    (fun φ h h' => c.b.ξ_sign φ h h') (τ.β : c.B) τ.v τ.herm τ.line τ.perp τ.defn c.D.g hg
  exact ⟨S, w₀, e1, e2, e3, e4, e5⟩
end TwistedShimuraGeometry
end
end
end HilbertGaloisRepresentation
end
end
