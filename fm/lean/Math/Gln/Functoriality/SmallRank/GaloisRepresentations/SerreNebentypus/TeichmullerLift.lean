import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.TracesAndEigenvalues
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp)
open EllipticTateModule (IsOpenKernelHom ez um SplC)
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.NebentypusTeichmullerLift
open Se Sm SerreFontaineMazurTraces
section
variable {p : ℕ} [Fact p.Prime]

theorem lt_iff {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ ‖a‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]

theorem norm_of {a : ℤ_[p]} (h : PadicInt.toZMod a ≠ 0) : ‖a‖ = 1 :=
  le_antisymm (PadicInt.norm_le_one a) (not_lt.1 fun c => h (lt_iff.2 c))

theorem pm1 : ((p - 1 : ℕ) : ZMod p) ≠ 0 := by
  have pp : p.Prime := Fact.out
  rw [Nat.cast_sub pp.one_lt.le]
  simp

theorem ex_root (a : ℤ_[p]) (ha : PadicInt.toZMod a ≠ 0) : ∃ t : ℤ_[p], t ^ (p - 1) = 1 ∧ PadicInt.toZMod t = PadicInt.toZMod a := by
  have pp : p.Prime := Fact.out
  set f : ℤ_[p][X] := X ^ (p - 1) - 1 with hf
  have e1 : Polynomial.aeval a f = a ^ (p - 1) - 1 := by simp [hf]
  have e2 : Polynomial.aeval a (derivative f) = ((p - 1 : ℕ) : ℤ_[p]) * a ^ (p - 1 - 1) := by
    rw [hf, derivative_sub, derivative_one, sub_zero, derivative_X_pow]
    simp
  have n1 : ‖Polynomial.aeval a f‖ < 1 := by
    rw [e1, ← lt_iff, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one ha, sub_self]
  have n2 : ‖Polynomial.aeval a (derivative f)‖ = 1 := norm_of (by
    rw [e2, map_mul, map_pow, map_natCast]
    exact mul_ne_zero pm1 (pow_ne_zero _ ha))
  obtain ⟨z, h1, h2, -, -⟩ := hensels_lemma (F := f) (a := a) (by rw [n2]; simpa using n1)
  rw [n2] at h2
  refine ⟨z, ?_, ?_⟩
  · have : Polynomial.aeval z f = z ^ (p - 1) - 1 := by simp [hf]
    rw [this] at h1
    exact sub_eq_zero.1 h1
  · have := lt_iff.2 h2
    rwa [map_sub, sub_eq_zero] at this

theorem root_uniq {s t : ℤ_[p]} (hs : s ^ (p - 1) = 1) (ht : t ^ (p - 1) = 1)
    (h : PadicInt.toZMod s = PadicInt.toZMod t) : s = t := by
  have pp : p.Prime := Fact.out
  have g := Commute.geom_sum₂_mul (Commute.all s t) (p - 1)
  rw [hs, ht, sub_self] at g
  rcases mul_eq_zero.1 g with g | g
  · exfalso
    have x0 : PadicInt.toZMod t ≠ 0 := fun c => by
      have := congrArg PadicInt.toZMod ht
      rw [map_pow, c, zero_pow (by have := pp.two_le; omega), map_one] at this
      exact zero_ne_one this
    have := congrArg PadicInt.toZMod g
    rw [map_sum, map_zero] at this
    have e : ∀ i ∈ Finset.range (p - 1), PadicInt.toZMod (s ^ i * t ^ (p - 1 - 1 - i)) = PadicInt.toZMod t ^ (p - 1 - 1) := by
      intro i hi
      rw [map_mul, map_pow, map_pow, h, ← pow_add]
      congr 1
      have := Finset.mem_range.1 hi
      omega
    rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact (mul_ne_zero pm1 (pow_ne_zero _ x0)) this
  · exact sub_eq_zero.1 g

theorem ex_unit (x : (ZMod p)ˣ) : ∃ t : ℤ_[p]ˣ, t ^ (p - 1) = 1 ∧ um p t = x := by
  have pp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) (x : ZMod p)
  obtain ⟨t, h1, h2⟩ := ex_root a (by rw [ha]; exact x.ne_zero)
  have n0 : p - 1 ≠ 0 := by have := pp.two_le; omega
  refine ⟨Units.ofPowEqOne t (p - 1) h1 n0, Units.ext (by simp), Units.ext ?_⟩
  show PadicInt.toZMod t = _
  rw [h2, ha]

def tc (x : (ZMod p)ˣ) : ℤ_[p]ˣ := (ex_unit x).choose
theorem teichmullerLift_pow_sub_one (x : (ZMod p)ˣ) : tc x ^ (p - 1) = 1 := (ex_unit x).choose_spec.1
theorem um_tc_eq_self (x : (ZMod p)ˣ) : um p (tc x) = x := (ex_unit x).choose_spec.2
theorem teichmullerLift_eq_of_pow_eq_one {x : (ZMod p)ˣ} {t : ℤ_[p]ˣ} (h : t ^ (p - 1) = 1) (hu : um p t = x) : tc x = t := by
  apply Units.ext
  refine root_uniq ?_ ?_ ?_
  · exact congrArg Units.val (teichmullerLift_pow_sub_one x) |>.trans (by simp)
  · exact congrArg Units.val h |>.trans (by simp)
  · exact congrArg Units.val ((um_tc_eq_self x).trans hu.symm)
theorem teichmullerLift_mul (x y : (ZMod p)ˣ) : tc (x * y) = tc x * tc y :=
  teichmullerLift_eq_of_pow_eq_one (by rw [mul_pow, teichmullerLift_pow_sub_one, teichmullerLift_pow_sub_one, one_mul]) (by rw [map_mul, um_tc_eq_self, um_tc_eq_self])
theorem teichmullerLift_one : tc (1 : (ZMod p)ˣ) = 1 := teichmullerLift_eq_of_pow_eq_one (one_pow _) (map_one _)
end

theorem fd_cyc (p : ℕ) [Fact p.Prime] : FiniteDimensional ℚ (cyc p) := by
  have pp : p.Prime := Fact.out
  have : Finite {z : Qb | z ^ p = 1} := by
    refine Set.Finite.subset (Polynomial.nthRoots p (1 : Qb)).toFinset.finite_toSet fun z hz => ?_
    simpa [Polynomial.mem_nthRoots pp.pos] using hz
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

section
variable {F : Type} [Field F] [NumberField F] {k : Fld} [NumberField k] {σ : k ≃+* F}
  {τ : Qb ≃+* AlgebraicClosure F} {e : G → Γ F} {p : ℕ} [Fact p.Prime]

def dq (r : Γ F →* GL (Fin 2) (ZMod p)) (e : G → Γ F) (g : G) : (ZMod p)ˣ :=
  Matrix.GeneralLinearGroup.det (r (e g)) * (modCyclotomicCharacter p g)⁻¹
def wt (r : Γ F →* GL (Fin 2) (ZMod p)) (e : G → Γ F) (g : G) : ℤ_[p]ˣ := tc (dq r e g)

variable {r : Γ F →* GL (Fin 2) (ZMod p)}

theorem detCyclotomicQuotient_mul (M : NumberFieldGaloisModel F k σ τ e) {a b : G} (ha : a ∈ Gal k) (hb : b ∈ Gal k) : dq r e (a * b) = dq r e a * dq r e b := by
  simp only [dq, e_mul M ha hb, map_mul, mul_inv]
  exact mul_mul_mul_comm _ _ _ _

theorem detCyclotomicQuotient_eq_one {g : G} (h : (r (e g)).val.det = (modCyclotomicCharacter p g : ZMod p)) : dq r e g = 1 := by
  have : Matrix.GeneralLinearGroup.det (r (e g)) = modCyclotomicCharacter p g := Units.ext h
  rw [dq, this, mul_inv_cancel]

theorem wt_one {g : G} (h : (r (e g)).val.det = (modCyclotomicCharacter p g : ZMod p)) : wt r e g = 1 := by
  rw [wt, detCyclotomicQuotient_eq_one h, teichmullerLift_one]

theorem wt_fz (M : NumberFieldGaloisModel F k σ τ e) (h : IsOpenKernelHom (Gal k) fun g => r (e g)) : IsOpenKernelHom (Gal k) (wt r e) := by
  obtain ⟨-, N, fN, hN⟩ := h
  have := fd_cyc p
  refine ⟨fun a ha b hb => by rw [wt, detCyclotomicQuotient_mul M ha hb, teichmullerLift_mul]; rfl, N ⊔ cyc p, inferInstance, fun g hg => wt_one ?_⟩
  have h1 : r (e g) = 1 := hN g ⟨hg.1, Gal_anti le_sup_left hg.2⟩
  rw [h1, modCyclotomicCharacter_one (Gal_anti le_sup_right hg.2)]
  simp

theorem conj_root {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) {N : ℕ} (hN : 0 < N) {z : Qb} (hz : z ^ N = 1) : c z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ, map_inv₀]
  have : ‖φ z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := N) (by rw [← map_pow, hz, map_one]) hN.ne'
  exact (Complex.inv_eq_conj this).symm

theorem modCyclotomicCharacter_complexConj₂ {c : G} (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : (modCyclotomicCharacter p c : ZMod p) = -1 := by
  have pp : p.Prime := Fact.out
  have : (modCyclotomicCharacter p c : ZMod p) = ((p - 1 : ℕ) : ZMod p) := modCyclotomicCharacter_eq₂ fun z hz => by
    rw [conj_root hc pp.pos hz]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel pp.one_lt.le, hz])
  rw [this, Nat.cast_sub pp.one_lt.le]
  simp

theorem det_conj (M : NumberFieldGaloisModel F k σ τ e) (od : TotOdd r) {c : G} (hk : c ∈ Gal k) (hc : PolarisedDeformation.GreenbergWilesCohomology.Conj c) :
    (r (e c)).val.det = (modCyclotomicCharacter p c : ZMod p) := by
  rw [modCyclotomicCharacter_complexConj₂ hc]
  obtain ⟨φ, hφ⟩ := hc
  refine od (φ.comp (τ.symm : AlgebraicClosure F →+* Qb)) (e c) ?_
  ext y
  obtain ⟨z, rfl⟩ := τ.surjective y
  have := M.act c hk z
  simp [ComplexEmbedding.conjugate, this, hφ]

theorem det_in (M : NumberFieldGaloisModel F k σ τ e) {g : G} (hg : g ∈ Gal k)
    (h : ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → (e g) ζ = ζ ^ (r (e g)).val.det.val) :
    (r (e g)).val.det = (modCyclotomicCharacter p g : ZMod p) := by
  have : (modCyclotomicCharacter p g : ZMod p) = ((r (e g)).val.det.val : ℕ) := modCyclotomicCharacter_eq₂ fun z hz => by
    apply τ.injective
    rw [← M.act g hg, h _ (by rw [← map_pow, hz, map_one]), map_pow]
  rw [this, ZMod.natCast_zmod_val]

theorem isPeuRamifieeOnInertia_comp_of_det_on_inertia (M : NumberFieldGaloisModel F k σ τ e) {P : Ideal Zb} (hd : ∀ g ∈ Ine P, (r (e g)).val.det = eb p g) (hI : Ine P ≤ Gal k)
    (h : IsPeuRamifieeOnInertia r (PulledBackClosureIdeal τ P)) : IsPeuRamifieeOnInertia₂ P (fun g => r (e g)) := by
  obtain ⟨X, ζ, y, hζ, hy, H⟩ := h
  have hz : IsPrimitiveRoot (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm ζ) p := hζ.map_of_injective (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm).injective
  refine ⟨X, (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm ζ : Zb), (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm y : Zb),
    hz.map_of_injective (f := algebraMap Zb Qb) RingOfIntegers.coe_injective, fun O hO => v1 hO hy, fun g hg => ?_⟩
  obtain ⟨κ, h1, h2⟩ := H _ (inert_e M (hI hg) hg)
  refine ⟨κ, ?_, ?_⟩
  · have := congrArg (HilbertGaloisRepresentation.ContragredientRepresentation.IntegersAlgebraicClosureEquiv τ.symm) h1
    rw [OE_symm_smul_eq_smul M (hI hg), map_mul, map_pow] at this
    exact congrArg (algebraMap Zb Qb) this
  · rw [h2, hd g hg]

theorem wt_res (M : NumberFieldGaloisModel F k σ τ e) (lg : Large r) : SerreNebentypus.Res (wt r e) k (fun g => r (e g)) := by
  refine ⟨fz_of M r lg.1, fun g _ => ?_, full_of M lg.2⟩
  have h : ((um p (wt r e g) : (ZMod p)ˣ) : ZMod p) = PadicInt.toZMod (wt r e g : ℤ_[p]) := rfl
  have h2 : Matrix.GeneralLinearGroup.det (r (e g)) = modCyclotomicCharacter p g * um p (wt r e g) := by
    rw [wt, um_tc_eq_self, dq, mul_comm, inv_mul_cancel_right]
  have := congrArg Units.val h2
  rw [Units.val_mul, h] at this
  exact this

theorem Neb_wt_of_det_eq_modCyclotomicCharacter (M : NumberFieldGaloisModel F k σ τ e) (lg : Large r) (od : TotOdd r)
    (hi : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, (r (e g)).val.det = (modCyclotomicCharacter p g : ZMod p)) :
    SerreNebentypus.IsEvenUnramifiedNebentypus (wt r e) k :=
  ⟨⟨wt_fz M (fz_of M r lg.1), fun _ _ => teichmullerLift_pow_sub_one _⟩, fun _ hk hc => wt_one (det_conj M od hk hc),
    fun Q hQ hp g hg => wt_one (hi Q hQ hp g hg)⟩

theorem eQ_one {w : G → ℤ_[p]ˣ} {g : G} (h : w g = 1) : SerreNebentypus.eQ w g = eps p g := by
  simp [SerreNebentypus.eQ, h]
end
end TotallyRealModularity.NebentypusTeichmullerLift
namespace TotallyRealModularity.SerreNebentypus
open Se Sm SerreFontaineMazurTraces NebentypusTeichmullerLift
theorem serreOf : T.SerreOf := by
  intro lf fw ds ft mx
  obtain ⟨C1, h1⟩ := lf
  obtain ⟨C2, h2⟩ := ds
  refine ⟨max (max C1 C2) 5, fun F _ _ _ p _ r ι hC sp lg od fl => ?_⟩
  obtain ⟨k, σ, τ, e, M⟩ := mx F
  have : NumberField k := NumberField.of_ringEquiv F k σ.symm
  have : IsTotallyReal k := IsTotallyReal.ofRingEquiv σ.symm
  have fd : FiniteDimensional ℚ k := inferInstance
  have c1 : C1 < p := by omega
  have c2 : C2 < p := by omega
  have p5 : 5 ≤ p := by omega
  have spC := splitsCompletely_of_splits M sp
  have un := TotallyRealModularity.Pg.unramIn_of_SplC spC
  have pb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → (PulledBackClosureIdeal τ P).IsMaximal ∧ (p : 𝓞 (AlgebraicClosure F)) ∈ PulledBackClosureIdeal τ P :=
    fun P hP hp => ⟨Ideal.comap_isMaximal_of_equiv _, by rw [Ideal.mem_comap, map_natCast]; exact hp⟩
  have hi : ∀ Q : Ideal Zb, Q.IsMaximal → (p : Zb) ∈ Q → ∀ g ∈ Ine Q ⊓ Gal k, (r (e g)).val.det = (modCyclotomicCharacter p g : ZMod p) :=
    fun Q hQ hp g hg => det_in M hg.2 ((fl _ (pb Q hQ hp).1 (pb Q hQ hp).2).1 _ (inert_e M hg.2 hg.1))
  have nb := Neb_wt_of_det_eq_modCyclotomicCharacter M lg od hi
  have res := wt_res M lg
  have fi : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → IsFlatOnInertia P (fun g => r (e g)) := fun P hP hp =>
    ((fl _ (pb P hP hp).1 (pb P hP hp).2).2).imp
      (isPeuRamifieeOnInertia_comp_of_det_on_inertia M (fun g hg => hi P hP hp g ⟨hg, un P hP hp hg⟩) (un P hP hp)) (hasLevelTwoFundamentalTrace_galoisModel M (un P hP hp))
  obtain ⟨R, rep, fin, dR, box, dual⟩ := h1 p (wt r e) k _ ⟨fd, inferInstance⟩ c1 spC nb res fi
  obtain ⟨F₀, sol, tr0, un0, w1, r2⟩ := fw p (wt r e) k _ p5 ⟨fd, inferInstance⟩ un nb res
  obtain ⟨π, w2, hs, B, hB⟩ := h2 p k F₀ ι R _ ⟨fd, inferInstance⟩ c2 sol tr0 un0 rep fin
    (fun P hP hp => ⟨box P hP hp, fi P hP hp⟩) dual r2 (fun g hg => by
      rw [← eQ_one (w1 g hg)]
      exact dR g (Gal_anti sol.1 hg))
  obtain ⟨φ, hφ, hF⟩ := ft F k σ π w2
  refine ⟨φ, hφ, prime_to hF hs, (eig_of M hF hB).mono fun v ⟨c, hc, hΦ⟩ => ⟨c, hc, fun Φ => ?_⟩⟩
  have := res_tr dual (hom_of M r) (galoisTransport_mem M Φ.σ)
  rw [e_T M] at this
  rw [hΦ Φ, RingEquiv.symm_apply_apply]
  exact this
end TotallyRealModularity.SerreNebentypus
