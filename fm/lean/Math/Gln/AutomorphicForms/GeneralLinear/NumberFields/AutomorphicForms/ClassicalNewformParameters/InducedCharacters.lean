import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.RationalAutomorphy
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers

open NumberField Filter Complex RamanujanSelberg GaussianFoundations.Statement
open GaussianFoundations LanglandsGroupTheory Automorphic
open GaussianFoundations.Motives (Qbar GalQ)
open scoped ComplexConjugate Classical

noncomputable section
namespace GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
open GeneralLinearForms.Local GeneralLinearForms.EpsilonFactors₂ GeneralLinearForms.EpsilonFactors₂.eqn GeneralLinearForms.SatakeSystemBackground
open GeneralLinearForms.SelbergMembership (ig)

theorem ind_sum {A G : Type} [Group A] [Group G] [Fintype G] (π : A →* G) (on : Function.Surjective π) {U : Subgroup A} {H : Subgroup G}
    (m : ∀ z, z ∈ U ↔ π z ∈ H) (l : H →* ℂ) (z : A) :
    Nat.card H * ind (fun u : U => l ⟨π u, (m u).1 u.2⟩) z = ∑ x : G, if h : x⁻¹ * π z * x ∈ H then l ⟨_, h⟩ else 0 := by
  let t (x : G) : ℂ := if h : x⁻¹ * π z * x ∈ H then l ⟨_, h⟩ else 0
  have inv (x : G) (k : H) : t (x * k) = t x := by
    have e : (x * k)⁻¹ * π z * (x * k) = k⁻¹ * (x⁻¹ * π z * x) * k := by simp [mul_assoc]
    by_cases h : x⁻¹ * π z * x ∈ H
    · have h' : (x * k)⁻¹ * π z * (x * k) ∈ H := e ▸ mul_mem (mul_mem (k⁻¹).2 h) k.2
      simp only [t, dite_eq_left h, dite_eq_left h']
      rw [show (⟨_, h'⟩ : H) = k⁻¹ * ⟨_, h⟩ * k from Subtype.ext e, map_mul, map_mul, mul_right_comm, ← map_mul, inv_mul_cancel, map_one, one_mul]
    · have h' : (x * k)⁻¹ * π z * (x * k) ∉ H := by rwa [e, mul_mem_cancel_right k.2, mul_mem_cancel_left (k⁻¹).2]
      simp only [t, dite_eq_right h, dite_eq_right h']
  have out (x : G) : t (x : G ⧸ H).out = t x := by
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H x
    rw [e, inv]
  have bij : Function.Bijective fun c : A ⧸ U => (π c.out : G ⧸ H) := ⟨fun c c' e => by
    rw [← c.out_eq, ← c'.out_eq]
    exact QuotientGroup.eq.2 ((m _).2 (by simpa using QuotientGroup.eq.1 e)), fun c => by
    obtain ⟨x, e⟩ := on c.out
    obtain ⟨k, ek⟩ := QuotientGroup.mk_out_eq_mul U x
    refine ⟨x, ?_⟩
    simp only [ek, map_mul, e]
    exact (QuotientGroup.mk_mul_of_mem _ ((m _).1 k.2)).trans c.out_eq⟩
  have one : ind (fun u : U => l ⟨π u, (m u).1 u.2⟩) z = ∑ c : G ⧸ H, t c.out := by
    rw [← finsum_eq_sum_of_fintype, ← finsum_comp _ bij, ind]
    refine finsum_congr fun c => ?_
    simp only [out, t, m, map_mul, map_inv]
  rw [one, Finset.mul_sum, ← Finset.sum_fiberwise (g := fun x : G => (x : G ⧸ H))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => t c.out) fun x hx => by rw [← (Finset.mem_filter.1 hx).2, out], Finset.sum_const, nsmul_eq_mul]
  congr 2
  simpa [Fintype.card_subtype] using (QuotientGroup.card_preimage_mk H {c}).symm

variable {K : Type} [Field K] [NumberField K]
def heckeCharacterSystem₂ (ψ : Hecke K) : Sys K := fun v => if ψ.χ v.asIdeal = 0 then 0 else {ψ.χ v.asIdeal}

theorem hecke_eqn (ψ : Hecke K) (h : ψ.Primitive) : ∃ μ ε, HasFunctionalEquation q (heckeCharacterSystem₂ ψ) μ ψ.level ε := by
  obtain ⟨m, τ, ξ, -, -, d, -, ⟨ε, f⟩, e⟩ := ψ.exists_xi h
  have N0 : (0 : ℝ) < ψ.level := Nat.cast_pos.2 ψ.level_pos
  have P (s : ℂ) : ((s - τ * I) * (s - τ * I - 1)) ^ m = pole (.replicate m τ) s := by simp [pole, sub_right_comm]
  refine ⟨ψ.shifts, ε, ⟨1, fun v => ?_⟩, fun x hx => ?_, N0, ?_, .replicate m τ, ξ, d, f, fun s hs => ?_⟩
  · rw [heckeCharacterSystem₂]; split_ifs with z
    · simp
    · simpa [z] using (ψ.4 _ v.ne_bot (by_contra fun n => z (ψ.5 _ n))).le
  · simp only [Hecke.shifts, Multiset.mem_sum, Multiset.mem_map] at hx
    obtain ⟨v, -, i, -, rfl⟩ := hx
    exact add_nonneg (ψ.shift_re v) i.cast_nonneg
  · have t : 1 < re 2 := by simp
    have z : ‖ξ 2‖ ≠ 0 := norm_ne_zero_iff.2 (e t ▸ mul_ne_zero (P 2 ▸ pole_ne _ t) (mul_ne_zero (Hecke.factor_ne_zero _ (one_pos.trans t)) (Hecke.series_ne_zero _ t)))
    have x := congrArg norm (f 2)
    rw [f (1 - conj 2)] at x
    simp only [norm_mul, norm_conj, map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc] at x
    nlinarith [mul_right_cancel₀ z ((one_mul _).trans x), norm_nonneg ε]
  · have t := one_lt_two.trans hs
    have g : ig ψ.shifts s = (ψ.gamma s)⁻¹ := by
      rw [ig, Multiset.prod_map_inv, Hecke.shifts, Finset.sum, ← Multiset.join, ← Multiset.bind, Multiset.map_bind, Multiset.prod_bind]
      simp only [Multiset.map_map]; rfl
    convert ψ.hasProd t using 1
    · funext v
      by_cases z : ψ.χ v.asIdeal = 0 <;> simp [eulerFactorPolynomial, heckeCharacterSystem₂, z, q, Hecke.term_apply, cpow_neg, div_eq_mul_inv]
    · have := ψ.gamma_ne_zero (one_pos.trans t)
      rw [e t, P, g, Hecke.factor, div_eq_iff (mul_ne_zero (Link.G.pow_ne N0 _) (pole_ne _ t)), Hecke.ofReal_cpow_eq N0, div_mul_eq_mul_div, mul_div_assoc]
      field_simp

variable {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z}

theorem induced (Λ : Labels N K) (hE : Equipped L) {η : Λ.group → ℂ} (c : IsChar 1 η) : (∃ n, IsChar n (ind η)) ∧
    ∃ β μ ε, ∃ Q : ℕ, HasRationalFunctionalEquation β μ Q ε ∧ ∀ᶠ p in cofinite, ∀ n ≥ 1, ind η (frob N p ^ n) = LanglandsGroupStatements.FunctorialLifts₂.ps n (β p) := by
  obtain ⟨ψ, hψ⟩ := Link.ST.Two.exists_hecke Λ hE η c
  obtain ⟨φ, pr, -, -, -, same⟩ := ψ.exists_primitive
  obtain ⟨μ, ε, e⟩ := hecke_eqn φ pr
  obtain ⟨ct, nm, mul⟩ := isChar_one_iff.1 c
  obtain ⟨F, eF, n, fr⟩ := Mod.induce Λ (φ := ⟨η, ct⟩) (γ := heckeCharacterSystem₂ φ) ⟨⟨1, c⟩, hψ.mono fun v h u f j => by
    have z : ψ.χ v.asIdeal ≠ 0 := h u f ▸ norm_ne_zero_iff.1 (nm u ▸ one_ne_zero)
    rw [heckeCharacterSystem₂, same _ (by_contra fun n => z (ψ.5 _ n)), ite_eq_right z, ← h u f]
    simp only [LanglandsGroupStatements.FunctorialLifts₂.ps, Multiset.map_singleton, Multiset.sum_singleton, ContinuousMap.coe_mk]
    induction j with
    | zero => simp [c.map_one]
    | succ j ih => rw [pow_succ, mul, ih, pow_succ]⟩
  rw [eF] at n fr
  refine ⟨n, down (heckeCharacterSystem₂ φ), μ, ε, _, (eqnApi.down K _ _ _ _ e.roots).1 e, fr.mono fun p h n hn => ?_⟩
  obtain ⟨_, -, -, w, hw, dn⟩ := CondK.above K p
  rw [(dn _).1, ← Mod.sm_eq_ps_of_mem_asIdeal _ hw]
  exact (h ⟨n, hn⟩).trans (LocalRootsTwistInduction.localSum_induced_eq _ p ⟨n, hn⟩).symm

variable (gal : Z →ₜ* GalQ) (E : IntermediateField ℚ Qbar) [NumberField E] [IsGalois ℚ E]

theorem zeta (Λ : Labels N E) (m : ∀ z, z ∈ Λ.group ↔ gal z ∈ E.fixingSubgroup) : ∀ᶠ p in cofinite, ∀ n ≥ 1,
    sm (ch 1 : Sys E) p n = if gal (frob N p ^ n) ∈ E.fixingSubgroup then Module.finrank ℚ E else 0 := by
  obtain ⟨F, eF, -, fr⟩ := Mod.induce Λ (φ := 1) (γ := ch 1) ⟨⟨1, isChar_one_iff.2 ⟨continuous_const, by simp, by simp⟩⟩, .of_forall fun v u f j => by
    simp [LanglandsGroupStatements.FunctorialLifts₂.ps, ch]⟩
  refine fr.mono fun p h n hn => (h ⟨n, hn⟩).symm.trans ?_
  have nm : E.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois E).2 inferInstance
  have : Λ.group.FiniteIndex := ⟨Λ.3 ▸ Module.finrank_pos.ne'⟩
  let := Fintype.ofFinite (Z ⧸ Λ.group)
  have k (x z : Z) : x⁻¹ * z * x ∈ Λ.group ↔ gal z ∈ E.fixingSubgroup := by
    rw [m, map_mul, nm.mem_comm_iff, ← map_mul, mul_inv_cancel_left]
  simp only [eF, ind, k, ContinuousMap.one_apply, dite_eq_ite, finsum_eq_sum_of_fintype, Finset.sum_const, ← Λ.3, Subgroup.index, PNat.mk_coe]
  split_ifs <;> simp

theorem mem_iff (H : Subgroup Gal(E/ℚ)) (σ : GalQ) :
    σ ∈ (IntermediateField.lift (IntermediateField.fixedField H)).fixingSubgroup ↔ AlgEquiv.restrictNormalHom E σ ∈ H := by
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  simp only [IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h x hx => Subtype.ext ((AlgEquiv.restrictNormalHom_apply E σ x).trans (h _ ⟨x, hx, rfl⟩)), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  exact (AlgEquiv.restrictNormalHom_apply E σ x).symm.trans (congrArg Subtype.val (h x hx))

theorem exists_functionalEquation_induced_character (hE : Equipped L) (on : Function.Surjective gal) (H : Subgroup Gal(E/ℚ)) (Λ : Labels N K)
    (m : ∀ z, z ∈ Λ.group ↔ AlgEquiv.restrictNormalHom E (gal z) ∈ H) (l : H →* ℂ) (F : Gal(E/ℚ) → ℂ)
    (h : ∀ g, Nat.card H * F g = ∑ x : Gal(E/ℚ), if h : x⁻¹ * g * x ∈ H then l ⟨_, h⟩ else 0) : IsChar H.index (fun z => F (AlgEquiv.restrictNormalHom E (gal z))) ∧
      ∃ β μ ε, ∃ Q : ℕ, HasRationalFunctionalEquation β μ Q ε ∧ ∀ᶠ p in cofinite, ∀ n ≥ 1, F (AlgEquiv.restrictNormalHom E (gal (frob N p ^ n))) = LanglandsGroupStatements.FunctorialLifts₂.ps n (β p) := by
  have c0 : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let π : Z →* Gal(E/ℚ) := (AlgEquiv.restrictNormalHom E).comp gal.toMonoidHom
  have e (z) : F (AlgEquiv.restrictNormalHom E (gal z)) = ind (fun u : Λ.group => l ⟨π u, (m u).1 u.2⟩) z :=
    mul_left_cancel₀ c0 ((h _).trans (ind_sum π ((AlgEquiv.restrictNormalHom_surjective _).comp on) m l z).symm)
  obtain ⟨⟨n, c⟩, r⟩ := induced Λ hE (η := fun u => l ⟨π u, (m u).1 u.2⟩) (isChar_one_iff.2 ⟨continuous_of_discreteTopology.comp
    ((((InfiniteGalois.restrictNormalHom_continuous E).comp gal.continuous).comp continuous_subtype_val).subtype_mk _),
    fun u => (l.isOfFinOrder (isOfFinOrder_of_finite _)).norm_eq_one, fun g k => by rw [← map_mul]; exact congrArg l (Subtype.ext (map_mul π _ _))⟩)
  simp only [e]
  refine ⟨?_, r⟩
  obtain rfl : n = H.index := by
    have := h 1
    rw [show F 1 = n by rw [← c.map_one, ← e, map_one, map_one], Finset.sum_congr rfl (g := fun _ => 1) fun x _ => by
      rw [dite_eq_left (by simp), ← map_one l]; exact congrArg l (Subtype.ext (by simp))] at this
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← H.card_mul_index, nsmul_one, Nat.cast_mul] at this
    exact_mod_cast mul_left_cancel₀ c0 this
  exact c

end GeneralLinearForms.ClassicalNewforms.RationalAutomorphy
