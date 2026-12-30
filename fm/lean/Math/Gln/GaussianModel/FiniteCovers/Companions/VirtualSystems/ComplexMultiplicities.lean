import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.ClassFunctionModule
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Conjugates

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
open GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Systems Filter Set Matrix Function
open Relations (Rationality mem_bot_of_fixed fixed_of_mem_bot)
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {χ x : GalQ → ℚ_[ℓ]} {σ : GalQ} {I : Type} [Fintype I]

variable (ι χ I) in
structure Parts where
  integral : Integral χ
  u : I → GalQ → ℂ
  m : I → ℂ
  injective : Injective u
  irr (i) : IsIrr ⊤ (u i)
  ne (i) : m i ≠ 0
  eq : along ι χ = ∑ i, m i • u i

namespace Parts
variable (S : Parts ι χ I) {a a' : I → ℂ}

def tr (σ : GalQ) (i : I) : ℂ := S.m i * S.u i σ

def rat : Submodule ℚ (I → ℂ) where
  carrier := {a | ∀ σ, FrobPow χ σ → a ⬝ᵥ S.tr σ ∈ (⊥ : IntermediateField ℚ ℂ)}
  zero_mem' := by simp
  add_mem' h k σ f := by rw [add_dotProduct]; exact add_mem (h σ f) (k σ f)
  smul_mem' q _ h σ f := by rw [smul_dotProduct]; exact IntermediateField.smul_mem _ (h σ f)

def BelongsToCentralElement (x : GalQ → ℚ_[ℓ]) (a : I → ℂ) : Prop := ∀ σ, ι (x σ) = a ⬝ᵥ S.tr σ

theorem sum_eq (a : I → ℂ) : (a ⬝ᵥ S.tr ·) = ∑ i, (a i * S.m i) • S.u i := by ext; simp [dotProduct, tr, mul_assoc]

theorem is_one : S.BelongsToCentralElement χ 1 := fun σ => by simpa [dotProduct, tr] using congrFun S.eq σ

theorem exists_project (i) : ∃ e : MonoidAlgebra ℂ (⊤ : Subgroup GalQ), ∀ y : I → GalQ → ℂ, (∀ j, y j ∈ translates ⊤ (S.u j)) → shift e (∑ j, y j) = y i := by
  obtain ⟨e, one, zero⟩ := (S.irr i).exists_shift (Finset.univ.1.map S.u)
  refine ⟨e, fun y m => ?_⟩
  rw [map_sum, Fintype.sum_eq_single i fun j n => (S.irr j).isChar.shift_eq_zero (zero _ (by simp) (S.irr j) (S.injective.ne n)) (m j),
    (S.irr i).isChar.shift_eq_smul (c := 1) (by simpa) (m i), one_smul]

theorem u_mem (i) : S.u i ∈ translates ⊤ (along ι χ) := have ⟨e, h⟩ := S.exists_project i
  (Submodule.smul_mem_iff _ (S.ne i)).1 (mem_translates.2 ⟨e, by rw [S.eq, h _ fun _ => Submodule.smul_mem _ _ self_mem_translates]⟩)

theorem shift_u {c : MonoidAlgebra ℂ (⊤ : Subgroup GalQ)} (h : shift c (along ι χ) = (a ⬝ᵥ S.tr ·)) (i) : shift c (S.u i) = a i • S.u i := by
  obtain ⟨e, k⟩ := S.exists_project i
  replace h := congrArg (shift e) h
  rw [S.eq, map_sum, sum_eq, k _ fun _ => shift_mem (Submodule.smul_mem _ _ self_mem_translates) c,
    k _ fun _ => Submodule.smul_mem _ _ self_mem_translates, map_smul, mul_comm, mul_smul] at h
  exact smul_right_injective _ (S.ne i) h

theorem mem_inf (a : I → ℂ) : (a ⬝ᵥ S.tr ·) ∈ translates ⊤ (along ι χ) ⊓ classes ℂ ⊤ :=
  S.sum_eq a ▸ sum_mem fun i _ => Submodule.smul_mem _ _ ⟨S.u_mem i, (S.irr i).isChar.mem_classes⟩

variable {S} in
theorem BelongsToCentralElement.mem (h : S.BelongsToCentralElement x a) : x ∈ translates ⊤ χ ⊓ classes ℚ_[ℓ] ⊤ :=
  have ⟨t, c⟩ : along ι x ∈ _ := mem_of_eq_of_mem (funext h) (SetLike.mem_coe.2 (S.mem_inf a))
  ⟨(Submodule.span_eq _).le ((along_mem_span ι).1 ((translates_along ι χ).le t)), mem_classes_top.2 fun g σ => ι.injective (c.2 g trivial σ)⟩

variable {S} in
theorem BelongsToCentralElement.nsmul (h : S.BelongsToCentralElement x a) (n : ℕ) : S.BelongsToCentralElement (n • x) (n • a) := fun σ => by rw [Pi.smul_apply, map_nsmul, h, smul_dotProduct]

theorem exists_central (h : x ∈ translates ⊤ χ ⊓ classes ℚ_[ℓ] ⊤) : ∃ a, S.BelongsToCentralElement x a := by
  have c : IsChar ⊤ (∑ i, S.u i) := .sum fun i _ => (S.irr i).isChar
  have p : (parts ⊤ (∑ i, S.u i) : Set _) = range S.u := by
    ext; simp [Systems.pieces_sum fun i _ => (S.irr i).isChar, (S.irr _).pieces_eq, Multiset.mem_sum, eq_comm]
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (x := along ι x)).1 <| p ▸ (Characters.inf_classes c le_rfl).le
    ⟨translates_le_of_mem (S.eq ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (c.mem_translates (mem_parts.1 (p.ge ⟨i, rfl⟩)))) (along_mem ι h.1),
      mem_classes_top.2 fun g σ => congrArg ι (h.2.2 g trivial σ)⟩
  exact ⟨a / S.m, congrFun (e.symm.trans ((S.sum_eq _).trans (by simp [S.ne])).symm)⟩

theorem ext_tr (h : ∀ σ, FrobPow χ σ → a ⬝ᵥ S.tr σ = a' ⬝ᵥ S.tr σ) : a = a' := by
  have adic (a) := mem_adic_of_mem_translates (mem_adic (ι := ι) S.integral.continuous) (S.mem_inf a).1
  have e := eq_of_adic (adic a) (adic a') ((usual_of_eventually S.integral.good).mono fun p g σ f => h σ (frobPow g f))
  have i : LinearIndependent ℂ S.u := (Characters.independent ⊤).comp (fun i => ⟨_, S.irr i⟩) fun _ _ e => S.injective congr(($e).1)
  rw [sum_eq, sum_eq] at e
  exact funext fun u => mul_right_cancel₀ (S.ne u) (Fintype.linearIndependent_iffₛ.1 i _ _ e u)

theorem exists_basis : ∃ b : Module.Basis I ℂ (I → ℂ), ∀ j, ∃ σ, FrobPow χ σ ∧ ∀ a, b.repr a j = a ⬝ᵥ S.tr σ := by
  classical
  have sp : ⊤ ≤ Submodule.span ℂ {φ : Module.Dual ℂ (I → ℂ) | ∃ σ, FrobPow χ σ ∧ ∀ a, φ a = a ⬝ᵥ S.tr σ} :=
    (Submodule.span_eq_top_of_ne_zero fun a n => by
      contrapose! n
      exact S.ext_tr fun σ f => (n ((dotProductBilin ℂ ℂ).flip (S.tr σ)) ⟨σ, f, fun _ => rfl⟩).trans (zero_dotProduct _).symm).ge
  let b := (Module.Basis.ofSpan sp).dualBasis.map (Module.evalEquiv ℂ _).symm
  refine ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun j => ?_⟩
  simpa [b] using Module.Basis.ofSpan_subset sp ⟨(b.indexEquiv (Pi.basisFun ..)).symm j, rfl⟩

def basis : Module.Basis I ℂ (I → ℂ) := S.exists_basis.choose

theorem basis_spec (j) : ∃ σ, FrobPow χ σ ∧ ∀ a, S.basis.repr a j = a ⬝ᵥ S.tr σ := S.exists_basis.choose_spec j

theorem repr_mem (h : a ∈ S.rat) (j) : S.basis.repr a j ∈ (⊥ : IntermediateField ℚ ℂ) := have ⟨σ, f, e⟩ := S.basis_spec j; e a ▸ h σ f

theorem one_mem : 1 ∈ S.rat := fun σ f => have ⟨q, e⟩ := S.integral.rational σ f; ⟨q, by simp [← S.is_one σ, ← e]⟩

theorem exists_is (h : ∀ j, S.basis.repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) : ∃ x, S.BelongsToCentralElement x a := by
  let _ := ι.toAlgebra
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ_[ℓ] ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ι.injective)
  obtain ⟨t, c⟩ := S.mem_inf a
  obtain ⟨a', i⟩ := S.exists_central ⟨(Submodule.span_eq _).le (comp_mem_span ((translates_along ι χ).le t) φ),
    mem_classes_top.2 fun g σ => congrArg φ (c.2 g trivial σ)⟩
  suffices a' = a from ⟨_, this ▸ i⟩
  refine S.basis.ext_elem fun j => ?_
  obtain ⟨σ, -, r⟩ := S.basis_spec j
  obtain ⟨q, hq : (q : ℂ) = _⟩ := h j
  rw [r a', ← i, Function.comp, ← r, ← hq, ← map_ratCast ι]
  exact congr(ι ($l q))

theorem eigen_le : ∃ C : ℕ, ∀ {p F}, IsGood ℓ χ p → IsFrobenius p F → ∀ i, ∀ z ∈ eigen (S.u i) F, IsIntegral ℤ z ∧ ‖z‖ ≤ p ^ C := by
  refine S.integral.poly.imp fun C h p F g f i z m => ?_
  obtain ⟨Q, q, k⟩ := h p g
  suffices Polynomial.aeval z Q = 0 from ⟨⟨Q, q.1, this⟩, q.4 z (Polynomial.mem_aroots.2 ⟨q.1.ne_zero, this⟩)⟩
  have e := S.shift_u (a := 0) (((k F f).along ι).trans (by ext; simp)) i
  obtain ⟨d, ρ, irr, hρ⟩ := S.irr i
  rw [← hρ, shift_char, Pi.zero_apply, zero_smul] at e
  replace e := (Polynomial.aeval_algHom_apply ((alg ρ).restrictScalars ℤ) _ Q).trans (isSemisimple_iff.1 irr.semisimple _ e)
  rw [← hρ, eigen_char ρ ⟨F, trivial⟩] at m
  have := NeZero.of_pos irr.1
  have := spectrum.subset_polynomial_aeval _ (Q.map (algebraMap ℤ ℂ)) ⟨z, mem_spectrum_of_isRoot_charpoly (Polynomial.isRoot_of_mem_roots m), rfl⟩
  simp only [AlgHom.coe_restrictScalars', alg_single, one_smul] at e
  simpa only [Polynomial.aeval_map_algebraMap, e, spectrum.zero_eq, Polynomial.eval_map_algebraMap, mem_singleton_iff] using this

theorem isIntegral_u (h : FrobPow χ σ) (i) : IsIntegral ℤ (S.u i σ) := by
  obtain ⟨p, F, j, g, f, rfl⟩ := h
  rw [(S.irr i).isChar.apply_pow trivial]
  exact .multiset_sum (Multiset.forall_mem_map_iff.2 fun z m => (S.eigen_le.choose_spec g f i z m).1.pow j)

theorem isIntegral_mul (h : ∀ j, S.basis.repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (i) : IsIntegral ℚ (a i * S.m i) := by
  let A := algebraicClosure ℚ ℂ
  obtain ⟨φ, l⟩ := (Algebra.linearMap A ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  suffices (fun i => (φ (a i * S.m i)).1 / S.m i) = a from (div_eq_iff (S.ne i)).1 (congrFun this i) ▸ (φ _).2
  refine S.basis.ext_elem fun j => ?_
  obtain ⟨σ, f, r⟩ := S.basis_spec j
  refine .trans ?_ congr(($l ⟨_, bot_le (a := A) (h j)⟩).1)
  change _ = (φ (S.basis.repr a j)).1
  simp only [r, dotProduct, map_sum, IntermediateField.coe_sum, tr, ← mul_assoc, div_mul_cancel₀ _ (S.ne _)]
  simp only [mul_comm _ (S.u ..)]
  exact Finset.sum_congr rfl fun i _ => congr($(φ.map_smul ⟨_, (S.isIntegral_u f i).tower_top⟩ (a i * S.m i)).1).symm

theorem isIntegral_m (i) : IsIntegral ℚ (S.m i) := by simpa using S.isIntegral_mul (S.repr_mem S.one_mem) i

theorem isIntegral_tr (h : FrobPow χ σ) (i) : IsIntegral ℚ (S.tr σ i) := (S.isIntegral_m i).mul (S.isIntegral_u h i).tower_top

theorem isIntegral_of_repr (h : ∀ j, S.basis.repr a j ∈ (⊥ : IntermediateField ℚ ℂ)) (i) : IsIntegral ℚ (a i) := by
  simpa [S.ne] using (S.isIntegral_mul h i).mul (S.isIntegral_m i).inv

variable {S} in
theorem BelongsToCentralElement.algebraic (h : S.BelongsToCentralElement x a) (alg : ∀ i, IsIntegral ℚ (a i)) (σ) (f : FrobPow χ σ) : IsAlgebraic ℚ (x σ) :=
  ((isIntegral_algHom_iff ι.toRatAlgHom ι.injective).1 (by
    rw [RingHom.toRatAlgHom_apply, h]; exact .sum _ fun i _ => (alg i).mul (S.isIntegral_tr f i))).isAlgebraic

variable {S} in
theorem BelongsToCentralElement.rational (h : S.BelongsToCentralElement x a) : Rational χ x ↔ a ∈ S.rat := forall₂_congr fun σ _ => exists_congr fun q => by
  rw [← ι.injective.eq_iff, h, map_ratCast]; rfl

variable {S} in
theorem BelongsToCentralElement.small (h : S.BelongsToCentralElement x a) (r : a ∈ S.rat) : ∃ d : ℕ, d ≠ 0 ∧ Small χ (d • x) := by
  obtain ⟨d, d0, int⟩ : ∃ d : ℕ, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d • (a i * S.m i)) := by
    choose d n k using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (S.isIntegral_mul (S.repr_mem r) i).isAlgebraic).exists_integral_multiple
    refine ⟨(∏ i, d i).natAbs, Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => n i), fun i => ?_⟩
    obtain ⟨c, e⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
    rw [← natCast_zsmul, e, mul_comm, mul_smul]
    exact (k i).zsmul c
  obtain ⟨C, le⟩ := S.eigen_le
  refine ⟨d, d0, small_of_le (∑ i, ‖d • (a i * S.m i)‖ * dim (S.u i)) C fun p F g f => ?_⟩
  have e : ι ((d • x) F) = ∑ i, d • (a i * S.m i) * S.u i F := by rw [h.nsmul]; simp [dotProduct, tr, mul_assoc]
  obtain ⟨n, hn⟩ := (e ▸ IsIntegral.sum _ fun i _ => (int i).mul (S.isIntegral_u (frobPow g f) i) : IsIntegral ℤ (ι ((d • x) F))).exists_int_iff_exists_rat.1
    (h.nsmul d F ▸ Exists.imp (fun _ => Eq.symm) (nsmul_mem r d _ (frobPow g f)))
  refine ⟨n, ι.injective (by rw [hn, map_intCast]), ?_⟩
  rw [← Complex.norm_intCast, ← hn, e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun i _ => by grw [norm_mul, (S.irr i).isChar.norm_le trivial fun z m => (le g f i z m).2, mul_assoc]

variable [Rationality ℓ]

theorem basis_mem (j) : S.basis j ∈ S.rat := by
  classical
  have h (i) : S.basis.repr (S.basis j) i ∈ (⊥ : IntermediateField ℚ ℂ) := by simp [Finsupp.single_apply, apply_ite]
  generalize S.basis j = a at h
  obtain ⟨x, is⟩ := S.exists_is h
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ ℚ_[ℓ]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨y, m, e⟩ := S.integral.coordinate is.mem (is.algebraic (S.isIntegral_of_repr h)) φ
  obtain ⟨a', is'⟩ := S.exists_central m
  suffices a' = a from this ▸ is'.rational.1 fun σ f => ⟨_, (e σ f).symm⟩
  refine S.basis.ext_elem fun j => ?_
  obtain ⟨σ, f, r⟩ := S.basis_spec j
  obtain ⟨q, hq : (q : ℂ) = _⟩ := h j
  rw [r, r, ← is, ← is', e σ f, show x σ = q from ι.injective (by rw [is, map_ratCast, hq, r])]
  exact congr(ι ($l q : ℚ))

theorem mul_mem (h : a ∈ S.rat) (h' : a' ∈ S.rat) : a * a' ∈ S.rat := by
  obtain ⟨x, is⟩ := S.exists_is (S.repr_mem h)
  obtain ⟨y, is'⟩ := S.exists_is (S.repr_mem h')
  obtain ⟨d, d0, small⟩ := is.small h
  obtain ⟨c, e⟩ := mem_translates.1 (is.nsmul d).mem.1
  have act := S.shift_u ((shift_along (ι := ι) c).symm.trans (e ▸ funext (is.nsmul d)))
  have key : S.BelongsToCentralElement (shift c y) (d • (a * a')) := congrFun <| (shift_along (ι := ι) c).trans <| by
    rw [show along ι y = _ from funext is', sum_eq, sum_eq, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, act, smul_smul]; congr 1; simp; ring
  rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ) |>.2 d0), Nat.cast_smul_eq_nsmul]
  exact key.rational.1 (S.integral.rational_shift (e ▸ small) is'.mem (is'.rational.2 h') key.mem.2
    (key.algebraic fun i => ((S.isIntegral_of_repr (S.repr_mem h) i).mul (S.isIntegral_of_repr (S.repr_mem h') i)).nsmul d))

theorem exists_perm (τ : ℂ ≃+* ℂ) : ∃ π : Equiv.Perm I, ∀ i σ, FrobPow χ σ → τ (S.tr σ i) = S.tr σ (π i) := by
  have (u : I) : ∃ v, ∀ a ∈ S.rat, a v = τ (a u) := by
    let ψ := S.basis.constr ℂ fun j => τ (S.basis j u)
    have e {a} (h : a ∈ S.rat) : ψ a = τ (a u) := by
      conv_rhs => rw [← S.basis.sum_repr a, Finset.sum_apply, map_sum]
      simp [ψ, fixed_of_mem_bot (S.repr_mem h _)]
    obtain ⟨v, h⟩ := (AlgHom.ofLinearMap ψ ((e S.one_mem).trans τ.map_one) ((LinearMap.map_mul_iff ψ).2 (LinearMap.ext_basis S.basis S.basis
      fun i j => by simp [e (S.basis_mem _), e (S.mul_mem (S.basis_mem i) (S.basis_mem j))]))).eq_piEvalAlgHom
    exact ⟨v, fun a m => congr($h a).symm.trans (e m)⟩
  choose π h using this
  classical
  have inj : Injective π := fun u v e => by
    have := S.basis.ext (f₁ := .proj (R := ℂ) u) (f₂ := .proj v) fun j => τ.injective (by simp [← h _ _ (S.basis_mem j), e])
    by_contra n
    simpa [n] using congr($this (Pi.single v 1))
  refine ⟨.ofBijective π inj.bijective_of_finite, fun u σ f => ?_⟩
  have := S.basis.ext (f₁ := ∑ u, τ (S.tr σ u) • LinearMap.proj (R := ℂ) (π u)) (f₂ := (dotProductBilin ℂ ℂ).flip (S.tr σ)) fun j =>
    .trans (by simp [dotProduct, h _ _ (S.basis_mem j), mul_comm]) (fixed_of_mem_bot (S.basis_mem j σ f) τ)
  have := congr($this (Pi.single (π u) 1))
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.single_apply, inj.eq_iff] at this
  simpa using this

theorem inv_mem : (S.tr 1)⁻¹ ∈ S.rat := fun σ f =>
  have one : FrobPow χ 1 := have ⟨p, F, _, g, f, _⟩ := f; ⟨p, F, 0, g, f, rfl⟩
  mem_bot_of_fixed (.sum _ fun i _ => (S.isIntegral_tr one i).inv.mul (S.isIntegral_tr f i)) fun τ =>
    have ⟨π, h⟩ := S.exists_perm τ
    (map_sum ..).trans (Fintype.sum_equiv π _ _ fun i => by simp [h _ _ f, h _ _ one])

theorem isMotive (i) : IsMotive ι ⊤ (S.u i) := by
  let N := ∏ i, dim (S.u i)
  have N0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (S.irr i).dim_pos.ne'
  choose k hk using fun i => show dim (S.u i) ∣ N from Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have r := nsmul_mem S.inv_mem N
  obtain ⟨x, is⟩ := S.exists_is (S.repr_mem r)
  have e : along ι x = ∑ i, k i • S.u i := (funext is).trans <| (S.sum_eq _).trans <| Finset.sum_congr rfl fun i _ => by
    rw [← Nat.cast_smul_eq_nsmul ℂ (k i), Pi.smul_apply, hk i]; congr 1
    have := S.ne i; have := (S.irr i).one_ne_zero
    simp [tr, (S.irr i).isChar.cast_dim, field]
  have c (i) (_ : i ∈ Finset.univ) := (S.irr i).isChar.nsmul (k i)
  obtain ⟨n, n0, char⟩ := exists_isChar (x := x) ι (e ▸ IsChar.sum c)
  obtain ⟨d, d0, C, small⟩ := is.small r
  have mem := ((is.nsmul d).nsmul n).mem.1
  have good := S.integral.good
  refine ⟨_, isSystem_iff.2 ⟨n • d • x, ⟨isOpen_univ, smul_comm d n x ▸ char.nsmul d, continuous_of_mem_translates mem S.integral.continuous,
    good.mono fun _ g q => (g q).of_mem_translates mem, nsmul_mem (show _ ∈ smalls from ⟨C, (usual_of_eventually good).mono fun p g F f =>
      (small p F g f).imp fun _ h => ⟨h.1, by have := h.2; exact_mod_cast this⟩⟩) n⟩, rfl⟩, ?_⟩
  rw [smul_smul, map_nsmul, e, (IsChar.sum c).pieces_nsmul, Systems.pieces_sum c, Multiset.mem_nsmul_of_ne_zero (mul_ne_zero n0 d0), Multiset.mem_sum]
  refine ⟨i, by simp, ?_⟩
  rw [(S.irr i).isChar.pieces_nsmul, (S.irr i).pieces_eq, Multiset.mem_nsmul_of_ne_zero (right_ne_zero_of_mul (hk i ▸ N0)), Multiset.mem_singleton]

end FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual.Parts
