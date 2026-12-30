import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.TranslateRepresentation
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.RationalCentralElements
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual
open GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Systems Filter Set Matrix Module Polynomial Submodule
open Relations (fn fn_coe fn_apply exists_multiple Rationality)
open Proof (combine combine_apply)

section
variable {G K : Type} [Group G] [Field K] {x y : G → K} {g : G} {Q Q' : ℤ[X]}

def Kills (x : G → K) (g : G) (Q : ℤ[X]) : Prop := shift (H := ⊤) (aeval (.single ⟨g, trivial⟩ 1) Q) x = 0

theorem kills_iff : Kills x g Q ↔ ∀ σ, ∑ i ∈ .range (Q.natDegree + 1), Q.coeff i * x (σ * g ^ i) = 0 := by
  simp only [Kills, aeval_eq_sum_range, map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, funext_iff]
  simp

theorem Kills.along (h : Kills x g Q) (ι : K →+* ℂ) : Kills (along ι x) g Q := kills_iff.2 fun σ => by simpa using congrArg ι (kills_iff.1 h σ)

theorem Kills.add (h : Kills x g Q) (k : Kills y g Q') : Kills (x + y) g (Q * Q') := by
  unfold Kills at *
  rw [map_add]; nth_rw 1 [mul_comm]; simp [h, k]

end

variable {ℓ p : ℕ} [Fact ℓ.Prime] {χ x y : GalQ → ℚ_[ℓ]} {M : Coefs ℓ} {σ : GalQ}

def FrobPow (χ : GalQ → ℚ_[ℓ]) (σ : GalQ) : Prop := ∃ (p : ℕ) (F : GalQ) (j : ℕ), IsGood ℓ χ p ∧ IsFrobenius p F ∧ F ^ j = σ

theorem frobPow (g : IsGood ℓ χ p) (f : IsFrobenius p σ) : FrobPow χ σ := ⟨p, σ, 1, g, f, pow_one σ⟩

def Rational (χ x : GalQ → ℚ_[ℓ]) : Prop := ∀ σ, FrobPow χ σ → ∃ q : ℚ, q = x σ

def Small (χ x : GalQ → ℚ_[ℓ]) : Prop := ∃ C : ℕ, ∀ p F, IsGood ℓ χ p → IsFrobenius p F → ∃ n : ℤ, x F = n ∧ |(n : ℝ)| ≤ p ^ C

theorem small_of_le (B : ℝ) (C : ℕ) (h : ∀ p F, IsGood ℓ χ p → IsFrobenius p F → ∃ n : ℤ, x F = n ∧ |(n : ℝ)| ≤ B * p ^ C) : Small χ x := by
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt B one_lt_two
  refine ⟨j + C, fun p F g f => (h p F g f).imp fun n k => ⟨k.1, ?_⟩⟩
  grw [k.2, l, pow_add]; gcongr; exact mod_cast g.prime.two_le

theorem Small.nsmul (h : Small χ x) (j : ℕ) : Small χ (j • x) := have ⟨C, h⟩ := h
  small_of_le j C fun p F g f => have ⟨n, e, l⟩ := h p F g f; ⟨j * n, by simp [e], by grw [← l]; simp⟩

structure SmallPoly (ℓ C p : ℕ) (Q : ℤ[X]) : Prop where
  monic : Q.Monic
  natDegree_le : Q.natDegree ≤ C
  not_dvd : ¬(ℓ : ℤ) ∣ Q.coeff 0
  norm_le : ∀ z ∈ Q.aroots ℂ, ‖z‖ ≤ p ^ C

structure Integral (χ : GalQ → ℚ_[ℓ]) : Prop where
  ne : χ ≠ 0
  continuous : Continuous χ
  finite : FiniteDimensional ℚ_[ℓ] (translates ⊤ χ)
  conj : χ ∈ classes ℚ_[ℓ] ⊤
  good : ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ χ p
  rational : Rational χ χ
  small : Small χ χ
  poly : ∃ C, ∀ p, IsGood ℓ χ p → ∃ Q, SmallPoly ℓ C p Q ∧ ∀ F, IsFrobenius p F → Kills χ F Q

def IsModuleOfClassFunction (M : Coefs ℓ) (χ : GalQ → ℚ_[ℓ]) : Prop := ∀ σ, ((M.form 0 σ ⬝ᵥ M.f : ℤ_[ℓ]) : ℚ_[ℓ]) = χ σ

namespace IsModuleOfClassFunction
variable (o : IsModuleOfClassFunction M χ)
include o

theorem fn_f : fn M 0 (M.f ·) = χ := funext fun σ => (fn_coe ..).trans (o σ)

theorem range_fn : LinearMap.range (fn M 0) = translates ⊤ χ := by
  have e (g) : fn M 0 ((M.act g *ᵥ M.f) ·) = fun σ => χ (σ * g) := funext fun σ => by
    rw [fn_coe, ← o, dotProduct_mulVec]; simp [Coefs.form]
  refine le_antisymm ?_ (translates_le.2 fun g _ => ⟨_, e g⟩)
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, y, z, h⟩ := exists_multiple x
  rw [← smul_mem_iff _ (Nat.cast_ne_zero (R := ℚ_[ℓ]) |>.2 z), Nat.cast_smul_eq_nsmul, ← map_nsmul, ← h]
  exact span_le (p := (((translates ⊤ χ).comap (fn M 0)).restrictScalars ℤ_[ℓ]).comap ((Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft _)).2
    (range_subset_iff.2 fun g => by exact mem_of_eq_of_mem (s := translates ⊤ χ) (e g) (translate_mem _ (Subgroup.mem_top g))) (M.span_f.ge (x := y) trivial)

theorem aeval_eq_zero (c : χ ∈ classes ℚ_[ℓ] ⊤) {Q} (h : Kills χ σ Q) : aeval (M.act σ) Q = 0 := by
  refine toLin'.map_eq_zero_iff.1 (LinearMap.ext_on_range M.span_f fun g => M.faithful _ fun τ => PadicInt.coe_eq_zero.1 ?_)
  have e (j : ℕ) : (M.type 0 ᵥ* M.act τ ⬝ᵥ (M.act σ ^ j) *ᵥ M.act g *ᵥ M.f : ℤ_[ℓ]) = χ (g * τ * σ ^ j) := by
    rw [mul_assoc, c.2 g trivial, ← o]; simp [Coefs.form, dotProduct_mulVec, mul_assoc]
  simp only [toLin'_apply, aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  simpa only [zsmul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast, e] using kills_iff.1 h (g * τ)

theorem good_iff (c : χ ∈ classes ℚ_[ℓ] ⊤) : M.Good p ↔ IsGood ℓ χ p :=
  ⟨fun g => ⟨g.1, g.2, fun τ m σ => by simp [← o _, Coefs.form, g.3 τ m]⟩, fun g => ⟨g.1, g.2, fun τ m => by
    have := o.aeval_eq_zero c (σ := τ) (Q := X - 1) (funext fun σ => by simp [g.3 m σ])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this⟩⟩

end IsModuleOfClassFunction

namespace Integral
variable (h : Integral χ)
include h

theorem ext (c : Continuous x) (c' : Continuous y) (e : ∀ p F, IsGood ℓ χ p → IsFrobenius p F → x F = y F) : x = y :=
  c.ext_on (Densities.chebotarev (usual_of_eventually h.good)) c' fun F ⟨p, _, g, f⟩ => e p F g f

theorem exists_basis : ∃ s, ∃ b : GalQ → Fin s → ℤ_[ℓ], Function.Injective (combine b) ∧
    span ℤ_[ℓ] (range fun i σ => (b σ i : ℚ_[ℓ])) = span _ (range fun g σ => χ (σ * g)) := by
  set N := span ℤ_[ℓ] (range fun g σ => χ (σ * g))
  obtain ⟨_, s⟩ := h.small
  have one : ∀ σ, ‖χ σ‖ ≤ 1 := (Densities.chebotarev (usual_of_eventually h.good)).induction
    (fun σ ⟨_, _, g, f⟩ => let ⟨a, e, _⟩ := s _ σ g f; e ▸ Padic.norm_int_le_one a) (isClosed_le h.continuous.norm continuous_const)
  let j := (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ]).compLeft GalQ
  have inj : Function.Injective j := Subtype.val_injective.comp_left
  have e : (N.comap j).map j = N := map_comap_eq_self (span_le.2 (range_subset_iff.2 fun g => ⟨fun σ => ⟨_, one (σ * g)⟩, rfl⟩))
  have sp : span ℚ_[ℓ] N = translates ⊤ χ := by simp [N, translates]
  have := h.finite
  obtain ⟨F, l⟩ := Finset.exists_inf_le fun σ => (LinearMap.proj σ ∘ₗ (translates ⊤ χ).subtype).ker
  have : Module.Finite ℤ_[ℓ] (N.comap j) := .of_injective (LinearMap.funLeft ℤ_[ℓ] ℤ_[ℓ] ((↑) : F → GalQ) ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun x z => Subtype.ext <| funext fun σ => Subtype.ext <|
      @l σ ⟨j x, sp.le (subset_span x.2)⟩ (mem_finsetInf.2 fun τ m => congrArg Subtype.val (congrFun z ⟨τ, m⟩))
  let B := finBasis ℤ_[ℓ] (N.comap j)
  refine ⟨_, fun σ i => (B i).1 σ, linearIndependent_iff_injective_fintypeLinearCombination.1 <|
    B.linearIndependent.map' (j ∘ₗ Submodule.subtype _) (LinearMap.ker_eq_bot.2 (inj.comp Subtype.val_injective)), .trans ?_ e⟩
  conv_rhs => rw [← map_subtype_top (N.comap j), ← B.span_eq, map_span, map_span, ← range_comp, ← range_comp]
  rfl

theorem exists_coefs : ∃ M : Coefs ℓ, IsModuleOfClassFunction M χ ∧ M.t = 0 := by
  obtain ⟨s, b, inj, sp⟩ := h.exists_basis
  set N := span ℤ_[ℓ] (range fun g σ => χ (σ * g))
  have r : (combine b).range = N := (Fintype.range_linearCombination ..).trans sp
  have mem i := sp.le (subset_span ⟨i, rfl⟩)
  have t i := (show span ℚ_[ℓ] N = translates ⊤ χ by simp [N, translates]).le (subset_span (mem i))
  have st g : N ≤ N.comap (LinearMap.funLeft _ _ (· * g)) := span_le.2 (range_subset_iff.2 fun g' => subset_span ⟨g * g', by ext; simp [mul_assoc]⟩)
  obtain ⟨A, e⟩ : ∃ A : GalQ → Matrix (Fin s) (Fin s) ℤ_[ℓ], ∀ σ g, b σ ᵥ* A g = b (σ * g) := by
    choose A e using fun g i => r.ge (st g (mem i))
    exact ⟨fun g => (of (A g))ᵀ, fun σ g => funext fun i => Subtype.ext ((combine_apply ..).symm.trans (congrFun (e g i) σ))⟩
  have u : Function.Injective fun (A : Matrix (Fin s) (Fin s) ℤ_[ℓ]) σ => b σ ᵥ* A := fun A B e =>
    ext_iff_mulVec.2 fun x => inj (funext fun σ => by simp only [combine_apply, dotProduct_mulVec, congrFun e σ])
  have c : Continuous b := continuous_pi fun i => continuous_induced_rng.2 (continuous_of_mem_translates (t i) h.continuous)
  obtain ⟨f, z⟩ := r.ge (subset_span ⟨1, rfl⟩)
  replace z σ : (b σ ⬝ᵥ f : ℤ_[ℓ]) = χ σ := by simpa [combine_apply] using congrFun z σ
  refine ⟨⟨s, ⟨⟨⟨A, u (by simp [e])⟩, fun _ _ => u (by simp [← vecMul_vecMul, e, mul_assoc])⟩, ?_⟩, ?_, f, ?_, 0, fun _ => b 1, ?_, fun x i => inj ?_⟩,
    fun σ => show (b 1 ᵥ* A σ ⬝ᵥ f : ℤ_[ℓ]) = χ σ by rw [e, z, one_mul], rfl⟩
  · have : CompactSpace (Matrix (Fin s) (Fin s) ℤ_[ℓ]) := Pi.compactSpace
    exact (Continuous.isClosedEmbedding (by fun_prop) u).continuous_iff.2 (by simp only [Function.comp_def, e]; fun_prop)
  · refine h.good.mono fun p g q σ m => u (funext fun τ => (e τ σ).trans ?_)
    exact (funext fun i => Subtype.ext (((g q).of_mem_translates (t i)).3 m τ)).trans (vecMul_one _).symm
  · refine map_injective_of_injective inj ?_
    rw [Submodule.map_top, r, map_span, ← range_comp]
    exact congrArg (span _ <| range ·) (funext₂ fun g σ => show combine b (A g *ᵥ f) σ = _ by rw [combine_apply, dotProduct_mulVec, e, z])
  · exact (linearIndependent_unique_iff (ι := Fin 1)).2 fun k => h.ne (funext fun σ => by rw [← z, ← one_mul σ, ← e]; simp [k])
  · ext σ; simpa [combine_apply, e] using (show b 1 ᵥ* A σ ⬝ᵥ x = 0 from i σ)

theorem integral (o : IsModuleOfClassFunction M χ) (s : ∀ i, Small χ (fn M i (M.f ·))) : M.Integral := by
  constructor
  · choose C s using s
    refine ⟨∑ i, C i, fun p σ g f i => ?_⟩
    obtain ⟨n, e, l⟩ := s i p σ ((o.good_iff h.conj).1 g) f
    have e : M.form i σ ⬝ᵥ M.f = n := Subtype.ext (by simpa [fn_coe] using e)
    simpa [Coefs.int, e] using l.trans (pow_le_pow_right₀ (mod_cast g.prime.pos) (Finset.single_le_sum (f := C) (by simp) (Finset.mem_univ i)))
  obtain ⟨C, poly⟩ := h.poly
  refine ⟨C * C + C, fun p g => (poly p ((o.good_iff h.conj).1 g)).imp fun Q ⟨q, k⟩ =>
    ⟨q.2.trans le_add_self, fun j => ?_, q.3, fun F f => o.aeval_eq_zero h.conj (k F f)⟩⟩
  have := coeff_le_of_roots_le (f := algebraMap ℤ ℂ) j q.1 (IsAlgClosed.splits _) q.4
  rw [coeff_map, eq_intCast, Complex.norm_intCast] at this
  have l : (p ^ C) ^ (Q.natDegree - j) * Q.natDegree.choose j ≤ p ^ (C * C + C) := by
    have := g.prime.pos
    grw [pow_add, pow_mul, Nat.sub_le, Nat.choose_le_two_pow, q.2, g.prime.two_le]
    all_goals first | exact Nat.one_le_pow _ _ this | norm_num
  exact Int.cast_le.1 (by simpa using this.trans (by exact_mod_cast l : _ ≤ (p : ℝ) ^ (C * C + C)) : ((_ : ℤ) : ℝ) ≤ _)

variable [Rationality ℓ]

theorem coordinates (o : IsModuleOfClassFunction M χ) (s : ∀ i, Small χ (fn M i (M.f ·))) {x} (c : ∀ i, fn M i x ∈ classes ℚ_[ℓ] ⊤)
    (alg : ∀ i σ, FrobPow χ σ → IsAlgebraic ℚ (fn M i x σ)) (φ : ℚ_[ℓ] →+ ℚ) : ∃ y, ∀ i σ, FrobPow χ σ → fn M i y σ = φ (fn M i x σ) := by
  obtain ⟨n, x', n0, e⟩ := exists_multiple x
  obtain ⟨y, k⟩ := Rationality.out (x := x') (h.integral o s) (fun i σ => .of_forall fun g => Subtype.ext <| by
    simp only [← fn_coe, e, map_nsmul, Pi.smul_apply, mul_assoc, (c i).2 g trivial, inv_mul_cancel, mul_one]) (fun ⟨p, F, g, ⟨F', f, m⟩, i, j⟩ => by
      rw [e, map_nsmul]
      convert (alg i _ ⟨p, F', j, (o.good_iff h.conj).1 g, f, rfl⟩).nsmul n using 1
      simp only [Pi.smul_apply, fn_apply, Coefs.form, map_pow, Relations.act_eq g m]) φ
  refine ⟨(n : ℚ_[ℓ])⁻¹ • y, ?_⟩
  rintro i _ ⟨p, F, j, g, f, rfl⟩
  have := k ⟨⟨p, g.prime⟩, F, (o.good_iff h.conj).2 g, f.mod, i, j⟩
  simp only [e, map_nsmul, Pi.smul_apply, Relations.Orbit.σ] at this
  simp [this, n0]

theorem coordinate (m : x ∈ translates ⊤ χ ⊓ classes ℚ_[ℓ] ⊤) (alg : ∀ σ, FrobPow χ σ → IsAlgebraic ℚ (x σ)) (φ : ℚ_[ℓ] →+ ℚ) :
    ∃ y ∈ translates ⊤ χ ⊓ classes ℚ_[ℓ] ⊤, ∀ σ, FrobPow χ σ → y σ = φ (x σ) := by
  obtain ⟨M, o, t⟩ := h.exists_coefs
  have z (i : M.TypeIndex) : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  obtain ⟨x, rfl⟩ := o.range_fn.ge m.1
  obtain ⟨y, e⟩ := h.coordinates o (x := x) (fun i => by rw [z i, o.fn_f]; exact h.small) (fun i => z i ▸ m.2) (fun i => z i ▸ alg) φ
  refine ⟨_, ⟨o.range_fn.le ⟨y, rfl⟩, mem_classes_top.2 fun g σ => ?_⟩, e 0⟩
  have c := Relations.continuous_fn 0 y
  simpa [mul_assoc] using congrFun (h.ext (x := fun σ => fn M 0 y (g * σ * g⁻¹)) (by fun_prop) c fun p F k f => by
    rw [e _ _ (frobPow k f), e _ _ (frobPow k (f.conj g)), mul_assoc, m.2.2 g trivial, inv_mul_cancel_right]) (σ * g)

theorem rational_shift {a : MonoidAlgebra ℚ_[ℓ] (⊤ : Subgroup GalQ)} (s : Small χ (shift a χ)) (m : x ∈ translates ⊤ χ ⊓ classes ℚ_[ℓ] ⊤)
    (r : Rational χ x) (c : shift a x ∈ classes ℚ_[ℓ] ⊤) (alg : ∀ σ, FrobPow χ σ → IsAlgebraic ℚ (shift a x σ)) : Rational χ (shift a x) := by
  by_cases const : ∃ z : ℚ_[ℓ], shift a χ = z • χ
  · obtain ⟨z, e⟩ := const
    have := mt (h.ext h.continuous continuous_zero) h.ne
    push Not at this
    obtain ⟨p, F, g, f, ne : χ F ≠ 0⟩ := this
    obtain ⟨n, hn, -⟩ := s.choose_spec p F g f
    obtain ⟨q, hq⟩ := h.rational F (frobPow g f)
    exact fun σ k => have ⟨q', hq'⟩ := r σ k; ⟨n / q * q', by simp [hq, hq', ← hn, e, shift_eq_smul h.conj e m.1, ne]⟩
  obtain ⟨M, o, -⟩ := h.exists_coefs
  obtain ⟨x, rfl⟩ := o.range_fn.ge m.1
  obtain ⟨n, v, n0, hv⟩ := exists_multiple (ℓ := ℓ) ((spread a).sum fun g t j => t * (M.form 0 g j : ℚ_[ℓ]))
  have key {y} (c : fn M 0 y ∈ classes ℚ_[ℓ] ⊤) (σ) : ∑ j, ((v ᵥ* M.act σ) j : ℚ_[ℓ]) * y j = n • shift a (fn M 0 y) σ := by
    have f (w : Fin M.s → ℤ_[ℓ]) : ∑ j, ((w ᵥ* M.act σ) j : ℚ_[ℓ]) * y j = (fun j => (w j : ℚ_[ℓ])) ⬝ᵥ (M.act σ).map (↑) *ᵥ y := by
      rw [dotProduct_mulVec]; simp [vecMul, dotProduct, PadicInt.coe_sum]; rfl
    rw [← convolve_spread c, f, hv, smul_dotProduct, Finsupp.sum, sum_dotProduct]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => (smul_dotProduct (spread a g) ..).trans ?_)
    simp [← f, fn_apply, Coefs.form]
  have keyf := key (o.fn_f ▸ h.conj)
  rw [o.fn_f] at keyf
  have ind : LinearIndependent ℤ_[ℓ] ![M.type 0, v] := LinearIndependent.pair_iff.2 fun s t e => by
    obtain rfl | t0 := eq_or_ne t 0
    · simpa [M.independent.ne_zero 0] using e
    refine (const ⟨-s / (t * n), funext fun σ => ?_⟩).elim
    have : s * χ σ + t * n • shift a χ σ = 0 := by
      have := congr(((($e ᵥ* M.act σ) ⬝ᵥ M.f : ℤ_[ℓ]) : ℚ_[ℓ]))
      simp only [add_vecMul, smul_vecMul, add_dotProduct, smul_dotProduct] at this
      rw [← keyf, ← o]; simpa [dotProduct, PadicInt.coe_sum, Coefs.form] using this
    have t0 : (t : ℚ_[ℓ]) ≠ 0 := by simpa
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] at this ⊢
    field_simp; linear_combination this
  let M' : Coefs ℓ := {M with t := 1, type := ![M.type 0, v], independent := ind}
  have e : fn M' (1 : Fin 2) x = n • shift a (fn M 0 x) := funext (key m.2)
  obtain ⟨φ, l⟩ := (Algebra.linearMap ℚ ℚ_[ℓ]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  obtain ⟨y, k⟩ := h.coordinates (M := M') (x := x) o
    (Fin.forall_fin_two.2 ⟨(congrArg _ o.fn_f).mpr h.small, (congrArg (Small χ) (funext keyf)).mpr (s.nsmul n)⟩)
    (Fin.forall_fin_two.2 ⟨m.2, mem_of_eq_of_mem (s := classes ℚ_[ℓ] (⊤ : Subgroup GalQ)) e (nsmul_mem c n)⟩)
    (Fin.forall_fin_two.2 ⟨fun σ f => (congrArg _ (r σ f).choose_spec).mp (isAlgebraic_algebraMap _),
      fun σ f => (congrArg _ (congrFun e σ)).mpr ((alg σ f).nsmul n)⟩) φ
  obtain rfl : y = x := Relations.fn_injective (M := M) <| h.ext (Relations.continuous_fn ..) (Relations.continuous_fn ..) fun p F g f => by
    obtain ⟨q, hq⟩ := r F (frobPow g f)
    exact (k 0 F (frobPow g f)).trans (show (φ (fn M 0 x F) : ℚ_[ℓ]) = _ from hq ▸ congr((($l q : ℚ) : ℚ_[ℓ])))
  exact fun σ f => ⟨_ / n, by rw [Rat.cast_div, ← k (1 : Fin 2) σ f, e]; simp [n0]⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Virtual.Integral
