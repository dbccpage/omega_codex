import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.PrimeRankBaseChange.InductionAdjunction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SatakeFrobeniusTraces
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace TotallyRealNormalClosure
open CharactersWithLocalConditions AutomorphyLiftingStatement

def rl : Fld where
  carrier := {x | ∀ ψ : Qb →+* ℂ, star (ψ x) = ψ x}
  mul_mem' := fun {a b} ha hb ψ => by rw [map_mul, star_mul', ha ψ, hb ψ]
  add_mem' := fun {a b} ha hb ψ => by rw [map_add, star_add, ha ψ, hb ψ]
  algebraMap_mem' := fun q ψ => by simp
  inv_mem' := fun a ha ψ => by rw [map_inv₀, star_inv₀, ha ψ]

theorem galois_apply_mem_rl (t : G) {x : Qb} (hx : x ∈ rl) : t x ∈ rl := fun ψ =>
  hx (ψ.comp (t : Qb →+* Qb))

theorem le_real_of_isTotallyReal (K : Fld) [NumberField K] [IsTotallyReal K] : K ≤ rl := fun x hx ψ =>
  RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (IsTotallyReal.complexEmbedding_isReal (ψ.comp (algebraMap K Qb)))) ⟨x, hx⟩

theorem real_of_le (L : Fld) [NumberField L] (h : L ≤ rl) : IsTotallyReal L where
  isReal w := by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    obtain ⟨ψ, e⟩ := CMBaseChange.exists_ringHom_complex_extend_of_isAlgebraic (E₀ := Qb) (F₀ := L) w.embedding
    refine RingHom.ext fun x => ?_
    show star (w.embedding x) = w.embedding x
    rw [← e x]
    exact h x.2 ψ
end TotallyRealNormalClosure

end CyclicBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace TotallyRealNormalClosure
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.TwistActionPoleCount

theorem fib_sum {Γ X M : Type} [Group Γ] [Fintype Γ] [AddCommMonoid M] (φ : Γ → X) (act : Γ → X → X)
    (hφ : ∀ σ τ, φ (σ * τ) = act τ (φ σ)) (O : Finset X) (hO : ∀ σ, φ σ ∈ O) (tr : ∀ y ∈ O, ∃ τ, y = φ τ)
    (O0 : O.Nonempty) (T : X → M) (f : ℕ) (hc : O.card * f = Fintype.card Γ) :
    ∑ σ, T (φ σ) = ∑ y ∈ O, f • T y := by
  set d := (Finset.univ.filter fun σ => φ σ = φ 1).card with hd
  have fib : ∀ y ∈ O, (Finset.univ.filter fun σ => φ σ = y).card = d := fun y hy => by
    obtain ⟨ρ, rfl⟩ := tr y hy
    refine (Finset.card_equiv (Equiv.mulRight ρ⁻¹) fun σ => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_mulRight]
    constructor
    · intro e
      rw [hφ, e, ← hφ, mul_inv_cancel]
    · intro e
      have := hφ (σ * ρ⁻¹) ρ
      rw [inv_mul_cancel_right, e, ← hφ, one_mul] at this
      exact this
  have c1 : Fintype.card Γ = O.card * d := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := φ) (t := O) (fun σ _ => hO σ),
      Finset.sum_congr rfl fib, Finset.sum_const, smul_eq_mul]
  have fd : f = d := Nat.eq_of_mul_eq_mul_left O0.card_pos (hc.trans c1)
  rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := O) (fun σ _ => hO σ)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [Finset.sum_congr rfl (g := fun _ => T y) (fun σ m => by rw [(Finset.mem_filter.1 m).2]),
    Finset.sum_const, fib y hy, fd]

theorem pow_sum {ι : Type} (V : Finset ι) (s : ι → Multiset ℂ) (t : Multiset ℂ) {f : ℕ} (f0 : 0 < f)
    (hs : ∀ w ∈ V, ∀ a ∈ s w, a ≠ 0) (ht : ∀ a ∈ t, a ≠ 0)
    (e : eulerPolynomial₂ t = ∏ w ∈ V, expand ℂ f (eulerPolynomial₂ (s w))) : t.map (· ^ f) = ∑ w ∈ V, f • s w := by
  have m := TotallyRealFunctoriality.x2.eulP_map_pow_eq_prod_expand_mackey V s (fun _ => f) (fun _ _ => f0) hs t ht f0 e
  simp only [Nat.gcd_self, Nat.div_self f0, expand_one, pow_one, Multiset.map_id'] at m
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (fun a ha => ?_) (fun a ha => ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact pow_ne_zero _ (ht b hb)
  · obtain ⟨w, hw, m1⟩ := Multiset.mem_sum.1 ha
    exact hs w hw a (Multiset.mem_of_mem_nsmul m1)
  · rw [m, BaseChangeAndInduction.eulerPoly_sum₃]
    exact Finset.prod_congr rfl fun w _ => (TotallyRealFunctoriality.x2.eul_nsmul f (s w)).symm

section
variable {F K : Fld} [NumberField F] [NumberField K]

theorem aut_data (g : GalOver F K) : ∃ (Γ : Type) (_ : Group Γ) (_ : Fintype Γ) (r : Γ → K ≃+* K),
    (∀ σ, TotallyRealFunctoriality.IsAutomorphismOver g.1 (r σ)) ∧ (∀ σ τ, r (σ * τ) = (r τ).trans (r σ)) ∧ (∀ τ, TotallyRealFunctoriality.IsAutomorphismOver g.1 τ → ∃ σ, r σ = τ) ∧
    Fintype.card Γ = F.relfinrank K := by
  let _ := ClassFieldsTheory.I.alg g.1
  have gal := (ClassFieldsTheory.I.gal_res g).1
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  refine ⟨K ≃ₐ[F] K, inferInstance, inferInstance, fun σ => σ.toRingEquiv, fun σ => RingHom.ext fun a => σ.commutes a,
    fun σ τ => rfl, fun τ hτ => ⟨AlgEquiv.ofRingEquiv (f := τ) (fun a => RingHom.congr_fun hτ a), rfl⟩, ?_⟩
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, IntermediateField.relfinrank_eq_finrank_of_le g.1]
  rfl

theorem placeMap_symm_apply_apply (τ : K ≃+* K) (w : AutomorphicTensorProduct.Pl K) : plE τ.symm (plE τ w) = w :=
  (over_placeTransport τ w).symm.eq.symm

theorem eventually_satake_conjugate_eq (I : AutomorphicTensorProduct.In) (τ : K ≃+* K) (A : Isob K) (uA : AutomorphicTensorProduct.Unit A) :
    ∀ᶠ w in cofinite, satI (BaseChangeAndInduction.cjI τ.symm A) w = satI A (plE τ w) := by
  have ev := (plE τ).injective.tendsto_cofinite.eventually (AutomorphicTensorProduct.sph_ev I A)
  filter_upwards [ev] with w hw
  unfold satI BaseChangeAndInduction.cjI
  rw [Multiset.bind_map]
  refine Multiset.bind_congr fun π m => ?_
  have := BaseChangeAndInduction.TwistActionPoleCount.satake_conj_loc I.glob I.exp τ.symm π.f π.2 (uA π m) (plE τ w) (hw π m)
  rwa [placeMap_symm_apply_apply] at this

theorem satake_isobaric_sum₃ {ι : Type} (s : Finset ι) (X : ι → Isob K) (w : AutomorphicTensorProduct.Pl K) :
    satI (∑ i ∈ s, X i) w = ∑ i ∈ s, satI (X i) w := by
  induction s using Finset.induction_on with
  | empty => simp [satI]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp [satI, Multiset.add_bind]

theorem res_eq (I : AutomorphicTensorProduct.In) (g : GalOver F K) (C : Isob F) (B C' : Isob K) (uB : AutomorphicTensorProduct.Unit B) (uC' : AutomorphicTensorProduct.Unit C')
    (wa : IsWeakAutomorphicInduction g.1 B C) (wb : WBC g.1 C C') : ∃ (Γ : Type) (_ : Fintype Γ) (r : Γ → K ≃+* K),
      C' = ∑ σ, BaseChangeAndInduction.cjI (r σ).symm B := by
  obtain ⟨Γ, _, _, r, fx, rm, sj, cd⟩ := aut_data g
  have uD : AutomorphicTensorProduct.Unit (∑ σ, BaseChangeAndInduction.cjI (r σ).symm B) := fun π m => by
    obtain ⟨σ, -, m1⟩ := Multiset.mem_sum.1 m
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m1
    exact AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary (uB b hb) _
  refine ⟨Γ, inferInstance, r, I.smo K C' _ uC' uD ?_⟩
  have e1 : ∀ᶠ w in cofinite, ∀ σ, satI (BaseChangeAndInduction.cjI (r σ).symm B) w = satI B (plE (r σ) w) :=
    Filter.eventually_all.2 fun σ => eventually_satake_conjugate_eq I _ B uB
  have e2 : ∀ᶠ w in cofinite, _ := BaseChangeAndInduction.eventually_placeUnder (h := g.1) (wa.and ((TotallyRealFunctoriality.QuadraticStepLifting.unr_ae g.1).and ((TotallyRealFunctoriality.sat_nz I C).and
    ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := g.1)).1 (TotallyRealFunctoriality.sat_nz I B)))))
  filter_upwards [wb, e1, e2] with w b1 c1 d
  obtain ⟨d1, d2, d3, d4⟩ := d
  have hall : ∀ x ∈ ov g.1 (und g.1 w), fd g.1 x = fd g.1 w := fun x hx => by
    obtain ⟨τ, hτ, rfl⟩ := TotallyRealFunctoriality.orb_gal g.1 g w x (BaseChangeAndInduction.mem_placesOver₆.1 hx).symm
    exact TotallyRealFunctoriality.residueDegree_conjPlace hτ w
  have d1' : eulerPolynomial₂ (satI C (und g.1 w)) = ∏ x ∈ ov g.1 (und g.1 w), expand ℂ (fd g.1 w) (eulerPolynomial₂ (satI B x)) :=
    d1.trans ((TotallyRealFunctoriality.QuadraticStepLifting.fp g.1 _ _).trans (Finset.prod_congr rfl fun x hx => by rw [hall x hx]))
  rw [b1, pow_sum _ _ _ (BaseChangeAndInduction.fd_pos g.1 w) d4 d3 d1', satake_isobaric_sum₃, Finset.sum_congr rfl fun σ _ => c1 σ]
  refine (fib_sum (fun σ => plE (r σ) w) (fun τ y => plE (r τ) y) (fun σ τ => ?_) (ov g.1 (und g.1 w))
    (fun σ => BaseChangeAndInduction.mem_placesOver₆.2 (TotallyRealFunctoriality.und_plE_eq_und_of_fixF (fx σ) w)) (fun y hy => ?_) ⟨w, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩ (satI B) (fd g.1 w) ?_).symm
  · show plE (r (σ * τ)) w = _
    rw [rm, ← below_eq_placeEquiv₂, ← below_eq_placeEquiv₂, ← below_eq_placeEquiv₂]
    exact BaseChangeAndInduction.below_comp (r τ).toRingHom (r σ).toRingHom w
  · obtain ⟨τ, hτ, rfl⟩ := TotallyRealFunctoriality.orb_gal g.1 g w y (BaseChangeAndInduction.mem_placesOver₆.1 hy).symm
    obtain ⟨σ, rfl⟩ := sj τ hτ
    exact ⟨σ, rfl⟩
  · rw [cd, ← TotallyRealFunctoriality.x2.unr_sum d2, Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul]
end
end TotallyRealNormalClosure

end CyclicBaseChange
end
end
section
open NumberField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open CharactersWithLocalConditions

theorem resInd (I : AutomorphicTensorProduct.In) : ResInd := by
  intro F K _ _ g C B C' uB uC uC' wa wb ρ hρ
  obtain ⟨Γ, _, r, e⟩ := TotallyRealNormalClosure.res_eq I g C B C' uB uC' wa wb
  rw [e] at hρ
  obtain ⟨σ, -, m⟩ := Multiset.mem_sum.1 hρ
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 m
  exact ⟨b, hb, rfl⟩

theorem totallyRealGaloisClosure_holds : TotallyRealGaloisClosure := by
  intro F K _ _ _ hFK
  obtain ⟨L, fL, hKL, st, mn⟩ := CMBaseChange.exists_normalClosure_rat K
  have nL : NumberField L := ⟨⟩
  refine ⟨L, nL, TotallyRealNormalClosure.real_of_le L (mn _ (TotallyRealNormalClosure.le_real_of_isTotallyReal K) fun t x => TotallyRealNormalClosure.galois_apply_mem_rl t), hKL, hFK.trans hKL, fun g _ h hh => ?_⟩
  refine CharactersWithLocalConditions.mem_Gal.2 fun x hx => ?_
  have e : h (g⁻¹ x) = g⁻¹ x := CharactersWithLocalConditions.mem_Gal.1 hh _ (st _ _ hx)
  show g (h (g⁻¹ x)) = x
  rw [e]
  exact g.apply_symm_apply x

end CyclicBaseChange

end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.EulerPolynomialCoefficients
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open PolarisedDeformation (pt)
open BaseChangeAndInduction (ov)

theorem eulerPoly_eval (s : Multiset ℂ) (x : ℂ) : (eulerPolynomial₂ s).eval x = (s.map fun a => 1 - a * x).prod := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih => rw [CyclicBaseChange.InductionBaseChangeAdjoint.eulerPoly_cons₃, eval_mul, ih]; simp

theorem eulerPoly_coeff_zero₂ (s : Multiset ℂ) : (eulerPolynomial₂ s).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eulerPoly_eval]; simp

theorem eulerPoly_coeff_one₂ (s : Multiset ℂ) : (eulerPolynomial₂ s).coeff 1 = -s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂, coeff_one]
  | cons a s ih =>
    have e : (1 - C a * X) * eulerPolynomial₂ s = eulerPolynomial₂ s - C a * (X * eulerPolynomial₂ s) := by ring
    rw [CyclicBaseChange.InductionBaseChangeAdjoint.eulerPoly_cons₃, e, coeff_sub, coeff_C_mul, coeff_X_mul, ih, eulerPoly_coeff_zero₂, Multiset.sum_cons]
    ring

theorem eulerPoly_ne_zero (s : Multiset ℂ) : eulerPolynomial₂ s ≠ 0 := fun e => by
  have := eulerPoly_coeff_zero₂ s
  rw [e] at this
  simp at this

theorem prod_c {ι : Type} (T : Finset ι) (f : ι → ℂ[X]) (h : ∀ i ∈ T, (f i).coeff 0 = 1) :
    (∏ i ∈ T, f i).coeff 0 = 1 ∧ (∏ i ∈ T, f i).coeff 1 = ∑ i ∈ T, (f i).coeff 1 := by
  induction T using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert a T ha ih =>
    obtain ⟨i0, i1⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    have h0 := h a (Finset.mem_insert_self _ _)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_coeff_zero, mul_coeff_one, i0, i1, h0]
    simp [add_comm]

theorem expand_c {f : ℕ} (f0 : 0 < f) (p : ℂ[X]) : (expand ℂ f p).coeff 0 = p.coeff 0 ∧
    (expand ℂ f p).coeff 1 = if f = 1 then p.coeff 1 else 0 := by
  refine ⟨by simp [coeff_expand f0], ?_⟩
  rw [coeff_expand f0]
  by_cases e : f = 1
  · simp [e]
  · simp [e]

variable {ι : Type} {T : Finset ι} {f : ι → ℕ} {b : ι → Multiset ℂ} {s : Multiset ℂ}

theorem sum_of (e : eulerPolynomial₂ s = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (b w))) (hf : ∀ w ∈ T, 0 < f w) :
    s.sum = ∑ w ∈ T, if f w = 1 then (b w).sum else 0 := by
  have c := (prod_c T (fun w => expand ℂ (f w) (eulerPolynomial₂ (b w))) fun w m => by
    rw [(expand_c (hf w m) _).1, eulerPoly_coeff_zero₂]).2
  rw [← e, eulerPoly_coeff_one₂] at c
  rw [← neg_neg s.sum, c, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w m => ?_
  rw [(expand_c (hf w m) _).2, eulerPoly_coeff_one₂]
  split_ifs <;> simp

theorem deg_of {s : Multiset ℂ} (hs : ∀ a ∈ s, a ≠ 0) : (eulerPolynomial₂ s).natDegree = Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a s ih =>
    have a0 := hs a (Multiset.mem_cons_self _ _)
    have l : (1 - C a * X : ℂ[X]) = C (-a) * X + C 1 := by simp; ring
    have l0 : (1 - C a * X : ℂ[X]) ≠ 0 := fun e => by
      have := congrArg (fun p => p.coeff 0) e
      simp at this
    rw [CyclicBaseChange.InductionBaseChangeAdjoint.eulerPoly_cons₃, natDegree_mul l0 (eulerPoly_ne_zero s), ih fun x m => hs x (Multiset.mem_cons_of_mem m), l,
      natDegree_linear (neg_ne_zero.2 a0), Multiset.card_cons, add_comm]

theorem card_of (e : eulerPolynomial₂ s = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (b w))) (hf : ∀ w ∈ T, 0 < f w) (hs : ∀ a ∈ s, a ≠ 0)
    (hb : ∀ w ∈ T, ∀ a ∈ b w, a ≠ 0) : Multiset.card s = ∑ w ∈ T, f w * Multiset.card (b w) := by
  rw [← deg_of hs, e, natDegree_prod _ _ fun w m => (expand_ne_zero (hf w m)).2 (eulerPoly_ne_zero _)]
  exact Finset.sum_congr rfl fun w m => by rw [natDegree_expand, deg_of (hb w m), mul_comm]

theorem root_of (e : eulerPolynomial₂ s = ∏ w ∈ T, expand ℂ (f w) (eulerPolynomial₂ (b w))) {α : ℂ} (hα : α ∈ s) (a0 : α ≠ 0) :
    ∃ w ∈ T, α ^ f w ∈ b w := by
  have z : (eulerPolynomial₂ s).eval α⁻¹ = 0 := by
    rw [eulerPoly_eval]
    refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨α, hα, ?_⟩)
    rw [mul_inv_cancel₀ a0, sub_self]
  rw [e, eval_prod, Finset.prod_eq_zero_iff] at z
  obtain ⟨w, m, z⟩ := z
  rw [expand_eval, eulerPoly_eval, Multiset.prod_eq_zero_iff] at z
  obtain ⟨β, hβ, z⟩ := Multiset.mem_map.1 z
  refine ⟨w, m, ?_⟩
  have : β = α ^ f w := by
    have p : α ^ f w ≠ 0 := pow_ne_zero _ a0
    rw [inv_pow] at z
    field_simp at z
    linear_combination -z
  exact this ▸ hβ

section
variable {k K : Fld} [NumberField k] [NumberField K]

theorem placeBelow_placeOfPrime (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) : und h (pt K P hP).v = (pt k P hP).v :=
  IsDedekindDomain.HeightOneSpectrum.ext (TotallyRealFunctoriality.QuadraticStepLifting.under_tr h (w := (pt K P hP).v) rfl).symm

theorem fd_of_dec (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl K) (e : P.under (𝓞 K) = w.asIdeal)
    (D : Dec P ⊓ Gal k ≤ Gal K) : fd h w = 1 := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have d := (CharactersWithLocalConditions.dict k K P).2
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, e] at d
  rw [BaseChangeAndInduction.Q.fd_eq h w]
  exact (d.2 D).2

theorem dec_of_fd (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl K) (e : P.under (𝓞 K) = w.asIdeal)
    (u : UnrIn h (und h w)) (f1 : fd h w = 1) : Dec P ⊓ Gal k ≤ Gal K := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower k K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have d := (CharactersWithLocalConditions.dict k K P).2
  rw [galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, e] at d
  rw [BaseChangeAndInduction.Q.fd_eq h w] at f1
  refine d.1 ⟨(BaseChangeAndInduction.Q.ramification_inertia_unramified_place h _).1 u w.asIdeal ⟨w.isPrime, ⟨?_⟩⟩, f1⟩
  exact ((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm
end
end TotallyRealModularity.EulerPolynomialCoefficients
end
end
section
open NumberField Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.EulerPolynomialCoefficients
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct
open PolarisedDeformation (pt)
open BaseChangeAndInduction (ov)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
variable {k K : Fld} [NumberField k] [NumberField K]

theorem mem_dec {P : Ideal Zb} {x y : G} : y ∈ Dec (x • P) ↔ x⁻¹ * y * x ∈ Dec P := by
  simp only [Dec, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]

theorem dec_gal {P : Ideal Zb} {x : G} (hx : x ∈ Gal k) (D : Dec P ≤ Gal k) : Dec (x • P) ≤ Gal k := fun y m => by
  have := mul_mem (mul_mem hx (D (mem_dec.1 m))) (inv_mem hx)
  simpa [mul_assoc] using this

theorem dec_iff (g : GalOver k K) {P : Ideal Zb} {x : G} (hx : x ∈ Gal k) (D : Dec P ≤ Gal k) :
    Dec (x • P) ⊓ Gal k ≤ Gal K ↔ Dec P ≤ Gal K := by
  constructor
  · intro H y m
    have m1 : x * y * x⁻¹ ∈ Dec (x • P) := mem_dec.2 (by simpa [mul_assoc] using m)
    have m2 : x * y * x⁻¹ ∈ Gal k := mul_mem (mul_mem hx (D m)) (inv_mem hx)
    have := g.2 x⁻¹ (inv_mem hx) _ (H ⟨m1, m2⟩)
    simpa [mul_assoc] using this
  · intro H y m
    have := g.2 x hx _ (H (mem_dec.1 m.1))
    simpa [mul_assoc] using this

theorem exists_galois_conj_place_eq (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (w : AutomorphicTensorProduct.Pl K) (m : w ∈ ov h (pt k P hP).v) :
    ∃ x ∈ Gal k, ∃ hx : (x • P).IsMaximal, (pt K (x • P) hx).v = w := by
  obtain ⟨Q, hQ, e⟩ := WeilDeligneTheory.exists_over K w
  have e' : P.under (𝓞 k) = Q.under (𝓞 k) := by
    rw [TotallyRealFunctoriality.QuadraticStepLifting.under_tr h e, BaseChangeAndInduction.mem_placesOver₆.1 m]; rfl
  have := hP
  obtain ⟨x, hx, rfl⟩ := trans_primes k P Q e'
  exact ⟨x, hx, hQ, IsDedekindDomain.HeightOneSpectrum.ext e⟩

theorem off_smul₃ {B : Finset ℕ} {P : Ideal Zb} (x : G) (o : Off B P) : Off B (x • P) := fun p a b c => o p a b (by
  have := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 c
  rwa [show x⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb x⁻¹) p] at this)

theorem weakBaseChange_tempered_and_satake_eq (I : AutomorphicTensorProduct.In) (h : k ≤ K) (A : Isob k) (A' : Isob K) (hW : WBC h A A') :
    (IsTemperedAlmostEverywhere₃ A → IsTemperedAlmostEverywhere₃ A') ∧ AlmostAllDegreeOnePlaces K fun P hP => sI A' P hP = sI A P hP := by
  refine ⟨fun T => ?_, ?_⟩
  · filter_upwards [hW, AutomorphicTensorProduct.sph_ev I A', BaseChangeAndInduction.eventually_placeUnder (h := h) T] with w e s t
    refine ⟨s, fun α m => ?_⟩
    rw [e] at m
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m
    rw [norm_pow, t.2 β hβ, one_pow]
  · obtain ⟨B, hB⟩ := LocalLanglandsCorrespondence.pg.off_of_ev hW
    refine ⟨B, fun P hP o D => ?_⟩
    have e := hB P hP o
    rw [fd_of_dec h P hP _ rfl (inf_le_left.trans D), placeBelow_placeOfPrime h P hP] at e
    simpa [sI] using e

theorem ind_ev (I : AutomorphicTensorProduct.In) (h : k ≤ K) (A' : Isob K) (A : Isob k) (hW : IsWeakAutomorphicInduction h A' A) : ∀ᶠ v in cofinite,
    eulerPolynomial₂ (satI A v) = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A' w)) ∧ UnrIn h v ∧
    (Multiset.card (satI A v) = rank A ∧ ∀ a ∈ satI A v, a ≠ 0) ∧
    ∀ w ∈ ov h v, Multiset.card (satI A' w) = rank A' ∧ ∀ a ∈ satI A' w, a ≠ 0 := by
  filter_upwards [hW, TotallyRealFunctoriality.QuadraticStepLifting.unr_ae h, BaseChangeAndInduction.ae_card I.glob A, BaseChangeAndInduction.eventually_iff_forall_placesOver.1 (BaseChangeAndInduction.ae_card I.glob A')] with v a b c d
  exact ⟨a.trans (TotallyRealFunctoriality.QuadraticStepLifting.fp h _ v), b, c, d⟩

theorem temperedAE_of_isWeakInduction (I : AutomorphicTensorProduct.In) (h : k ≤ K) (A' : Isob K) (A : Isob k) (hW : IsWeakAutomorphicInduction h A' A) (T : IsTemperedAlmostEverywhere₃ A') : IsTemperedAlmostEverywhere₃ A := by
  filter_upwards [ind_ev I h A' A hW, AutomorphicTensorProduct.sph_ev I A, BaseChangeAndInduction.eventually_iff_forall_placesOver.1 T] with v d s t
  obtain ⟨e, -, c, -⟩ := d
  refine ⟨s, fun α m => ?_⟩
  obtain ⟨w, mw, r⟩ := root_of e m (c.2 α m)
  have := (t w mw).2 _ r
  rw [norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (BaseChangeAndInduction.fd_pos h w).ne').1 this

theorem ind_rank (I : AutomorphicTensorProduct.In) (h : k ≤ K) (A' : Isob K) (A : Isob k) (hW : IsWeakAutomorphicInduction h A' A) :
    rank A = k.relfinrank K * rank A' := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, u, c, d⟩ := (ind_ev I h A' A hW).exists
  have := card_of e (fun w _ => BaseChangeAndInduction.fd_pos h w) c.2 fun w m => (d w m).2
  rwa [c.1, Finset.sum_congr rfl fun w m => by rw [(d w m).1], ← Finset.sum_mul, TotallyRealFunctoriality.x2.unr_sum u] at this

theorem ind_tr (I : AutomorphicTensorProduct.In) (h : k ≤ K) (A' : Isob K) (A : Isob k) (hW : IsWeakAutomorphicInduction h A' A) (g : GalOver k K)
    (t : Ideal Zb → ℂ) (ht : ∀ x ∈ Gal k, ∀ P, t (x • P) = t P)
    (H : AlmostAllDegreeOnePlaces K fun P hP => (sI A' P hP).sum = t P) :
    AlmostAllDegreeOnePlaces k fun P hP => (sI A P hP).sum = if Dec P ≤ Gal K then (k.relfinrank K : ℂ) * t P else 0 := by
  obtain ⟨B₀, hB⟩ := H
  obtain ⟨B₁, hB₁⟩ := LocalLanglandsCorrespondence.pg.off_of_ev (ind_ev I h A' A hW)
  refine ⟨B₀ ∪ B₁, fun P hP o D => ?_⟩
  obtain ⟨e, u, -, -⟩ := hB₁ P hP fun p m => o p (Finset.mem_union_right _ m)
  have o₀ : Off B₀ P := fun p m => o p (Finset.mem_union_left _ m)
  have key : ∀ w ∈ ov h (pt k P hP).v, fd h w = 1 ↔ Dec P ≤ Gal K := fun w m => by
    obtain ⟨x, hx, hm, rfl⟩ := exists_galois_conj_place_eq h P hP w m
    have ex : und h (pt K (x • P) hm).v = (pt k P hP).v := BaseChangeAndInduction.mem_placesOver₆.1 m
    constructor
    · intro f1
      exact (dec_iff g hx D).1 (dec_of_fd h _ hm _ rfl (by rw [ex]; exact u) f1)
    · intro c
      exact fd_of_dec h _ hm _ rfl ((dec_iff g hx D).2 c)
  have s := sum_of e fun w _ => BaseChangeAndInduction.fd_pos h w
  show (satI A (pt k P hP).v).sum = _
  rw [s]
  split_ifs with c
  · have e1 : ∀ w ∈ ov h (pt k P hP).v, (if fd h w = 1 then (satI A' w).sum else 0) = t P := fun w m => by
      rw [if_pos ((key w m).2 c)]
      obtain ⟨x, hx, hm, rfl⟩ := exists_galois_conj_place_eq h P hP w m
      rw [← ht x hx P]
      exact hB (x • P) hm (off_smul₃ x o₀) fun y my => (dec_iff g hx D).2 c ⟨my, dec_gal hx D my⟩
    have n := TotallyRealFunctoriality.x2.unr_sum u
    rw [Finset.sum_congr rfl fun w m => (key w m).2 c, Finset.sum_const, smul_eq_mul, mul_one] at n
    rw [Finset.sum_congr rfl e1, Finset.sum_const, nsmul_eq_mul, n]
  · exact Finset.sum_eq_zero fun w m => if_neg fun f => c ((key w m).1 f)
end TotallyRealModularity.EulerPolynomialCoefficients
namespace TotallyRealModularity
theorem baseChangeInductionTraces_of_inputs (I : AutomorphicTensorProduct.In) : BaseChangeInductionTraces := fun _ _ _ _ h A A' => ⟨EulerPolynomialCoefficients.weakBaseChange_tempered_and_satake_eq I h A A', fun hW =>
  ⟨EulerPolynomialCoefficients.temperedAE_of_isWeakInduction I h A' A hW, EulerPolynomialCoefficients.ind_rank I h A' A hW, fun g t ht H => EulerPolynomialCoefficients.ind_tr I h A' A hW g t ht H⟩⟩
end TotallyRealModularity
end
end
