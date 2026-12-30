import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingParts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FunctionsBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.BasisSurjection

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Scalars
open Module Polynomial TensorProduct

variable {K L V W H G : Type} [Field K] [Field L] [Algebra K L] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module L W] [AddCommGroup H] [Module L H] [Monoid G] {N : ℕ} {θ : L}

theorem finrank_ker_prod_le [FiniteDimensional L W] (A : End L W) (s : Finset L) :
    finrank L (LinearMap.ker (aeval A (∏ a ∈ s, (X - C a)))) ≤
      ∑ a ∈ s, finrank L (A.eigenspace a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, map_one, End.one_eq_id, LinearMap.ker_id]; simp
  | insert a s ha ih =>
    have coprime : IsCoprime (X - C a) (∏ b ∈ s, (X - C b)) := .prod_right fun b hb =>
      pairwise_coprime_X_sub_C Function.injective_id (ne_of_mem_of_not_mem hb ha).symm
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime A coprime, End.eigenspace_def, map_sub, aeval_X,
      aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ih _)

theorem baseChange_cyclotomic (A : End K V) (N : ℕ) :
    (aeval A (cyclotomic N K)).baseChange L = aeval (A.baseChange L) (cyclotomic N L) := by
  rw [← map_cyclotomic N (algebraMap K L), aeval_map_algebraMap]
  exact (aeval_algHom_apply (End.baseChangeHom K L V) A _).symm

variable (e : L ⊗[K] V ≃ₗ[L] W)

def extend (U : Submodule K V) : L ⊗[K] U →ₗ[L] W := e.toLinearMap ∘ₗ U.subtype.baseChange L

theorem extend_injective (U : Submodule K V) : Function.Injective (extend e U) :=
  e.injective.comp (Flat.lTensor_preserves_injective_linearMap _ U.injective_subtype)

section
variable {A : End K V} {B : End L W} (h : ∀ x, e (A.baseChange L x) = B (e x))
include h

theorem range_extend (N : ℕ) :
    LinearMap.range (extend e (cyclotomicPart A N)) = cyclotomicPart B N := by
  refine Submodule.ext (e.surjective.forall.2 fun x => ?_)
  rw [mem_cyclotomicPart, ← e.coe_coe, ← map_aeval e.toLinearMap h, ← baseChange_cyclotomic,
    e.coe_coe, e.map_eq_zero_iff]
  exact (exists_congr fun _ => e.injective.eq_iff).trans
    (Flat.lTensor_exact L (LinearMap.exact_subtype_ker_map (aeval A (cyclotomic N K))) x).symm

theorem finrank_cyclotomicPart_le [FiniteDimensional K V] (hθ : IsPrimitiveRoot θ N) {n : ℕ}
    (bound : ∀ μ : L, IsPrimitiveRoot μ N → finrank L (B.eigenspace μ) ≤ n) :
    finrank K (cyclotomicPart A N) ≤ n * N.totient := by
  have := e.finiteDimensional
  rw [← finrank_baseChange (R := L), ← LinearMap.finrank_range_of_inj (extend_injective e _),
    range_extend e h, cyclotomicPart, cyclotomic_eq_prod_X_sub_primitiveRoots hθ,
    ← hθ.card_primitiveRoots, mul_comm]
  exact (finrank_ker_prod_le B _).trans
    (Finset.sum_le_card_nsmul _ _ n fun μ hμ => bound μ (isPrimitiveRoot_of_mem_primitiveRoots hμ))

theorem eigenspace_eq_map (hN : N ≠ 0) (hθ : IsPrimitiveRoot θ N) {D : End K (cyclotomicPart A N)}
    (hD : ∀ v, (D v).1 = A v) :
    B.eigenspace θ = (End.eigenspace (D.baseChange L) θ).map (extend e _) := by
  have intertwines (x) : B (extend e _ x) = extend e _ (D.baseChange L x) := by
    induction x with
    | zero => simp only [map_zero]
    | tmul c v => simp [extend, ← h, hD]
    | add x y hx hy => simp only [map_add, hx, hy]
  have le : B.eigenspace θ ≤ LinearMap.range (extend e (cyclotomicPart A N)) := fun x hx => by
    obtain rfl | ne := eq_or_ne x 0
    · exact zero_mem _
    rw [range_extend e h, mem_cyclotomicPart, End.aeval_apply_of_hasEigenvector ⟨hx, ne⟩,
      hθ.isRoot_cyclotomic hN.bot_lt, zero_smul]
  rw [← Submodule.map_comap_eq_self le]
  congr 1
  ext x
  rw [Submodule.mem_comap, End.mem_eigenspace_iff, End.mem_eigenspace_iff, intertwines, ← map_smul,
    (extend_injective e _).eq_iff]

end

theorem exists_average [CharZero K] [CharZero L] [IsAlgClosed L] [FiniteDimensional K V]
    {T : G → End K V} {τ : G → End L W} (hτ : ∀ γ x, e ((T γ).baseChange L x) = τ γ (e x)) {d : G}
    (central : ∀ γ, Commute (T γ) (T d)) (irreducible : Irreducible (cyclotomic N K))
    (hθ : IsPrimitiveRoot θ N) {j : H →ₗ[L] W} (injective : Function.Injective j)
    (range : LinearMap.range j = (τ d).eigenspace θ) {η : G → End L H}
    (hη : ∀ γ l, j (η γ l) = τ γ (j l)) {g : G →* End K (cyclotomicPart (T d) N)}
    (hg : ∀ γ v, (g γ v).1 = T γ v)
    (simple : ∀ U : Submodule K _, (∀ γ, ∀ v ∈ U, g γ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (commutant : ∀ f, (∀ γ, Commute f (g γ)) → f ∈ Algebra.adjoin K {g d}) :
    ∃ P : cyclotomicPart (T d) N →ₛₗ[algebraMap K L] H,
      (∀ v, j (P v) = ∑ i ∈ Finset.range N, e ((θ⁻¹ ^ i) ⊗ₜ (g (d ^ i) v).1)) ∧
      Submodule.span L (Set.range P) = ⊤ ∧ (∀ γ v, P (g γ v) = η γ (P v)) ∧
      Algebra.adjoin L (Set.range η) = ⊤ := by
  have hN := ne_zero_of_irreducible_cyclotomic irreducible
  have killed : aeval (g d) (cyclotomic N K) = 0 := LinearMap.ext fun v =>
    Subtype.ext ((map_aeval (Submodule.subtype _) (hg d) _ v).trans v.2)
  have order : g d ^ N = 1 := by
    simpa [sub_eq_zero] using
      aeval_eq_zero_of_dvd_aeval_eq_zero (cyclotomic.dvd_X_pow_sub_one N K) killed
  have commutes (γ) : Commute (g γ) (g d) := LinearMap.ext fun v => Subtype.ext (by
    simpa [hg] using LinearMap.congr_fun (central γ).eq v.1)
  have eigenspace := range.trans (eigenspace_eq_map e (hτ d) hN hθ (hg d))
  have rank : finrank K (cyclotomicPart (T d) N) = finrank L H * (cyclotomic N K).natDegree := by
    rw [← LinearMap.finrank_range_of_inj injective, eigenspace, natDegree_cyclotomic,
      ← (Submodule.equivMapOfInjective _ (extend_injective e _) _).finrank_eq]
    exact ProPGrothendieck.AbsoluteGenusZero.N.v1_rank hN.bot_lt irreducible killed hθ
  have spanned : LinearMap.range j = Submodule.span L
      (Set.range fun v => ∑ i ∈ Finset.range N, e ((θ⁻¹ ^ i) ⊗ₜ (g (d ^ i) v).1)) := by
    rw [eigenspace, ProPGrothendieck.AbsoluteGenusZero.N.v1_span hN.bot_lt order hθ.pow_eq_one, Submodule.map_span,
      ← Set.range_comp]
    simp [Function.comp_def, extend]
  choose Q hQ using fun v => spanned.ge (Submodule.subset_span ⟨v, rfl⟩)
  let P : cyclotomicPart (T d) N →ₛₗ[algebraMap K L] H :=
    { toFun := Q
      map_add' v w := injective (by simp [hQ, tmul_add, Finset.sum_add_distrib])
      map_smul' c v := injective (by
        rw [j.map_smul, hQ, hQ, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← e.map_smul, algebraMap_smul, (g _).map_smul, Submodule.coe_smul, tmul_smul]) }
  have hP (v) : j (P v) = ∑ i ∈ Finset.range N, e ((θ⁻¹ ^ i) ⊗ₜ (g (d ^ i) v).1) := hQ v
  have spans : Submodule.span L (Set.range P) = ⊤ :=
    Submodule.map_injective_of_injective injective (by
      simp only [Submodule.map_top, spanned, Submodule.map_span, ← Set.range_comp,
        Function.comp_def, hP])
  have equivariant (γ v) : P (g γ v) = η γ (P v) := injective (by
    rw [hη, hP, hP, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hτ, LinearMap.baseChange_tmul, ← hg, map_pow, ← End.mul_apply, ← End.mul_apply,
      ((commutes γ).pow_right i).eq])
  have root : aeval θ (cyclotomic N K) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic, hθ.isRoot_cyclotomic hN.bot_lt]
  have eigenvector (v) : P (g d v) = θ • P v := injective (by
    rw [equivariant, hη, j.map_smul, End.mem_eigenspace_iff.1 (range.le ⟨_, rfl⟩)])
  exact ⟨P, hP, spans, equivariant, (ProPGrothendieck.AbsoluteGenusZero.N.j0_mid P g η (g d) θ _ irreducible killed root
    eigenvector spans rank equivariant commutes Set.univ
    fun f _ hf => commutant f fun γ => hf γ trivial).1 simple⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting.Scalars
