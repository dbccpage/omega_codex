import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
open scoped TensorProduct Classical
open Module
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.CyclicBaseChange₂.PrimeDegreeNorms
variable {F E M Ω : Type} [Field F] [Field E] [Algebra F E] [Field M] [Algebra F M]
  [Field Ω] [Algebra F Ω] [Algebra M Ω] [IsScalarTower F M Ω]

theorem cyclic (s : E ≃ₐ[F] E) (hs : IsOfFinOrder s) (fix : ∀ x, s x = x → x ∈ Set.range (algebraMap F E)) :
    FiniteDimensional F E ∧ IsGalois F E ∧ ∀ τ, τ ∈ Subgroup.zpowers s := by
  have : Finite (Subgroup.zpowers s) := hs.finite_zpowers
  have : IsGaloisGroup (Subgroup.zpowers s) F E :=
    ⟨inferInstance, inferInstance, ⟨fun x h => fix x (h ⟨s, Subgroup.mem_zpowers s⟩)⟩⟩
  have fd := IsGaloisGroup.finiteDimensional (Subgroup.zpowers s) F E
  refine ⟨fd, IsGaloisGroup.isGalois (Subgroup.zpowers s) F E, fun τ => ?_⟩
  rw [← IntermediateField.fixingSubgroup_fixedField (Subgroup.zpowers s)]
  rintro ⟨x, h⟩
  obtain ⟨a, rfl⟩ := fix x (h ⟨s, Subgroup.mem_zpowers s⟩)
  exact τ.commutes a

theorem prod_gen {G A : Type} [Group G] [Fintype G] [CommMonoid A] {s : G} (h : ∀ τ, τ ∈ Subgroup.zpowers s) (f : G → A) :
    ∏ τ, f τ = ∏ i ∈ Finset.range (orderOf s), f (s ^ i) := by
  rw [← IsCyclic.image_range_orderOf h, Finset.prod_image]
  simpa using pow_injOn_Iio_orderOf

variable (M) in
def act : (E ≃ₐ[F] E) →* (M ⊗[F] E ≃ₐ[M] M ⊗[F] E) :=
  .mk' (fun τ => Algebra.TensorProduct.congr .refl τ) fun a b => AlgEquiv.ext fun z => by
    induction z with
    | zero => simp
    | tmul m x => rfl
    | add x y h k => rw [map_add, map_add, h, k]
@[simp] theorem act_tmul (τ : E ≃ₐ[F] E) (m : M) (x : E) : act M τ (m ⊗ₜ x) = m ⊗ₜ τ x := rfl

variable (M) in
def ev (φ : E →ₐ[F] Ω) : M ⊗[F] E →ₐ[M] Ω := Algebra.TensorProduct.lift (Algebra.ofId M Ω) φ fun _ _ => .all _ _
@[simp] theorem ev_tmul (φ : E →ₐ[F] Ω) (m : M) (x : E) : ev M φ (m ⊗ₜ x) = algebraMap M Ω m * φ x := rfl

theorem exists_mat {n : ℕ} (ρ : M →ₐ[F] Matrix (Fin n) (Fin n) F) : ∃ Φ : M ⊗[F] E →* Matrix (Fin n) (Fin n) E,
    (∀ m, Φ (algebraMap M _ m) = (ρ m).map (algebraMap F E)) ∧ ∀ (τ : E ≃ₐ[F] E) z, Φ (act M τ z) = (Φ z).map τ := by
  let Φ := Algebra.TensorProduct.lift ((Algebra.ofId F E).mapMatrix.comp ρ)
    (IsScalarTower.toAlgHom F E (Matrix (Fin n) (Fin n) E)) fun _ x => Algebra.commute_algebraMap_right x _
  have e (m : M) (x : E) : Φ (m ⊗ₜ x) = x • (ρ m).map (algebraMap F E) := by
    rw [Algebra.smul_def, Algebra.commutes]; rfl
  refine ⟨Φ, fun m => (e m 1).trans (one_smul _ _), fun τ z => ?_⟩
  show Φ (act M τ z) = τ.toAlgHom.mapMatrix (Φ z)
  induction z with
  | zero => simp only [map_zero]
  | tmul m x => rw [act_tmul, e, e]; ext; simp
  | add x y h k => simp only [map_add, h, k]

variable [FiniteDimensional F E] [IsGalois F E]

theorem card_eq : Fintype.card (E ≃ₐ[F] E) = finrank F E := by
  rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem ev_inj (φ : E →ₐ[F] Ω) (z : M ⊗[F] E) (h : ∀ τ : E ≃ₐ[F] E, ev M φ (act M τ z) = 0) : z = 0 := by
  have b : Basis (E ≃ₐ[F] E) F E := (finBasis F E).reindex (Fintype.equivFinOfCardEq card_eq).symm
  let B : Matrix (E ≃ₐ[F] E) (E ≃ₐ[F] E) Ω := .of fun τ i => φ (τ (b i))
  have li := (linearIndependent_algHom_toLinearMap F E Ω).comp (fun τ : E ≃ₐ[F] E => φ.comp τ.toAlgHom)
    fun a b h => AlgEquiv.ext fun x => φ.injective (DFunLike.congr_fun h x)
  have hB : B.det ≠ 0 := fun h => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    refine v0 (funext (Fintype.linearIndependent_iff.1 li v (b.ext fun i => ?_)))
    simpa [Matrix.vecMul, dotProduct, B] using congrFun hv i
  obtain ⟨m, rfl⟩ := (b.baseChange M).equivFun.symm.surjective z
  have := Matrix.eq_zero_of_mulVec_eq_zero hB (v := fun i => algebraMap M Ω (m i)) (funext fun τ => by
    have := h τ
    simp only [Basis.equivFun_symm_apply, map_sum, map_smul, Basis.baseChange_apply, act_tmul, ev_tmul] at this
    simpa [Matrix.mulVec, dotProduct, B, Algebra.smul_def, mul_comm] using this)
  rw [show m = 0 from funext fun i => (map_eq_zero _).1 (congrFun this i), map_zero]

theorem of_split (φ : E →ₐ[F] M) (g : M) : ∃ z : M ⊗[F] E, ∏ τ : E ≃ₐ[F] E, act M τ z = algebraMap M _ g := by
  let T : M ⊗[F] E →ₗ[M] (E ≃ₐ[F] E) → M := .pi fun τ => (ev M φ).toLinearMap ∘ₗ (act M τ).toLinearMap
  have inj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun z h => ev_inj φ z (congrFun h)
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [card_eq])).1 inj
    fun τ => if τ = 1 then g else 1
  have e (τ) : ev M φ (act M τ z) = if τ = 1 then g else 1 := congrFun hz τ
  refine ⟨z, inj (funext fun τ => ?_)⟩
  have t (z) : T z τ = ev M φ (act M τ z) := rfl
  rw [t, t, AlgEquiv.commutes, AlgHom.commutes]
  simp only [map_prod, ← AlgEquiv.mul_apply, ← map_mul, e, mul_eq_one_iff_inv_eq]
  simp

theorem of_field [IsCyclic (E ≃ₐ[F] E)] {L : Type} [Field L] [Algebra M L] (e : M ⊗[F] E ≃ₐ[M] L) :
    FiniteDimensional M L ∧ IsAbelianGalois M L ∧
      ∀ b : L, ∃ z : M ⊗[F] E, ∏ τ : E ≃ₐ[F] E, act M τ z = algebraMap M _ (Algebra.norm M b) := by
  have fd : FiniteDimensional M L := e.toLinearEquiv.finiteDimensional
  have rk : finrank M L = Fintype.card (E ≃ₐ[F] E) := by rw [← e.toLinearEquiv.finrank_eq, card_eq]; simp
  let f : (E ≃ₐ[F] E) →* (L ≃ₐ[M] L) := e.autCongr.toMonoidHom.comp (act M)
  have inj : Function.Injective f := e.autCongr.injective.comp (f := act M) fun a b h => AlgEquiv.ext fun x =>
    (Algebra.TensorProduct.includeRight (R := F) (A := M) (B := E)).injective (DFunLike.congr_fun h (1 ⊗ₜ x))
  have bij : Function.Bijective f := inj.bijective_of_nat_card_le (by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← rk]; exact AlgEquiv.card_le)
  have : IsGalois M L := .of_card_aut_eq_finrank M L (by rw [← Nat.card_eq_of_bijective _ bij, rk, Nat.card_eq_fintype_card])
  have := isCyclic_of_surjective f bij.2
  refine ⟨fd, .of_isCyclic M L, fun b => ⟨e.symm b, e.injective ?_⟩⟩
  rw [e.commutes, Algebra.norm_eq_prod_automorphisms, map_prod, ← bij.prod_comp]; rfl

theorem of_symbol [IsGalois M Ω] (hp : (Nat.card (E ≃ₐ[F] E)).Prime) (φ : E →ₐ[F] Ω) (ρ : Ω ≃ₐ[M] Ω)
    (hρ : ∀ x, ρ (φ x) = φ x) (g : M) (h : ∀ L : IntermediateField M Ω, FiniteDimensional M L → IsAbelianGalois M L →
      (∀ z ∈ L, ρ z = z) → ∃ b : L, g = Algebra.norm M b) :
    ∃ z : M ⊗[F] E, ∏ τ : E ≃ₐ[F] E, act M τ z = algebraMap M _ g := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ : ∃ r : (Ω ≃ₐ[M] Ω) →* (E ≃ₐ[F] E), ∀ a x, a (φ x) = φ (r a x) := by
    let _ := φ.toAlgebra
    have : IsScalarTower F E Ω := .of_algHom φ
    exact ⟨(AlgEquiv.restrictNormalHom E).comp (.mk' (fun a : Ω ≃ₐ[M] Ω => a.restrictScalars F) fun _ _ => rfl),
      fun a x => ((a.restrictScalars F).restrictNormal_commutes E x).symm⟩
  have key (a : Ω ≃ₐ[M] Ω) (τ : E ≃ₐ[F] E) (h : ∀ x, a (φ x) = φ (τ x)) (z) : a (ev M φ z) = ev M φ (act M τ z) := by
    induction z with
    | zero => simp only [map_zero]
    | tmul m x => simp [h]
    | add x y h k => simp only [map_add, h, k]
  rcases r.range.eq_bot_or_eq_top_of_prime_card with e | e
  · refine of_split (((Algebra.botEquiv M Ω).toAlgHom.restrictScalars F).comp
      (φ.codRestrict ((⊥ : Subalgebra M Ω).restrictScalars F) fun x => ?_)) g
    refine (Algebra.mem_bot (R := M)).2 ((InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun a => ?_)
    rw [hr, Subgroup.mem_bot.1 (e.le ⟨a, rfl⟩)]; rfl
  · have inj : Function.Injective (ev M φ) := (injective_iff_map_eq_zero _).2 fun z h => ev_inj φ z fun τ => by
      obtain ⟨a, rfl⟩ := MonoidHom.range_eq_top.1 e τ
      rw [← key a _ (hr a), h, map_zero]
    let L := (ev M φ).range.toIntermediateField' (Subalgebra.isField_of_algebraic _)
    have : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card rfl
    obtain ⟨a, b, c⟩ := of_field (F := F) (E := E) (M := M) (L := L) (AlgEquiv.ofInjective _ inj)
    obtain ⟨y, rfl⟩ := h L a b (by
      rintro _ ⟨z, rfl⟩
      exact (key ρ 1 hρ z).trans (by rw [map_one]; rfl))
    exact c y

theorem exists_field {n : ℕ} (γ : Matrix (Fin n) (Fin n) F) (h : Irreducible γ.charpoly) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra F M) (_ : FiniteDimensional F M) (ρ : M →ₐ[F] Matrix (Fin n) (Fin n) F) (g : M),
      ρ g = γ ∧ Algebra.norm F g = γ.det := by
  have := Fact.mk h
  let b := AdjoinRoot.powerBasis h.ne_zero
  have e : minpoly F b.gen = γ.charpoly := AdjoinRoot.minpoly_powerBasis_gen_of_monic γ.charpoly_monic
  refine ⟨AdjoinRoot γ.charpoly, inferInstance, inferInstance, b.finite,
    b.lift γ (by rw [e, Matrix.aeval_self_charpoly]), b.gen, b.lift_gen _ _, ?_⟩
  rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, ← b.natDegree_minpoly, e, Matrix.det_eq_sign_charpoly_coeff,
    Matrix.charpoly_natDegree_eq_dim]
end ArtinSoluble.X.CyclicBaseChange₂.PrimeDegreeNorms
