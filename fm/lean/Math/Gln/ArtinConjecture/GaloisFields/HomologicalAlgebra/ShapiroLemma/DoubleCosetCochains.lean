import Gln.ArtinConjecture.GaloisFields.Statements.CocycleOperator.PairsOfComponents
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.BarResolutions
set_option autoImplicit false
noncomputable section
open CategoryTheory Rep groupCohomology
namespace ArtinGaloisProofs.ShapiroLemmaBarResolutions
open ArtinGalois.PairwiseShapiroOperator ArtinGalois.Z

variable {K : Type} [Field K] [NumberField K] {N : ℕ} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ρ : Representation R U M)

def toU (a : FiniteAdelicGeneralLinear₂ K N) (s : ArithmeticSubgroupAt U a) : U :=
  ⟨a⁻¹ * iK K N s.1 * a, by
    obtain ⟨u, hu, e⟩ := s.2; simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulAut.conj_apply] at e
    rw [← e]; simpa [mul_assoc] using hu⟩

lemma ρa_apply (a : FiniteAdelicGeneralLinear₂ K N) (s : ArithmeticSubgroupAt U a) : ρa U ρ a s = ρ (toU a s) := rfl

lemma mem_stabilizer_of_conj_mem_level (a : FiniteAdelicGeneralLinear₂ K N) (γ : GL (Fin N) K) (h : a⁻¹ * iK K N γ * a ∈ U) : γ ∈ ArithmeticSubgroupAt U a :=
  ⟨_, h, by simp [mul_assoc]⟩

lemma key (a : FiniteAdelicGeneralLinear₂ K N) (s : ArithmeticSubgroupAt U a) (h : GL (Fin N) K) :
    (iK K N ((s : GL (Fin N) K) * h))⁻¹ * a = (iK K N h)⁻¹ * a * (((toU a s)⁻¹ : U) : FiniteAdelicGeneralLinear₂ K N) := by
  rw [map_mul, Subgroup.coe_inv]; simp only [toU]; group

def piLin (a : FiniteAdelicGeneralLinear₂ K N) : EquivariantFunctions₃ U ρ →ₗ[R] Representation.coindV (ArithmeticSubgroupAt U a).subtype (ρa U ρ a) where
  toFun f := ⟨fun h => f.1 ((iK K N h)⁻¹ * a), fun s h => by
    show f.1 ((iK K N ((s : GL (Fin N) K) * h))⁻¹ * a) = ρ (toU a s) (f.1 _)
    rw [key, f.2, inv_inv]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def piMap (a : FiniteAdelicGeneralLinear₂ K N) : Rep.of (EquivariantFunctionsRep₂ U ρ) ⟶ Rep.coind (ArithmeticSubgroupAt U a).subtype (Rep.of (ρa U ρ a)) :=
  Rep.ofHom
    { toLinearMap := piLin ρ a
      isIntertwining' := fun γ => LinearMap.ext fun f => Subtype.ext (funext fun h => by
        show f.1 ((iK K N γ)⁻¹ * ((iK K N h)⁻¹ * a)) = f.1 ((iK K N (h * γ))⁻¹ * a)
        rw [map_mul, mul_inv_rev, mul_assoc]) }

def pc (a : FiniteAdelicGeneralLinear₂ K N) : LevelCochainComplex₄ U ρ ⟶ inhomogeneousCochains (Rep.coind (ArithmeticSubgroupAt U a).subtype (Rep.of (ρa U ρ a))) :=
  cochainsMap (MonoidHom.id _) (piMap ρ a)

def doubleCosetRestriction (a : FiniteAdelicGeneralLinear₂ K N) : LevelCochainComplex₄ U ρ ⟶ inhomogeneousCochains (Rep.of (ρa U ρ a)) :=
  pc ρ a ≫ (shapiroCochainHomotopyEquiv (ArithmeticSubgroupAt U a) (Rep.of (ρa U ρ a))).hom

lemma doubleCosetRestriction_apply (a : FiniteAdelicGeneralLinear₂ K N) (i : ℕ) (f : (Fin i → GL (Fin N) K) → EquivariantFunctions₃ U ρ) :
    ((doubleCosetRestriction ρ a).f i).hom f = restrictCochainToComponent a f := by
  rw [doubleCosetRestriction, shapiroCochainHomotopyEquiv_hom, pc]
  funext γ
  show (f (fun j => (γ j).1)).1 ((iK K N 1)⁻¹ * a) = (f fun j => (γ j).1).1 a
  simp

variable (A : Set (FiniteAdelicGeneralLinear₂ K N))

def IsRep : Prop := ∀ x : FiniteAdelicGeneralLinear₂ K N, ∃! a, a ∈ A ∧ ∃ (γ : GL (Fin N) K) (u : U), x = iK K N γ * a * u

lemma wd {a : FiniteAdelicGeneralLinear₂ K N} (ψ : Representation.coindV (ArithmeticSubgroupAt U a).subtype (ρa U ρ a)) {γ γ' : GL (Fin N) K} (u u' : U)
    (h : iK K N γ * a * u = iK K N γ' * a * u') : ρ u⁻¹ (ψ.1 γ⁻¹) = ρ u'⁻¹ (ψ.1 γ'⁻¹) := by
  have hs : a⁻¹ * iK K N (γ'⁻¹ * γ) * a = (u' : FiniteAdelicGeneralLinear₂ K N) * (u : FiniteAdelicGeneralLinear₂ K N)⁻¹ := by
    rw [map_mul, map_inv]
    calc a⁻¹ * ((iK K N γ')⁻¹ * iK K N γ) * a
        = a⁻¹ * (iK K N γ')⁻¹ * (iK K N γ * a * u) * (u : FiniteAdelicGeneralLinear₂ K N)⁻¹ := by group
      _ = _ := by rw [h]; group
  have hm : γ'⁻¹ * γ ∈ ArithmeticSubgroupAt U a := mem_stabilizer_of_conj_mem_level a _ (by rw [hs]; exact U.mul_mem u'.2 (U.inv_mem u.2))
  have hv : toU a ⟨_, hm⟩ = u' * u⁻¹ := Subtype.ext (by simpa [toU] using hs)
  have h2 := ψ.2 ⟨_, hm⟩ γ⁻¹
  simp only [Subgroup.coe_subtype] at h2
  rw [show γ'⁻¹ * γ * γ⁻¹ = γ'⁻¹ by group, ρa_apply, hv] at h2
  rw [h2, ← Module.End.mul_apply, ← map_mul]
  congr 2; group

variable {A}

lemma exists_lift (hA : IsRep (U := U) A) (ψ : ∀ a : A, Representation.coindV (ArithmeticSubgroupAt U a.1).subtype (ρa U ρ a.1)) :
    ∃! f : EquivariantFunctions₃ U ρ, ∀ a : A, piLin ρ a.1 f = ψ a := by
  choose a ha γ u hx using fun x => (hA x).exists
  have ev : ∀ (b : A) (δ : GL (Fin N) K) (v : U) (x : FiniteAdelicGeneralLinear₂ K N), x = iK K N δ * b * v →
      ρ (u x)⁻¹ ((ψ ⟨a x, ha x⟩).1 (γ x)⁻¹) = ρ v⁻¹ ((ψ b).1 δ⁻¹) := by
    intro b δ v x hb
    have e : (⟨a x, ha x⟩ : A) = b :=
      Subtype.ext ((hA x).unique ⟨ha x, γ x, u x, hx x⟩ ⟨b.2, δ, v, hb⟩)
    subst e
    exact wd ρ _ _ _ ((hx x).symm.trans hb)
  refine ⟨⟨fun x => ρ (u x)⁻¹ ((ψ ⟨a x, ha x⟩).1 (γ x)⁻¹), fun v x => ?_⟩, fun b => ?_, fun f hf => ?_⟩
  · show ρ (u (x * v))⁻¹ ((ψ ⟨a (x * v), ha _⟩).1 (γ (x * v))⁻¹) = ρ v⁻¹ (ρ (u x)⁻¹ ((ψ ⟨a x, ha x⟩).1 (γ x)⁻¹))
    rw [ev ⟨a x, ha x⟩ (γ x) (u x * v) (x * v) (by
      show x * (v : FiniteAdelicGeneralLinear₂ K N) = iK K N (γ x) * a x * ((u x : FiniteAdelicGeneralLinear₂ K N) * v); rw [← mul_assoc, ← hx x])]
    rw [mul_inv_rev, map_mul, Module.End.mul_apply]
  · refine Subtype.ext (funext fun h => ?_)
    show ρ (u _)⁻¹ _ = _
    rw [ev b h⁻¹ 1 ((iK K N h)⁻¹ * b) (by simp)]
    simp
  · refine Subtype.ext (funext fun x => ?_)
    show f.1 x = ρ (u x)⁻¹ _
    rw [← hf ⟨a x, ha x⟩]
    show f.1 x = ρ (u x)⁻¹ (f.1 ((iK K N (γ x)⁻¹)⁻¹ * a x))
    rw [map_inv (iK K N), inv_inv, ← f.2, ← hx x]

lemma prod_cochains (hA : IsRep (U := U) A) (n : ℕ) (X : ModuleCat.{0} R)
    (l : ∀ a : A, X ⟶ (inhomogeneousCochains (Rep.coind (ArithmeticSubgroupAt U a.1).subtype (Rep.of (ρa U ρ a.1)))).X n) :
    ∃! m : X ⟶ (LevelCochainComplex₄ U ρ).X n, ∀ a : A, m ≫ (pc ρ a.1).f n = l a := by
  let q : EquivariantFunctions₃ U ρ →ₗ[R] ∀ a : A, Representation.coindV (ArithmeticSubgroupAt U a.1).subtype (ρa U ρ a.1) :=
    LinearMap.pi fun a => piLin ρ a.1
  have hq : Function.Bijective q := (Function.bijective_iff_existsUnique q).2 fun ψ => by
    simpa [q, funext_iff] using exists_lift ρ hA ψ
  let e := LinearEquiv.ofBijective q hq
  refine ⟨ModuleCat.ofHom ((e.symm.toLinearMap.compLeft (Fin n → GL (Fin N) K)) ∘ₗ
    LinearMap.pi fun g => LinearMap.pi fun a => (LinearMap.proj g).comp (l a).hom), fun a => ?_, fun m hm => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun g => ?_)
    exact congrFun (e.apply_symm_apply fun b => (l b).hom x g) a
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun g => e.injective (funext fun a => ?_))
    refine Eq.trans ?_ (congrFun (e.apply_symm_apply fun b => (l b).hom x g) a).symm
    rw [← hm a]
    rfl

end ArtinGaloisProofs.ShapiroLemmaBarResolutions
