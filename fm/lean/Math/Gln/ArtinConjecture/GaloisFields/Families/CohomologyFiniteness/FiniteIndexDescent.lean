import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.ComparisonAndCount
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LongExactSequence
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyFiniteIndex
open ArtinGalois.Fam
variable {B : Base} {D : Datum B} {R : Type} [CommRing R] (U : Subgroup (FiniteAdelicGL₁₁ D)) (V : Subgroup U)

variable {M : Type} [AddCommGroup M] [Module R M] (ρ : Representation R U M)

def wRep : Representation R U (U ⧸ V → M) where
  toFun u :=
    { toFun := fun F x => ρ u (F (u⁻¹ • x))
      map_add' := fun F F' => funext fun x => map_add _ _ _
      map_smul' := fun r F => funext fun x => map_smul _ _ _ }
  map_one' := LinearMap.ext fun F => funext fun x => by simp
  map_mul' u v := LinearMap.ext fun F => funext fun x => by simp [mul_smul]

theorem wRep_apply (u : U) (F : U ⧸ V → M) (x : U ⧸ V) : wRep U V ρ u F x = ρ u (F (u⁻¹ • x)) := rfl

def lvl : Subgroup (FiniteAdelicGL₁₁ D) := V.map U.subtype

theorem lvl_le {g : FiniteAdelicGL₁₁ D} (h : g ∈ lvl U V) : g ∈ U := by
  obtain ⟨v, -, rfl⟩ := h
  exact v.2

theorem lvl_mem {v : U} (h : (v : FiniteAdelicGL₁₁ D) ∈ lvl U V) : v ∈ V := by
  obtain ⟨w, hw, e⟩ := h
  obtain rfl : w = v := Subtype.ext e
  exact hw

def lvlIn : lvl U V →* U where
  toFun v := ⟨v.1, lvl_le U V v.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

def rRep : Representation R (lvl U V) M := ρ.comp (lvlIn U V)

theorem key (f : Fu D U (wRep U V ρ)) (u : U) (g : FiniteAdelicGL₁₁ D) :
    f.1 g (QuotientGroup.mk u) = ρ u (f.1 (g * u) (QuotientGroup.mk 1)) := by
  rw [f.2 u g, wRep_apply, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one,
    ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem extend_wd (f : FiniteAdelicGL₁₁ D → M) (hf : f ∈ Fu D (lvl U V) (rRep U V ρ)) (g : FiniteAdelicGL₁₁ D) (a b : U)
    (hab : a⁻¹ * b ∈ V) : ρ a (f (g * a)) = ρ b (f (g * b)) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v ∈ V, b = a * v := ⟨a⁻¹ * b, hab, by group⟩
  rw [Subgroup.coe_mul, ← mul_assoc, hf ⟨v, ⟨v, hv, rfl⟩⟩ (g * a)]
  show _ = ρ (a * v) (ρ v⁻¹ (f (g * a)))
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]

def shapiroEquiv : Fu D U (wRep U V ρ) ≃ₗ[R] Fu D (lvl U V) (rRep U V ρ) where
  toFun f := ⟨fun g => f.1 g (QuotientGroup.mk 1), fun v g => by
    show f.1 (g * v) _ = ρ (lvlIn U V v⁻¹) _
    have h := congrFun (f.2 (lvlIn U V v) g) (QuotientGroup.mk 1)
    rw [wRep_apply, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at h
    rw [map_inv, show QuotientGroup.mk (s := V) 1 = QuotientGroup.mk (lvlIn U V v) from
      QuotientGroup.eq.2 (by simpa using lvl_mem U V (v := lvlIn U V v) v.2)]
    convert h using 1
    exact congrArg _ (QuotientGroup.eq.2 (by simpa using lvl_mem U V (v := lvlIn U V v) v.2)).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨fun g x => Quotient.liftOn' x (fun u : U => ρ u (f.1 (g * u))) fun a b h =>
      extend_wd U V ρ f.1 f.2 g a b (QuotientGroup.leftRel_apply.1 h), fun a g => funext fun x => by
    induction x using QuotientGroup.induction_on with
    | H u =>
      show ρ u (f.1 (g * a * u)) = ρ a⁻¹ (ρ (a⁻¹⁻¹ * u) (f.1 (g * ((a⁻¹⁻¹ * u : U) : FiniteAdelicGL₁₁ D))))
      rw [inv_inv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]⟩
  left_inv f := Subtype.ext (funext fun g => funext fun x => by
    induction x using QuotientGroup.induction_on with
    | H u => exact (key U V ρ f u g).symm)
  right_inv f := Subtype.ext (funext fun g => by
    show ρ 1 (f.1 (g * ((1 : U) : FiniteAdelicGL₁₁ D))) = f.1 g
    simp)

def shapiroIso : Rep.of (EquivariantFunctionsRep D U (wRep U V ρ)) ≅ Rep.of (EquivariantFunctionsRep D (lvl U V) (rRep U V ρ)) :=
  Rep.mkIso (Representation.Equiv.mk (shapiroEquiv U V ρ) fun _ => rfl)

def functionRepHom {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (σ : Representation R U M) (σ' : Representation R U M') (φ : M →ₗ[R] M')
    (h : ∀ u x, φ (σ u x) = σ' u (φ x)) : Rep.of (EquivariantFunctionsRep D U σ) ⟶ Rep.of (EquivariantFunctionsRep D U σ') :=
  Rep.ofHom (Representation.IntertwiningMap.mk
    (LinearMap.codRestrict (Fu D U σ') ((φ.compLeft (FiniteAdelicGL₁₁ D)).comp (Fu D U σ).subtype) fun f u g => by
      show φ (f.1 (g * u)) = σ' u⁻¹ (φ (f.1 g))
      rw [f.2 u g, h]) fun _ => rfl)

def cst : M →ₗ[R] (U ⧸ V → M) := LinearMap.pi fun _ => LinearMap.id

theorem cst_comm (u : U) (x : M) : cst (R := R) U V (ρ u x) = wRep U V ρ u (cst (R := R) U V x) := rfl

def qRep : Representation R U ((U ⧸ V → M) ⧸ LinearMap.range (cst (R := R) (M := M) U V)) where
  toFun u := Submodule.mapQ _ _ (wRep U V ρ u) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨ρ u x, cst_comm U V ρ u x⟩)
  map_one' := LinearMap.ext fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H F => simp
  map_mul' u v := LinearMap.ext fun z => by
    induction z using Submodule.Quotient.induction_on with
    | H F => simp

def seq : ShortComplex (Rep R (GL (Fin D.N) D.K)) :=
  ShortComplex.mk (functionRepHom U ρ (wRep U V ρ) (cst (R := R) U V) (cst_comm U V ρ))
    (functionRepHom U (wRep U V ρ) (qRep U V ρ) (Submodule.mkQ _) fun _ _ => rfl) (by
      ext f
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨f.1 _, rfl⟩)

theorem exists_lift {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (σ : Representation R U M) (σ' : Representation R U M') (φ : M →ₗ[R] M') (h : ∀ u x, φ (σ u x) = σ' u (φ x))
    (hφ : Function.Surjective φ) (f : Fu D U σ') : ∃ F : Fu D U σ, ∀ g, φ (F.1 g) = f.1 g := by
  choose s hs using hφ
  let r : FiniteAdelicGL₁₁ D → FiniteAdelicGL₁₁ D := fun g => (QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ U).out
  have hr : ∀ g, (r g)⁻¹ * g ∈ U := fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
  let a : FiniteAdelicGL₁₁ D → U := fun g => ⟨(r g)⁻¹ * g, hr g⟩
  refine ⟨⟨fun g => σ (a g)⁻¹ (s (f.1 (r g))), fun u g => ?_⟩, fun g => ?_⟩
  · have e : r (g * u) = r g := by
      simp only [r]
      rw [show (QuotientGroup.mk (g * u) : FiniteAdelicGL₁₁ D ⧸ U) = QuotientGroup.mk g from
        QuotientGroup.mk_mul_of_mem g u.2]
    have e2 : a (g * u) = a g * u := Subtype.ext (by
      show (r (g * u))⁻¹ * (g * u) = (r g)⁻¹ * g * u
      rw [e, mul_assoc])
    show σ (a (g * u))⁻¹ (s (f.1 (r (g * u)))) = σ u⁻¹ (σ (a g)⁻¹ (s (f.1 (r g))))
    rw [e, e2, mul_inv_rev, map_mul, Module.End.mul_apply]
  · show φ (σ (a g)⁻¹ (s (f.1 (r g)))) = f.1 g
    rw [h, hs, ← f.2 (a g) (r g)]
    simp [a]

theorem seq_exact : (seq U V ρ).ShortExact := by
  have inj : Function.Injective (seq U V ρ).f.hom := fun f f' e => Subtype.ext (funext fun g =>
    congrFun (congrFun (congrArg Subtype.val e) g) (QuotientGroup.mk 1))
  have sur : Function.Surjective (seq U V ρ).g.hom := fun f => by
    obtain ⟨F, hF⟩ := exists_lift U (wRep U V ρ) (qRep U V ρ) (Submodule.mkQ _) (fun _ _ => rfl)
      (Submodule.mkQ_surjective _) f
    exact ⟨F, Subtype.ext (funext hF)⟩
  refine { exact := ?_, mono_f := (Rep.mono_iff_injective _).2 inj, epi_g := (Rep.epi_iff_surjective _).2 sur }
  rw [← ShortComplex.exact_map_iff_of_faithful _ (forget₂ (Rep R (GL (Fin D.N) D.K)) (ModuleCat R)),
    ShortComplex.moduleCat_exact_iff]
  intro F hF
  have h : ∀ g, ∃ x : M, cst (R := R) U V x = F.1 g := fun g =>
    (Submodule.Quotient.mk_eq_zero _).1 (congrFun (congrArg Subtype.val hF) g)
  choose s hs using h
  have hinj : Function.Injective (cst (R := R) (M := M) U V) := fun x y e => congrFun e (QuotientGroup.mk 1)
  refine ⟨⟨s, fun u g => hinj ?_⟩, Subtype.ext (funext hs)⟩
  rw [cst_comm, hs, hs]
  exact F.2 u g

theorem mid_finite {S : ShortComplex (ModuleCat.{0} R)} (hS : S.Exact) (h1 : Finite S.X₁) (h3 : Finite S.X₃) :
    Finite S.X₂ := by
  have hk : Finite (LinearMap.ker S.g.hom) := by
    rw [← hS.moduleCat_range_eq_ker]
    exact Finite.of_surjective S.f.hom.rangeRestrict S.f.hom.surjective_rangeRestrict
  have hq : Finite (S.X₂ ⧸ LinearMap.ker S.g.hom) :=
    Finite.of_injective _ (S.g.hom.quotKerEquivRange).injective
  have : Finite (LinearMap.ker S.g.hom).toAddSubgroup := hk
  have : Finite (S.X₂ ⧸ (LinearMap.ker S.g.hom).toAddSubgroup) := hq
  exact Finite.of_addSubgroup_quotient (LinearMap.ker S.g.hom).toAddSubgroup

variable [Finite (U ⧸ V)]

theorem finite_up (hsub : ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M] (σ : Representation R (lvl U V) M) (i : ℕ),
      Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D (lvl U V) σ)) i)) :
    ∀ (i : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M] (ρ : Representation R U M),
      Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D U ρ)) i) := by
  have hW : ∀ (i : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M] (ρ : Representation R U M),
      Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D U (wRep U V ρ))) i) := fun i M _ _ _ ρ => by
    have := hsub M (rRep U V ρ) i
    exact @Finite.of_equiv _ _ this ((groupCohomology.functor R _ i).mapIso (shapiroIso U V ρ)).toLinearEquiv.symm.toEquiv
  intro i
  induction i with
  | zero =>
    intro M _ _ _ ρ
    have h2 : Finite (groupCohomology (seq U V ρ).X₂ 0) := hW 0 M ρ
    have := (seq_exact U V ρ).mono_f
    have hm := groupCohomology.mono_map_0_of_mono (G := GL (Fin D.N) D.K) (seq U V ρ).f
    exact @Finite.of_injective _ _ h2 _ ((ModuleCat.mono_iff_injective _).1 hm)
  | succ i ih =>
    intro M _ _ _ ρ
    have hE := seq_exact U V ρ
    have : Finite (U ⧸ V → M) := inferInstance
    have : Finite ((U ⧸ V → M) ⧸ LinearMap.range (cst (R := R) (M := M) U V)) :=
      Finite.of_surjective _ (Submodule.mkQ_surjective _)
    have h3 : Finite (groupCohomology (seq U V ρ).X₃ i) :=
      ih ((U ⧸ V → M) ⧸ LinearMap.range (cst (R := R) (M := M) U V)) (qRep U V ρ)
    have h2 : Finite (groupCohomology (seq U V ρ).X₂ (i + 1)) := hW (i + 1) M ρ
    exact mid_finite (groupCohomology.mapShortComplex₁_exact hE (rfl : i + 1 = i + 1)) h3 h2

end ArtinGaloisProofs.CohomologyFiniteIndex
