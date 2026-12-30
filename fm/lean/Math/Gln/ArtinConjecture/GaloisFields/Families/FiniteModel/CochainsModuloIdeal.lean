import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.ReductionOfComplexes
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelHecke
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open ArtinGaloisProofs.CochainHomotopyLifting (ev dd)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainReductionModIdeal
open DworkFamily.St (Ql)

theorem pi_smul_top {A M ι : Type} [CommRing A] [AddCommGroup M] [Module A M] {I : Ideal A} (hI : I.FG)
    (x : ι → M) (hx : ∀ i, x i ∈ I • (⊤ : Submodule A M)) : x ∈ I • (⊤ : Submodule A (ι → M)) := by
  obtain ⟨s, rfl⟩ := hI
  have key : ∀ i, ∃ y : s → M, ∑ k : s, (k : A) • y k = x i := fun i => by
    have hle : Ideal.span (s : Set A) • (⊤ : Submodule A M) ≤
        LinearMap.range (∑ k : s, (k : A) • LinearMap.proj (R := A) (φ := fun _ : s => M) k) := by
      rw [Submodule.smul_le]
      intro a ha m _
      induction ha using Submodule.span_induction with
      | mem b hb =>
        refine ⟨Pi.single ⟨b, hb⟩ m, ?_⟩
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply]
        rw [Finset.sum_eq_single (⟨b, hb⟩ : s)]
        · rw [Pi.single_eq_same]
        · intro k _ hk; rw [Pi.single_eq_of_ne hk, smul_zero]
        · exact fun h => absurd (Finset.mem_univ _) h
      | zero => rw [zero_smul]; exact zero_mem _
      | add b b' _ _ h h' => rw [add_smul]; exact add_mem h h'
      | smul r b _ h => rw [smul_eq_mul, mul_smul]; exact Submodule.smul_mem _ r h
    obtain ⟨y, hy⟩ := hle (hx i)
    exact ⟨y, by simpa [LinearMap.sum_apply] using hy⟩
  choose y hy using key
  have : x = ∑ k : s, (k : A) • fun i => y i k := by
    funext i; rw [Finset.sum_apply]; exact (hy i).symm
  rw [this]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem_smul (Ideal.subset_span k.2) trivial

variable {B : Base} {D : Datum B}
variable {A A' M M' : Type} [CommRing A] [CommRing A'] [AddCommGroup M] [Module A M] [AddCommGroup M'] [Module A' M']
variable {U : Subgroup (FiniteAdelicGL₁₁ D)}

theorem function_apply_mul_mem (ρ : Representation A U M) (f : Fu D U ρ) (u : U) (g : FiniteAdelicGL₁₁ D) : f.1 (g * u) = ρ u⁻¹ (f.1 g) := f.2 u g

def uRest (U : Subgroup (FiniteAdelicGL₁₁ D)) (g : FiniteAdelicGL₁₁ D) : U :=
  ⟨((QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ U).out)⁻¹ * g,
    QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk g : FiniteAdelicGL₁₁ D ⧸ U))⟩

def functionsOfRepresentatives (ρ : Representation A U M) : ((FiniteAdelicGL₁₁ D ⧸ U) → M) →ₗ[A] Fu D U ρ where
  toFun v := ⟨fun g => ρ (uRest U g)⁻¹ (v (QuotientGroup.mk g)), fun u g => by
    have e : (QuotientGroup.mk (g * u.1) : FiniteAdelicGL₁₁ D ⧸ U) = QuotientGroup.mk g := QuotientGroup.mk_mul_of_mem g u.2
    have e' : uRest U (g * u.1) = uRest U g * u := Subtype.ext (by simp [uRest, e, mul_assoc])
    show ρ (uRest U (g * u.1))⁻¹ (v _) = ρ u⁻¹ (ρ (uRest U g)⁻¹ (v _))
    rw [e, e', mul_inv_rev, map_mul]; rfl⟩
  map_add' v w := Subtype.ext (funext fun g => map_add (ρ (uRest U g)⁻¹) _ _)
  map_smul' r v := Subtype.ext (funext fun g => map_smul (ρ (uRest U g)⁻¹) r _)

theorem functionsOfRepresentatives_out (ρ : Representation A U M) (f : Fu D U ρ) :
    functionsOfRepresentatives ρ (fun x => f.1 x.out) = f := by
  refine Subtype.ext (funext fun g => ?_)
  show ρ (uRest U g)⁻¹ (f.1 _) = f.1 g
  rw [← function_apply_mul_mem ρ f (uRest U g)]
  simp [uRest]

structure RepChange (σ : A →+* A') (ρ : Representation A U M) (ρ' : Representation A' U M') where
  j : M →+ M'
  σsurj : Function.Surjective σ
  surj : Function.Surjective j
  smul : ∀ (a : A) (x : M), j (a • x) = σ a • j x
  comm : ∀ u x, j (ρ u x) = ρ' u (j x)
  ker_coeffChange : ∀ x, j x = 0 → x ∈ RingHom.ker σ • (⊤ : Submodule A M)
  fg : (RingHom.ker σ).FG

variable {σ : A →+* A'} {ρ : Representation A U M} {ρ' : Representation A' U M'}

def RepChange.qFu (r : RepChange σ ρ ρ') : Fu D U ρ →+ Fu D U ρ' where
  toFun f := ⟨fun g => r.j (f.1 g), fun u g => by
    show r.j (f.1 (g * u.1)) = ρ' u⁻¹ (r.j (f.1 g))
    rw [function_apply_mul_mem, r.comm]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero r.j)
  map_add' f g := Subtype.ext (funext fun _ => map_add r.j _ _)

theorem RepChange.qFu_smul (r : RepChange σ ρ ρ') (a : A) (f : Fu D U ρ) : r.qFu (a • f) = σ a • r.qFu f :=
  Subtype.ext (funext fun _ => r.smul a _)

theorem RepChange.qFu_surj (r : RepChange σ ρ ρ') : Function.Surjective r.qFu := by
  intro f
  refine ⟨functionsOfRepresentatives ρ fun x => Function.surjInv r.surj (f.1 x.out), ?_⟩
  refine Eq.trans (Subtype.ext (funext fun g => ?_)) (functionsOfRepresentatives_out ρ' f)
  show r.j (ρ (uRest U g)⁻¹ _) = ρ' (uRest U g)⁻¹ _
  rw [r.comm, Function.surjInv_eq r.surj]

theorem RepChange.qFu_ker (r : RepChange σ ρ ρ') (f : Fu D U ρ) (h : r.qFu f = 0) :
    f ∈ RingHom.ker σ • (⊤ : Submodule A (Fu D U ρ)) := by
  have h1 : (fun x : FiniteAdelicGL₁₁ D ⧸ U => f.1 x.out) ∈ RingHom.ker σ • (⊤ : Submodule A ((FiniteAdelicGL₁₁ D ⧸ U) → M)) :=
    pi_smul_top r.fg _ fun x => r.ker_coeffChange _ (congrFun (congrArg Subtype.val h) x.out)
  have h2 := Submodule.mem_map_of_mem (f := functionsOfRepresentatives ρ) h1
  rw [Submodule.map_smul'', functionsOfRepresentatives_out] at h2
  exact Submodule.smul_mono le_rfl le_top h2

def RepChange.red (r : RepChange σ ρ ρ') : Red σ (LevelCochainComplex₃ D U ρ) (LevelCochainComplex₃ D U ρ') where
  q i := r.qFu.compLeft (Fin i → GL (Fin D.N) D.K)
  σsurj := r.σsurj
  surj i := r.qFu_surj.comp_left
  smul i a x := funext fun k => Subtype.ext (funext fun g => r.smul a _)
  comm i j x := by
    by_cases hj : i + 1 = j
    · subst hj
      simp only [dd, LevelCochainComplex₃, groupCohomology.inhomogeneousCochains, CochainComplex.of_d]
      funext g
      show r.qFu ((inhomogeneousCochains.d (Rep.of (EquivariantFunctionsRep D U ρ)) i).hom x g) = _
      rw [inhomogeneousCochains.d_hom_apply, map_add, map_sum]
      refine Eq.trans ?_ (inhomogeneousCochains.d_hom_apply
        (Rep.of (EquivariantFunctionsRep D U ρ')) i _ g).symm
      refine congrArg₂ (· + ·) (Subtype.ext (funext fun h => rfl)) (Finset.sum_congr rfl fun k _ => ?_)
      refine (r.qFu_smul _ _).trans ?_
      rw [map_pow, map_neg, map_one]
      rfl
    · have h1 : (LevelCochainComplex₃ D U ρ).d i j = 0 := (LevelCochainComplex₃ D U ρ).shape i j hj
      have h2 : (LevelCochainComplex₃ D U ρ').d i j = 0 := (LevelCochainComplex₃ D U ρ').shape i j hj
      show r.qFu.compLeft _ (((LevelCochainComplex₃ D U ρ).d i j).hom x) = ((LevelCochainComplex₃ D U ρ').d i j).hom _
      rw [h1, h2]
      exact map_zero _
  kernelLe i x hx := pi_smul_top r.fg _ fun k => r.qFu_ker _ (congrFun hx k)

theorem RepChange.over_cochainMap_of_coefficientChange (r : RepChange σ ρ ρ') (ψ : FuR D U ρ ⟶ FuR D U ρ) (ψ' : FuR D U ρ' ⟶ FuR D U ρ')
    (h : ∀ x y, (∀ g, y.1 g = r.j (x.1 g)) → ∀ g, (Rep.fn D ψ' y).1 g = r.j ((Rep.fn D ψ x).1 g)) :
    Over r.red r.red (cochainMapOfHom D ψ) (cochainMapOfHom D ψ') := by
  intro i x
  exact funext fun k => Subtype.ext (funext fun g =>
    h ((show (Fin i → GL (Fin D.N) D.K) → Fu D U ρ from x) k) _ (fun _ => rfl) g)

end ArtinGaloisProofs.CochainReductionModIdeal
