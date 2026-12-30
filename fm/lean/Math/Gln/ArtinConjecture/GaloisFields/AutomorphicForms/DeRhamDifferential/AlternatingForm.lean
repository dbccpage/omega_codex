import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DeRhamDifferential.CartanFormula
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Matrix
namespace ArtinGaloisProofs.drd
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison
variable {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ)

def lieBracketBilin : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D :=
  LinearMap.mk₂ ℂ (complexLieBracket D)
    (fun a b c => by funext ι; simp only [complexLieBracket, Pi.add_apply, add_mul, mul_add]; abel)
    (fun r a b => by funext ι; simp only [complexLieBracket, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
    (fun a b c => by funext ι; simp only [complexLieBracket, Pi.add_apply, add_mul, mul_add]; abel)
    (fun r a b => by funext ι; simp only [complexLieBracket, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub])

theorem lieBracketBilin_apply (a b : ComplexLieAlgebraCoordinates D) : lieBracketBilin D a b = complexLieBracket D a b := rfl

theorem bracket_swap_eq_neg (a b : ComplexLieAlgebraCoordinates D) : complexLieBracket D b a = -complexLieBracket D a b := by
  funext ι; simp only [complexLieBracket, Pi.neg_apply, neg_sub]

theorem pair_sum {k : ℕ} (g : Fin (k + 2) → Fin (k + 2) → ℂ) :
    ∑ i : Fin (k + 2), ∑ m : Fin (k + 2), (if i < m then g i m else 0) =
      ∑ i : Fin (k + 1), ∑ m ∈ Finset.Ici i, g i.castSucc m.succ := by
  rw [Fin.sum_univ_castSucc]
  have hl : ∑ m : Fin (k + 2), (if Fin.last (k + 1) < m then g (Fin.last (k + 1)) m else 0) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [if_neg (not_lt.mpr (Fin.le_last m))]
  rw [hl, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ, if_neg (by simp [Fin.lt_def]), zero_add]
  simp only [Fin.castSucc_lt_succ_iff]
  rw [← Finset.sum_filter]
  congr 1
  ext m; simp

section build
variable {V : Type} [AddCommGroup V] [Module ℂ V]

def omL {n : ℕ} (ω : Alt D V n) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : ComplexLieAlgebraCoordinates D [⋀^Fin n]→ₗ[ℂ] ℂ :=
  (ℓ ∘ₗ LinearMap.proj x).compAlternatingMap ω

theorem omL_apply {n : ℕ} (ω : Alt D V n) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (X : Fin n → ComplexLieAlgebraCoordinates D) :
    omL D ω ℓ x X = ℓ (ω X x) := rfl

def fP {k : ℕ} (ω : Alt D V (k + 1)) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) :
    ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D [⋀^Fin k]→ₗ[ℂ] ℂ :=
  (lieBracketBilin D).compr₂ (omL D ω ℓ x).curryLeft

theorem fP_apply {k : ℕ} (ω : Alt D V (k + 1)) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (a b : ComplexLieAlgebraCoordinates D)
    (R : Fin k → ComplexLieAlgebraCoordinates D) : fP D ω ℓ x a b R = ℓ (ω (Fin.cons (complexLieBracket D a b) R) x) := rfl

theorem pairT_succ_eq_alternatizeUncurryFin {k : ℕ} (ω : Alt D V (k + 1)) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N)
    (X : Fin (k + 2) → ComplexLieAlgebraCoordinates D) :
    ℓ (chevalleyEilenbergPairTerm D (k + 1) ω X x) =
      (-1 / 2 : ℂ) * AlternatingMap.alternatizeUncurryFin
        (AlternatingMap.alternatizeUncurryFinLM ∘ₗ fP D ω ℓ x) X := by
  rw [AlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinLM_comp_apply]
  simp only [chevalleyEilenbergPairTerm, map_sum, apply_ite, map_zero, map_smul, smul_eq_mul]
  rw [pair_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, fP_apply]
  rw [bracket_swap_eq_neg D (X m.succ)]
  have hn : ∀ (v : ComplexLieAlgebraCoordinates D) (R : Fin k → ComplexLieAlgebraCoordinates D), ℓ (ω (Fin.cons (-v) R) x) = -ℓ (ω (Fin.cons v R) x) := by
    intro v R
    have := (omL D ω ℓ x).map_update_smul (Fin.cons v R) 0 (-1 : ℂ) v
    simp only [Fin.update_cons_zero, omL_apply, neg_one_smul, smul_eq_mul, neg_one_mul] at this
    exact this
  have hR : ∀ h, (⟨(m.succ : ℕ) - 1, h⟩ : Fin (k + 1)) = m := fun h => Fin.ext (by simp)
  rw [hR, hn, zsmul_eq_mul]
  push_cast
  simp only [Fin.coe_castSucc, Fin.val_succ, pow_succ]
  ring

def pA : (n : ℕ) → Alt D V n → Module.Dual ℂ V → RamanujanSelberg.G D.K D.N → ComplexLieAlgebraCoordinates D [⋀^Fin (n + 1)]→ₗ[ℂ] ℂ
  | 0, _, _, _ => 0
  | k + 1, ω, ℓ, x => (-1 / 2 : ℂ) •
      AlternatingMap.alternatizeUncurryFin (AlternatingMap.alternatizeUncurryFinLM ∘ₗ fP D ω ℓ x)

theorem pA_apply_eq_pairT : ∀ (n : ℕ) (ω : Alt D V n) (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D),
    pA D n ω ℓ x X = ℓ (chevalleyEilenbergPairTerm D n ω X x)
  | 0, _, ℓ, _, _ => by simp [pA, chevalleyEilenbergPairTerm]
  | k + 1, ω, ℓ, x, X => by rw [pairT_succ_eq_alternatizeUncurryFin]; rfl

variable {σ : Representation ℂ (GL (Fin D.N) D.K) V} {ρi : Representation ℂ ((D.K →+* ℂ) → GL (Fin D.N) ℂ) V}

def g1 (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : ComplexLieAlgebraCoordinates D →ₗ[ℂ] ComplexLieAlgebraCoordinates D [⋀^Fin n]→ₗ[ℂ] ℂ where
  toFun Z :=
    { toFun := fun X => dC D j (fun y => ℓ (ω X y)) Z x + dRho D ρi Z (ω X x) ℓ
      map_update_add' := fun X i a b => by
        simp only [AlternatingMap.map_update_add, Pi.add_apply, map_add]
        rw [complexDeriv_fun_add D j (hω.2.1 _ ℓ) (hω.2.1 _ ℓ), dRho_add_v D j hE]; ring
      map_update_smul' := fun X i c a => by
        simp only [AlternatingMap.map_update_smul, Pi.smul_apply, map_smul, smul_eq_mul]
        rw [complexDeriv_const_mul D j (hω.2.1 _ ℓ), dRho_smul_v D j hE]; ring
      map_eq_zero_of_eq' := fun X i i' h hne => by
        simp only [ω.map_eq_zero_of_eq X h hne, Pi.zero_apply, map_zero]
        rw [dC_zero_fun, dRho_zero_v D j hE]; ring }
  map_add' Z Z' := by
    ext X
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, AlternatingMap.add_apply]
    rw [dC_add_direction, dRho_add_Z D j hE]; ring
  map_smul' c Z := by
    ext X
    simp only [AlternatingMap.coe_mk, MultilinearMap.coe_mk, AlternatingMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [dC_smul_direction, dRho_smul_Z D j hE]; ring

theorem g1_apply (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (Z : ComplexLieAlgebraCoordinates D) (X : Fin n → ComplexLieAlgebraCoordinates D) :
    g1 D j hE ω hω ℓ x Z X = dC D j (fun y => ℓ (ω X y)) Z x + dRho D ρi Z (ω X x) ℓ := rfl

def cA (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) : ComplexLieAlgebraCoordinates D [⋀^Fin (n + 1)]→ₗ[ℂ] ℂ :=
  AlternatingMap.alternatizeUncurryFin (g1 D j hE ω hω ℓ x) + pA D n ω ℓ x

theorem cA_apply_eq_chevalleyEilenbergValue (hE : IsArchimedeanExtension D j σ ρi) {U : Subgroup (FiniteAdelicGL₁₁ D)} {n : ℕ} (ω : Alt D V n) (hω : ω ∈ Om D j ρi U n)
    (ℓ : Module.Dual ℂ V) (x : RamanujanSelberg.G D.K D.N) (X : Fin (n + 1) → ComplexLieAlgebraCoordinates D) :
    cA D j hE ω hω ℓ x X = diagonalChevalleyEilenbergValue D j ρi n ω X ℓ x := by
  rw [cA, AlternatingMap.add_apply, pA_apply_eq_pairT, AlternatingMap.alternatizeUncurryFin_apply, diagonalChevalleyEilenbergValue]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [g1_apply]
  simp [zsmul_eq_mul]
  ring

end build

end ArtinGaloisProofs.drd
