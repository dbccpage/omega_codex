import Gln.ArtinConjecture.GaloisFields.Algebra.SemilinearTrace.RelationAlgebra
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.SemilinearTraceIntegrality
open ArtinGalois.FA Module

section Obj
variable {B : Type} [CommRing B] {j : ℕ} (P : Fin j → Polynomial B) (γB : B →+* B)
  (hinv : ∀ k, (P k).map γB = P k)

structure SemilinearModuleObject where
  C : Type
  [g : AddCommGroup C]
  [m1 : Module (B1 P) C]
  [m : Module B C]
  [t : IsScalarTower B (B1 P) C]
  [fin : Module.Finite B C]
  u : C →ₛₗ[relationAlgebraMap P γB hinv] C

attribute [instance] SemilinearModuleObject.g SemilinearModuleObject.m1 SemilinearModuleObject.m SemilinearModuleObject.t SemilinearModuleObject.fin

variable {P γB hinv}

lemma semilinearModuleObject_finite (O : SemilinearModuleObject P γB hinv) : Module.Finite (B1 P) O.C :=
  Module.Finite.of_restrictScalars_finite B (B1 P) O.C

lemma semilinearModuleObject_exists_span_eq_top (O : SemilinearModuleObject P γB hinv) : ∃ (n : ℕ) (s : Fin n → O.C), Submodule.span (B1 P) (Set.range s) = ⊤ :=
  Submodule.fg_iff_exists_fin_generating_family.1 (semilinearModuleObject_finite O).fg_top

def rk (O : SemilinearModuleObject P γB hinv) : ℕ := (semilinearModuleObject_exists_span_eq_top O).choose
def gen (O : SemilinearModuleObject P γB hinv) : Fin (rk O) → O.C := (semilinearModuleObject_exists_span_eq_top O).choose_spec.choose
lemma gen_span (O : SemilinearModuleObject P γB hinv) : Submodule.span (B1 P) (Set.range (gen O)) = ⊤ :=
  (semilinearModuleObject_exists_span_eq_top O).choose_spec.choose_spec

def pc (O : SemilinearModuleObject P γB hinv) : (Fin (rk O) → B1 P) →ₗ[B1 P] O.C where
  toFun v := ∑ i, v i • gen O i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, mul_smul]

lemma pc_surjective (O : SemilinearModuleObject P γB hinv) : Function.Surjective (pc O) := by
  intro x
  have hx : x ∈ Submodule.span (B1 P) (Set.range (gen O)) := by rw [gen_span]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (B1 P)).1 hx
  exact ⟨c, hc⟩

def wl (O : SemilinearModuleObject P γB hinv) (i : Fin (rk O)) : Fin (rk O) → B1 P := (pc_surjective O (O.u (gen O i))).choose

lemma pc_wl_eq_u_gen (O : SemilinearModuleObject P γB hinv) (i : Fin (rk O)) : pc O (wl O i) = O.u (gen O i) :=
  (pc_surjective O (O.u (gen O i))).choose_spec

def uF (O : SemilinearModuleObject P γB hinv) : (Fin (rk O) → B1 P) →ₛₗ[relationAlgebraMap P γB hinv] (Fin (rk O) → B1 P) where
  toFun v := ∑ i, relationAlgebraMap P γB hinv (v i) • wl O i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by ext t; simp [mul_assoc]

lemma pc_uF_eq_u_pc (O : SemilinearModuleObject P γB hinv) (v : Fin (rk O) → B1 P) : pc O (uF O v) = O.u (pc O v) := by
  simp only [uF, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, pc_wl_eq_u_gen]
  simp only [pc, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.map_smulₛₗ]

def uK (O : SemilinearModuleObject P γB hinv) : LinearMap.ker (pc O) →ₛₗ[relationAlgebraMap P γB hinv] LinearMap.ker (pc O) where
  toFun x := ⟨uF O x, by rw [LinearMap.mem_ker, pc_uF_eq_u_pc, LinearMap.mem_ker.1 x.2, map_zero]⟩
  map_add' x y := by ext1; simp
  map_smul' c x := by ext1; simp

variable [IsNoetherianRing B] [hB1 : Module.Finite B (B1 P)]

lemma ker_fin (O : SemilinearModuleObject P γB hinv) : Module.Finite B (LinearMap.ker (pc O)) :=
  Module.Finite.of_injective ((LinearMap.ker (pc O)).subtype.restrictScalars B) Subtype.val_injective

def nxt (O : SemilinearModuleObject P γB hinv) : SemilinearModuleObject P γB hinv :=
  @SemilinearModuleObject.mk B _ j P γB hinv (LinearMap.ker (pc O)) _ _ _ _ (ker_fin O) (uK O)

def sq (O0 : SemilinearModuleObject P γB hinv) : ℕ → SemilinearModuleObject P γB hinv
  | 0 => O0
  | i + 1 => nxt (sq O0 i)

lemma sq_free (hsyz : RegularLocalSyzygyFree) [IsRegularLocalRing B] (hfr : Module.Free B (B1 P)) :
    ∃ e : ℕ, ∀ O0 : SemilinearModuleObject P γB hinv, Module.Free B (sq O0 e).C := by
  obtain ⟨e, he⟩ := hsyz B
  refine ⟨e, fun O0 => ?_⟩
  exact he (fun i => (sq O0 i).C) (fun i => Fin (rk (sq O0 i)) → B1 P)
    (fun i => (pc (sq O0 i)).restrictScalars B)
    (fun i => (LinearMap.ker (pc (sq O0 i))).subtype.restrictScalars B)
    (fun i => pc_surjective _) (fun i => Subtype.val_injective)
    (fun i => LinearMap.exact_subtype_ker_map _)

end Obj
end ArtinGaloisProofs.SemilinearTraceIntegrality
