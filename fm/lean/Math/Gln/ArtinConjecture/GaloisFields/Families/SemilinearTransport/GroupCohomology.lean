import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoefficientTransportOperators
variable {R S G : Type} [CommRing R] [CommRing S] [Group G] (φ : R →+* S) {A : Rep R G} {A' : Rep S G}

structure SL (A : Rep R G) (A' : Rep S G) where
  f : A →+ A'
  sl : ∀ (r : R) a, f (r • a) = φ r • f a
  eq : ∀ g a, f (A.ρ g a) = A'.ρ g (f a)

variable {φ} (T : SL φ A A')

def fc (n : ℕ) (x : (groupCohomology.inhomogeneousCochains A).X n) :
    (groupCohomology.inhomogeneousCochains A').X n := fun g => T.f (x g)

lemma d_cochainTransport_comm (i j : ℕ) (x : (groupCohomology.inhomogeneousCochains A).X i) :
    (groupCohomology.inhomogeneousCochains A').d i j (fc T i x) =
      fc T j ((groupCohomology.inhomogeneousCochains A).d i j x) := by
  by_cases h : i + 1 = j
  · subst h
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    refine funext fun g => ?_
    simp only [inhomogeneousCochains.d_hom_apply, fc, map_add, map_sum, T.eq, T.sl, map_pow,
      map_neg, map_one]
  · rw [HomologicalComplex.shape _ i j (by simpa using h), HomologicalComplex.shape _ i j (by simpa using h)]
    refine funext fun g => ?_
    exact (map_zero T.f).symm

lemma cyc_d (n : ℕ) (z : groupCohomology.cocycles A n) :
    inhomogeneousCochains.d A n (groupCohomology.iCocycles A n z) = 0 := by
  rw [← groupCohomology.inhomogeneousCochains.d_def]
  exact ConcreteCategory.congr_hom ((groupCohomology.inhomogeneousCochains A).iCycles_d n (n + 1)) z

lemma d_cochainTransport_iCocycles (n : ℕ) (z : groupCohomology.cocycles A n) :
    inhomogeneousCochains.d A' n (fc T n (groupCohomology.iCocycles A n z)) = 0 := by
  rw [← groupCohomology.inhomogeneousCochains.d_def, d_cochainTransport_comm, groupCohomology.inhomogeneousCochains.d_def, cyc_d]
  exact funext fun g => map_zero T.f

def fz (n : ℕ) (z : groupCohomology.cocycles A n) : groupCohomology.cocycles A' n :=
  groupCohomology.cocyclesMk (fc T n (groupCohomology.iCocycles A n z)) (d_cochainTransport_iCocycles T n z)

lemma i_fz (n : ℕ) (z : groupCohomology.cocycles A n) :
    groupCohomology.iCocycles A' n (fz T n z) = fc T n (groupCohomology.iCocycles A n z) :=
  groupCohomology.iCocycles_mk _ (d_cochainTransport_iCocycles T n z)

lemma i_inj (n : ℕ) : Function.Injective (groupCohomology.iCocycles A n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

lemma pi_surj (n : ℕ) : Function.Surjective (groupCohomology.π A n) :=
  fun x => groupCohomology_induction_on x fun z => ⟨z, rfl⟩

lemma pi_eq_zero {n : ℕ} {z : groupCohomology.cocycles A n} (h : groupCohomology.π A n z = 0) :
    ∃ (j : ℕ) (y : (groupCohomology.inhomogeneousCochains A).X j),
      (groupCohomology.inhomogeneousCochains A).d j n y = groupCohomology.iCocycles A n z := by
  let C := groupCohomology.inhomogeneousCochains A
  let j := (ComplexShape.up ℕ).prev n
  have hex := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk (C.toCycles j n) (C.homologyπ n)
    (C.toCycles_comp_homologyπ j n)) (C.homologyIsCokernel j n rfl)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z h
  refine ⟨j, y, ?_⟩
  rw [← C.toCycles_i j n]
  exact congrArg (C.iCycles n) hy

lemma pi_fz_zero {n : ℕ} {z : groupCohomology.cocycles A n} (h : groupCohomology.π A n z = 0) :
    groupCohomology.π A' n (fz T n z) = 0 := by
  obtain ⟨j, y, hy⟩ := pi_eq_zero h
  let C' := groupCohomology.inhomogeneousCochains A'
  have e : fz T n z = C'.toCycles j n (fc T j y) := by
    apply i_inj n
    rw [i_fz, ← hy, ← d_cochainTransport_comm]
    exact (ConcreteCategory.congr_hom (C'.toCycles_i j n) _).symm
  rw [e]
  exact ConcreteCategory.congr_hom (C'.toCycles_comp_homologyπ j n) _

lemma fz_add (n : ℕ) (z z' : groupCohomology.cocycles A n) : fz T n (z + z') = fz T n z + fz T n z' := by
  apply i_inj n
  rw [map_add, i_fz, i_fz, i_fz, map_add]
  exact funext fun g => map_add T.f _ _

lemma fz_smul (n : ℕ) (r : R) (z : groupCohomology.cocycles A n) : fz T n (r • z) = φ r • fz T n z := by
  apply i_inj n
  rw [map_smul, i_fz, i_fz, map_smul]
  exact funext fun g => T.sl r _

def lif (n : ℕ) (x : groupCohomology A n) : groupCohomology.cocycles A n := (pi_surj n x).choose

lemma groupCohomology_pi_lif (n : ℕ) (x : groupCohomology A n) : groupCohomology.π A n (lif n x) = x := (pi_surj n x).choose_spec

lemma well (n : ℕ) {z z' : groupCohomology.cocycles A n} (h : groupCohomology.π A n z = groupCohomology.π A n z') :
    groupCohomology.π A' n (fz T n z) = groupCohomology.π A' n (fz T n z') := by
  have h0 := pi_fz_zero T (z := z - z') (by rw [map_sub, h, sub_self])
  have e : fz T n z = fz T n (z - z') + fz T n z' := by rw [← fz_add, sub_add_cancel]
  rw [e, map_add, h0, zero_add]

def fh (n : ℕ) : groupCohomology A n →+ groupCohomology A' n :=
  AddMonoidHom.mk' (fun x => groupCohomology.π A' n (fz T n (lif n x))) fun x y => by
    rw [← map_add, ← fz_add]
    exact well T n (by rw [map_add, groupCohomology_pi_lif, groupCohomology_pi_lif, groupCohomology_pi_lif])

lemma cohomologyTransport_pi (n : ℕ) (z : groupCohomology.cocycles A n) :
    fh T n (groupCohomology.π A n z) = groupCohomology.π A' n (fz T n z) := well T n (groupCohomology_pi_lif n _)

lemma cohomologyTransport_smul (n : ℕ) (r : R) (x : groupCohomology A n) : fh T n (r • x) = φ r • fh T n x := by
  obtain ⟨z, rfl⟩ := pi_surj n x
  rw [← map_smul, cohomologyTransport_pi, cohomologyTransport_pi, fz_smul, map_smul]

lemma cohomologyTransport_leftInverse {ψ : S →+* R} (U : SL ψ A' A) (h : ∀ a, U.f (T.f a) = a) (n : ℕ) (x : groupCohomology A n) :
    fh U n (fh T n x) = x := by
  obtain ⟨z, rfl⟩ := pi_surj n x
  rw [cohomologyTransport_pi, cohomologyTransport_pi]
  congr 1
  apply i_inj n
  rw [i_fz, i_fz]
  exact funext fun g => h _

lemma cohomologyTransport_map_comm (a : A ⟶ A) (a' : A' ⟶ A') (h : ∀ v, T.f (a.hom v) = a'.hom (T.f v)) (n : ℕ)
    (x : groupCohomology A n) :
    groupCohomology.map (MonoidHom.id G) a' n (fh T n x) = fh T n (groupCohomology.map (MonoidHom.id G) a n x) := by
  obtain ⟨z, rfl⟩ := pi_surj n x
  have e1 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (groupCohomology.cochainsMap (MonoidHom.id G) a') n) (fz T n z)
  have e2 := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (groupCohomology.cochainsMap (MonoidHom.id G) a) n) z
  rw [cohomologyTransport_pi]
  refine e1.trans ?_
  refine Eq.trans ?_ (congrArg (fh T n) e2).symm
  refine Eq.trans ?_ (cohomologyTransport_pi T n _).symm
  refine congrArg (groupCohomology.π A' n) ?_
  apply i_inj n
  rw [i_fz]
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (groupCohomology.cochainsMap (MonoidHom.id G) a') n) (fz T n z)).trans ?_
  have e3 := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (groupCohomology.cochainsMap (MonoidHom.id G) a) n) z
  refine Eq.trans ?_ (congrArg (fc T n) e3).symm
  refine funext fun g => ?_
  show a'.hom (groupCohomology.iCocycles A' n (fz T n z) g) = T.f (a.hom (groupCohomology.iCocycles A n z g))
  rw [i_fz]
  exact (h _).symm

end ArtinGaloisProofs.CoefficientTransportOperators
end
