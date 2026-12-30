import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.GroupHomology.InhomogeneousChainMap
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.FiniteDomination
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.VoronoiDomination
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution.GeneralLinearFiniteHomology
open ArtinSoluble.L.Op

section Arith
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (L : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n))

abbrev Gam : Subgroup (GL (Fin n) K) := L.comap (ArtinGalois.Z.iK K n)

variable {R : Type} [CommRing R] (A : Rep.{0} R (Gam L))

def cL (m : ℕ) (t : List (GL (Fin n) K)) (b : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) : A →ₗ[R] ((Fin m → Gam L) →₀ A) :=
  if b ∈ L then πs (Gam L) A m t else 0

theorem cL_nil (m : ℕ) (b : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) : cL L A m [] b = 0 := by
  unfold cL
  split_ifs
  · exact πs_of_ne _ A m [] (by simp)
  · rfl

theorem cL_map (m : ℕ) (γ : Gam L) (t : List (GL (Fin n) K)) (b : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) :
    cL L A m (t.map ((γ : GL (Fin n) K) * ·)) (ArtinGalois.Z.iK K n γ * b * (ArtinGalois.Z.iK K n γ)⁻¹) = cL L A m t b ∘ₗ A.ρ γ⁻¹ := by
  have hγ : ArtinGalois.Z.iK K n γ ∈ L := γ.2
  have e : ArtinGalois.Z.iK K n γ * b * (ArtinGalois.Z.iK K n γ)⁻¹ ∈ L ↔ b ∈ L := by
    constructor
    · intro h
      have := L.mul_mem (L.mul_mem (L.inv_mem hγ) h) hγ
      simpa [mul_assoc] using this
    · intro h
      exact L.mul_mem (L.mul_mem hγ h) (L.inv_mem hγ)
  unfold cL
  by_cases hb : b ∈ L
  · rw [if_pos (e.2 hb), if_pos hb, πs_map]
  · rw [if_neg (fun h => hb (e.1 h)), if_neg hb, LinearMap.zero_comp]

theorem cob_cL (m : ℕ) (t : List (GL (Fin n) K)) (b : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) :
    ArtinSoluble.Z.K.cob (fun t => cL L A m t b) t = (groupHomology.inhomogeneousChains.d A m).hom ∘ₗ cL L A (m + 1) t b := by
  unfold cL
  by_cases hb : b ∈ L
  · simp only [if_pos hb]
    exact cob_πs _ A m t
  · simp only [if_neg hb, ArtinSoluble.Z.K.cob_zero, LinearMap.comp_zero]

theorem ι_face_zero {m : ℕ} (g : Fin (m + 1) → Gam L) :
    (List.ofFn fun j : Fin (m + 1) => ((Fin.partialProd g (Fin.succAbove 0 j) : Gam L) : GL (Fin n) K)) =
      (ι (Gam L) (Fin.tail g)).map (((g 0 : Gam L) : GL (Fin n) K) * ·) := by
  rw [ι, List.map_ofFn]
  congr 1
  funext j
  simp [Fin.partialProd_succ']

theorem partialProd_contractNth {G : Type} [Group G] {m : ℕ} (g : Fin (m + 1) → G) (j : Fin (m + 1)) (k : Fin (m + 1)) :
    Fin.partialProd (j.contractNth (fun x y => x * y) g) k = Fin.partialProd g (j.succ.succAbove k) := by
  induction k using Fin.induction with
  | zero => rw [Fin.partialProd_zero, Fin.succ_succAbove_zero, Fin.partialProd_zero]
  | succ k ih =>
    rw [Fin.partialProd_succ, ih, ← Fin.inv_partialProd_mul_eq_contractNth, mul_inv_cancel_left, Fin.succ_succAbove_succ]

theorem ι_face_succ {m : ℕ} (g : Fin (m + 1) → Gam L) (j : Fin (m + 1)) :
    (List.ofFn fun k : Fin (m + 1) => ((Fin.partialProd g (j.succ.succAbove k) : Gam L) : GL (Fin n) K)) =
      ι (Gam L) (j.contractNth (fun x y => x * y) g) := by
  rw [ι]
  congr 1
  funext k
  rw [partialProd_contractNth]

variable (H : List (GL (Fin n) K) → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n → Chain K n)

def GeneratorHomotopy (m : ℕ) (g : Fin m → Gam L) : A →ₗ[R] ((Fin (m + 1) → Gam L) →₀ A) := integ (H (ι (Gam L) g) 1) (cL L A (m + 1))

def InhomogeneousChainHomotopy (m : ℕ) : ((Fin m → Gam L) →₀ A) →ₗ[R] ((Fin (m + 1) → Gam L) →₀ A) := Finsupp.lsum R (GeneratorHomotopy L A H m)

theorem generatorHomotopy_map
    (Heqv : ∀ (γ : GL (Fin n) K) s a, ∀ u ∈ L, H (s.map (γ * ·)) (ArtinGalois.Z.iK K n γ * a * u) =
      (H s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K n γ * x.2 * u))
    (m : ℕ) (γ : Gam L) (g : Fin m → Gam L) :
    integ (H ((ι (Gam L) g).map ((γ : GL (Fin n) K) * ·)) 1) (cL L A (m + 1)) = GeneratorHomotopy L A H m g ∘ₗ A.ρ γ⁻¹ := by
  have e := Heqv γ (ι (Gam L) g) 1 (ArtinGalois.Z.iK K n γ)⁻¹ (L.inv_mem γ.2)
  rw [mul_one, mul_inv_cancel] at e
  rw [e, ArtinAllFieldsProofs.NeatLevelResolution.integ_mapDomain]
  simp_rw [cL_map]
  exact ArtinAllFieldsProofs.NeatLevelResolution.integ_map _ _ ⟨⟨fun φ => φ ∘ₗ A.ρ γ⁻¹, by simp⟩, fun _ _ => by simp [LinearMap.add_comp]⟩

end Arith


section Key
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (L : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n))
variable {R : Type} [CommRing R] (A : Rep.{0} R (Gam L))
variable (H P : List (GL (Fin n) K) → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n → Chain K n)

theorem cob_H (m : ℕ) (g : Fin (m + 1) → Gam L) :
    integ (H (ι (Gam L) g) 1) (ArtinSoluble.Z.K.cob (cL L A (m + 1))) =
      (groupHomology.inhomogeneousChains.d A (m + 1)).hom ∘ₗ GeneratorHomotopy L A H (m + 1) g := by
  have e : ArtinSoluble.Z.K.cob (cL L A (m + 1)) = fun t b => (groupHomology.inhomogeneousChains.d A (m + 1)).hom ∘ₗ cL L A (m + 1 + 1) t b :=
    funext fun t => funext fun b => by rw [ArtinSoluble.Z.K.cob_apply, cob_cL]
  rw [e]
  exact ArtinAllFieldsProofs.NeatLevelResolution.integ_map _ (cL L A (m + 1 + 1)) ⟨⟨fun φ => (groupHomology.inhomogeneousChains.d A (m + 1)).hom ∘ₗ φ, LinearMap.comp_zero _⟩,
    fun _ _ => LinearMap.comp_add _ _ _⟩

theorem cob_H0 (g : Fin 0 → Gam L) :
    integ (H (ι (Gam L) g) 1) (ArtinSoluble.Z.K.cob (cL L A 0)) = (groupHomology.inhomogeneousChains.d A 0).hom ∘ₗ GeneratorHomotopy L A H 0 g := by
  have e : ArtinSoluble.Z.K.cob (cL L A 0) = fun t b => (groupHomology.inhomogeneousChains.d A 0).hom ∘ₗ cL L A (0 + 1) t b :=
    funext fun t => funext fun b => by rw [ArtinSoluble.Z.K.cob_apply, cob_cL]
  rw [e]
  exact ArtinAllFieldsProofs.NeatLevelResolution.integ_map _ (cL L A (0 + 1)) ⟨⟨fun φ => (groupHomology.inhomogeneousChains.d A 0).hom ∘ₗ φ, LinearMap.comp_zero _⟩,
    fun _ _ => LinearMap.comp_add _ _ _⟩

theorem cob_side
    (Heqv : ∀ (γ : GL (Fin n) K) s a, ∀ u ∈ L, H (s.map (γ * ·)) (ArtinGalois.Z.iK K n γ * a * u) =
      (H s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K n γ * x.2 * u))
    (m : ℕ) (g : Fin (m + 1) → Gam L) :
    ArtinSoluble.Z.K.cob (fun s a => integ (H s a) (cL L A (m + 1))) (ι (Gam L) g) 1 =
      GeneratorHomotopy L A H m (Fin.tail g) ∘ₗ A.ρ (g 0)⁻¹ +
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j.1 + 1) • GeneratorHomotopy L A H m (j.contractNth (fun x y => x * y) g) := by
  rw [ArtinSoluble.Z.K.cob_apply, ι, ArtinSoluble.Z.K.cob_ofFn, Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
  rw [ι_face_zero, generatorHomotopy_map L A H Heqv]
  simp_rw [ι_face_succ]
  rfl

theorem coboundary_integral_degree_zero (H0 : H [] = 0) (g : Fin 0 → Gam L) :
    ArtinSoluble.Z.K.cob (fun s a => integ (H s a) (cL L A 0)) (ι (Gam L) g) 1 = 0 := by
  rw [ArtinSoluble.Z.K.cob_apply, ι, ArtinSoluble.Z.K.cob_ofFn, Fin.sum_univ_one]
  simp [H0, ArtinSoluble.L.Op.integ]

theorem key_succ
    (Heqv : ∀ (γ : GL (Fin n) K) s a, ∀ u ∈ L, H (s.map (γ * ·)) (ArtinGalois.Z.iK K n γ * a * u) =
      (H s a).mapDomain fun x => (x.1.map (γ * ·), ArtinGalois.Z.iK K n γ * x.2 * u))
    (Hid : ∀ (A' : Type) [AddCommGroup A'] (c : List (GL (Fin n) K) → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n → A'), c [] = 0 → ∀ s a,
      c s a = integ (P s a) c + integ (H s a) (ArtinSoluble.Z.K.cob c) + ArtinSoluble.Z.K.cob (fun s a => integ (H s a) c) s a)
    (m : ℕ) (g : Fin (m + 1) → Gam L) (a : A) :
    Finsupp.single g a - (groupHomology.inhomogeneousChains.d A (m + 1)).hom (InhomogeneousChainHomotopy L A H (m + 1) (Finsupp.single g a))
      - InhomogeneousChainHomotopy L A H m ((groupHomology.inhomogeneousChains.d A m).hom (Finsupp.single g a)) =
        integ (P (ι (Gam L) g) 1) (cL L A (m + 1)) a := by
  have e := Hid _ (cL L A (m + 1)) (funext fun b => cL_nil L A (m + 1) b) (ι (Gam L) g) 1
  rw [cob_H, cob_side L A H Heqv] at e
  have e1 : cL L A (m + 1) (ι (Gam L) g) 1 = Finsupp.lsingle g := by rw [cL, if_pos L.one_mem, πs_ι]
  rw [e1] at e
  have e' := congrArg (fun φ => φ a) e
  simp only [Finsupp.lsingle_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply] at e'
  have hX : (groupHomology.inhomogeneousChains.d A (m + 1)).hom (InhomogeneousChainHomotopy L A H (m + 1) (Finsupp.single g a)) =
      (groupHomology.inhomogeneousChains.d A (m + 1)).hom (GeneratorHomotopy L A H (m + 1) g a) := by
    rw [InhomogeneousChainHomotopy, Finsupp.lsum_single]
  have hY : InhomogeneousChainHomotopy L A H m ((groupHomology.inhomogeneousChains.d A m).hom (Finsupp.single g a)) =
      GeneratorHomotopy L A H m (Fin.tail g) (A.ρ (g 0)⁻¹ a) +
        ∑ j : Fin (m + 1), ((-1 : ℤ) ^ (j.1 + 1) • GeneratorHomotopy L A H m (j.contractNth (fun x y => x * y) g)) a := by
    erw [groupHomology.inhomogeneousChains.d_single]
    rw [map_add, map_sum, InhomogeneousChainHomotopy, Finsupp.lsum_single]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Finsupp.lsum_single, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul R]
    push_cast
    rfl
  rw [hX, hY]
  rw [e']
  abel

theorem key_zero (H0 : H [] = 0)
    (Hid : ∀ (A' : Type) [AddCommGroup A'] (c : List (GL (Fin n) K) → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n → A'), c [] = 0 → ∀ s a,
      c s a = integ (P s a) c + integ (H s a) (ArtinSoluble.Z.K.cob c) + ArtinSoluble.Z.K.cob (fun s a => integ (H s a) c) s a)
    (g : Fin 0 → Gam L) (a : A) :
    Finsupp.single g a - (groupHomology.inhomogeneousChains.d A 0).hom (InhomogeneousChainHomotopy L A H 0 (Finsupp.single g a)) =
        integ (P (ι (Gam L) g) 1) (cL L A 0) a := by
  have e := Hid _ (cL L A 0) (funext fun b => cL_nil L A 0 b) (ι (Gam L) g) 1
  rw [cob_H0, coboundary_integral_degree_zero L A H H0] at e
  have e1 : cL L A 0 (ι (Gam L) g) 1 = Finsupp.lsingle g := by rw [cL, if_pos L.one_mem, πs_ι]
  rw [e1] at e
  have e' := congrArg (fun φ => φ a) e
  simp only [Finsupp.lsingle_apply, LinearMap.add_apply, LinearMap.comp_apply, add_zero] at e'
  rw [InhomogeneousChainHomotopy, Finsupp.lsum_single, e']
  abel

end Key

section Fin
variable {K : Type} [Field K] [NumberField K] {n : ℕ} (L : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n))
variable {R : Type} [CommRing R] (A : Rep.{0} R (Gam L))

def γy (y : List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) : GL (Fin n) K :=
  if h : ∃ γ : GL (Fin n) K, ArtinGalois.Z.iK K n γ * y.2 ∈ L then h.choose else 1

def zl (y : List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) : List (GL (Fin n) K) := y.1.map (γy L y * ·)

def FiniteChainSubmodule (T : Finset (List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n)) (m : ℕ) : Submodule R ((Fin m → Gam L) →₀ A) :=
  ⨆ y : T, LinearMap.range (πs (Gam L) A m (zl L y.1))

theorem fg_Fsub_of_finite [Module.Finite R A] (T : Finset (List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n)) (m : ℕ) : (FiniteChainSubmodule L A T m).FG :=
  Submodule.fg_iSup _ fun _ => by rw [LinearMap.range_eq_map]; exact Module.Finite.fg_top.map _

theorem cL_mem (T : Finset (List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n)) (m : ℕ) {y : List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n} (hy : y ∈ T)
    (γ : GL (Fin n) K) {u : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n} (hu : u ∈ L) (a : A) :
    cL L A m (y.1.map (γ * ·)) (ArtinGalois.Z.iK K n γ * y.2 * u) a ∈ FiniteChainSubmodule L A T m := by
  unfold cL
  split_ifs with hb
  · have h1 : ArtinGalois.Z.iK K n γ * y.2 ∈ L := by simpa using L.mul_mem hb (L.inv_mem hu)
    have ex : ∃ γ' : GL (Fin n) K, ArtinGalois.Z.iK K n γ' * y.2 ∈ L := ⟨γ, h1⟩
    have hs : ArtinGalois.Z.iK K n (γy L y) * y.2 ∈ L := by rw [γy, dif_pos ex]; exact ex.choose_spec
    have hδ : γ * (γy L y)⁻¹ ∈ Gam L := by
      change ArtinGalois.Z.iK K n (γ * (γy L y)⁻¹) ∈ L
      have := L.mul_mem h1 (L.inv_mem hs)
      simpa [map_mul, map_inv, mul_assoc] using this
    have el : y.1.map (γ * ·) = (zl L y).map (((⟨_, hδ⟩ : Gam L) : GL (Fin n) K) * ·) := by
      rw [zl, List.map_map]
      congr 1
      funext x
      simp [mul_assoc]
    rw [el, πs_map]
    exact Submodule.mem_iSup_of_mem ⟨y, hy⟩ ⟨_, rfl⟩
  · exact zero_mem _

theorem integ_P_mem (T : Finset (List (GL (Fin n) K) × ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n)) (P : List (GL (Fin n) K) → ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n → Chain K n)
    (Psupp : ∀ s a, ∀ x ∈ (P s a).support, ∃ y ∈ T, ∃ γ, ∃ u ∈ L, x = (y.1.map (γ * ·), ArtinGalois.Z.iK K n γ * y.2 * u))
    (m : ℕ) (s : List (GL (Fin n) K)) (a : A) : integ (P s 1) (cL L A m) a ∈ FiniteChainSubmodule L A T m := by
  have key : integ (P s 1) (cL L A m) a = integ (P s 1) (fun t b => cL L A m t b a) :=
    (ArtinAllFieldsProofs.NeatLevelResolution.integ_map (P s 1) (cL L A m) ⟨⟨fun φ => φ a, rfl⟩, fun _ _ => rfl⟩).symm
  rw [key]
  refine ArtinAllFieldsProofs.NeatLevelResolution.integ_mem _ fun x hx => ?_
  obtain ⟨y, hy, γ, u, hu, rfl⟩ := Psupp s 1 x hx
  exact cL_mem L A T m hy γ hu a

theorem finite_homology_GL_totallyComplex [NumberField.IsTotallyComplex K] {R : Type} [CommRing R] [IsNoetherianRing R]
    (op : IsOpen (L : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n))) (cpt : IsCompact (L : Set (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n)))
    (neat : ∀ (a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K n) (γ : GL (Fin n) K), a⁻¹ * ArtinGalois.Z.iK K n γ * a ∈ L → IsOfFinOrder γ → γ = 1) :
    ArtinAllFieldsProofs.NeatLevelResolution.FinHom R (Gam L) := by
  intro A hA k
  obtain ⟨T, P, H, H0, -, Heqv, Psupp, Hid⟩ := (IsNeat.mk op cpt (fun γ a => neat a γ) : IsNeat L).exists_dominate
  refine finite_homology_of_cycles (groupHomology.inhomogeneousChains A) k (InhomogeneousChainHomotopy L A H k) (FiniteChainSubmodule L A T k) (fg_Fsub_of_finite L A T k) ?_
  intro z
  cases k with
  | zero =>
    rw [groupHomology.inhomogeneousChains.d_def]
    suffices h : ∀ x : (Fin 0 → Gam L) →₀ A, x - (groupHomology.inhomogeneousChains.d A 0).hom (InhomogeneousChainHomotopy L A H 0 x) ∈ FiniteChainSubmodule L A T 0 from
      h _
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hx hy
    | single g a => rw [key_zero L A H P H0 Hid]; exact integ_P_mem L A T P Psupp 0 _ a
  | succ m =>
    rw [groupHomology.inhomogeneousChains.d_def]
    have hz : (groupHomology.inhomogeneousChains.d A m).hom ((HomologicalComplex.iCycles (groupHomology.inhomogeneousChains A) (m + 1)).hom z) = 0 := by
      have := (groupHomology.inhomogeneousChains A).iCycles_d (m + 1) m
      rw [groupHomology.inhomogeneousChains.d_def] at this
      exact congrArg (fun f => f.hom z) this
    have gen : ∀ x : (Fin (m + 1) → Gam L) →₀ A, x - (groupHomology.inhomogeneousChains.d A (m + 1)).hom (InhomogeneousChainHomotopy L A H (m + 1) x)
        - InhomogeneousChainHomotopy L A H m ((groupHomology.inhomogeneousChains.d A m).hom x) ∈ FiniteChainSubmodule L A T (m + 1) := by
      intro x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        have e : ∀ (u v : (Fin (m + 1) → Gam L) →₀ A) (p q r s : _), (u + v) - (p + q) - (r + s) = (u - p - r) + (v - q - s) :=
          fun u v p q r s => by abel
        rw [map_add, map_add, map_add, map_add, e]; exact add_mem hx hy
      | single g a => rw [key_succ L A H P Heqv Hid]; exact integ_P_mem L A T P Psupp (m + 1) _ a
    have := gen ((HomologicalComplex.iCycles (groupHomology.inhomogeneousChains A) (m + 1)).hom z)
    rwa [hz, map_zero, sub_zero] at this

end Fin

end ArtinAllFieldsProofs.NeatLevelResolution.GeneralLinearFiniteHomology
