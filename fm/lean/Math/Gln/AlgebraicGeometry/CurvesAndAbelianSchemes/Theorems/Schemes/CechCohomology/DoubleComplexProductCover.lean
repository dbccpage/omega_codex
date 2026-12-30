import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.Away.Basic
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.OrderedAffineCover
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CoverOfOpen
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Proofs.OpenCommand
import Mathlib
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.OfModules
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.ModulePresheaf.Hom
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.DoubleComplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.CechBicomplex
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Definitions.CechCohomology.IteratedCech
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CoherentSheaves.RestrictQuasicoherent
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.QuasicoherentExactness
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.CechCohomology.ZeroCocyclesGlobalSections
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.TotalCohomologyOfExactRows
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.HomologicalAlgebra.DoubleComplex.TotalCohomologyOfTranspose
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent

set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

p2m_open "AlgebraicGeometry FermatProofs.S_AlgebraicGeometry_OModulePresheaf_d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.basicOpen_res IsAffine Spec Scheme IsSeparated isAffineOpen_top IsAffineOpen Scheme.OrderedAffineCover OModulePresheaf Scheme.OrderedAffineCoverOf Scheme.OrderedAffineCoverOf.Idx Scheme.OrderedAffineCoverOf.inter Scheme.OrderedAffineCoverOf.face Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "res_refl_apply res_res cochain d IsQuasicoherent res res_smul module obj moduleSections"
namespace AffineAcyclicF0
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

universe u
section AltImg

variable {V : Scheme.{u}} {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)

abbrev altImg {i : ℕ} (s : K.Idx i) : Finset K.ι :=
  Finset.univ.image s.1

theorem card_altImg {i : ℕ} (s : K.Idx i) :
    (altImg K s).card = i + 1 := by
  rw [Finset.card_image_of_injective _ s.2.injective, Finset.card_univ, Fintype.card_fin]

theorem altIdx_canonical {i : ℕ} (s : K.Idx i) :
    s.1 = (altImg K s).orderEmbOfFin (card_altImg K s) :=
  Finset.orderEmbOfFin_unique _ (fun k => Finset.mem_image_of_mem _ (Finset.mem_univ k)) s.2

theorem altIdx_eq_of_altImg {i : ℕ} {s t : K.Idx i}
    (h : altImg K s = altImg K t) : s = t := by
  apply Subtype.ext
  rw [altIdx_canonical K s]
  exact (Finset.orderEmbOfFin_unique (card_altImg K s)
    (fun k => h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) t.2).symm

theorem altOpen_eq_biInf {i : ℕ} (s : K.Idx i) :
    K.inter s = ⨅ j ∈ altImg K s, K.U j := by
  refine le_antisymm (le_iInf₂ fun j hj => ?_) (le_iInf fun k => biInf_le _
    (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
  exact iInf_le _ k

theorem altImg_altFace {i : ℕ} (s : K.Idx (i + 1))
    (j : Fin (i + 2)) :
    altImg K (K.face s j)
      = (altImg K s).erase (s.1 j) := by
  ext x
  simp only [altImg, Scheme.OrderedAffineCoverOf.face, Finset.mem_image, Finset.mem_univ,
    true_and, Finset.mem_erase, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨s.2.injective.ne (Fin.succAbove_ne j k), Fin.succAbove j k, rfl⟩
  · rintro ⟨hne, k, rfl⟩
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (fun h => hne (congrArg s.1 h))
    exact ⟨k', rfl⟩

def altOfFinset {i : ℕ} (T : Finset K.ι) (hT : T.card = i + 1) :
    K.Idx i :=
  ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩

theorem altImg_altOfFinset {i : ℕ} (T : Finset K.ι) (hT : T.card = i + 1) :
    altImg K (altOfFinset K T hT) = T :=
  Finset.image_orderEmbOfFin_univ T hT

theorem altImg_deg0 (σ : K.Idx 0) :
    altImg K σ = {σ.1 0} := by
  refine Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ 0), fun x hx => ?_⟩
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx; rw [← hj, Fin.fin_one_eq_zero j]

def altPos {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∈ altImg K s) : Fin (i + 1) :=
  ((altImg K s).orderIsoOfFin (card_altImg K s)).symm ⟨j, hj⟩

theorem altIdx_val_altPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∈ altImg K s) :
    s.1 (altPos K s j hj) = j := by
  rw [altIdx_canonical K s, ← Finset.coe_orderIsoOfFin_apply,
    altPos, OrderIso.apply_symm_apply]

theorem altPos_val {i : ℕ} (s : K.Idx i) (p : Fin (i + 1)) :
    altPos K s (s.1 p) (Finset.mem_image_of_mem _ (Finset.mem_univ p)) = p :=
  s.2.injective (altIdx_val_altPos K s (s.1 p) _)

def altInsert {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∉ altImg K s) : K.Idx (i + 1) :=
  altOfFinset K (insert j (altImg K s))
    (by rw [Finset.card_insert_of_notMem hj, card_altImg])

theorem altImg_altInsert {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    altImg K (altInsert K s j hj)
      = insert j (altImg K s) :=
  altImg_altOfFinset K _ _

def insPos {i : ℕ} (s : K.Idx i) (j : K.ι)
    (hj : j ∉ altImg K s) : Fin (i + 2) :=
  altPos K (altInsert K s j hj) j
    (by rw [altImg_altInsert]; exact Finset.mem_insert_self j _)

theorem altInsert_val_insertPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    (altInsert K s j hj).1 (insPos K s j hj) = j :=
  altIdx_val_altPos K _ j _

theorem altFace_altInsert_insertPos {i : ℕ} (s : K.Idx i)
    (j : K.ι) (hj : j ∉ altImg K s) :
    K.face (altInsert K s j hj)
      (insPos K s j hj) = s := by
  apply altIdx_eq_of_altImg
  rw [altImg_altFace, altInsert_val_insertPos,
    altImg_altInsert, Finset.erase_insert hj]

theorem altPos_congr {i : ℕ} {s t : K.Idx i}
    (h : s = t) (j : K.ι) (hjs : j ∈ altImg K s)
    (hjt : j ∈ altImg K t) :
    altPos K s j hjs = altPos K t j hjt := by
  subst h; rfl

theorem altInsert_altFace_altPos {i : ℕ} (σ : K.Idx (i + 1))
    (j : K.ι) (hj : j ∈ altImg K σ)
    (hjp : j ∉ altImg K
      (K.face σ (altPos K σ j hj))) :
    altInsert K (K.face σ (altPos K σ j hj))
      j hjp = σ := by
  apply altIdx_eq_of_altImg
  rw [altImg_altInsert, altImg_altFace,
    altIdx_val_altPos, Finset.insert_erase hj]

theorem altFace_altPos {i : ℕ} (σ : K.Idx (i + 1))
    (j : K.ι) (hj : j ∈ altImg K σ)
    (hjp : j ∉ altImg K
      (K.face σ (altPos K σ j hj))) :
    insPos K (K.face σ (altPos K σ j hj)) j hjp
      = altPos K σ j hj := by
  unfold insPos
  exact altPos_congr K
    (altInsert_altFace_altPos K σ j hj hjp) j _ hj

theorem altFace_altInsert_ne {i : ℕ} (s : K.Idx (i + 1))
    (j : K.ι) (hj : j ∉ altImg K s)
    (k : Fin (i + 3)) (hk : k ≠ insPos K s j hj) :
    ∃ (p : Fin (i + 2)) (hjp : j ∉ altImg K (K.face s p)),
      K.face (altInsert K s j hj) k
        = altInsert K (K.face s p) j hjp
      ∧ (altInsert K s j hj).1 k = s.1 p := by
  set m := (altInsert K s j hj).1 k with hm_def
  have hmne : m ≠ j := fun heq => hk ((altInsert K s j hj).2.injective
    (heq.trans (altInsert_val_insertPos K s j hj).symm))
  have hmem : m ∈ altImg K s := by
    have : m ∈ altImg K (altInsert K s j hj) :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [altImg_altInsert] at this
    exact (Finset.mem_insert.mp this).resolve_left hmne
  refine ⟨altPos K s m hmem, ?_, ?_, ?_⟩
  · rw [altImg_altFace, altIdx_val_altPos]
    exact fun h => hj (Finset.mem_of_mem_erase h)
  · apply altIdx_eq_of_altImg
    rw [altImg_altFace, altImg_altInsert,
      altImg_altInsert, altImg_altFace,
      altIdx_val_altPos, Finset.erase_insert_of_ne hmne.symm]
  · exact (altIdx_val_altPos K s m hmem).symm

end AltImg

section FCochain

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)

abbrev cochainOf (i : ℕ) : Type u := ∀ s : K.Idx i, F.obj (K.inter s)

def dOf (i : ℕ) : cochainOf F K i →ₗ[R] cochainOf F K (i + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    ((F.res (K.inter_le_inter_face s j)).comp (LinearMap.proj (K.face s j)))

theorem dOf_apply (i : ℕ) (c : cochainOf F K i) (s : K.Idx (i + 1)) :
    dOf F K i c s = ∑ j : Fin (i + 2), ((-1 : ℤ) ^ (j : ℕ)) • F.res (K.inter_le_inter_face s j) (c (K.face s j)) := by
  simp only [dOf, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem altC_at_eq {n : ℕ} (z : cochainOf F K n) {σ τ : K.Idx n} (h : σ = τ)
    {O : V.Opens} (hσ : O ≤ K.inter σ) (hτ : O ≤ K.inter τ) :
    F.res hσ (z σ) = F.res hτ (z τ) := by
  subst h; rfl

theorem res_self {O : V.Opens} (h : O ≤ O) (x : F.obj O) : F.res h x = x := F.res_refl_apply O x

end FCochain

section WholeSpace

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W) (i₀ : K.ι) (hi₀ : K.U i₀ = W)
include hi₀

theorem altOpen_altInsert {i : ℕ} (s : K.Idx i)
    (hj : i₀ ∉ altImg K s) :
    K.inter (altInsert K s i₀ hj)
      = K.inter s := by
  refine le_antisymm ?_ (le_iInf fun k => ?_)
  · have := K.inter_le_inter_face (altInsert K s i₀ hj)
      (insPos K s i₀ hj)
    rwa [altFace_altInsert_insertPos] at this
  · by_cases hk : k = insPos K s i₀ hj
    · rw [hk, altInsert_val_insertPos, hi₀]
      exact K.inter_le_base s
    · have hmem : (altInsert K s i₀ hj).1 k ∈ altImg K s := by
        have h1 : (altInsert K s i₀ hj).1 k
            ∈ altImg K (altInsert K s i₀ hj) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ k)
        rw [altImg_altInsert] at h1
        refine (Finset.mem_insert.mp h1).resolve_left fun heq => hk ?_
        exact (altInsert K s i₀ hj).2.injective
          (heq.trans (altInsert_val_insertPos K s i₀ hj).symm)
      obtain ⟨p, -, hp⟩ := Finset.mem_image.mp hmem
      rw [← hp]; exact iInf_le _ p

def htpy (i : ℕ) : cochainOf F K (i + 1) →ₗ[R] cochainOf F K i :=
  LinearMap.pi fun σ =>
    if hσ : i₀ ∈ altImg K σ then 0
    else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
      ((F.res (ge_of_eq (altOpen_altInsert K i₀ hi₀ σ hσ))).comp
        (LinearMap.proj (R := R) (altInsert K σ i₀ hσ)))

theorem htpy_apply (i : ℕ) (z : cochainOf F K (i + 1)) (σ : K.Idx i) :
    htpy F K i₀ hi₀ i z σ =
      if hσ : i₀ ∈ altImg K σ then 0
      else ((-1 : ℤ) ^ ((insPos K σ i₀ hσ : ℕ))) •
        F.res (ge_of_eq (altOpen_altInsert K i₀ hi₀ σ hσ)) (z (altInsert K σ i₀ hσ)) := by
  simp only [htpy, LinearMap.pi_apply]
  split_ifs with h
  · rfl
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply]

omit hi₀ in

theorem notMem_altImg_altFace {i : ℕ} (σ : K.Idx (i + 1))
    (hσ : i₀ ∉ altImg K σ) (p : Fin (i + 2)) :
    i₀ ∉ altImg K (K.face σ p) := by
  rw [altImg_altFace]; exact fun h => hσ (Finset.mem_of_mem_erase h)

omit hi₀ in

theorem sign_rel {i : ℕ} (σ : K.Idx (i + 1))
    (hσ : i₀ ∉ altImg K σ) (p : Fin (i + 2)) :
    K.face (altInsert K σ i₀ hσ)
        ((insPos K σ i₀ hσ).succAbove p)
      = altInsert K (K.face σ p) i₀
          (notMem_altImg_altFace K i₀ σ hσ p)
    ∧ (insPos K σ i₀ hσ : ℕ)
        + ((insPos K σ i₀ hσ).succAbove p : ℕ)
      = (p : ℕ) + (insPos K (K.face σ p) i₀
          (notMem_altImg_altFace K i₀ σ hσ p) : ℕ) + 1 := by
  have hjp := notMem_altImg_altFace K i₀ σ hσ p

  have hval : (altInsert K σ i₀ hσ).1
      ((insPos K σ i₀ hσ).succAbove p) = σ.1 p :=
    congrFun (congrArg Subtype.val (altFace_altInsert_insertPos K σ i₀ hσ)) p

  have heq : K.face (altInsert K σ i₀ hσ)
        ((insPos K σ i₀ hσ).succAbove p)
      = altInsert K (K.face σ p) i₀ hjp := by
    apply altIdx_eq_of_altImg
    rw [altImg_altFace, altImg_altInsert,
      altImg_altInsert, altImg_altFace, hval,
      Finset.erase_insert_of_ne
        (fun h => hσ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _, h.symm⟩))]
  refine ⟨heq, ?_⟩

  have hq_eq : (insPos K σ i₀ hσ : Fin _)
      = ((insPos K σ i₀ hσ).succAbove p).succAbove
          (insPos K (K.face σ p) i₀ hjp) := by
    refine (altInsert K σ i₀ hσ).2.injective ?_
    have step : (altInsert K σ i₀ hσ).1
        (((insPos K σ i₀ hσ).succAbove p).succAbove
          (insPos K (K.face σ p) i₀ hjp))
        = (altInsert K (K.face σ p) i₀ hjp).1
            (insPos K (K.face σ p) i₀ hjp) :=
      congrFun (congrArg Subtype.val heq) _
    rw [altInsert_val_insertPos K σ i₀ hσ, step,
      altInsert_val_insertPos]

  set q := insPos K σ i₀ hσ
  set q' := insPos K (K.face σ p) i₀ hjp
  have hcast : ∀ {n} (a : Fin n), (a.castSucc : ℕ) = (a : ℕ) := fun _ => rfl
  rcases lt_or_ge p.castSucc q with hpq | hpq
  · have hkp : (q.succAbove p : ℕ) = (p : ℕ) := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hpq, hcast]
    have hpqN : (p : ℕ) < (q : ℕ) := by have := hpq; rwa [Fin.lt_def, hcast] at this
    have hqq' : (q : ℕ) = (q' : ℕ) + 1 := by
      rcases lt_or_ge q'.castSucc (q.succAbove p) with h | h
      · exfalso
        have hN : (q' : ℕ) < (q.succAbove p : ℕ) := by rwa [Fin.lt_def, hcast] at h
        have : (q : ℕ) = (q' : ℕ) := by
          rw [show (q:ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
            Fin.succAbove_of_castSucc_lt _ _ h, hcast]
        omega
      · rw [show (q:ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
          Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
    omega
  · have hkp : (q.succAbove p : ℕ) = (p : ℕ) + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hpq, Fin.val_succ]
    have hpqN : (q : ℕ) ≤ (p : ℕ) := by have := hpq; rwa [Fin.le_def, hcast] at this
    have hqq' : (q : ℕ) = (q' : ℕ) := by
      rcases lt_or_ge q'.castSucc (q.succAbove p) with h | h
      · rw [show (q:ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
          Fin.succAbove_of_castSucc_lt _ _ h, hcast]
      · exfalso
        have hN : (q.succAbove p : ℕ) ≤ (q' : ℕ) := by rwa [Fin.le_def, hcast] at h
        have : (q : ℕ) = (q' : ℕ) + 1 := by
          rw [show (q:ℕ) = ((q.succAbove p).succAbove q':ℕ) from congrArg Fin.val hq_eq,
            Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ]
        omega
    omega

theorem htpy_rel (i : ℕ) :
    dOf F K i ∘ₗ htpy F K i₀ hi₀ i
      + htpy F K i₀ hi₀ (i + 1) ∘ₗ dOf F K (i + 1)
      = LinearMap.id := by
  refine LinearMap.ext fun z => funext fun σ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply]
  by_cases hσ : i₀ ∈ altImg K σ
  · rw [htpy_apply F K i₀ hi₀, dif_pos hσ, add_zero, dOf_apply]
    set p₀ := altPos K σ i₀ hσ with hp₀
    have hjp₀ : i₀ ∉ altImg K (K.face σ p₀) := by
      rw [altImg_altFace, hp₀, altIdx_val_altPos]
      exact Finset.notMem_erase _ _
    rw [Finset.sum_eq_single p₀]
    · rw [htpy_apply F K i₀ hi₀, dif_neg hjp₀,
        altFace_altPos K σ i₀ hσ hjp₀, map_zsmul, smul_smul,
        ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
        F.res_res,
        altC_at_eq F K z (altInsert_altFace_altPos K σ i₀ hσ hjp₀)
          _ le_rfl,
        res_self]
    · intro j _ hj
      have hjmem : i₀ ∈ altImg K (K.face σ j) := by
        rw [altImg_altFace]
        refine Finset.mem_erase.mpr ⟨fun heq => hj ?_, hσ⟩
        have h1 : σ.1 j = σ.1 p₀ :=
          heq.symm.trans (altIdx_val_altPos K σ i₀ hσ).symm
        exact σ.2.injective h1
      rw [htpy_apply F K i₀ hi₀, dif_pos hjmem, map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [htpy_apply F K i₀ hi₀, dif_neg hσ,
      dOf_apply F K (i + 1) z,
      Fin.sum_univ_succAbove _ (insPos K σ i₀ hσ), map_add, smul_add,
      map_zsmul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
      F.res_res,
      altC_at_eq F K z (altFace_altInsert_insertPos K σ i₀ hσ) _ le_rfl,
      res_self, map_sum, Finset.smul_sum,
      dOf_apply F K i,
      add_comm (z σ), ← add_assoc, add_eq_right, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hjp := notMem_altImg_altFace K i₀ σ hσ p
    obtain ⟨heq, hparity⟩ := sign_rel K i₀ σ hσ p
    rw [htpy_apply F K i₀ hi₀, dif_neg hjp,
      map_zsmul, smul_smul, ← pow_add, F.res_res,
      map_zsmul, smul_smul, ← pow_add, F.res_res,
      altC_at_eq F K z heq _
        ((K.inter_le_inter_face σ p).trans
          (ge_of_eq (altOpen_altInsert K i₀ hi₀ _ hjp))),
      hparity, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

theorem wholeSpace_exact (i : ℕ) :
    LinearMap.ker (dOf F K (i + 1)) ≤ LinearMap.range (dOf F K i) := by
  intro z hz
  have key := htpy_rel F K i₀ hi₀ i
  have : z = dOf F K i (htpy F K i₀ hi₀ i z) := by
    have := LinearMap.congr_fun key z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.mem_ker.mp hz, map_zero, add_zero] at this
    exact this.symm
  exact ⟨_, this.symm⟩

end WholeSpace

section AffineAcyclic

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable [IsSeparated π] (F : OModulePresheaf π) {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)
include π

theorem isAffineOpen_altOpen :
    ∀ {i : ℕ} (σ : K.Idx i),
      IsAffineOpen (K.inter σ) := by
  intro i
  induction i with
  | zero =>
    intro σ
    have heq : K.inter σ = K.U (σ.1 0) :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by rw [Fin.fin_one_eq_zero j])
    exact heq ▸ K.isAffineOpen _
  | succ n ih =>
    intro σ
    have heq : K.inter σ
        = K.U (σ.1 0) ⊓ K.inter (K.face σ 0) := by
      refine le_antisymm (le_inf (iInf_le _ 0) (K.inter_le_inter_face σ 0))
        (le_iInf fun j => ?_)
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · exact inf_le_left
      · exact inf_le_right.trans (iInf_le _ k)
    exact heq ▸ Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (K.isAffineOpen _) (ih _)

@[reducible] noncomputable def moduleW_altC (i : ℕ) :
    Module Γ(V, W) (cochainOf F K i) :=
  @Pi.module _ _ _ _ _ (fun σ =>
    Module.compHom (F.obj (K.inter σ)) ((V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom))

theorem smulW_apply {i : ℕ} (a : Γ(V, W)) (x : cochainOf F K i)
    (σ : K.Idx i) :
    letI := moduleW_altC π F K i
    (a • x) σ = (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom a • x σ :=
  rfl

omit π [IsSeparated π] in

theorem resΓ_resΓ {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃) (x : Γ(V, O₃)) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x := by
  rw [← CommRingCat.comp_apply, ← V.presheaf.map_comp]; rfl

omit π [IsSeparated π] in
theorem resΓ_pow_resΓ {O₁ O₂ O₃ : V.Opens} (h12 : O₁ ≤ O₂) (h23 : O₂ ≤ O₃) (x : Γ(V, O₃)) (N : ℕ) :
    (V.presheaf.map (homOfLE h12).op).hom ((V.presheaf.map (homOfLE h23).op).hom x ^ N)
      = (V.presheaf.map (homOfLE (h12.trans h23)).op).hom x ^ N := by
  rw [map_pow, resΓ_resΓ]

theorem alternatingDifferential_smul_section (i : ℕ) (a : Γ(V, W)) (x : cochainOf F K i) :
    letI := moduleW_altC π F K i
    letI := moduleW_altC π F K (i + 1)
    dOf F K i (a • x) = a • dOf F K i x := by
  funext τ
  rw [dOf_apply, smulW_apply, dOf_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smulW_apply, F.res_smul, resΓ_resΓ, smul_comm]

noncomputable def rangeW (p : ℕ) :
    letI := moduleW_altC π F K (p + 1)
    Submodule (V.presheaf.obj (Opposite.op W)) (cochainOf F K (p + 1)) :=
  letI := moduleW_altC π F K (p + 1)
  letI := moduleW_altC π F K p
  { carrier := Set.range (dOf F K p)
    add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by rw [map_add, h₁, h₂]⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' := fun a _ ⟨w, hw⟩ =>
      ⟨a • w, (alternatingDifferential_smul_section π F K p a w).trans (congrArg (a • ·) hw)⟩ }

noncomputable def restrictBasic (hW : IsAffineOpen W) (f : Γ(V, W)) :
    Scheme.OrderedAffineCoverOf (V.basicOpen f) :=
  { ι := K.ι
    U := fun i => K.U i ⊓ V.basicOpen f
    isAffineOpen := fun i => Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (K.isAffineOpen i) (hW.basicOpen f)
    le := fun _ => inf_le_right
    iSup_eq := by rw [← iSup_inf_eq, K.iSup_eq]; exact inf_of_le_right (V.basicOpen_le f) }

theorem altOpen_restrictBasic (hW : IsAffineOpen W) (f : Γ(V, W))
    {i : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) i) :
    Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ
      = K.inter σ ⊓ V.basicOpen f := by
  refine le_antisymm (le_inf (le_iInf fun j => (iInf_le _ j).trans inf_le_left)
    ((iInf_le _ 0).trans inf_le_right)) (le_iInf fun j => inf_le_inf_right _ (iInf_le _ j))

theorem altOpen_restrictBasic_le (hW : IsAffineOpen W) (f : Γ(V, W))
    {i : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) i) :
    Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ
      ≤ K.inter σ :=
  (altOpen_restrictBasic π K hW f σ).le.trans inf_le_left

noncomputable def resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ) :
    cochainOf F K q →ₗ[R] cochainOf F (restrictBasic π K hW f) q :=
  LinearMap.pi fun σ =>
    (F.res (altOpen_restrictBasic_le π K hW f σ)).comp (LinearMap.proj σ)

theorem resBasic_apply (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : cochainOf F K q)
    (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q) :
    resBasic π F K hW f q x σ = F.res (altOpen_restrictBasic_le π K hW f σ) (x σ) := by
  simp only [resBasic, LinearMap.pi_apply, LinearMap.comp_apply]
  rfl

theorem alternatingDifferential_resBasic (hW : IsAffineOpen W) (f : Γ(V, W)) (q : ℕ)
    (x : cochainOf F K q) :
    dOf F (restrictBasic π K hW f) q (resBasic π F K hW f q x)
      = resBasic π F K hW f (q + 1) (dOf F K q x) := by
  funext τ
  rw [dOf_apply, resBasic_apply, dOf_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [resBasic_apply, map_zsmul, F.res_res, F.res_res]
  rfl

theorem away_surj (hF : F.IsQuasicoherent) (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (y : F.obj (Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ)) :
    ∃ (n : ℕ) (a : F.obj (K.inter σ)),
      F.res (altOpen_restrictBasic_le π K hW f σ) a
        = (V.presheaf.map (homOfLE
            (((altOpen_restrictBasic π K hW f σ).le.trans inf_le_right).trans
              (V.basicOpen_le f))).op).hom f ^ n • y := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f with hg_def
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  obtain ⟨n, a, ha⟩ := (hF ⟨K.inter σ, isAffineOpen_altOpen π K σ⟩ g).1 (F.res hDg.le y)
  refine ⟨n, a, ?_⟩
  have key := congrArg (F.res hDg.ge) ha
  rw [F.res_res, F.res_smul, F.res_res, res_self, map_pow, resΓ_resΓ, resΓ_pow_resΓ] at key
  exact key

theorem away_ker (hF : F.IsQuasicoherent) (hW : IsAffineOpen W) (f : Γ(V, W))
    {q : ℕ} (σ : Scheme.OrderedAffineCoverOf.Idx (restrictBasic π K hW f) q)
    (x : F.obj (K.inter σ))
    (hx : F.res (altOpen_restrictBasic_le π K hW f σ) x = 0) :
    ∃ m : ℕ,
      ((V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ m) • x = 0 := by
  set g : Γ(V, K.inter σ) :=
    (V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f
  have hDg : V.basicOpen g = Scheme.OrderedAffineCoverOf.inter (restrictBasic π K hW f) σ := by
    rw [Scheme.basicOpen_res, altOpen_restrictBasic]
  have hx' : F.res (V.basicOpen_le g) x = 0 := by
    rw [← F.res_res hDg.le (altOpen_restrictBasic_le π K hW f σ), hx, map_zero]
  obtain ⟨m, hm⟩ := (hF ⟨K.inter σ, isAffineOpen_altOpen π K σ⟩ g).2 x hx'
  exact ⟨m, hm⟩

omit π in

theorem exists_refinement (hW : IsAffineOpen W) :
    ∃ (s : Set Γ(V, W)) (ι : s → K.ι),
      Ideal.span s = ⊤ ∧ ∀ r : s, V.basicOpen (r : Γ(V, W)) ≤ K.U (ι r) := by
  have hch : ∀ x : W, ∃ (g : Γ(V, W)) (i : K.ι),
      V.basicOpen g ≤ K.U i ∧ (x : V) ∈ V.basicOpen g := by
    intro x
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (K.iSup_eq.ge x.2)
    obtain ⟨g, hgle, hxg⟩ := hW.exists_basicOpen_le ⟨x, hxi⟩ x.2
    exact ⟨g, i, hgle, hxg⟩
  choose g ιg hgle hxg using hch
  refine ⟨Set.range g, fun r => ιg r.2.choose, ?_, fun r => ?_⟩
  · rw [← hW.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun r => V.basicOpen_le _) (fun x hxW => ?_)
    exact Opens.mem_iSup.mpr ⟨⟨g ⟨x, hxW⟩, ⟨_, rfl⟩⟩, hxg ⟨x, hxW⟩⟩
  · have : g r.2.choose = r.1 := r.2.choose_spec
    exact this ▸ hgle r.2.choose

theorem smul_pow_mem_range (hF : F.IsQuasicoherent) (hW : IsAffineOpen W)
    (f : Γ(V, W)) (i₀ : K.ι) (hfi : V.basicOpen f ≤ K.U i₀)
    (p : ℕ) (z : cochainOf F K (p + 1))
    (hz : dOf F K (p + 1) z = 0) :
    letI := moduleW_altC π F K (p + 1)
    ∃ N : ℕ, f ^ N • z ∈ rangeW π F K p := by
  letI := moduleW_altC π F K (p + 1)
  letI := moduleW_altC π F K p
  set Kf := restrictBasic π K hW f with hKf
  have hi₀f : Kf.U i₀ = V.basicOpen f := inf_eq_right.mpr hfi
  have hzf : dOf F Kf (p + 1) (resBasic π F K hW f (p + 1) z) = 0 := by
    rw [alternatingDifferential_resBasic, hz, map_zero]
  obtain ⟨w, hw⟩ := wholeSpace_exact F Kf i₀ hi₀f p (LinearMap.mem_ker.mpr hzf)
  choose nσ aσ haσ using fun σ => away_surj π F K hF hW f σ (w σ)
  set N₁ : ℕ := Finset.univ.sup nσ with hN₁
  have hN₁le : ∀ σ, nσ σ ≤ N₁ := fun σ => Finset.le_sup (Finset.mem_univ σ)
  set a : cochainOf F K p := fun σ =>
    ((V.presheaf.map (homOfLE (K.inter_le_base σ)).op).hom f ^ (N₁ - nσ σ)) • aσ σ
    with ha_def
  have hresA : ∀ σ, resBasic π F K hW f p a σ
      = ((V.presheaf.map (homOfLE (((altOpen_restrictBasic π K hW f σ).le.trans
          inf_le_right).trans (V.basicOpen_le f))).op).hom f ^ N₁) • w σ := by
    intro σ
    rw [resBasic_apply, ha_def, F.res_smul, map_pow, resΓ_resΓ,
      haσ σ, smul_smul, ← pow_add, Nat.sub_add_cancel (hN₁le σ)]
  have hstep : resBasic π F K hW f (p + 1) (dOf F K p a)
      = resBasic π F K hW f (p + 1) (f ^ N₁ • z) := by
    rw [← alternatingDifferential_resBasic]
    funext τ
    rw [dOf_apply, resBasic_apply, smulW_apply, F.res_smul, map_pow, resΓ_pow_resΓ]
    have hwτ := congrFun hw τ
    rw [dOf_apply, resBasic_apply] at hwτ
    rw [← hwτ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hresA, F.res_smul, resΓ_pow_resΓ, smul_comm]
  have hker : ∀ τ : K.Idx (p + 1), ∃ m : ℕ,
      ((V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ m)
        • (dOf F K p a τ - (f ^ N₁ • z) τ) = 0 := by
    intro τ
    refine away_ker π F K hF hW f τ _ ?_
    have := congrFun hstep τ
    rw [resBasic_apply, resBasic_apply] at this
    rw [map_sub, this, sub_self]
  choose mτ hmτ using hker
  set N₂ : ℕ := Finset.univ.sup mτ
  refine ⟨N₁ + N₂, f ^ N₂ • a, ?_⟩
  rw [alternatingDifferential_smul_section]
  funext τ
  rw [smulW_apply, smulW_apply, map_pow, map_pow]
  have hN₂le : mτ τ ≤ N₂ := Finset.le_sup (f := mτ) (Finset.mem_univ τ)
  have key := hmτ τ
  rw [smulW_apply, map_pow] at key
  have key2 : ((V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₂)
      • (dOf F K p a τ
        - ((V.presheaf.map (homOfLE (K.inter_le_base τ)).op).hom f ^ N₁) • z τ)
      = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₂le, pow_add, mul_smul, key]
    exact smul_zero _
  rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero, add_comm N₂ N₁] at key2
  exact key2

theorem affine_acyclic (hF : F.IsQuasicoherent) (hW : IsAffineOpen W) (p : ℕ) :
    LinearMap.ker (dOf F K (p + 1)) ≤ LinearMap.range (dOf F K p) := by
  letI := moduleW_altC π F K (p + 1)
  intro z hz
  obtain ⟨s, ιs, hspan, hle⟩ := exists_refinement K hW
  have : z ∈ rangeW π F K p :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hspan z fun r =>
      smul_pow_mem_range π F K hF hW r (ιs r) (hle r) p z hz
  exact this

end AffineAcyclic

section DegreeZero

variable {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (F : OModulePresheaf π)
variable {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)

def augOf : F.obj W →ₗ[R] cochainOf F K 0 :=
  LinearMap.pi fun s => F.res (K.inter_le_base s)

theorem augOf_apply (x : F.obj W) (s : K.Idx 0) : augOf F K x s = F.res (K.inter_le_base s) x := rfl

theorem dOf_augOf (x : F.obj W) : dOf F K 0 (augOf F K x) = 0 := by
  funext τ
  rw [dOf_apply, Fin.sum_univ_two]
  simp only [augOf_apply, F.res_res, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
    neg_one_smul, Pi.zero_apply, add_neg_cancel]

def idx0 (i₀ : K.ι) : K.Idx 0 :=
  ⟨fun _ => i₀, fun a b h => absurd (Subsingleton.elim (α := Fin 1) a b) (ne_of_lt h)⟩

variable (i₀ : K.ι) (hi₀ : K.U i₀ = W)
include hi₀

theorem altOpen_idx0 : K.inter (idx0 K i₀) = W := by
  refine le_antisymm ((iInf_le _ 0).trans (le_of_eq hi₀)) (le_iInf fun j => ge_of_eq hi₀)

def hAug : cochainOf F K 0 →ₗ[R] F.obj W :=
  (F.res (altOpen_idx0 K i₀ hi₀).ge).comp (LinearMap.proj (idx0 K i₀))

theorem htpy_rel₀ :
    (htpy F K i₀ hi₀ 0 ∘ₗ dOf F K 0 + augOf F K ∘ₗ hAug F K i₀ hi₀ = LinearMap.id)
      ∧ hAug F K i₀ hi₀ ∘ₗ augOf F K = LinearMap.id := by
  have hone : ∀ (a : Fin 2), (a : ℕ) + ((a.succAbove 0 : Fin 2) : ℕ) = 1 := by decide
  have hle_idx0 : ∀ (σ : K.Idx 0), K.inter σ ≤ K.inter (idx0 K i₀) :=
    fun σ => (K.inter_le_base σ).trans (altOpen_idx0 K i₀ hi₀).ge
  refine ⟨LinearMap.ext fun z => funext fun σ => ?_, LinearMap.ext fun w => ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply,
      augOf_apply, hAug, LinearMap.proj_apply, F.res_res]
    by_cases hσ : i₀ ∈ altImg K σ
    · have hσ0 : σ.1 0 = i₀ := by
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hσ; rwa [Fin.fin_one_eq_zero j] at hj
      have hσeq : σ = idx0 K i₀ :=
        Subtype.ext (funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hσ0)
      rw [htpy_apply, dif_pos hσ, zero_add,
        altC_at_eq F K z hσeq.symm (hle_idx0 σ) le_rfl, res_self]
    · rw [htpy_apply, dif_neg hσ, dOf_apply,
        Fin.sum_univ_succAbove _ (insPos K σ i₀ hσ), Fin.sum_univ_one,
        map_add, smul_add, map_zsmul, smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul,
        F.res_res,
        altC_at_eq F K z (altFace_altInsert_insertPos K σ i₀ hσ) _ le_rfl,
        res_self,
        map_zsmul, smul_smul, ← pow_add, hone, pow_one, neg_one_smul,
        F.res_res]
      have hne : i₀ ≠ σ.1 0 := fun h =>
        hσ (altImg_deg0 K σ ▸ Finset.mem_singleton.mpr h)
      have hface0 : K.face (altInsert K σ i₀ hσ)
          ((insPos K σ i₀ hσ).succAbove 0) = idx0 K i₀ := by
        apply altIdx_eq_of_altImg
        have hval0 : (altInsert K σ i₀ hσ).1
            ((insPos K σ i₀ hσ).succAbove 0) = σ.1 0 :=
          congrFun (congrArg Subtype.val
            (altFace_altInsert_insertPos K σ i₀ hσ)) 0
        rw [altImg_altFace, altImg_altInsert, hval0,
          altImg_deg0, altImg_deg0,
          Finset.erase_insert_of_ne hne]
        simp only [Finset.erase_singleton, if_pos rfl, Finset.insert_empty]
        rfl
      rw [altC_at_eq F K z hface0 _ (hle_idx0 σ)]
      abel
  · simp only [LinearMap.comp_apply, LinearMap.id_apply, hAug, augOf_apply, LinearMap.proj_apply,
      F.res_res, res_self]

theorem wholeSpace_exact₀ : LinearMap.ker (dOf F K 0) ≤ LinearMap.range (augOf F K) := by
  obtain ⟨hrel, -⟩ := htpy_rel₀ F K i₀ hi₀
  intro z hz
  have := LinearMap.congr_fun hrel z
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.mem_ker.mp hz, map_zero, zero_add] at this
  exact ⟨_, this⟩

end DegreeZero

section DegreeZeroAffine

variable {R : Type u} [CommRing R] {V : Scheme.{u}} (π : V ⟶ Spec (.of R))
variable [IsSeparated π] (F : OModulePresheaf π) {W : V.Opens} (K : Scheme.OrderedAffineCoverOf W)
include π

theorem augOf_smul_section (a : Γ(V, W)) (x : F.obj W) :
    letI := moduleW_altC π F K 0
    augOf F K (a • x) = a • augOf F K x := by
  funext s
  rw [augOf_apply, smulW_apply, augOf_apply, F.res_smul]

noncomputable def rangeAugW :
    letI := moduleW_altC π F K 0
    Submodule (V.presheaf.obj (Opposite.op W)) (cochainOf F K 0) :=
  letI := moduleW_altC π F K 0
  { carrier := Set.range (augOf F K)
    add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ + w₂, by rw [map_add, h₁, h₂]⟩
    zero_mem' := ⟨0, map_zero _⟩
    smul_mem' := fun a _ ⟨w, hw⟩ =>
      ⟨a • w, (augOf_smul_section π F K a w).trans (congrArg (a • ·) hw)⟩ }

theorem resBasic_augOf (hW : IsAffineOpen W) (f : Γ(V, W)) (x : F.obj W) :
    resBasic π F K hW f 0 (augOf F K x)
      = augOf F (restrictBasic π K hW f) (F.res (V.basicOpen_le f) x) := by
  funext s
  rw [resBasic_apply, augOf_apply, augOf_apply, F.res_res, F.res_res]

theorem smul_pow_mem_rangeAug (hF : F.IsQuasicoherent) (hW : IsAffineOpen W)
    (f : Γ(V, W)) (i₀ : K.ι) (hfi : V.basicOpen f ≤ K.U i₀)
    (z : cochainOf F K 0) (hz : dOf F K 0 z = 0) :
    letI := moduleW_altC π F K 0
    ∃ N : ℕ, f ^ N • z ∈ rangeAugW π F K := by
  letI := moduleW_altC π F K 0
  set Kf := restrictBasic π K hW f with hKf
  have hi₀f : Kf.U i₀ = V.basicOpen f := inf_eq_right.mpr hfi
  have hzf : dOf F Kf 0 (resBasic π F K hW f 0 z) = 0 := by
    rw [alternatingDifferential_resBasic, hz, map_zero]
  obtain ⟨w, hw⟩ := wholeSpace_exact₀ F Kf i₀ hi₀f (LinearMap.mem_ker.mpr hzf)

  obtain ⟨n, a, ha⟩ := (hF ⟨W, hW⟩ f).1 w

  have hstep : resBasic π F K hW f 0 (augOf F K a) = resBasic π F K hW f 0 (f ^ n • z) := by
    letI := moduleW_altC π F Kf 0
    rw [resBasic_augOf, ha, augOf_smul_section, hw]
    funext s
    simp only [smulW_apply, resBasic_apply, F.res_smul, map_pow, resΓ_resΓ]
  have hker : ∀ s : K.Idx 0, ∃ m : ℕ,
      ((V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom f ^ m) • (augOf F K a s - (f ^ n • z) s) = 0 := by
    intro s
    refine away_ker π F K hF hW f s _ ?_
    have := congrFun hstep s
    rw [resBasic_apply, resBasic_apply] at this
    rw [map_sub, this, sub_self]
  choose ms hms using hker
  set N₂ : ℕ := Finset.univ.sup ms
  refine ⟨n + N₂, ⟨f ^ N₂ • a, ?_⟩⟩
  rw [augOf_smul_section]
  funext s
  rw [smulW_apply, smulW_apply, map_pow, map_pow]
  have hN₂le : ms s ≤ N₂ := Finset.le_sup (f := ms) (Finset.mem_univ s)
  have key := hms s
  rw [smulW_apply, map_pow] at key
  have key2 : ((V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom f ^ N₂)
      • (augOf F K a s - ((V.presheaf.map (homOfLE (K.inter_le_base s)).op).hom f ^ n) • z s) = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hN₂le, pow_add, mul_smul, key]
    exact smul_zero _
  rw [smul_sub, smul_smul, ← pow_add, sub_eq_zero, add_comm N₂ n] at key2
  exact key2

theorem affine_acyclic₀ (hF : F.IsQuasicoherent) (hW : IsAffineOpen W) :
    LinearMap.ker (dOf F K 0) ≤ LinearMap.range (augOf F K) := by
  letI := moduleW_altC π F K 0
  intro z hz
  obtain ⟨s, ιs, hspan, hle⟩ := exists_refinement K hW
  have : z ∈ rangeAugW π F K :=
    Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hspan z fun r =>
      smul_pow_mem_rangeAug π F K hF hW r (ιs r) (hle r) z hz
  exact this

theorem augOf_injective (hF : F.IsQuasicoherent) (hW : IsAffineOpen W) :
    Function.Injective (augOf F K) := by
  letI : Module (V.presheaf.obj (Opposite.op W)) (F.obj W) := F.moduleSections W
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  obtain ⟨s, ιs, hspan, hle⟩ := exists_refinement K hW
  have hmem : x ∈ (⊥ : Submodule (V.presheaf.obj (Opposite.op W)) (F.obj W)) := by
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem _ s hspan x fun r => ?_

    have h0 : F.res (K.inter_le_base (idx0 K (ιs r))) x = 0 := by
      have := congrFun (LinearMap.mem_ker.mp hx) (idx0 K (ιs r))
      rwa [augOf_apply] at this
    have hDle : V.basicOpen (r : Γ(V, W)) ≤ K.inter (idx0 K (ιs r)) :=
      le_iInf fun _ => hle r
    have hres : F.res (V.basicOpen_le (r : Γ(V, W))) x = 0 := by
      rw [← F.res_res hDle (K.inter_le_base (idx0 K (ιs r))), h0, map_zero]
    obtain ⟨n, hn⟩ := (hF ⟨W, hW⟩ (r : Γ(V, W))).2 x hres
    exact ⟨n, by rw [Submodule.mem_bot]; exact hn⟩
  rw [Submodule.mem_bot] at hmem
  rw [hmem]
  exact Submodule.zero_mem _

end DegreeZeroAffine

end AlgebraicGeometry.OModulePresheaf.AffineAcyclicF0

end

universe u

open _root_.AlgebraicGeometry _root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent.AlgebraicGeometry in
theorem solution
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (c : F.cochain K 0) :
    F.d K 0 c = 0 ↔ ∃! x : F.obj ⊤, ∀ s : K.Idx 0, c s = F.res le_top x := by
  have hsurj := OModulePresheaf.AffineAcyclicF0.affine_acyclic₀ π F K.toCoverOf hF (isAffineOpen_top V)
  have hinj := OModulePresheaf.AffineAcyclicF0.augOf_injective π F K.toCoverOf hF (isAffineOpen_top V)
  constructor
  · intro hc
    obtain ⟨x, hx⟩ := hsurj (LinearMap.mem_ker.mpr hc)
    refine ⟨x, fun s => (congrFun hx s).symm, fun x' hx' => hinj ?_⟩
    rw [hx]
    funext s
    exact (hx' s).symm
  · rintro ⟨x, hx, -⟩
    have hc : c = OModulePresheaf.AffineAcyclicF0.augOf F K.toCoverOf x := funext fun s => hx s
    rw [hc]
    exact OModulePresheaf.AffineAcyclicF0.dOf_augOf F K.toCoverOf x
end S_AlgebraicGeometry_OModulePresheaf_d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent
    {R : Type u} [CommRing R] {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} [IsAffine V] [IsSeparated π]
    (F : OModulePresheaf π) (hF : F.IsQuasicoherent) (K : V.OrderedAffineCover) (c : F.cochain K 0) :
    F.d K 0 c = 0 ↔ ∃! x : F.obj ⊤, ∀ s : K.Idx 0, c s = F.res le_top x := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_iterCech_rows_exact_of_isQuasicoherent
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace G3Sol

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R))

omit π in
theorem inf_iInf_fin {n : ℕ} (a : Z.Opens) (f : Fin (n + 1) → Z.Opens) : a ⊓ (⨅ j, f j) = ⨅ j, (a ⊓ f j) :=
  le_antisymm (le_iInf fun j => inf_le_inf_left _ (iInf_le _ j))
    (le_inf ((iInf_le _ 0).trans inf_le_left) (le_iInf fun j => (iInf_le _ j).trans inf_le_right))

theorem isAffineOpen_iInf_fin [IsSeparated π] :
    ∀ (n : ℕ) (f : Fin (n + 1) → Z.Opens), (∀ j, IsAffineOpen (f j)) → IsAffineOpen (⨅ j, f j) := by
  intro n
  induction n with
  | zero =>
    intro f hf
    have h1 : (⨅ j : Fin 1, f j) = f 0 :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)
    rw [h1]; exact hf 0
  | succ m ih =>
    intro f hf
    have hsplit : (⨅ j : Fin (m + 2), f j) = f 0 ⊓ (⨅ j : Fin (m + 1), f j.succ) :=
      le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
        (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
    rw [hsplit]
    exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (hf 0) (ih _ fun j => hf j.succ)

variable (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))

include isAffineOpen_coverInter in

theorem isAffineOpen_slot [IsSeparated π] {p q : ℕ} (s : 𝔄.Idx p) (t : 𝔅.Idx q) :
    IsAffineOpen (𝔄.inter s ⊓ 𝔅.inter t) := by
  have h1 : 𝔄.inter s ⊓ 𝔅.inter t = ⨅ i, (𝔄.U (s.1 i) ⊓ 𝔅.inter t) := by
    show (⨅ i, 𝔄.U (s.1 i)) ⊓ 𝔅.inter t = _
    rw [inf_comm, inf_iInf_fin]
    exact iInf_congr fun i => inf_comm _ _
  rw [h1]
  refine isAffineOpen_iInf_fin π _ _ fun i => ?_
  show IsAffineOpen (𝔄.U (s.1 i) ⊓ ⨅ j, 𝔅.U (t.1 j))
  rw [inf_iInf_fin]
  exact isAffineOpen_iInf_fin π _ _ fun j => isAffineOpen_coverInter _ _

variable (ℭ : Z.OrderedAffineCover)

def sliceCover [IsSeparated π] (O : Z.Opens) (hO : IsAffineOpen O) : (O : Scheme.{u}).OrderedAffineCover where
  ι := ℭ.ι
  U k := O.ι ⁻¹ᵁ (O ⊓ ℭ.U k)
  isAffineOpen k := (Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π hO (ℭ.isAffineOpen k))
    |>.preimage_of_isOpenImmersion O.ι (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_left)
  iSup_eq_top := by
    apply eq_top_iff.mpr
    intro x _
    have hx : (O.ι.base x) ∈ (⨆ k, ℭ.U k) := by rw [ℭ.iSup_eq_top]; trivial
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨k, ⟨x.2, hk⟩⟩

theorem sliceCover_U [IsSeparated π] (O : Z.Opens) (hO : IsAffineOpen O) (k : ℭ.ι) :
    (sliceCover π ℭ O hO).U k = O.ι ⁻¹ᵁ (O ⊓ ℭ.U k) := rfl

theorem image_inter_sliceCover_le [IsSeparated π] (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r) :
    O.ι ''ᵁ (sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K) ≤ O ⊓ ℭ.toOpenFamily.inter K := by
  refine le_inf ((Scheme.Hom.image_le_opensRange _ _).trans (by rw [Scheme.Opens.opensRange_ι]))
    (le_iInf fun l => ?_)
  refine (Scheme.Hom.image_mono _ (iInf_le _ l)).trans ?_
  show O.ι ''ᵁ (O.ι ⁻¹ᵁ (O ⊓ ℭ.U (K.1 l))) ≤ ℭ.U (K.1 l)
  exact (Scheme.Hom.image_preimage_le _ _).trans inf_le_right

theorem le_image_inter_sliceCover [IsSeparated π] (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r) :
    O ⊓ ℭ.toOpenFamily.inter K ≤ O.ι ''ᵁ (sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K) := by
  have h1 : O.ι ⁻¹ᵁ (O ⊓ ℭ.toOpenFamily.inter K) ≤ (sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K) :=
    le_iInf fun l => Scheme.Hom.preimage_mono _ (inf_le_inf_left _ (iInf_le _ l))
  calc O ⊓ ℭ.toOpenFamily.inter K = O.ι ''ᵁ O.ι ⁻¹ᵁ (O ⊓ ℭ.toOpenFamily.inter K) := by
        rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          inf_eq_right.mpr inf_le_left]
    _ ≤ _ := Scheme.Hom.image_mono _ h1

theorem image_top_le (O : Z.Opens) : O.ι ''ᵁ ⊤ ≤ O := (Scheme.Opens.ι_image_top O).le
theorem le_image_top (O : Z.Opens) : O ≤ O.ι ''ᵁ ⊤ := (Scheme.Opens.ι_image_top O).ge

theorem slot_le {p q r : ℕ} (s : 𝔄.Idx p) (t : 𝔅.Idx q) (K : ℭ.Idx r) :
    𝔄.inter s ⊓ (𝔅.restr (ℭ.toOpenFamily.inter K)).inter (show (𝔅.restr _).Idx q from t)
      ≤ (𝔄.inter s ⊓ 𝔅.inter t) ⊓ ℭ.toOpenFamily.inter K :=
  le_inf (inf_le_inf_left _ ((𝔅.restr_inter_le _ t).trans inf_le_left))
    (inf_le_right.trans ((𝔅.restr_inter_le _ t).trans inf_le_right))

theorem le_slot {p q r : ℕ} (s : 𝔄.Idx p) (t : 𝔅.Idx q) (K : ℭ.Idx r) :
    (𝔄.inter s ⊓ 𝔅.inter t) ⊓ ℭ.toOpenFamily.inter K
      ≤ 𝔄.inter s ⊓ (𝔅.restr (ℭ.toOpenFamily.inter K)).inter (show (𝔅.restr _).Idx q from t) := by
  refine le_inf (inf_le_left.trans inf_le_left) ?_
  exact (inf_le_inf_right _ inf_le_right).trans (𝔅.le_restr_inter _ t)

section Slot

variable (N : Z.Modules)

local notation "FX" => OModulePresheaf.ofModules π N

noncomputable def restrictedCechDifferential (O : Z.Opens) (r : ℕ)
    (y : ∀ K : ℭ.Idx r, (OModulePresheaf.ofModules π N).obj (O ⊓ ℭ.toOpenFamily.inter K))
    (K : ℭ.Idx (r + 1)) : (OModulePresheaf.ofModules π N).obj (O ⊓ ℭ.toOpenFamily.inter K) :=
  ∑ j : Fin (r + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    (OModulePresheaf.ofModules π N).res (inf_le_inf_left O (ℭ.toOpenFamily.inter_le_inter_face K j))
      (y (ℭ.toOpenFamily.face K j))

variable [IsSeparated π]

omit [IsSeparated π] in
theorem restrict_res_eq_res_image (O : Z.Opens) {W W' : (O : Scheme.{u}).Opens} (h : W ≤ W') (y : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).obj W') :
    (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).res h y = (FX).res (O.ι.image_mono h) (show (FX).obj (O.ι ''ᵁ W') from y) := by
  show (N.restrict O.ι).presheaf.map (homOfLE h).op y = N.presheaf.map (homOfLE _).op y
  rw [Scheme.Modules.restrict_map]
  exact congrArg (fun g : (O.ι ''ᵁ W ⟶ O.ι ''ᵁ W') => N.presheaf.map g.op y) (Subsingleton.elim _ _)

noncomputable def up (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r)
    (v : (FX).obj (O ⊓ ℭ.toOpenFamily.inter K)) :
    (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).obj ((sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K)) :=
  show (FX).obj (O.ι ''ᵁ (sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K)) from
    (FX).res (image_inter_sliceCover_le π ℭ O hO K) v

noncomputable def down (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r)
    (w : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).obj ((sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K))) :
    (FX).obj (O ⊓ ℭ.toOpenFamily.inter K) :=
  (FX).res (le_image_inter_sliceCover π ℭ O hO K)
    (show (FX).obj (O.ι ''ᵁ (sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K)) from w)

theorem down_up (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r)
    (v : (FX).obj (O ⊓ ℭ.toOpenFamily.inter K)) : down π ℭ N O hO K (up π ℭ N O hO K v) = v := by
  show (FX).res _ ((FX).res _ v) = v
  rw [OModulePresheaf.res_res]; exact OModulePresheaf.res_refl_apply _ _ _

theorem up_down (O : Z.Opens) (hO : IsAffineOpen O) {r : ℕ} (K : ℭ.Idx r)
    (w : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).obj ((sliceCover π ℭ O hO).inter (show (sliceCover π ℭ O hO).Idx r from K))) :
    up π ℭ N O hO K (down π ℭ N O hO K w) = w := by
  show (FX).res _ ((FX).res _ w) = w
  rw [OModulePresheaf.res_res]; exact OModulePresheaf.res_refl_apply _ _ _

theorem d_up (O : Z.Opens) (hO : IsAffineOpen O) (r : ℕ)
    (y : ∀ K : ℭ.Idx r, (FX).obj (O ⊓ ℭ.toOpenFamily.inter K)) (K : ℭ.Idx (r + 1)) :
    (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).d (sliceCover π ℭ O hO) r (fun K => up π ℭ N O hO K (y K)) K
      = up π ℭ N O hO K (restrictedCechDifferential π ℭ N O r y K) := by
  rw [OModulePresheaf.d_apply]
  show _ = (FX).res _ (restrictedCechDifferential π ℭ N O r y K)
  rw [restrictedCechDifferential, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [restrict_res_eq_res_image, map_zsmul]
  show _ = ((-1 : ℤ) ^ (j : ℕ)) • (FX).res _ ((FX).res _ (y _))
  rw [OModulePresheaf.res_res]
  show ((-1 : ℤ) ^ (j : ℕ)) • (FX).res _ ((FX).res _ (y _)) = _
  rw [OModulePresheaf.res_res]
  rfl

theorem slot_exact (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (O : Z.Opens) (hO : IsAffineOpen O) (r : ℕ)
    (y : ∀ K : ℭ.Idx (r + 1), (OModulePresheaf.ofModules π N).obj (O ⊓ ℭ.toOpenFamily.inter K))
    (hy : ∀ K', restrictedCechDifferential π ℭ N O (r + 1) y K' = 0) :
    ∃ b : ∀ K : ℭ.Idx r, (OModulePresheaf.ofModules π N).obj (O ⊓ ℭ.toOpenFamily.inter K),
      ∀ K, y K = restrictedCechDifferential π ℭ N O r b K := by
  haveI : IsAffine (O : Scheme.{u}) := hO
  have hF' : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).IsQuasicoherent := OModulePresheaf.isQuasicoherent_ofModules_restrict π N hN O
  set y' : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).cochain (sliceCover π ℭ O hO) (r + 1) := fun K => up π ℭ N O hO K (y K) with hy'
  have hker : y' ∈ LinearMap.ker ((OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).d (sliceCover π ℭ O hO) (r + 1)) := by
    rw [LinearMap.mem_ker]
    funext K
    rw [hy', d_up, hy]
    exact map_zero _
  obtain ⟨b', hb'⟩ := OModulePresheaf.ker_d_succ_le_range_d_of_isQuasicoherent (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)) hF' _ r hker
  refine ⟨fun K => down π ℭ N O hO K (b' K), fun K => ?_⟩
  rw [← down_up π ℭ N O hO K (y K), ← down_up π ℭ N O hO K (restrictedCechDifferential π ℭ N O r _ K), ← d_up]
  congr 1
  rw [show ((OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).d (sliceCover π ℭ O hO) r)
      (fun K => up π ℭ N O hO K (down π ℭ N O hO K (b' K))) = y' from by
    rw [← hb']; congr 1; exact funext fun K => up_down π ℭ N O hO K _]

theorem slot_exact_zero (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (O : Z.Opens) (hO : IsAffineOpen O)
    (y : ∀ K : ℭ.Idx 0, (OModulePresheaf.ofModules π N).obj (O ⊓ ℭ.toOpenFamily.inter K))
    (hy : ∀ K', restrictedCechDifferential π ℭ N O 0 y K' = 0) :
    ∃! x : (OModulePresheaf.ofModules π N).obj O,
      ∀ K, y K = (OModulePresheaf.ofModules π N).res inf_le_left x := by
  haveI : IsAffine (O : Scheme.{u}) := hO
  have hF' : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).IsQuasicoherent := OModulePresheaf.isQuasicoherent_ofModules_restrict π N hN O
  set y' : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).cochain (sliceCover π ℭ O hO) 0 := fun K => up π ℭ N O hO K (y K) with hy'
  have hd : (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).d (sliceCover π ℭ O hO) 0 y' = 0 := by
    funext K
    rw [hy', d_up, hy]
    exact map_zero _
  obtain ⟨x', hx', huniq⟩ :=
    (OModulePresheaf.d_zero_eq_zero_iff_existsUnique_of_isQuasicoherent (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)) hF' _ y').mp hd

  refine ⟨(FX).res (le_image_top O) (show (FX).obj (O.ι ''ᵁ ⊤) from x'), fun K => ?_, fun x₁ hx₁ => ?_⟩
  · rw [← down_up π ℭ N O hO K (y K), show up π ℭ N O hO K (y K) = y' K from rfl, hx' K, restrict_res_eq_res_image]
    show (FX).res _ ((FX).res _ x') = (FX).res _ ((FX).res _ x')
    rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
  · have h1 : (show (OModulePresheaf.ofModules (O.ι ≫ π) (N.restrict O.ι)).obj ⊤ from (FX).res (image_top_le O) x₁) = x' := by
      refine huniq _ fun K => ?_
      rw [show y' K = up π ℭ N O hO K (y K) from rfl, hx₁ K, restrict_res_eq_res_image]
      show (FX).res _ ((FX).res _ x₁) = (FX).res _ ((FX).res _ x₁)
      rw [OModulePresheaf.res_res, OModulePresheaf.res_res]
    rw [← h1]
    show x₁ = (FX).res _ ((FX).res _ x₁)
    rw [OModulePresheaf.res_res]; exact (OModulePresheaf.res_refl_apply _ _ _).symm

end Slot

section Rows

variable (N : Z.Modules)

local notation "FX" => OModulePresheaf.ofModules π N
local notation "ℭf" => Scheme.OrderedAffineCover.toOpenFamily ℭ

noncomputable def toSlot {r m : ℕ} (c : OModulePresheaf.IterCech.C FX 𝔄 𝔅 ℭf r m) (pq : DoubleComplex.Diag m)
    (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) (K : ℭ.Idx r) :
    (FX).obj ((𝔄.inter st.1 ⊓ 𝔅.inter st.2) ⊓ (ℭf).inter K) :=
  (FX).res (le_slot 𝔄 𝔅 ℭ st.1 st.2 K) (c K pq st)

theorem res_res_self' {O O' : Z.Opens} (h : O ≤ O') (h' : O' ≤ O) (y : (FX).obj O) :
    (FX).res h ((FX).res h' y) = y := by
  rw [OModulePresheaf.res_res]; exact OModulePresheaf.res_refl_apply _ _ _

theorem toSlot_horizontalDiff {r m : ℕ} (c : OModulePresheaf.IterCech.C FX 𝔄 𝔅 ℭf r m) (pq : DoubleComplex.Diag m)
    (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) (K : ℭ.Idx (r + 1)) :
    toSlot π 𝔄 𝔅 ℭ N (OModulePresheaf.IterCech.dH FX 𝔄 𝔅 ℭf r m c) pq st K
      = restrictedCechDifferential π ℭ N (𝔄.inter st.1 ⊓ 𝔅.inter st.2) r (toSlot π 𝔄 𝔅 ℭ N c pq st) K := by
  rw [toSlot, OModulePresheaf.IterCech.horizontalDifferential_apply, Finset.sum_apply, Finset.sum_apply, map_sum, restrictedCechDifferential]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, map_zsmul, OModulePresheaf.IterCech.resTot_apply, toSlot,
    OModulePresheaf.res_res, OModulePresheaf.res_res]

theorem res_toSlot {r m : ℕ} (c : OModulePresheaf.IterCech.C FX 𝔄 𝔅 ℭf r m) (pq : DoubleComplex.Diag m)
    (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) (K : ℭ.Idx r) :
    (FX).res (slot_le 𝔄 𝔅 ℭ st.1 st.2 K) (toSlot π 𝔄 𝔅 ℭ N c pq st K) = c K pq st :=
  res_res_self' π N _ _ _

variable [IsSeparated π] (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)

include hN isAffineOpen_coverInter in

theorem rows_exact (r m : ℕ) :
    LinearMap.ker (OModulePresheaf.IterCech.dH FX 𝔄 𝔅 ℭf (r + 1) m)
      ≤ LinearMap.range (OModulePresheaf.IterCech.dH FX 𝔄 𝔅 ℭf r m) := by
  intro c hc
  rw [LinearMap.mem_ker] at hc

  have hslot : ∀ (pq : DoubleComplex.Diag m) (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) (K' : ℭ.Idx (r + 2)),
      restrictedCechDifferential π ℭ N (𝔄.inter st.1 ⊓ 𝔅.inter st.2) (r + 1) (toSlot π 𝔄 𝔅 ℭ N c pq st) K' = 0 := by
    intro pq st K'
    rw [← toSlot_horizontalDiff, hc]; exact map_zero _
  choose b hb using fun (pq : DoubleComplex.Diag m) (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) =>
    slot_exact π ℭ N hN _ (isAffineOpen_slot π 𝔄 𝔅 isAffineOpen_coverInter st.1 st.2) r (toSlot π 𝔄 𝔅 ℭ N c pq st) (hslot pq st)
  refine ⟨fun K pq st => (FX).res (slot_le 𝔄 𝔅 ℭ st.1 st.2 K) (b pq st K), ?_⟩
  funext K pq st
  rw [← res_toSlot π 𝔄 𝔅 ℭ N (OModulePresheaf.IterCech.dH FX 𝔄 𝔅 ℭf r m _) pq st K, toSlot_horizontalDiff,
    ← res_toSlot π 𝔄 𝔅 ℭ N c pq st K, hb pq st K]
  congr 1
  refine congrArg (fun y => restrictedCechDifferential π ℭ N _ r y K) ?_
  funext K'
  exact res_res_self' π N _ _ _

include hN isAffineOpen_coverInter in

theorem ker_dH_zero_eq_range_augTot (m : ℕ) :
    LinearMap.ker (OModulePresheaf.IterCech.dH FX 𝔄 𝔅 ℭf 0 m)
      = LinearMap.range (OModulePresheaf.IterCech.augTot FX 𝔄 𝔅 ℭf m) := by
  refine le_antisymm ?_ ?_
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    have hslot : ∀ (pq : DoubleComplex.Diag m) (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) (K' : ℭ.Idx 1),
        restrictedCechDifferential π ℭ N (𝔄.inter st.1 ⊓ 𝔅.inter st.2) 0 (toSlot π 𝔄 𝔅 ℭ N c pq st) K' = 0 := by
      intro pq st K'
      rw [← toSlot_horizontalDiff, hc]; exact map_zero _
    choose a ha _ using fun (pq : DoubleComplex.Diag m) (st : 𝔄.Idx pq.1.1 × 𝔅.Idx pq.1.2) =>
      slot_exact_zero π ℭ N hN _ (isAffineOpen_slot π 𝔄 𝔅 isAffineOpen_coverInter st.1 st.2) (toSlot π 𝔄 𝔅 ℭ N c pq st) (hslot pq st)
    refine ⟨fun pq st => a pq st, ?_⟩
    funext K pq st
    rw [OModulePresheaf.IterCech.augTot_apply, OModulePresheaf.IterCech.resTot₀_apply,
      ← res_toSlot π 𝔄 𝔅 ℭ N c pq st K, ha pq st K, OModulePresheaf.res_res]
  · rintro c ⟨a, rfl⟩
    exact LinearMap.mem_ker.mpr (congrFun (congrArg DFunLike.coe
      (OModulePresheaf.IterCech.horizontalDiff_comp_augTot FX 𝔄 𝔅 ℭf m)) a)

include hN isAffineOpen_coverInter in

theorem augTot_injective (m : ℕ) :
    Function.Injective (OModulePresheaf.IterCech.augTot FX 𝔄 𝔅 ℭf m) := by
  refine (LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun a ha => ?_))
  rw [LinearMap.mem_ker] at ha
  funext pq st
  have h0 : ∀ K' : ℭ.Idx 1, restrictedCechDifferential π ℭ N (𝔄.inter st.1 ⊓ 𝔅.inter st.2) 0
      (fun K => (0 : (FX).obj ((𝔄.inter st.1 ⊓ 𝔅.inter st.2) ⊓ (ℭf).inter K))) K' = 0 := by
    intro K'; simp only [restrictedCechDifferential, map_zero, smul_zero, Finset.sum_const_zero]
  obtain ⟨x, -, huniq⟩ := slot_exact_zero π ℭ N hN _ (isAffineOpen_slot π 𝔄 𝔅 isAffineOpen_coverInter st.1 st.2) _ h0
  have h1 : a pq st = x := huniq (a pq st) fun K => by
    have h := congrFun (congrFun (congrFun ha K) pq) st
    rw [OModulePresheaf.IterCech.augTot_apply, OModulePresheaf.IterCech.resTot₀_apply] at h
    show (0 : _) = (FX).res _ (a pq st)
    rw [← OModulePresheaf.res_res _ (le_slot 𝔄 𝔅 ℭ st.1 st.2 K)
      (inf_le_inf_left _ (le_trans (𝔅.restr_inter_le _ st.2) inf_le_left)) (a pq st), h]
    exact (map_zero _).symm
  have h2 : (0 : (FX).obj (𝔄.inter st.1 ⊓ 𝔅.inter st.2)) = x := huniq 0 fun K => by rw [map_zero]
  exact h1.trans h2.symm

end Rows

end G3Sol

open G3Sol in
theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (ℭ : Z.OrderedAffineCover) :
    (∀ m, Function.Injective
        (OModulePresheaf.IterCech.augTot (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily m)) ∧
      (∀ m, LinearMap.ker (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily 0 m)
        = LinearMap.range (OModulePresheaf.IterCech.augTot (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily m)) ∧
      ∀ r m, LinearMap.ker (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily (r + 1) m)
        ≤ LinearMap.range (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r m) :=
  ⟨fun m => augTot_injective π 𝔄 𝔅 isAffineOpen_coverInter ℭ N hN m, fun m => ker_dH_zero_eq_range_augTot π 𝔄 𝔅 isAffineOpen_coverInter ℭ N hN m,
    fun r m => rows_exact π 𝔄 𝔅 isAffineOpen_coverInter ℭ N hN r m⟩
end S_AlgebraicGeometry_OModulePresheaf_iterCech_rows_exact_of_isQuasicoherent
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.iterCech_rows_exact_of_isQuasicoherent
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (ℭ : Z.OrderedAffineCover) :
    (∀ m, Function.Injective
        (OModulePresheaf.IterCech.augTot (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily m)) ∧
      (∀ m, LinearMap.ker (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily 0 m)
        = LinearMap.range (OModulePresheaf.IterCech.augTot (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily m)) ∧
      ∀ r m, LinearMap.ker (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily (r + 1) m)
        ≤ LinearMap.range (OModulePresheaf.IterCech.dH (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r m) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_iterCech_rows_exact_of_isQuasicoherent.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_iterCech_cols_exact_of_isQuasicoherent
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

namespace IteratedCechColumnsExact

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules)
variable (W : Z.Opens) (𝔘 : Z.OrderedOpenFamily) (O : (p : ℕ) → 𝔘.Idx p → Z.Opens)
variable (hOface : ∀ (p : ℕ) (s : 𝔘.Idx (p + 1)) (j : Fin (p + 2)), O (p + 1) s ≤ O p (𝔘.face s j))

noncomputable def δ (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) :
    ∀ s : 𝔘.Idx (p + 1), (ofModules π N).obj (O (p + 1) s) :=
  fun s => ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j))

theorem δ_apply (p : ℕ) (c : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s)) (s : 𝔘.Idx (p + 1)) :
    δ π N 𝔘 O hOface p c s
      = ∑ j : Fin (p + 2), ((-1 : ℤ) ^ (j : ℕ)) • (ofModules π N).res (hOface p s j) (c (𝔘.face s j)) :=
  rfl

section transport

theorem map_map_eq {A B B' C : Z.Opens} (f : A ⟶ B) (g : B ⟶ C) (f' : A ⟶ B') (g' : B' ⟶ C)
    (x : Γ(N, C)) :
    N.presheaf.map f.op (N.presheaf.map g.op x) = N.presheaf.map f'.op (N.presheaf.map g'.op x) := by
  rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, Subsingleton.elim (f ≫ g) (f' ≫ g')]

theorem scalar_eq (V : (W : Scheme.{u}).Opens) (r : R) :
    (W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r) =
      (Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r := by
  rw [Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom,
    Scheme.TwoAffineOpenCover.algebraMap_algebraOfHom, Scheme.Hom.comp_appLE]
  have h1 : W.ι.appLE (π ⁻¹ᵁ ⊤) V
      (show V ≤ W.ι ⁻¹ᵁ (π ⁻¹ᵁ ⊤) from le_top) =
      Z.presheaf.map (homOfLE (le_top : W.ι ''ᵁ V ≤ ⊤)).op ≫ (W.ι.appIso V).hom := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rfl
  rw [h1]
  exact Iso.hom_inv_id_apply (W.ι.appIso V) _

theorem smul_eq (V : (W : Scheme.{u}).Opens) (r : R) (y : Γ(N, W.ι ''ᵁ V)) :
    (letI : Module R Γ(N, W.ι ''ᵁ V) :=
        (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).module V; r • y) =
    (letI : Module R Γ(N, W.ι ''ᵁ V) := (OModulePresheaf.ofModules π N).module (W.ι ''ᵁ V); r • y) := by
  show ((W.ι.appIso V).inv.hom ((Scheme.TwoAffineOpenCover.algebraOfHom (W.ι ≫ π) V).algebraMap r)) • y =
    ((Scheme.TwoAffineOpenCover.algebraOfHom π (W.ι ''ᵁ V)).algebraMap r) • y
  rw [scalar_eq]

def eEntry (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁) :
    (OModulePresheaf.ofModules π N).obj V₁ ≃ₗ[R]
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj V₂ := by
  subst h
  exact
    { toFun := fun x => x
      invFun := fun y => y
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (smul_eq π N W V₂ r x).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem eEntry_apply (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = N.presheaf.map (eqToHom h).op x := by
  subst h
  rw [eqToHom_refl, op_id, N.presheaf.map_id]
  rfl

theorem eEntry_apply_res (V₂ : (W : Scheme.{u}).Opens) (V₁ : Z.Opens) (h : W.ι ''ᵁ V₂ = V₁)
    (x : Γ(N, V₁)) :
    (show Γ(N, W.ι ''ᵁ V₂) from eEntry π N W V₂ V₁ h x) = (OModulePresheaf.ofModules π N).res h.le x := by
  refine (eEntry_apply π N W V₂ V₁ h x).trans ?_
  change N.presheaf.map _ x = N.presheaf.map _ x
  exact congrArg (fun φ => N.presheaf.map (Quiver.Hom.op φ) x) (Subsingleton.elim _ _)

end transport

def coverW (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i) :
    (W : Scheme.{u}).OrderedAffineCover where
  ι := 𝔘.ι
  U i := W.ι ⁻¹ᵁ (𝔘.U i ⊓ W)
  isAffineOpen i := (hUaff i).preimage_of_isOpenImmersion W.ι
    (by rw [Scheme.Opens.opensRange_ι]; exact inf_le_right)
  iSup_eq_top := by
    apply eq_top_iff.mpr
    intro x _
    have hxW : W.ι.base x ∈ W := x.2
    have hx : W.ι.base x ∈ (⨆ i, 𝔘.U i) := hcovW hxW
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, ⟨hi, hxW⟩⟩

theorem image_inter_coverW (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s) (p : ℕ) (s : 𝔘.Idx p) :
    W.ι ''ᵁ (coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s) = O p s := by
  apply le_antisymm
  · refine le_trans ?_ (hO₂ p s)
    refine le_inf (le_iInf fun j => ?_)
      ((Scheme.Hom.image_le_opensRange _ _).trans (Scheme.Opens.opensRange_ι W).le)
    refine (Scheme.Hom.image_mono _ (iInf_le _ j)).trans ?_
    show W.ι ''ᵁ (W.ι ⁻¹ᵁ (𝔘.U (s.1 j) ⊓ W)) ≤ 𝔘.U (s.1 j)
    exact (Scheme.Hom.image_preimage_le _ _).trans inf_le_left
  · have hle : O p s ≤ W := (hO₁ p s).trans inf_le_right
    have h1 : W.ι ⁻¹ᵁ (O p s) ≤ (coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s) :=
      le_iInf fun j => Scheme.Hom.preimage_mono _ ((hO₁ p s).trans (inf_le_inf_right W (𝔘.inter_le s j)))
    calc O p s = W.ι ''ᵁ (W.ι ⁻¹ᵁ (O p s)) := by
          rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr hle]
      _ ≤ _ := Scheme.Hom.image_mono _ h1

def eSlot (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s) (p : ℕ) (s : 𝔘.Idx p) :
    (OModulePresheaf.ofModules π N).obj (O p s) ≃ₗ[R]
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj
        ((coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx p from s)) :=
  eEntry π N W _ _ (image_inter_coverW W 𝔘 O hUaff hcovW hO₁ hO₂ p s)

theorem eSlot_δ (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (p : ℕ) (c : ∀ s : 𝔘.Idx p, (OModulePresheaf.ofModules π N).obj (O p s)) (s' : 𝔘.Idx (p + 1)) :
    eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ (p + 1) s' (δ π N 𝔘 O hOface p c s') =
      (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d (coverW W 𝔘 hUaff hcovW) p
        (fun s => eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ p s (c s)) s' := by
  change (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (δ π N 𝔘 O hOface p c s')) = _
  rw [eEntry_apply_res, δ_apply, OModulePresheaf.d_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  congr 1
  change N.presheaf.map _ (N.presheaf.map _ _) =
    N.presheaf.map _ (show Γ(N, W.ι ''ᵁ _) from eEntry π N W _ _ _ (c (𝔘.face s' j)))
  rw [eEntry_apply_res]
  exact map_map_eq N _ _ _ _ _

def eTop : (OModulePresheaf.ofModules π N).obj W ≃ₗ[R]
    (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj ⊤ :=
  eEntry π N W ⊤ W (Scheme.Opens.ι_image_top W)

theorem map_eTop (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (x : (OModulePresheaf.ofModules π N).obj W) (s : 𝔘.Idx 0) :
    (N.restrict W.ι).presheaf.map
        (homOfLE (le_top : (coverW W 𝔘 hUaff hcovW).inter
          (show (coverW W 𝔘 hUaff hcovW).Idx 0 from s) ≤ ⊤)).op (eTop π N W x) =
      eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ 0 s
        ((OModulePresheaf.ofModules π N).res ((hO₁ 0 s).trans inf_le_right) x) := by
  rw [Scheme.Modules.restrict_map]
  change N.presheaf.map _ (show Γ(N, W.ι ''ᵁ ⊤) from eEntry π N W ⊤ W (Scheme.Opens.ι_image_top W) x) =
    (show Γ(N, W.ι ''ᵁ ((coverW W 𝔘 hUaff hcovW).inter (show (coverW W 𝔘 hUaff hcovW).Idx 0 from s))) from
      eEntry π N W _ _ (image_inter_coverW W 𝔘 O hUaff hcovW hO₁ hO₂ 0 s)
        ((OModulePresheaf.ofModules π N).res ((hO₁ 0 s).trans inf_le_right) x))
  rw [eEntry_apply_res, eEntry_apply_res]
  exact map_map_eq N _ _ _ _ _

theorem exists_δ_eq_of_δ_eq_zero [IsSeparated π] (hN : (ofModules π N).IsQuasicoherent)
    (hW : IsAffineOpen W) (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (p : ℕ) (c : ∀ s : 𝔘.Idx (p + 1), (ofModules π N).obj (O (p + 1) s))
    (hc : δ π N 𝔘 O hOface (p + 1) c = 0) :
    ∃ b : ∀ s : 𝔘.Idx p, (ofModules π N).obj (O p s), δ π N 𝔘 O hOface p b = c := by
  classical
  haveI : IsAffine (W : Scheme.{u}) := hW
  have hN' : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).IsQuasicoherent :=
    AlgebraicGeometry.OModulePresheaf.isQuasicoherent_ofModules_restrict π N hN W

  let c' : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).cochain (coverW W 𝔘 hUaff hcovW) (p + 1) :=
    fun s => eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ (p + 1) s (c s)
  have hc' : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d (coverW W 𝔘 hUaff hcovW) (p + 1) c' = 0 := by
    funext s'
    rw [Pi.zero_apply, ← eSlot_δ π N W 𝔘 O hOface hUaff hcovW hO₁ hO₂, hc]
    exact map_zero _
  obtain ⟨b', hb'⟩ := (AlgebraicGeometry.OModulePresheaf.ker_d_succ_le_range_d_of_isQuasicoherent
    (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)) hN' (coverW W 𝔘 hUaff hcovW) p)
      (LinearMap.mem_ker.mpr hc')
  refine ⟨fun s => (eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ p s).symm (b' s), funext fun s' => ?_⟩
  apply (eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ (p + 1) s').injective
  rw [eSlot_δ]
  simp only [LinearEquiv.apply_symm_apply]
  exact congrFun hb' s'

theorem exists_eq_res_of_δ_zero_eq_zero
    (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (c : ∀ s : 𝔘.Idx 0, (ofModules π N).obj (O 0 s)) (hc : δ π N 𝔘 O hOface 0 c = 0) :
    ∃ x : (ofModules π N).obj W,
      ∀ s : 𝔘.Idx 0, c s = (ofModules π N).res ((hO₁ 0 s).trans inf_le_right) x := by
  classical
  let c' : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).cochain (coverW W 𝔘 hUaff hcovW) 0 :=
    fun s => eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ 0 s (c s)
  have hc' : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d (coverW W 𝔘 hUaff hcovW) 0 c' = 0 := by
    funext s'
    rw [Pi.zero_apply, ← eSlot_δ π N W 𝔘 O hOface hUaff hcovW hO₁ hO₂, hc]
    exact map_zero _
  obtain ⟨x', hx', -⟩ := (AlgebraicGeometry.OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique
    (W.ι ≫ π) (N.restrict W.ι) (coverW W 𝔘 hUaff hcovW) c').mp hc'
  refine ⟨(eTop π N W).symm x', fun s => ?_⟩
  apply (eSlot π N W 𝔘 O hUaff hcovW hO₁ hO₂ 0 s).injective
  rw [← map_eTop π N W 𝔘 O hUaff hcovW hO₁ hO₂ ((eTop π N W).symm x') s, LinearEquiv.apply_symm_apply]
  exact hx' s

theorem eq_zero_of_forall_res_eq_zero
    (hUaff : ∀ i, IsAffineOpen (𝔘.U i ⊓ W)) (hcovW : W ≤ ⨆ i, 𝔘.U i)
    (hO₁ : ∀ (p : ℕ) (s : 𝔘.Idx p), O p s ≤ 𝔘.inter s ⊓ W)
    (hO₂ : ∀ (p : ℕ) (s : 𝔘.Idx p), 𝔘.inter s ⊓ W ≤ O p s)
    (x : (ofModules π N).obj W)
    (hx : ∀ s : 𝔘.Idx 0, (ofModules π N).res ((hO₁ 0 s).trans inf_le_right) x = 0) : x = 0 := by
  classical
  have h0 : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).d (coverW W 𝔘 hUaff hcovW) 0 0 = 0 :=
    map_zero _
  obtain ⟨x', -, huniq⟩ := (AlgebraicGeometry.OModulePresheaf.d_zero_ofModules_eq_zero_iff_existsUnique
    (W.ι ≫ π) (N.restrict W.ι) (coverW W 𝔘 hUaff hcovW) 0).mp h0
  have h1 : eTop π N W x = x' := huniq _ fun s => by
    rw [Pi.zero_apply, map_eTop π N W 𝔘 O hUaff hcovW hO₁ hO₂ x s, hx s]
    exact (map_zero _).symm
  have h2 : (0 : (OModulePresheaf.ofModules (W.ι ≫ π) (N.restrict W.ι)).obj ⊤) = x' :=
    huniq _ fun s => by
      rw [Pi.zero_apply]
      exact (map_zero _).symm
  apply (eTop π N W).injective
  rw [map_zero, h1, ← h2]

end IteratedCechColumnsExact

namespace G4Sol

p2m_open "AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.OModulePresheaf"

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (.of R)) (N : Z.Modules)
variable (𝔄 𝔅 : Z.OrderedOpenFamily) (ℭ : Z.OrderedOpenFamily)

local notation "FZ" => OModulePresheaf.ofModules π N

theorem isAffineOpen_iInf [IsSeparated π] {n : ℕ} (U : Fin (n + 1) → Z.Opens) (h : ∀ j, IsAffineOpen (U j)) :
    IsAffineOpen (⨅ j, U j) := by
  induction n with
  | zero =>
    have h1 : (⨅ j : Fin 1, U j) = U 0 :=
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)
    rw [h1]; exact h 0
  | succ m ih =>
    have hsplit : (⨅ j : Fin (m + 2), U j) = U 0 ⊓ (⨅ j : Fin (m + 1), U j.succ) :=
      le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
        (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
    rw [hsplit]
    exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (h 0) (ih (fun j => U j.succ) fun j => h _)

variable (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
variable (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤)

include hcov in
theorem iSup_A_eq_top : ⨆ i, 𝔄.U i = ⊤ :=
  top_le_iff.mp (hcov.symm.le.trans (iSup_le fun ij => inf_le_left.trans (le_iSup _ ij.1)))

include hcov in
theorem iSup_B_eq_top : ⨆ j, 𝔅.U j = ⊤ :=
  top_le_iff.mp (hcov.symm.le.trans (iSup_le fun ij => inf_le_right.trans (le_iSup _ ij.2)))

structure GoodOpen (C : Z.Opens) : Prop where
  isAffineOpen : IsAffineOpen C
  exists_le : ∃ j, C ≤ 𝔅.U j

variable {C : Z.Opens}

include isAffineOpen_coverInter in
theorem isAffineOpen_U_inf [IsSeparated π] (hC : GoodOpen 𝔅 C) (i : 𝔄.ι) : IsAffineOpen (𝔄.U i ⊓ C) := by
  obtain ⟨j, hj⟩ := hC.exists_le
  have : 𝔄.U i ⊓ C = (𝔄.U i ⊓ 𝔅.U j) ⊓ C :=
    le_antisymm (le_inf (le_inf inf_le_left (inf_le_right.trans hj)) inf_le_right)
      (inf_le_inf_right _ inf_le_left)
  rw [this]
  exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (isAffineOpen_coverInter i j) hC.isAffineOpen

include isAffineOpen_coverInter in
theorem isAffineOpen_inter_inf [IsSeparated π] (hC : GoodOpen 𝔅 C) {p : ℕ} (s : 𝔄.Idx p) :
    IsAffineOpen (𝔄.inter s ⊓ C) := by
  have : 𝔄.inter s ⊓ C = ⨅ j, (𝔄.U (s.1 j) ⊓ C) :=
    le_antisymm (le_iInf fun j => inf_le_inf_right _ (𝔄.inter_le s j))
      (le_inf (le_iInf fun j => (iInf_le _ j).trans inf_le_left) ((iInf_le _ 0).trans inf_le_right))
  rw [this]
  exact isAffineOpen_iInf π _ fun j => isAffineOpen_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC _

include isAffineOpen_coverInter in
theorem isAffineOpen_restr_U_inf [IsSeparated π] (hC : GoodOpen 𝔅 C) (j : 𝔅.ι) {p : ℕ} (s : 𝔄.Idx p) :
    IsAffineOpen ((𝔅.restr C).U j ⊓ (𝔄.inter s ⊓ C)) := by
  have : (𝔅.restr C).U j ⊓ (𝔄.inter s ⊓ C) = (𝔄.U (s.1 0) ⊓ 𝔅.U j) ⊓ (𝔄.inter s ⊓ C) :=
    le_antisymm
      (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans (𝔄.inter_le s 0))) (inf_le_left.trans inf_le_left))
        inf_le_right)
      (le_inf (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) inf_le_right)
  rw [this]
  exact Scheme.OrderedAffineCover.isAffineOpen_inf_of_isSeparated π (isAffineOpen_coverInter _ j)
    (isAffineOpen_inter_inf π 𝔄 𝔅 isAffineOpen_coverInter hC s)

section Column

variable (C : Z.Opens)

local notation "𝔘" => 𝔅.restr C
local notation "DK" => OModulePresheaf.biCech (OModulePresheaf.ofModules π N) 𝔄 (𝔅.restr C)

abbrev A (m : ℕ) : Type u := ∀ s : 𝔄.Idx m, (FZ).obj (𝔄.inter s ⊓ C)

noncomputable def dA (m : ℕ) : A π N 𝔄 C m →ₗ[R] A π N 𝔄 C (m + 1) :=
  LinearMap.pi fun s => ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) •
    (((FZ).res (inf_le_inf_right C (𝔄.inter_le_inter_face s j))).comp (LinearMap.proj (𝔄.face s j)))

theorem dA_apply_eq_alternatingSum (m : ℕ) (g : A π N 𝔄 C m) (s : 𝔄.Idx (m + 1)) :
    dA π N 𝔄 C m g s = ∑ j : Fin (m + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (FZ).res (inf_le_inf_right C (𝔄.inter_le_inter_face s j)) (g (𝔄.face s j)) := by
  simp only [dA, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]

theorem slot_le (m : ℕ) (st : 𝔄.Idx m × (𝔘).Idx 0) :
    𝔄.inter st.1 ⊓ (𝔘).inter st.2 ≤ 𝔄.inter st.1 ⊓ C :=
  inf_le_inf_left _ ((𝔅.restr_inter_le C st.2).trans inf_le_right)

noncomputable def ε (m : ℕ) : A π N 𝔄 C m →ₗ[R] BiCech.C (FZ) 𝔄 (𝔘) m 0 :=
  LinearMap.pi fun st => ((FZ).res (slot_le 𝔄 𝔅 C m st)).comp (LinearMap.proj st.1)

theorem ε_apply (m : ℕ) (g : A π N 𝔄 C m) (st : 𝔄.Idx m × (𝔘).Idx 0) :
    ε π N 𝔄 𝔅 C m g st = (FZ).res (slot_le 𝔄 𝔅 C m st) (g st.1) := rfl

abbrev OB {m : ℕ} (s : 𝔄.Idx m) : (q : ℕ) → (𝔘).Idx q → Z.Opens := fun _ t => 𝔄.inter s ⊓ (𝔘).inter t

theorem OB_succ_le_face {m : ℕ} (s : 𝔄.Idx m) (q : ℕ) (t : (𝔘).Idx (q + 1)) (j : Fin (q + 2)) :
    OB 𝔄 𝔅 C s (q + 1) t ≤ OB 𝔄 𝔅 C s q ((𝔘).face t j) :=
  BiCech.inter_inf_le_right 𝔄 (𝔘) s t j

theorem OB_le_inter_inf {m : ℕ} (s : 𝔄.Idx m) (q : ℕ) (t : (𝔘).Idx q) :
    OB 𝔄 𝔅 C s q t ≤ (𝔘).inter t ⊓ (𝔄.inter s ⊓ C) :=
  le_inf inf_le_right (inf_le_inf_left _ ((𝔅.restr_inter_le C t).trans inf_le_right))

theorem inter_inf_le_productOverlap {m : ℕ} (s : 𝔄.Idx m) (q : ℕ) (t : (𝔘).Idx q) :
    (𝔘).inter t ⊓ (𝔄.inter s ⊓ C) ≤ OB 𝔄 𝔅 C s q t :=
  le_inf (inf_le_right.trans inf_le_left) inf_le_left

include hcov in
theorem inter_inf_le_iSup_restr {m : ℕ} (s : 𝔄.Idx m) : 𝔄.inter s ⊓ C ≤ ⨆ j, (𝔘).U j := by
  refine inf_le_right.trans ?_
  show C ≤ ⨆ j, 𝔅.U j ⊓ C
  rw [← iSup_inf_eq, iSup_B_eq_top 𝔄 𝔅 hcov, top_inf_eq]

theorem dV_apply_eq_columnDifferential (m q : ℕ) (c : BiCech.C (FZ) 𝔄 (𝔘) m q) (s : 𝔄.Idx m) (t : (𝔘).Idx (q + 1)) :
    BiCech.dV (FZ) 𝔄 (𝔘) m q c (s, t)
      = IteratedCechColumnsExact.δ π N (𝔘) (OB 𝔄 𝔅 C s) (OB_succ_le_face 𝔄 𝔅 C s) q (fun t' => c (s, t')) t := by
  rw [BiCech.verticalDifferential_apply, IteratedCechColumnsExact.δ_apply]

include isAffineOpen_coverInter hcov in

theorem biCech_ker_verticalDiff_le_range [IsSeparated π] (hN : (FZ).IsQuasicoherent) (hC : GoodOpen 𝔅 C) (m q : ℕ) :
    LinearMap.ker (BiCech.dV (FZ) 𝔄 (𝔘) m (q + 1)) ≤ LinearMap.range (BiCech.dV (FZ) 𝔄 (𝔘) m q) := by
  intro c hc
  have hc' : ∀ s : 𝔄.Idx m,
      IteratedCechColumnsExact.δ π N (𝔘) (OB 𝔄 𝔅 C s) (OB_succ_le_face 𝔄 𝔅 C s) (q + 1) (fun t' => c (s, t')) = 0 := fun s =>
    funext fun t => (dV_apply_eq_columnDifferential π N 𝔄 𝔅 C m (q + 1) c s t).symm.trans (congrFun (LinearMap.mem_ker.mp hc) (s, t))
  choose b hb using fun s : 𝔄.Idx m => IteratedCechColumnsExact.exists_δ_eq_of_δ_eq_zero π N (𝔄.inter s ⊓ C) (𝔘) (OB 𝔄 𝔅 C s)
    (OB_succ_le_face 𝔄 𝔅 C s) hN (isAffineOpen_inter_inf π 𝔄 𝔅 isAffineOpen_coverInter hC s)
    (fun j => isAffineOpen_restr_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC j s) (inter_inf_le_iSup_restr 𝔄 𝔅 hcov C s)
    (OB_le_inter_inf 𝔄 𝔅 C s) (inter_inf_le_productOverlap 𝔄 𝔅 C s) q (fun t' => c (s, t')) (hc' s)
  refine ⟨fun st => b st.1 st.2, funext fun st => ?_⟩
  obtain ⟨s, t⟩ := st
  rw [dV_apply_eq_columnDifferential]
  exact congrFun (hb s) t

include isAffineOpen_coverInter hcov in

theorem ker_dV_zero_eq_range_augmentation [IsSeparated π] (hC : GoodOpen 𝔅 C) (m : ℕ) :
    LinearMap.ker (BiCech.dV (FZ) 𝔄 (𝔘) m 0) = LinearMap.range (ε π N 𝔄 𝔅 C m) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · have hc' : ∀ s : 𝔄.Idx m,
        IteratedCechColumnsExact.δ π N (𝔘) (OB 𝔄 𝔅 C s) (OB_succ_le_face 𝔄 𝔅 C s) 0 (fun t' => c (s, t')) = 0 := fun s =>
      funext fun t => (dV_apply_eq_columnDifferential π N 𝔄 𝔅 C m 0 c s t).symm.trans (congrFun (LinearMap.mem_ker.mp hc) (s, t))
    choose g hg using fun s : 𝔄.Idx m => IteratedCechColumnsExact.exists_eq_res_of_δ_zero_eq_zero π N (𝔄.inter s ⊓ C) (𝔘)
      (OB 𝔄 𝔅 C s) (OB_succ_le_face 𝔄 𝔅 C s)
      (fun j => isAffineOpen_restr_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC j s) (inter_inf_le_iSup_restr 𝔄 𝔅 hcov C s)
      (OB_le_inter_inf 𝔄 𝔅 C s) (inter_inf_le_productOverlap 𝔄 𝔅 C s) (fun t' => c (s, t')) (hc' s)
    exact ⟨g, funext fun st => (hg st.1 st.2).symm⟩
  · rintro _ ⟨g, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun st => ?_)
    obtain ⟨s, t⟩ := st
    rw [BiCech.verticalDifferential_apply, Pi.zero_apply]
    have : ∀ j : Fin 2, (FZ).res (BiCech.inter_inf_le_right 𝔄 (𝔘) s t j) (ε π N 𝔄 𝔅 C m g (s, (𝔘).face t j))
        = (FZ).res ((OB_le_inter_inf 𝔄 𝔅 C s 1 t).trans inf_le_right) (g s) := fun j => by
      rw [ε_apply, OModulePresheaf.res_res]
    simp [Fin.sum_univ_two, this]

include isAffineOpen_coverInter hcov in

theorem ε_injective [IsSeparated π] (hC : GoodOpen 𝔅 C) (m : ℕ) : Function.Injective (ε π N 𝔄 𝔅 C m) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun g hg => funext fun s => ?_)
  exact IteratedCechColumnsExact.eq_zero_of_forall_res_eq_zero π N (𝔄.inter s ⊓ C) (𝔘) (OB 𝔄 𝔅 C s)
    (fun j => isAffineOpen_restr_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC j s) (inter_inf_le_iSup_restr 𝔄 𝔅 hcov C s)
    (OB_le_inter_inf 𝔄 𝔅 C s) (inter_inf_le_productOverlap 𝔄 𝔅 C s) (g s) fun t => congrFun (LinearMap.mem_ker.mp hg) (s, t)

theorem dH_comp_augmentation (m : ℕ) :
    BiCech.dH (FZ) 𝔄 (𝔘) m 0 ∘ₗ ε π N 𝔄 𝔅 C m = ε π N 𝔄 𝔅 C (m + 1) ∘ₗ dA π N 𝔄 C m := by
  refine LinearMap.ext fun g => funext fun st => ?_
  obtain ⟨s, t⟩ := st
  rw [LinearMap.comp_apply, LinearMap.comp_apply, BiCech.horizontalDifferential_apply, ε_apply, dA_apply_eq_alternatingSum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ε_apply, map_zsmul, OModulePresheaf.res_res, OModulePresheaf.res_res]

abbrev OA : (p : ℕ) → 𝔄.Idx p → Z.Opens := fun _ s => 𝔄.inter s ⊓ C

theorem OA_succ_le_face (p : ℕ) (s : 𝔄.Idx (p + 1)) (j : Fin (p + 2)) : OA 𝔄 C (p + 1) s ≤ OA 𝔄 C p (𝔄.face s j) :=
  inf_le_inf_right C (𝔄.inter_le_inter_face s j)

theorem dA_eq_columnDifferential (m : ℕ) (g : A π N 𝔄 C m) :
    dA π N 𝔄 C m g = IteratedCechColumnsExact.δ π N 𝔄 (OA 𝔄 C) (OA_succ_le_face 𝔄 C) m g := by
  funext s; rw [dA_apply_eq_alternatingSum, IteratedCechColumnsExact.δ_apply]

include hcov in
theorem le_iSup_A : C ≤ ⨆ i, 𝔄.U i := by rw [iSup_A_eq_top 𝔄 𝔅 hcov]; exact le_top

include isAffineOpen_coverInter hcov in

theorem ker_restrictedCoverDiff_le_range [IsSeparated π] (hN : (FZ).IsQuasicoherent) (hC : GoodOpen 𝔅 C) (n : ℕ) :
    LinearMap.ker (dA π N 𝔄 C (n + 1)) ≤ LinearMap.range (dA π N 𝔄 C n) := by
  intro g hg
  obtain ⟨h, hh⟩ := IteratedCechColumnsExact.exists_δ_eq_of_δ_eq_zero π N C 𝔄 (OA 𝔄 C) (OA_succ_le_face 𝔄 C) hN hC.isAffineOpen
    (fun i => isAffineOpen_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC i) (le_iSup_A 𝔄 𝔅 hcov C) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    n g ((dA_eq_columnDifferential π N 𝔄 C (n + 1) g).symm.trans (LinearMap.mem_ker.mp hg))
  exact ⟨h, (dA_eq_columnDifferential π N 𝔄 C n h).trans hh⟩

include isAffineOpen_coverInter hcov in

theorem exists_eq_res_of_restrictedCoverDiff_eq_zero [IsSeparated π] (hC : GoodOpen 𝔅 C) (g : A π N 𝔄 C 0) (hg : dA π N 𝔄 C 0 g = 0) :
    ∃ x : (FZ).obj C, ∀ s : 𝔄.Idx 0, g s = (FZ).res inf_le_right x :=
  IteratedCechColumnsExact.exists_eq_res_of_δ_zero_eq_zero π N C 𝔄 (OA 𝔄 C) (OA_succ_le_face 𝔄 C)
    (fun i => isAffineOpen_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC i) (le_iSup_A 𝔄 𝔅 hcov C) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    g ((dA_eq_columnDifferential π N 𝔄 C 0 g).symm.trans hg)

include isAffineOpen_coverInter hcov in

theorem eq_zero_of_forall_res [IsSeparated π] (hC : GoodOpen 𝔅 C) (x : (FZ).obj C)
    (hx : ∀ s : 𝔄.Idx 0, (FZ).res (inf_le_right : 𝔄.inter s ⊓ C ≤ C) x = 0) : x = 0 :=
  IteratedCechColumnsExact.eq_zero_of_forall_res_eq_zero π N C 𝔄 (OA 𝔄 C)
    (fun i => isAffineOpen_U_inf π 𝔄 𝔅 isAffineOpen_coverInter hC i) (le_iSup_A 𝔄 𝔅 hcov C) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    x hx

end Column

section Tot

variable (C : Z.Opens)

local notation "DK" => OModulePresheaf.biCech (OModulePresheaf.ofModules π N) 𝔄 (𝔅.restr C)

include isAffineOpen_coverInter hcov in
theorem subsingleton_HTot [IsSeparated π] (hN : (FZ).IsQuasicoherent) (hC : GoodOpen 𝔅 C) (n : ℕ) :
    Subsingleton (DoubleComplex.TotalComplexCohomology (DK) (n + 1)) := by
  have hG1 := DoubleComplex.nonempty_totalCohomology_equiv_of_augmented_rows_exact (DoubleComplex.transpose (DK))
    (A π N 𝔄 C) (dA π N 𝔄 C) (ε π N 𝔄 𝔅 C) (ε_injective π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC)
    (dH_comp_augmentation π N 𝔄 𝔅 C) (ker_dV_zero_eq_range_augmentation π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC)
    (fun p m => biCech_ker_verticalDiff_le_range π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hN hC m p)
  obtain ⟨e1⟩ := hG1.2 n
  obtain ⟨e0⟩ := DoubleComplex.nonempty_totalCohomology_transpose_equiv (DK) (n + 1)
  haveI : Subsingleton (LinearMap.ker (dA π N 𝔄 C (n + 1)) ⧸
      (LinearMap.range (dA π N 𝔄 C n)).comap (LinearMap.ker (dA π N 𝔄 C (n + 1))).subtype) :=
    Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun g _ => ker_restrictedCoverDiff_le_range π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hN hC n g.2)
  haveI : Subsingleton (DoubleComplex.TotalComplexCohomology (DoubleComplex.transpose (DK)) (n + 1)) := e1.toEquiv.subsingleton
  exact e0.symm.toEquiv.subsingleton

include isAffineOpen_coverInter hcov in
theorem ker_dTot_le_range [IsSeparated π] (hN : (FZ).IsQuasicoherent) (hC : GoodOpen 𝔅 C) (n : ℕ) :
    LinearMap.ker (DoubleComplex.dTot (DK) (n + 1)) ≤ LinearMap.range (DoubleComplex.dTot (DK) n) := by
  intro x hx
  have htop : (LinearMap.range (DoubleComplex.dTot (DK) n)).comap
      (LinearMap.ker (DoubleComplex.dTot (DK) (n + 1))).subtype = ⊤ :=
    Submodule.Quotient.subsingleton_iff.mp (subsingleton_HTot π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hN hC n)
  have : (⟨x, hx⟩ : LinearMap.ker (DoubleComplex.dTot (DK) (n + 1))) ∈
      (LinearMap.range (DoubleComplex.dTot (DK) n)).comap
        (LinearMap.ker (DoubleComplex.dTot (DK) (n + 1))).subtype := htop ▸ Submodule.mem_top
  exact this

include isAffineOpen_coverInter hcov in

theorem exists_of_dTot_zero [IsSeparated π] (hC : GoodOpen 𝔅 C) (w : DoubleComplex.Tot (DK) 0)
    (hw : DoubleComplex.dTot (DK) 0 w = 0) :
    ∃ x : (FZ).obj C, ∀ st : 𝔄.Idx 0 × (𝔅.restr C).Idx 0,
      w ⟨(0, 0), rfl⟩ st = (FZ).res ((slot_le 𝔄 𝔅 C 0 st).trans inf_le_right) x := by
  have hV : BiCech.dV (FZ) 𝔄 (𝔅.restr C) 0 0 (w ⟨(0, 0), rfl⟩) = 0 := by
    have := congrFun hw ⟨(0, 1), rfl⟩
    rwa [DoubleComplex.dTot_apply_zero_succ] at this
  have hH : BiCech.dH (FZ) 𝔄 (𝔅.restr C) 0 0 (w ⟨(0, 0), rfl⟩) = 0 := by
    have := congrFun hw ⟨(1, 0), rfl⟩
    rwa [DoubleComplex.dTot_apply_succ_zero] at this
  obtain ⟨g, hg⟩ : w ⟨(0, 0), rfl⟩ ∈ LinearMap.range (ε π N 𝔄 𝔅 C 0) := by
    rw [← ker_dV_zero_eq_range_augmentation π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC 0]; exact hV
  have hdA : dA π N 𝔄 C 0 g = 0 := by
    refine ε_injective π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC 1 ?_
    rw [map_zero, ← LinearMap.comp_apply, ← dH_comp_augmentation, LinearMap.comp_apply, hg, hH]
  obtain ⟨x, hx⟩ := exists_eq_res_of_restrictedCoverDiff_eq_zero π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC g hdA
  refine ⟨x, fun st => ?_⟩
  rw [← hg, ε_apply, hx, OModulePresheaf.res_res]

include isAffineOpen_coverInter hcov in

theorem eq_zero_of_forall_res_slot [IsSeparated π] (hC : GoodOpen 𝔅 C) (x : (FZ).obj C)
    (hx : ∀ st : 𝔄.Idx 0 × (𝔅.restr C).Idx 0, (FZ).res ((slot_le 𝔄 𝔅 C 0 st).trans inf_le_right) x = 0) :
    x = 0 := by
  refine eq_zero_of_forall_res π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC x fun s => ?_
  have : ε π N 𝔄 𝔅 C 0 (fun s => (FZ).res inf_le_right x) = 0 := funext fun st => by
    rw [ε_apply, OModulePresheaf.res_res]; exact hx st
  exact congrFun (ε_injective π N 𝔄 𝔅 isAffineOpen_coverInter hcov C hC 0 (this.trans (map_zero _).symm)) s

end Tot

section Main

variable [IsSeparated π] (𝔈 : Z.OrderedAffineCover) (hrefine : ∀ k, ∃ j, 𝔈.U k ≤ 𝔅.U j)

include π hrefine in
theorem goodOpen_inter {r : ℕ} (K : 𝔈.toOpenFamily.Idx r) : GoodOpen 𝔅 (𝔈.toOpenFamily.inter K) := by
  refine ⟨𝔈.isAffineOpen_inter π (show 𝔈.Idx r from K), ?_⟩
  obtain ⟨j, hj⟩ := hrefine (K.1 0)
  exact ⟨j, (𝔈.toOpenFamily.inter_le K 0).trans hj⟩

include isAffineOpen_coverInter hcov hrefine in
theorem main_pos (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent) (r m : ℕ) :
    LinearMap.ker (IterCech.dV (FZ) 𝔄 𝔅 𝔈.toOpenFamily r (m + 1))
      ≤ LinearMap.range (IterCech.dV (FZ) 𝔄 𝔅 𝔈.toOpenFamily r m) := by
  intro c hc
  have hc' : IterCech.dV (FZ) 𝔄 𝔅 𝔈.toOpenFamily r (m + 1) c = 0 := LinearMap.mem_ker.mp hc
  have hK : ∀ K : 𝔈.toOpenFamily.Idx r,
      ∃ y, DoubleComplex.dTot ((FZ).biCech 𝔄 (𝔅.restr (𝔈.toOpenFamily.inter K))) m y = c K := fun K => by
    refine ker_dTot_le_range π N 𝔄 𝔅 isAffineOpen_coverInter hcov (𝔈.toOpenFamily.inter K) hN
      (goodOpen_inter π 𝔅 𝔈 hrefine K) m ?_
    rw [LinearMap.mem_ker, ← IterCech.verticalDifferential_apply (FZ) 𝔄 𝔅 𝔈.toOpenFamily r (m + 1) c K, hc', Pi.zero_apply]
  refine ⟨fun K => (hK K).choose, funext fun K => ?_⟩
  rw [IterCech.verticalDifferential_apply]
  exact (hK K).choose_spec

include isAffineOpen_coverInter hcov hrefine in
theorem main_inj (r : ℕ) : Function.Injective (IterCech.augCech (FZ) 𝔄 𝔅 𝔈 r) := by
  refine LinearMap.ker_eq_bot.mp ((Submodule.eq_bot_iff _).mpr fun x hx => funext fun K => ?_)
  refine eq_zero_of_forall_res_slot π N 𝔄 𝔅 isAffineOpen_coverInter hcov (𝔈.toOpenFamily.inter K) (goodOpen_inter π 𝔅 𝔈 hrefine K)
    (x K) fun st => ?_
  have := congrFun (congrFun (congrFun (LinearMap.mem_ker.mp hx) K) ⟨(0, 0), rfl⟩) st
  rw [IterCech.augCech_apply] at this
  exact this

include isAffineOpen_coverInter hcov hrefine in
theorem main_zero (r : ℕ) :
    LinearMap.ker (IterCech.dV (FZ) 𝔄 𝔅 𝔈.toOpenFamily r 0) = LinearMap.range (IterCech.augCech (FZ) 𝔄 𝔅 𝔈 r) := by
  refine le_antisymm (fun c hc => ?_) ?_
  · have hcK : ∀ K : 𝔈.toOpenFamily.Idx r,
        DoubleComplex.dTot ((FZ).biCech 𝔄 (𝔅.restr (𝔈.toOpenFamily.inter K))) 0 (c K) = 0 :=
      fun K => (IterCech.verticalDifferential_apply (FZ) 𝔄 𝔅 𝔈.toOpenFamily r 0 c K).symm.trans (congrFun (LinearMap.mem_ker.mp hc) K)
    choose x hx using fun K => exists_of_dTot_zero π N 𝔄 𝔅 isAffineOpen_coverInter hcov (𝔈.toOpenFamily.inter K)
      (goodOpen_inter π 𝔅 𝔈 hrefine K) (c K) (hcK K)
    refine ⟨x, funext fun K => funext fun pq => funext fun st => ?_⟩
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    rw [IterCech.augCech_apply]
    exact (hx K st).symm
  · rintro _ ⟨x, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun K => ?_)
    rw [IterCech.verticalDifferential_apply, Pi.zero_apply]
    funext pq st
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    rcases p with _ | p <;> rcases q with _ | q
    · exact absurd hpq (by omega)
    · obtain rfl : q = 0 := by omega
      rw [DoubleComplex.dTot_apply_zero_succ, biCech_verticalDifferential, BiCech.verticalDifferential_apply, Pi.zero_apply, Pi.zero_apply]
      simp only [IterCech.augCech_apply, OModulePresheaf.res_res]
      rw [Fin.sum_univ_two]
      simp
    · obtain rfl : p = 0 := by omega
      rw [DoubleComplex.dTot_apply_succ_zero, biCech_horizontalDifferential, BiCech.horizontalDifferential_apply, Pi.zero_apply, Pi.zero_apply]
      simp only [IterCech.augCech_apply, OModulePresheaf.res_res]
      rw [Fin.sum_univ_two]
      simp
    · exact absurd hpq (by omega)

end Main

end G4Sol

open G4Sol in

theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤)
    (ℭ : Z.OrderedAffineCover) (hrefine : ∀ k, ∃ j, ℭ.U k ≤ 𝔅.U j) :
    (∀ r, Function.Injective
        (OModulePresheaf.IterCech.augCech (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ r)) ∧
      (∀ r, LinearMap.ker (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r 0)
        = LinearMap.range (OModulePresheaf.IterCech.augCech (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ r)) ∧
      ∀ r m, LinearMap.ker (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r (m + 1))
        ≤ LinearMap.range (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r m) :=
  ⟨fun r => main_inj π N 𝔄 𝔅 isAffineOpen_coverInter hcov ℭ hrefine r, fun r => main_zero π N 𝔄 𝔅 isAffineOpen_coverInter hcov ℭ hrefine r,
    fun r m => main_pos π N 𝔄 𝔅 isAffineOpen_coverInter hcov ℭ hrefine hN r m⟩
end S_AlgebraicGeometry_OModulePresheaf_iterCech_cols_exact_of_isQuasicoherent
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.iterCech_cols_exact_of_isQuasicoherent
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤)
    (ℭ : Z.OrderedAffineCover) (hrefine : ∀ k, ∃ j, ℭ.U k ≤ 𝔅.U j) :
    (∀ r, Function.Injective
        (OModulePresheaf.IterCech.augCech (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ r)) ∧
      (∀ r, LinearMap.ker (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r 0)
        = LinearMap.range (OModulePresheaf.IterCech.augCech (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ r)) ∧
      ∀ r m, LinearMap.ker (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r (m + 1))
        ≤ LinearMap.range (OModulePresheaf.IterCech.dV (OModulePresheaf.ofModules π N) 𝔄 𝔅 ℭ.toOpenFamily r m) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_iterCech_cols_exact_of_isQuasicoherent.solution
end
section
namespace FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤) :
    Nonempty (DoubleComplex.TotalComplexCohomology ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) 0 ≃ₗ[R]
        (OModulePresheaf.ofModules π N).H0 (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov)) ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.TotalComplexCohomology ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) (n + 1) ≃ₗ[R]
        (OModulePresheaf.ofModules π N).HSucc (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov) n) := by
  classical
  set F := OModulePresheaf.ofModules π N with hF
  set ℭ := 𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov with hℭ
  have hrefine : ∀ k, ∃ j, ℭ.U k ≤ 𝔅.U j := fun k => ⟨(ofLex k).2, inf_le_right⟩

  obtain ⟨hinj, hker, hrows⟩ :=
    OModulePresheaf.iterCech_rows_exact_of_isQuasicoherent π N hN 𝔄 𝔅 isAffineOpen_coverInter ℭ
  obtain ⟨⟨e1⟩, e1'⟩ := DoubleComplex.nonempty_totalCohomology_equiv_of_augmented_rows_exact
    (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily)
    (fun m => DoubleComplex.Tot (F.biCech 𝔄 𝔅) m)
    (fun m => DoubleComplex.dTot (F.biCech 𝔄 𝔅) m)
    (fun m => OModulePresheaf.IterCech.augTot F 𝔄 𝔅 ℭ.toOpenFamily m)
    hinj (fun m => OModulePresheaf.IterCech.verticalDiff_comp_augTot F 𝔄 𝔅 ℭ.toOpenFamily m) hker hrows

  obtain ⟨hinjC, hkerC, hcols⟩ :=
    OModulePresheaf.iterCech_cols_exact_of_isQuasicoherent π N hN 𝔄 𝔅 isAffineOpen_coverInter hcov ℭ hrefine
  obtain ⟨⟨e2⟩, e2'⟩ := DoubleComplex.nonempty_totalCohomology_equiv_of_augmented_rows_exact
    (DoubleComplex.transpose (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily))
    (fun r => F.cochain ℭ r) (fun r => F.d ℭ r)
    (fun r => OModulePresheaf.IterCech.augCech F 𝔄 𝔅 ℭ r)
    hinjC (fun r => OModulePresheaf.IterCech.horizontalDiff_comp_augCech F 𝔄 𝔅 ℭ r) hkerC (fun p r => hcols r p)
  have t := fun n => DoubleComplex.nonempty_totalCohomology_transpose_equiv (F.iterCech 𝔄 𝔅 ℭ.toOpenFamily) n
  refine ⟨?_, fun n => ?_⟩
  · obtain ⟨t0⟩ := t 0
    refine ⟨(Submodule.quotEquivOfEqBot _ rfl).trans (e1.symm.trans (t0.symm.trans e2))⟩
  · obtain ⟨tn⟩ := t (n + 1)
    obtain ⟨f1⟩ := e1' n
    obtain ⟨f2⟩ := e2' n
    exact ⟨f1.symm.trans (tn.symm.trans f2)⟩
end S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent
end FermatProofs
end
section
attribute [-instance] AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx
attribute [-simp] AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.OModulePresheaf.nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent
    {R : Type u} [CommRing R] {Z : Scheme.{u}} (π : Z ⟶ Spec (CommRingCat.of R)) [IsSeparated π]
    (N : Z.Modules) (hN : (OModulePresheaf.ofModules π N).IsQuasicoherent)
    (𝔄 𝔅 : Z.OrderedOpenFamily) (isAffineOpen_coverInter : ∀ i j, IsAffineOpen (𝔄.U i ⊓ 𝔅.U j))
    (hcov : ⨆ ij : 𝔄.ι × 𝔅.ι, 𝔄.U ij.1 ⊓ 𝔅.U ij.2 = ⊤) :
    Nonempty (DoubleComplex.TotalComplexCohomology ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) 0 ≃ₗ[R]
        (OModulePresheaf.ofModules π N).H0 (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov)) ∧
      ∀ n : ℕ, Nonempty (DoubleComplex.TotalComplexCohomology ((OModulePresheaf.ofModules π N).biCech 𝔄 𝔅) (n + 1) ≃ₗ[R]
        (OModulePresheaf.ofModules π N).HSucc (𝔄.prodCover 𝔅 isAffineOpen_coverInter hcov) n) := by p2m_exact_reverting @_root_.FermatProofs.S_AlgebraicGeometry_OModulePresheaf_nonempty_HTot_biCech_equiv_prodCover_of_isQuasicoherent.solution
end
