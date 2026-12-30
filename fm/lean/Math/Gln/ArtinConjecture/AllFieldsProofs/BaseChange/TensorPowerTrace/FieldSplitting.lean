import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Limits

namespace FieldSplit

variable {k : Type} [Field k] (K : ChainComplex (ModuleCat.{0} k) ℕ)

def SplittingCycles (n : ℕ) : Submodule k (K.X n) := LinearMap.ker (K.d n (n - 1)).hom

def SplittingBoundaries (n : ℕ) : Submodule k (K.X n) := LinearMap.range (K.d (n + 1) n).hom

theorem mem_splittingCycles_succ {n : ℕ} {x : K.X (n + 1)} : x ∈ SplittingCycles K (n + 1) ↔ (K.d (n + 1) n).hom x = 0 := Iff.rfl

theorem d_hom_d_hom_apply (i j l : ℕ) (x : K.X i) : (K.d j l).hom ((K.d i j).hom x) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, K.d_comp_d]
  rfl

theorem d_mem_splittingCycles (n : ℕ) (x : K.X (n + 1)) : (K.d (n + 1) n).hom x ∈ SplittingCycles K n := by
  show (K.d n (n - 1)).hom _ = 0
  exact d_hom_d_hom_apply K _ _ _ x

theorem boundarySubmodule_le_cycleSubmodule (n : ℕ) : SplittingBoundaries K n ≤ SplittingCycles K n := by
  rintro _ ⟨y, rfl⟩
  exact d_mem_splittingCycles K n y

theorem splittingCycles_zero : SplittingCycles K 0 = ⊤ := by
  ext x
  simp only [SplittingCycles, LinearMap.mem_ker, Submodule.mem_top, iff_true]
  rw [K.shape 0 (0 - 1) (by simp)]
  rfl

def CyclesComplement (n : ℕ) : Submodule k (K.X n) := (Submodule.exists_isCompl (SplittingCycles K n)).choose

theorem hC (n : ℕ) : IsCompl (SplittingCycles K n) (CyclesComplement K n) := (Submodule.exists_isCompl (SplittingCycles K n)).choose_spec

def BoundariesInCycles (n : ℕ) : Submodule k (SplittingCycles K n) := (SplittingBoundaries K n).comap (SplittingCycles K n).subtype

def HomologySubmoduleOfCycles (n : ℕ) : Submodule k (SplittingCycles K n) := (Submodule.exists_isCompl (BoundariesInCycles K n)).choose

theorem hH (n : ℕ) : IsCompl (BoundariesInCycles K n) (HomologySubmoduleOfCycles K n) := (Submodule.exists_isCompl (BoundariesInCycles K n)).choose_spec

def pZ (n : ℕ) : K.X n →ₗ[k] SplittingCycles K n := (SplittingCycles K n).projectionOnto (CyclesComplement K n) (hC K n)

def pB (n : ℕ) : SplittingCycles K n →ₗ[k] BoundariesInCycles K n := (BoundariesInCycles K n).projectionOnto (HomologySubmoduleOfCycles K n) (hH K n)

def cyclesProjectionToHomology (n : ℕ) : SplittingCycles K n →ₗ[k] HomologySubmoduleOfCycles K n := (HomologySubmoduleOfCycles K n).projectionOnto (BoundariesInCycles K n) (hH K n).symm

theorem decompZ (n : ℕ) (x : K.X n) : x = ((pZ K n x : SplittingCycles K n) : K.X n) + (CyclesComplement K n).projection (SplittingCycles K n) (hC K n).symm x := by
  rw [pZ, Submodule.coe_projectionOnto_apply, Submodule.projection_add_projection_eq_self]

theorem cycle_eq_boundary_add_homology (n : ℕ) (z : SplittingCycles K n) : z = ((pB K n z : BoundariesInCycles K n) : SplittingCycles K n) + ((cyclesProjectionToHomology K n z : HomologySubmoduleOfCycles K n) : SplittingCycles K n) := by
  rw [pB, cyclesProjectionToHomology, Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply,
    Submodule.projection_add_projection_eq_self]

def dC (n : ℕ) : CyclesComplement K (n + 1) →ₗ[k] BoundariesInCycles K n where
  toFun c := ⟨⟨(K.d (n + 1) n).hom c, d_mem_splittingCycles K n c⟩, ⟨c, rfl⟩⟩
  map_add' a b := by ext; simp
  map_smul' a b := by ext; simp

theorem d_complement_bijective (n : ℕ) : Function.Bijective (dC K n) := by
  constructor
  · intro a b hab
    have h1 : (K.d (n + 1) n).hom ((a : K.X (n + 1)) - b) = 0 := by
      have := congrArg (fun t : BoundariesInCycles K n => ((t : SplittingCycles K n) : K.X n)) hab
      simp only [dC, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [map_sub, this, sub_self]
    have hmem : (a : K.X (n + 1)) - b ∈ SplittingCycles K (n + 1) ⊓ CyclesComplement K (n + 1) :=
      ⟨h1, Submodule.sub_mem _ a.2 b.2⟩
    rw [(hC K (n + 1)).inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
    exact Subtype.ext hmem
  · rintro ⟨z, y, hy⟩
    refine ⟨⟨(CyclesComplement K (n + 1)).projection (SplittingCycles K (n + 1)) (hC K (n + 1)).symm y, Submodule.projection_apply_mem _ _⟩, ?_⟩
    ext
    simp only [dC, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← show (K.d (n + 1) n).hom y = z from hy]
    conv_rhs => rw [decompZ K (n + 1) y]
    rw [map_add, (mem_splittingCycles_succ K).1 (pZ K (n + 1) y).2, zero_add]

def eC (n : ℕ) : CyclesComplement K (n + 1) ≃ₗ[k] BoundariesInCycles K n := LinearEquiv.ofBijective (dC K n) (d_complement_bijective K n)

def sMap (n : ℕ) : K.X n →ₗ[k] K.X (n + 1) :=
  (CyclesComplement K (n + 1)).subtype ∘ₗ (eC K n).symm.toLinearMap ∘ₗ pB K n ∘ₗ pZ K n

end FieldSplit
end ArtinAllFieldsProofs.DoldKanSimplicialTraces

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
namespace FieldSplit
open CategoryTheory Limits
variable {k : Type} [Field k] (K : ChainComplex (ModuleCat.{0} k) ℕ)

abbrev complementComponent (n : ℕ) : K.X n →ₗ[k] K.X n := (CyclesComplement K n).projection (SplittingCycles K n) (hC K n).symm

theorem d_apply_eC_symm (n : ℕ) (b : BoundariesInCycles K n) :
    (K.d (n + 1) n).hom (((eC K n).symm b : CyclesComplement K (n + 1)) : K.X (n + 1)) = ((b : SplittingCycles K n) : K.X n) := by
  have h := congrArg (fun t : BoundariesInCycles K n => ((t : SplittingCycles K n) : K.X n)) ((eC K n).apply_symm_apply b)
  exact h

theorem d_sMap (n : ℕ) (x : K.X n) :
    (K.d (n + 1) n).hom (sMap K n x) = ((pB K n (pZ K n x) : SplittingCycles K n) : K.X n) := by
  simp only [sMap, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe]
  exact d_apply_eC_symm K n _

theorem sMap_d (n : ℕ) (x : K.X (n + 1)) : sMap K n ((K.d (n + 1) n).hom x) = complementComponent K (n + 1) x := by
  have hZ : pZ K n ((K.d (n + 1) n).hom x) = ⟨_, d_mem_splittingCycles K n x⟩ :=
    Submodule.projectionOnto_apply_of_mem_left _ (d_mem_splittingCycles K n x)
  have hB : pB K n ⟨_, d_mem_splittingCycles K n x⟩ = ⟨⟨_, d_mem_splittingCycles K n x⟩, ⟨x, rfl⟩⟩ :=
    Submodule.projectionOnto_apply_of_mem_left _ (show (⟨_, d_mem_splittingCycles K n x⟩ : SplittingCycles K n) ∈ BoundariesInCycles K n from ⟨x, rfl⟩)
  have hE : (eC K n).symm ⟨⟨_, d_mem_splittingCycles K n x⟩, ⟨x, rfl⟩⟩ = ⟨complementComponent K (n + 1) x, Submodule.projection_apply_mem _ _⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    ext
    simp only [eC, LinearEquiv.ofBijective_apply, dC, LinearMap.coe_mk, AddHom.coe_mk]
    conv_lhs => rw [decompZ K (n + 1) x]
    rw [map_add, (mem_splittingCycles_succ K).1 (pZ K (n + 1) x).2, zero_add]
  simp only [sMap, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, hZ, hB, hE,
    Submodule.coe_subtype]

theorem decomp3 (n : ℕ) (x : K.X n) :
    x = (((cyclesProjectionToHomology K n (pZ K n x) : HomologySubmoduleOfCycles K n) : SplittingCycles K n) : K.X n) + ((pB K n (pZ K n x) : SplittingCycles K n) : K.X n) + complementComponent K n x := by
  conv_lhs => rw [decompZ K n x]
  conv_lhs => rw [cycle_eq_boundary_add_homology K n (pZ K n x)]
  simp only [Submodule.coe_add]
  abel

theorem auxMap_at_zero (x : K.X 0) : complementComponent K 0 x = 0 := by
  have h1 : complementComponent K 0 x ∈ CyclesComplement K 0 := Submodule.projection_apply_mem _ _
  have h2 : complementComponent K 0 x ∈ SplittingCycles K 0 := by rw [splittingCycles_zero]; trivial
  have := (hC K 0).inf_eq_bot
  have h3 : complementComponent K 0 x ∈ SplittingCycles K 0 ⊓ CyclesComplement K 0 := ⟨h2, h1⟩
  rw [this, Submodule.mem_bot] at h3
  exact h3

def HomologyZeroDifferentialComplex : ChainComplex (ModuleCat.{0} k) ℕ where
  X n := ModuleCat.of k (HomologySubmoduleOfCycles K n)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

def iH : HomologyZeroDifferentialComplex K ⟶ K where
  f n := ModuleCat.ofHom ((SplittingCycles K n).subtype ∘ₗ (HomologySubmoduleOfCycles K n).subtype)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun (h : HomologySubmoduleOfCycles K (j + 1)) => ?_)
    change (K.d (j + 1) j).hom (((h : SplittingCycles K (j + 1)) : K.X (j + 1))) = (0 : K.X j)
    exact ((mem_splittingCycles_succ K).1 ((h : SplittingCycles K (j + 1))).2)

def homologyCopyProj : K ⟶ HomologyZeroDifferentialComplex K where
  f n := ModuleCat.ofHom (cyclesProjectionToHomology K n ∘ₗ pZ K n)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : K.X (j + 1)) => ?_)
    change (0 : HomologySubmoduleOfCycles K j) = cyclesProjectionToHomology K j (pZ K j ((K.d (j + 1) j).hom x))
    symm
    rw [pZ, Submodule.projectionOnto_apply_of_mem_left _ (d_mem_splittingCycles K j x), cyclesProjectionToHomology,
      Submodule.projectionOnto_apply_of_mem_right]
    exact ⟨x, rfl⟩

theorem iH_pHc : iH K ≫ homologyCopyProj K = 𝟙 _ := by
  ext n : 1
  refine ModuleCat.hom_ext (LinearMap.ext fun (h : HomologySubmoduleOfCycles K n) => ?_)
  change cyclesProjectionToHomology K n (pZ K n ((h : SplittingCycles K n) : K.X n)) = h
  rw [pZ, Submodule.projectionOnto_apply_left, cyclesProjectionToHomology, Submodule.projectionOnto_apply_left]

def hmap (i j : ℕ) (r : (ComplexShape.down ℕ).Rel j i) : K.X i ⟶ K.X j :=
  ModuleCat.ofHom (sMap K i) ≫ (K.XIsoOfEq (show i + 1 = j from r)).hom

theorem hmap_eq_ofHom_sMap (n : ℕ) (r : (ComplexShape.down ℕ).Rel (n + 1) n) :
    hmap K n (n + 1) r = ModuleCat.ofHom (sMap K n) := by
  simp [hmap]

theorem id_sub_eq : 𝟙 K - homologyCopyProj K ≫ iH K = Homotopy.nullHomotopicMap' (hmap K) := by
  ext n : 1
  rcases n with _ | n
  · rw [Homotopy.nullHomotopicMap'_f_of_not_rel_left (show (ComplexShape.down ℕ).Rel (0 + 1) 0 from rfl)
      (fun l hl => by simp at hl), hmap_eq_ofHom_sMap]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : K.X 0) => ?_)
    change x - (((cyclesProjectionToHomology K 0 (pZ K 0 x) : HomologySubmoduleOfCycles K 0) : SplittingCycles K 0) : K.X 0) = (K.d (0 + 1) 0).hom (sMap K 0 x)
    rw [d_sMap, sub_eq_iff_eq_add]
    have hx := decomp3 K 0 x
    rw [auxMap_at_zero, add_zero] at hx
    nth_rewrite 1 [hx]
    abel
  · rw [Homotopy.nullHomotopicMap'_f (show (ComplexShape.down ℕ).Rel (n + 1 + 1) (n + 1) from rfl)
      (show (ComplexShape.down ℕ).Rel (n + 1) n from rfl), hmap_eq_ofHom_sMap, hmap_eq_ofHom_sMap]
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : K.X (n + 1)) => ?_)
    change x - (((cyclesProjectionToHomology K (n + 1) (pZ K (n + 1) x) : HomologySubmoduleOfCycles K (n + 1)) : SplittingCycles K (n + 1)) : K.X (n + 1)) =
      sMap K n ((K.d (n + 1) n).hom x) + (K.d (n + 1 + 1) (n + 1)).hom (sMap K (n + 1) x)
    rw [d_sMap, sMap_d, sub_eq_iff_eq_add]
    nth_rewrite 1 [decomp3 K (n + 1) x]
    abel

def homotopyH : Homotopy (homologyCopyProj K ≫ iH K) (𝟙 K) :=
  (Homotopy.equivSubZero.symm ((Homotopy.ofEq (id_sub_eq K)).trans (Homotopy.nullHomotopy' (hmap K)))).symm

def hEquiv : HomotopyEquiv K (HomologyZeroDifferentialComplex K) where
  hom := homologyCopyProj K
  inv := iH K
  homotopyHomInvId := homotopyH K
  homotopyInvHomId := Homotopy.ofEq (iH_pHc K)

instance : QuasiIso (homologyCopyProj K) := (hEquiv K).quasiIso_hom
instance : QuasiIso (iH K) := (hEquiv K).symm.quasiIso_hom

theorem Hc_d (i j : ℕ) : (HomologyZeroDifferentialComplex K).d i j = 0 := rfl

theorem isIso_of_quasiIso_of_zero {H H' : ChainComplex (ModuleCat.{0} k) ℕ} (hd : ∀ i j, H.d i j = 0)
    (hd' : ∀ i j, H'.d i j = 0) (c : H ⟶ H') [QuasiIso c] : IsIso c := by
  have key : ∀ n, IsIso (c.f n) := by
    intro n
    have h1 : IsIso (H.iCycles n) := H.isIso_iCycles n _ rfl (hd _ _)
    have h2 : IsIso (H'.iCycles n) := H'.isIso_iCycles n _ rfl (hd' _ _)
    have h3 : IsIso (H.homologyπ n) := H.isIso_homologyπ _ n rfl (hd _ _)
    have h4 : IsIso (H'.homologyπ n) := H'.isIso_homologyπ _ n rfl (hd' _ _)
    have h5 : IsIso (HomologicalComplex.homologyMap c n) := by
      rw [← quasiIsoAt_iff_isIso_homologyMap]
      infer_instance
    have e1 : HomologicalComplex.cyclesMap c n =
        H.homologyπ n ≫ HomologicalComplex.homologyMap c n ≫ inv (H'.homologyπ n) := by
      rw [HomologicalComplex.homologyπ_naturality_assoc, IsIso.hom_inv_id, Category.comp_id]
    have h6 : IsIso (HomologicalComplex.cyclesMap c n) := by rw [e1]; infer_instance
    have e2 : c.f n = inv (H.iCycles n) ≫ HomologicalComplex.cyclesMap c n ≫ H'.iCycles n := by
      rw [HomologicalComplex.cyclesMap_i, IsIso.inv_hom_id_assoc]
    rw [e2]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components c

end FieldSplit

open CategoryTheory

open FieldSplit in
theorem exists_homotopy_inverse_of_quasiIso {k : Type} [Field k] {K L : ChainComplex (ModuleCat.{0} k) ℕ}
    (a : K ⟶ L) [QuasiIso a] :
    ∃ b : L ⟶ K, Nonempty (Homotopy (a ≫ b) (𝟙 K)) ∧ Nonempty (Homotopy (b ≫ a) (𝟙 L)) := by
  let c : HomologyZeroDifferentialComplex K ⟶ HomologyZeroDifferentialComplex L := iH K ≫ a ≫ homologyCopyProj L
  have : IsIso c := isIso_of_quasiIso_of_zero (Hc_d K) (Hc_d L) c
  refine ⟨homologyCopyProj L ≫ inv c ≫ iH K, ⟨?_⟩, ⟨?_⟩⟩
  · refine (Homotopy.ofEq (Category.id_comp _).symm).trans
      (((homotopyH K).symm.compRight (a ≫ homologyCopyProj L ≫ inv c ≫ iH K)).trans
        ((Homotopy.ofEq ?_).trans (homotopyH K)))
    simp only [Category.assoc]
    rw [show iH K ≫ a ≫ homologyCopyProj L ≫ inv c ≫ iH K = c ≫ inv c ≫ iH K by simp only [c, Category.assoc],
      IsIso.hom_inv_id_assoc]
  · refine (Homotopy.ofEq (Category.comp_id _).symm).trans
      (((homotopyH L).symm.compLeft (homologyCopyProj L ≫ inv c ≫ iH K ≫ a)).trans
        ((Homotopy.ofEq ?_).trans (homotopyH L)))
    have : iH K ≫ a ≫ homologyCopyProj L ≫ iH L = c ≫ iH L := by simp [c]
    simp only [Category.assoc, this, IsIso.inv_hom_id_assoc]

theorem quasiIso_of_homotopy_inverse {A : Type*} [Category A] [Abelian A] {K L : ChainComplex A ℕ}
    (a : K ⟶ L) (b : L ⟶ K) (h₁ : Homotopy (a ≫ b) (𝟙 K)) (h₂ : Homotopy (b ≫ a) (𝟙 L)) : QuasiIso a :=
  (HomotopyEquiv.mk a b h₁ h₂).quasiIso_hom

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
