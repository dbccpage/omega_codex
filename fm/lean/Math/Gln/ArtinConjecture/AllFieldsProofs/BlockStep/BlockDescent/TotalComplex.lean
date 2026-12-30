import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.TwoOutOfThree
import Gln.ArtinConjecture.AllFields.EveryField.Operators.BlockPoles.BoundedChains
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.TotalComplexRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory CategoryTheory.Limits ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh

variable {A : Type} [CommRing A] {𝒞 : Type 1} [Category.{0} 𝒞] [Preadditive 𝒞]

section ETot
variable {Φ : 𝒞 ⥤ Cx A} [Φ.Additive] {𝔟 : Ideal A} (e : ∀ V, AdditiveChainMapModIdeal (Φ.obj V) (Φ.obj V) 𝔟 𝔟)
  (he : ∀ V V' (f : V ⟶ V') n x, ((Φ.map f).f n).hom ((e V).f n x) = (e V').f n (((Φ.map f).f n).hom x))
  {π : CochainComplex 𝒞 ℤ} {w : ℕ} (hw : Within w π)

theorem totOf_ap {a b n a' b' n' : ℤ} (h : a + b = n) (ha : a + 1 = a') (hb : b + 1 = b') (hn : n + 1 = n') (y : (Φ.obj (π.X a)).X b) :
    (((tot Φ).obj π).d n n').hom ((totOf Φ π a b n).hom y) =
      (totOf Φ π a' b n').hom (((Φ.map (π.d a a')).f b).hom y) + a.negOnePow • (totOf Φ π a b' n').hom (((Φ.obj (π.X a)).d b b').hom y) := by
  have := congr(($(totOf_d (Φ := Φ) (V := π) h ha hb hn)).hom y)
  simpa using this

def totalEndFun (n : ℤ) : ((tot Φ).obj π).X n →+ ((tot Φ).obj π).X n where
  toFun x := ∑ a ∈ Finset.Icc (-(w : ℤ)) w, (totOf Φ π a (n - a) n).hom ((e (π.X a)).f (n - a) ((ArtinAllFields.EF.Op.BlockPoles.pr Φ π a (n - a) n).hom x))
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

include hw in
theorem totalEndFun_of {a b n : ℤ} (h : a + b = n) (y : (Φ.obj (π.X a)).X b) :
    totalEndFun e (w := w) n ((totOf Φ π a b n).hom y) = (totOf Φ π a b n).hom ((e (π.X a)).f b y) := by
  obtain rfl : b = n - a := by omega
  simp only [totalEndFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases ha : a ∈ Finset.Icc (-(w : ℤ)) w
  · rw [Finset.sum_eq_single a]
    · rw [ArtinAllFields.EF.Op.BlockPoles.proj_totOf Φ π h]
    · intro a' _ hne
      rw [ArtinAllFields.EF.Op.BlockPoles.proj_totOf_of_ne Φ π h (Ne.symm hne), map_zero, map_zero]
    · intro hn; exact absurd ha hn
  · have hz : IsZero (π.X a) := hw a (by simp [Finset.mem_Icc] at ha; omega)
    have hy : y = 0 := (ModuleCat.isZero_iff_subsingleton.1 (Tot.isZero_obj (Φ := Φ) (b := n - a) hz)).elim _ _
    subst hy
    simp

include hw he in
theorem totalEndFun_d (n m : ℤ) (x : ((tot Φ).obj π).X n) :
    totalEndFun e (w := w) m (dif ((tot Φ).obj π) n m x) = dif ((tot Φ).obj π) n m (totalEndFun e (w := w) n x) := by
  by_cases hnm : n + 1 = m
  · subst hnm
    refine tot_induction (P := fun x => totalEndFun e (w := w) (n + 1) (dif _ n (n + 1) x) = dif _ n (n + 1) (totalEndFun e (w := w) n x)) x ?_ ?_
    · intro a b hab y
      simp only [dif]
      rw [totalEndFun_of e hw hab, totOf_ap hab rfl rfl rfl, totOf_ap hab rfl rfl rfl, map_add, Units.smul_def, Units.smul_def, map_zsmul,
        totalEndFun_of e hw (by omega : a + 1 + b = n + 1), totalEndFun_of e hw (by omega : a + (b + 1) = n + 1), he]
      congr 3
      exact (e (π.X a)).d b (b + 1) y
    · intro u v hu hv
      simp only [map_add] at hu hv ⊢
      rw [hu, hv]
  · have : ((tot Φ).obj π).d n m = 0 := ((tot Φ).obj π).shape n m (by simpa using hnm)
    simp [dif, this]

include e he hw in
def totalEndMap : AdditiveChainMapModIdeal ((tot Φ).obj π) ((tot Φ).obj π) 𝔟 𝔟 where
  f := totalEndFun e (w := w)
  d := totalEndFun_d e he hw
  sm n x hx := by
    show ∑ a ∈ Finset.Icc (-(w : ℤ)) w, _ ∈ _
    exact Submodule.sum_mem _ fun a _ => lin_mem _ ((e (π.X a)).sm _ _ (lin_mem _ hx))

theorem totalEndMap_of {a b n : ℤ} (h : a + b = n) (y : (Φ.obj (π.X a)).X b) :
    (totalEndMap e he hw).f n ((totOf Φ π a b n).hom y) = (totOf Φ π a b n).hom ((e (π.X a)).f b y) := totalEndFun_of e hw h y

theorem totalEndMap_map {π' : CochainComplex 𝒞 ℤ} (hw' : Within w π') (F : π' ⟶ π) (n : ℤ) (x : ((tot Φ).obj π').X n) :
    (((tot Φ).map F).f n).hom ((totalEndMap e he hw').f n x) = (totalEndMap e he hw).f n ((((tot Φ).map F).f n).hom x) := by
  refine tot_induction (P := fun x => (((tot Φ).map F).f n).hom ((totalEndMap e he hw').f n x) = (totalEndMap e he hw).f n ((((tot Φ).map F).f n).hom x)) x ?_ ?_
  · intro a b hab y
    have k := fun z => congr(($(totOf_map (Φ := Φ) (a := a) (b := b) (n := n) F)).hom z)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
    rw [totalEndMap_of e he hw' hab, k, k, totalEndMap_of e he hw hab, he]
  · intro u v hu hv
    simp only [map_add] at hu hv ⊢
    rw [hu, hv]
end ETot

theorem good_transfer_H {M M' T T' : Cx A} {𝔟 : Ideal A} {z : AdditiveChainMapModIdeal M M 𝔟 𝔟} {z' : AdditiveChainMapModIdeal M' M' 𝔟 𝔟} {ε : AdditiveChainMapModIdeal T T 𝔟 𝔟}
    {ε' : AdditiveChainMapModIdeal T' T' 𝔟 𝔟} {Θ : AdditiveChainMapModIdeal M T 𝔟 𝔟} {Θ' : AdditiveChainMapModIdeal M' T' 𝔟 𝔟} {b n : ℤ} (ψ : H M 𝔟 b →+ H M' 𝔟 n) (χ : H T 𝔟 b →+ H T' 𝔟 n)
    (bψ : Function.Bijective ψ) (bχ : Function.Bijective χ) (iz : Inter ψ (z.eH b) (z'.eH n)) (iε : Inter χ (ε.eH b) (ε'.eH n))
    (iΘ : ∀ c, χ (Θ.H b c) = Θ'.H n (ψ c)) (h : Good z ε Θ b) : Good z' ε' Θ' n :=
  ⟨nil_transfer bψ.2 iz h.1, nil_transfer bχ.2 iε h.2.1, surj_transfer bχ.2 iz iε iΘ h.2.2.1, inj_transfer bψ bχ.1 iz iε iΘ h.2.2.2⟩

section Single
variable {Φ : 𝒞 ⥤ Cx A} [Φ.Additive] {V : CochainComplex 𝒞 ℤ} {a : ℤ} (hz : ∀ i ≠ a, IsZero (V.X i)) (𝔟 : Ideal A)

include hz in
theorem single_d {b n b' n' : ℤ} (h : a + b = n) (hb : b + 1 = b') (hn : n + 1 = n') (y : (Φ.obj (V.X a)).X b) :
    (((tot Φ).obj V).d n n').hom ((totOf Φ V a b n).hom y) = a.negOnePow • (totOf Φ V a b' n').hom (((Φ.obj (V.X a)).d b b').hom y) := by
  rw [totOf_ap h rfl hb hn]
  have : V.d a (a + 1) = 0 := (hz (a + 1) (by omega)).eq_of_tgt _ _
  simp [this]

include hz in
theorem tot_inv {b n : ℤ} (h : a + b = n) : ∃ ρ : ((tot Φ).obj V).X n →ₗ[A] (Φ.obj (V.X a)).X b,
    (∀ y, ρ ((totOf Φ V a b n).hom y) = y) ∧ ∀ z, (totOf Φ V a b n).hom (ρ z) = z := by
  have := isIso_totOf (Φ := Φ) hz h
  refine ⟨(inv (totOf Φ V a b n)).hom, fun y => ?_, fun z => ?_⟩
  · simpa using congr(($(IsIso.hom_inv_id (totOf Φ V a b n))).hom y)
  · simpa using congr(($(IsIso.inv_hom_id (totOf Φ V a b n))).hom z)

include hz in
theorem single_cyc {b n : ℤ} (h : a + b = n) (x : (Φ.obj (V.X a)).X b) (hx : x ∈ cyc (Φ.obj (V.X a)) 𝔟 b) :
    (totOf Φ V a b n).hom x ∈ cyc ((tot Φ).obj V) 𝔟 n := by
  rw [mem_cyc_iff]
  show (((tot Φ).obj V).d n (n + 1)).hom ((totOf Φ V a b n).hom x) ∈ _
  rw [single_d hz h rfl rfl, Units.smul_def]
  exact Submodule.smul_of_tower_mem _ _ (lin_mem _ hx)

include hz in
theorem totOf_mem_boundaries {b n : ℤ} (h : a + b = n) (x : (Φ.obj (V.X a)).X b) (hx : x ∈ boundary₂ (Φ.obj (V.X a)) 𝔟 b) :
    (totOf Φ V a b n).hom x ∈ boundary₂ ((tot Φ).obj V) 𝔟 n := by
  obtain ⟨y, hy⟩ := (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := b - 1) (by omega) x).1 hx
  refine (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := n - 1) (by omega) _).2 ⟨a.negOnePow • (totOf Φ V a (b - 1) (n - 1)).hom y, ?_⟩
  show _ - (((tot Φ).obj V).d (n - 1) n).hom (a.negOnePow • (totOf Φ V a (b - 1) (n - 1)).hom y) ∈ _
  rw [Units.smul_def, map_zsmul, ← Units.smul_def, single_d hz (b := b - 1) (n := n - 1) (b' := b) (n' := n) (by omega) (by omega) (by omega), smul_smul, Int.units_mul_self,
    one_smul, ← map_sub]
  exact lin_mem _ hy

include hz in
theorem mem_boundaries_of_totOf_mem {b n : ℤ} (h : a + b = n) (x : (Φ.obj (V.X a)).X b) (hx : (totOf Φ V a b n).hom x ∈ boundary₂ ((tot Φ).obj V) 𝔟 n) :
    x ∈ boundary₂ (Φ.obj (V.X a)) 𝔟 b := by
  obtain ⟨z, hz'⟩ := (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := n - 1) (by omega) _).1 hx
  obtain ⟨ρ, hρ₁, hρ₂⟩ := tot_inv (Φ := Φ) hz (b := b - 1) (n := n - 1) (by omega)
  obtain ⟨ρ', hρ₁', -⟩ := tot_inv (Φ := Φ) hz h
  refine (mem_boundaries_iff_exists_sub_differential _ 𝔟 (k := b - 1) (by omega) x).2 ⟨a.negOnePow • ρ z, ?_⟩
  have e : (totOf Φ V a b n).hom (x - dif (Φ.obj (V.X a)) (b - 1) b (a.negOnePow • ρ z)) = (totOf Φ V a b n).hom x - dif _ (n - 1) n z := by
    rw [map_sub]
    congr 1
    conv_rhs => rw [← hρ₂ z]
    show _ = (((tot Φ).obj V).d (n - 1) n).hom ((totOf Φ V a (b - 1) (n - 1)).hom (ρ z))
    rw [single_d hz (b := b - 1) (n := n - 1) (b' := b) (n' := n) (by omega) (by omega) (by omega)]
    simp only [dif, Units.smul_def, map_zsmul]
  rw [← hρ₁' (x - _), e]
  exact lin_mem _ hz'

include hz in
theorem single_surj {b n : ℤ} (h : a + b = n) (z : ((tot Φ).obj V).X n) (hz' : z ∈ cyc ((tot Φ).obj V) 𝔟 n) :
    ∃ x, ∃ _ : x ∈ cyc (Φ.obj (V.X a)) 𝔟 b, (totOf Φ V a b n).hom x = z := by
  obtain ⟨ρ, -, hρ₂⟩ := tot_inv (Φ := Φ) hz h
  obtain ⟨ρ', hρ₁', -⟩ := tot_inv (Φ := Φ) hz (b := b + 1) (n := n + 1) (by omega)
  refine ⟨ρ z, ?_, hρ₂ z⟩
  rw [mem_cyc_iff, ← hρ₁' (dif _ b (b + 1) (ρ z))]
  apply lin_mem
  rw [mem_cyc_iff, ← hρ₂ z] at hz'
  have := Submodule.smul_of_tower_mem _ ((a.negOnePow : ℤ)) hz'
  change _ ∈ _ at this
  simp only [dif] at this ⊢
  rw [single_d hz h rfl rfl, Units.smul_def, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at this
  exact this

def columnToTotalCohomology {b n : ℤ} (h : a + b = n) : H (Φ.obj (V.X a)) 𝔟 b →+ H ((tot Φ).obj V) 𝔟 n :=
  QuotientAddGroup.map _ _ ((((totOf Φ V a b n).hom.toAddMonoidHom).comp (cy _ 𝔟 b).subtype).codRestrict _
    fun x => single_cyc hz 𝔟 h x.1 x.2) fun x hx => totOf_mem_boundaries hz 𝔟 h x.1 hx

theorem columnToTotalCohomology_cls {b n : ℤ} (h : a + b = n) (x : (Φ.obj (V.X a)).X b) (hx : x ∈ cyc (Φ.obj (V.X a)) 𝔟 b) :
    (columnToTotalCohomology (Φ := Φ) hz 𝔟 h) (cls x hx) = cls ((totOf Φ V a b n).hom x) (single_cyc hz 𝔟 h x hx) := rfl

theorem columnToTotalCohomology_bijective {b n : ℤ} (h : a + b = n) : Function.Bijective (columnToTotalCohomology (Φ := Φ) hz 𝔟 h) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    obtain ⟨x, hx, rfl⟩ := cls_surj c
    rw [columnToTotalCohomology_cls, cls_eq_zero] at hc
    exact (cls_eq_zero _).2 (mem_boundaries_of_totOf_mem hz 𝔟 h x hc)
  · intro c
    obtain ⟨z, hz', rfl⟩ := cls_surj c
    obtain ⟨x, hx, rfl⟩ := single_surj hz 𝔟 h z hz'
    exact ⟨cls x hx, rfl⟩
end Single

end ArtinAllFieldsProofs.KoszulConeDescent
