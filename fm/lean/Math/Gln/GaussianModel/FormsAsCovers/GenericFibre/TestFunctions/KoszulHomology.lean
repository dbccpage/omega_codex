import Gln.GaussianModel.FormsAsCovers.Sheaf.Irregularity.KoszulLength
import Gln.GaussianModel.Ramanujan.LengthCategory.Homology

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Test
open CategoryTheory Limits RamanujanBound Grand Submodule FormsAsCovers.Sheaf

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} (𝔸 : Axes 𝒜 r) (g : G)
  {C C' : Type*} [Category C] [Abelian C] [Category C'] [Abelian C'] {M N : GrMod 𝒜 C} {a : ℤ}

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev deg (a : ℤ) : G := a • 𝔸.h + g

theorem deg_succ (a : ℤ) : deg 𝔸 g a + 𝔸.h = deg 𝔸 g (a + 1) := by simp only [deg]; module

def kosMap (M : GrMod 𝒜 C) (a b : G) : (⨁ fun _ : KoszulIndex r => M.obj a) ⟶ ⨁ fun _ : KoszulIndex r => M.obj b :=
  biproduct.lift fun T => ∑ i ∈ T, Koszul.sign i T • biproduct.π _ (T.erase i) ≫ M.act a b (𝔸.x i)

@[reassoc] theorem kosMap_π (M : GrMod 𝒜 C) (a b T) :
    kosMap 𝔸 M a b ≫ biproduct.π _ T = ∑ i ∈ T, Koszul.sign i T • biproduct.π _ (T.erase i) ≫ M.act a b (𝔸.x i) := biproduct.lift_π ..

theorem kosMap_comp (M : GrMod 𝒜 C) {a b : G} (e : a + 𝔸.h = b) (c) : kosMap 𝔸 M a b ≫ kosMap 𝔸 M b c = 0 := biproduct.hom_ext _ _ fun T => by
  have mem (i) : 𝔸.x i ∈ 𝒜 (b - a) := by rw [← e, add_sub_cancel_left]; exact (𝔸.form i).mem
  simp only [Category.assoc, kosMap_π, Preadditive.comp_sum, Preadditive.comp_zsmul, kosMap_π_assoc, Preadditive.sum_comp, Preadditive.zsmul_comp,
    Finset.smul_sum, smul_smul, M.act_comp (mem _), Finset.sum_sigma', zero_comp]
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) (fun ⟨i, j⟩ m => ?_) (by simp +contextual [Sigma.forall]) (by simp +contextual [eq_comm]) (by simp)
  simp only [Finset.mem_sigma, Finset.mem_erase] at m ⊢
  rw [Finset.erase_right_comm, show 𝔸.x i * 𝔸.x j = 𝔸.x j * 𝔸.x i from Subring.mem_center_iff.1 (𝔸.form j).cen.2 _, ← add_smul]
  refine smul_eq_zero_of_left ?_ _
  rw [Koszul.sign, Koszul.sign, Koszul.sign, Koszul.sign, ← Finset.mul_prod_erase _ _ m.2.2, ← Finset.mul_prod_erase T _ m.1]
  obtain l | l := m.2.1.lt_or_gt <;> simp only [l, l.not_gt, ite_true, ite_false] <;> ring

@[reducible] def koszul (M : GrMod 𝒜 C) (a : ℤ) : ShortComplex C := .mk _ _ (kosMap_comp 𝔸 M (deg_succ 𝔸 g a) (deg 𝔸 g (a + 1 + 1)))

variable {𝔸 g}

def koszulIso (f : M ⟶ N) (h : ∀ n ∈ Set.Icc a (a + 2), IsIso (f.app (deg 𝔸 g n))) : koszul 𝔸 g M a ≅ koszul 𝔸 g N a :=
  let e (n) (m : a ≤ n ∧ n ≤ a + 2) := biproduct.mapIso fun _ : KoszulIndex r => @asIso _ _ _ _ _ (h n m)
  ShortComplex.isoMk (e _ (by omega)) (e _ (by omega)) (e _ (by omega))
    (biproduct.hom_ext _ _ fun T => by simp [e, kosMap_π, kosMap_π_assoc, Preadditive.comp_sum, Preadditive.sum_comp, f.comm])
    (biproduct.hom_ext _ _ fun T => by simp [e, kosMap_π, kosMap_π_assoc, Preadditive.comp_sum, Preadditive.sum_comp, f.comm])

theorem kosMap_map (T : C ⥤ C') [T.Additive] (M : GrMod 𝒜 C) (a b) :
    (T.mapBiproduct fun _ : KoszulIndex r => M.obj a).hom ≫ kosMap 𝔸 (M.map T) a b = T.map (kosMap 𝔸 M a b) ≫ (T.mapBiproduct fun _ : KoszulIndex r => M.obj b).hom := by
  have k (a I) : (T.mapBiproduct fun _ : KoszulIndex r => M.obj a).hom ≫ biproduct.π (fun _ : KoszulIndex r => (M.map T).obj a) I = T.map (biproduct.π _ I) := by
    rw [Functor.mapBiproduct_hom]; exact biproduct.lift_π ..
  refine biproduct.hom_ext _ _ fun I => ?_
  rw [Category.assoc, Category.assoc, k, ← T.map_comp, kosMap_π, kosMap_π, T.map_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Preadditive.comp_zsmul, ← Category.assoc, k, T.map_zsmul, T.map_comp]; rfl

def koszulMap (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] (M : GrMod 𝒜 C) :
    (koszul 𝔸 g (M.map T) a).homology ≅ T.obj (koszul 𝔸 g M a).homology :=
  (ShortComplex.homologyMapIso (ShortComplex.isoMk (S₁ := (koszul 𝔸 g M a).map T) (S₂ := koszul 𝔸 g (M.map T) a) _ _ _ (kosMap_map ..) (kosMap_map ..))).symm ≪≫
    ShortComplex.mapHomologyIso ..

section
variable {R : Type} [Ring R] (M : GrMod 𝒜 (ModuleCat.{0} R))

variable (𝔸) in
theorem exists_coordinates : ∃ s : ∀ a, ↥(⨁ fun _ : KoszulIndex r => M.obj a) ≃ₗ[R] KoszulIndex r → M.obj a, ∀ a b v, kos 𝔸 M a b (s a v) = s b (kosMap 𝔸 M a b v) := by
  let s (a) := (ModuleCat.biproductIsoPi fun _ : KoszulIndex r => M.obj a).toLinearEquiv
  have val (a v T) : s a v T = biproduct.π (fun _ : KoszulIndex r => M.obj a) T v := by
    rw [← Iso.hom_inv_id_assoc (ModuleCat.biproductIsoPi _) (biproduct.π _ T), ModuleCat.biproductIsoPi_inv_comp_π]; rfl
  refine ⟨s, fun a b v => funext fun T => ?_⟩
  rw [val, ← ModuleCat.comp_apply, kosMap_π, kos_apply]; simp only [val]; simp

theorem kos_kos (a : ℤ) (c v) : kos 𝔸 M (deg 𝔸 g (a + 1)) c (kos 𝔸 M (deg 𝔸 g a) _ v) = 0 := by
  obtain ⟨s, comm⟩ := exists_coordinates 𝔸 M
  obtain ⟨v, rfl⟩ := (s _).surjective v
  rw [comm, comm, ← ModuleCat.comp_apply, kosMap_comp 𝔸 M (deg_succ 𝔸 g a)]; exact map_zero (s c)

theorem elength_koszul_homology_eq_defect [BigLength R] : elen (koszul 𝔸 g M a).homology = defect 𝔸 M (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) := by
  obtain ⟨s, comm⟩ := exists_coordinates 𝔸 M
  let K := koszul 𝔸 g M a
  have k := (ShortComplex.exact_of_f_is_kernel (.mk _ _ K.iCycles_g) K.cyclesIsKernel).moduleCat_range_eq_ker
  have l := (ShortComplex.exact_of_g_is_cokernel (.mk _ _ K.f_pOpcycles) K.opcyclesIsCokernel).moduleCat_range_eq_ker
  dsimp only at k l
  rw [← imageLength_of_epi K.homologyπ, ← imageLength_comp_mono _ K.homologyι, K.homology_π_ι, erank, ModuleCat.hom_comp, LinearMap.range_comp, ParametrisedFamilies.moduleLength_map, ← l, k,
    ← ker_mkQ K.f.hom.range, ← ParametrisedFamilies.moduleLength_map]
  refine (congrArg₂ (ParametrisedFamilies.gauge R).of ?_ ?_).symm.trans ((ParametrisedFamilies.gauge R).comap_eq (f := (s _).toLinearMap) (s _).surjective _ _)
  · ext v; change kos 𝔸 M _ _ (s _ v) = 0 ↔ _; rw [comm]; exact (s _).map_eq_zero_iff
  · ext v; exact (s _).surjective.exists.trans (exists_congr fun _ => by rw [comm]; exact (s _).injective.eq_iff)

end

variable [SemiLength C] [SemiLength C']

variable (𝔸 g) in
def koszulHomologyLength (M : GrMod 𝒜 C) (a : ℤ) : ℝ := len (koszul 𝔸 g M a).homology

theorem koszulHomologyLength_nonneg : 0 ≤ koszulHomologyLength 𝔸 g M a := len_nonneg _

theorem koszulHomologyLength_congr (f : M ⟶ N) (h : ∀ n ∈ Set.Icc a (a + 2), IsIso (f.app (deg 𝔸 g n))) : koszulHomologyLength 𝔸 g M a = koszulHomologyLength 𝔸 g N a :=
  len_congr (ShortComplex.homologyMapIso (koszulIso f h))

theorem koszulHomologyLength_map (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {c} [Scales T c] (M : GrMod 𝒜 C) :
    koszulHomologyLength 𝔸 g (M.map T) a = c * koszulHomologyLength 𝔸 g M a := (len_congr (koszulMap T M)).trans (len_obj T _)

theorem defect_map {R : Type} [Ring R] [BigLength R] {U : C ⥤ ModuleCat.{0} R} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (h : ∀ X, elen (U.obj X) = .ofReal (len X)) (M : GrMod 𝒜 C) :
    defect 𝔸 (M.map U) (deg 𝔸 g a) (deg 𝔸 g (a + 1)) (deg 𝔸 g (a + 1 + 1)) = .ofReal (koszulHomologyLength 𝔸 g M a) :=
  (elength_koszul_homology_eq_defect _).symm.trans ((objectLength_congr (koszulMap U M)).trans (h _))

end FormsAsCovers.GenericFibreTheory.Test
