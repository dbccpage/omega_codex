import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.RigidMeasureDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.Defs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CommRing O']
open scoped Classical
open Iwasawa.Integral (ind inv_ind exists_inv)

abbrev pre (V : OpenSubgroup (ClassGroupModTorsion S)) : OpenSubgroup S.LevelClassGroup := V.comap (ClassGroupModTorsion.mk S).toMonoidHom (ClassGroupModTorsion.mk S).2

theorem mk_surj : Function.Surjective (ClassGroupModTorsion.mk S) := QuotientGroup.mk'_surjective (tor S)

theorem tors_iff {U : OpenSubgroup S.LevelClassGroup} : (∀ g, IsOfFinOrder g → g ∈ U) ↔ ∃ V, pre V = U := by
  refine ⟨fun h => ⟨⟨U.toSubgroup.map (QuotientGroup.mk' (tor S)), QuotientGroup.isOpenMap_coe _ U.isOpen⟩, OpenSubgroup.toSubgroup_injective ?_⟩, ?_⟩
  · exact Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' (tor S)).trans_le (Subgroup.topologicalClosure_minimal _ h U.isClosed))
  · rintro ⟨V, rfl⟩ g h
    have : ClassGroupModTorsion.mk S g = 1 := (QuotientGroup.eq_one_iff g).2 (Subgroup.le_topologicalClosure _ h)
    exact show ClassGroupModTorsion.mk S g ∈ V from this ▸ one_mem V

theorem ind_apply {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (V : OpenSubgroup G) (a g) :
    ind V a g = if (g : G ⧸ V.toSubgroup) = a then 1 else 0 := by simp [ind]

theorem ind_coset (V : OpenSubgroup (ClassGroupModTorsion S)) (g a) : ind V (ClassGroupModTorsion.mk S g) (ClassGroupModTorsion.mk S a) = if a / g ∈ pre V then 1 else 0 := by
  rw [ind_apply]; exact if_congr (by rw [QuotientGroup.eq_iff_div_mem, ← map_div]; rfl) rfl rfl

theorem ext_mass {N : Type} [AddCommGroup N] {a b : LocallyConstant (ClassGroupModTorsion S) ℤ →+ N}
    (h : ∀ (U : OpenSubgroup S.LevelClassGroup) g (l : LocallyConstant (ClassGroupModTorsion S) ℤ), (∀ a, l (ClassGroupModTorsion.mk S a) = if a / g ∈ U then 1 else 0) → a l = b l) (l) : a l = b l := by
  obtain ⟨V, i⟩ := exists_inv l
  have := Fintype.ofFinite (ClassGroupModTorsion S ⧸ V.toSubgroup)
  have : l = ∑ g : ClassGroupModTorsion S ⧸ V.toSubgroup, l (Quotient.out g) • ind V g := LocallyConstant.ext fun g => by
    refine .trans ?_ (map_sum (LocallyConstant.evalAddMonoidHom (Y := ℤ) g) ..).symm
    simpa [-zsmul_eq_mul, ind_apply] using i _ _ (QuotientGroup.out_eq' _).symm
  have h : ∀ g, a (ind V g) = b (ind V g) := (QuotientGroup.mk_surjective.comp mk_surj).forall.2 fun g => h _ _ _ (ind_coset V g)
  rw [this]; simp only [map_sum, map_zsmul, h]

def coset (c : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup) : LocallyConstant (ClassGroupModTorsion S) ℤ := Classical.epsilon fun l => ∀ a, l (ClassGroupModTorsion.mk S a) = if a / c.2 ∈ c.1 then 1 else 0

theorem coset_eq {U : OpenSubgroup S.LevelClassGroup} {g} {l : LocallyConstant (ClassGroupModTorsion S) ℤ} (h : ∀ a, l (ClassGroupModTorsion.mk S a) = if a / g ∈ U then 1 else 0) : coset (U, g) = l :=
  LocallyConstant.ext <| mk_surj.forall.2 fun a =>
    (Classical.epsilon_spec (p := fun l : LocallyConstant (ClassGroupModTorsion S) ℤ => ∀ a, l (ClassGroupModTorsion.mk S a) = if a / g ∈ U then 1 else 0) ⟨l, h⟩ a).trans (h a).symm

theorem coset_spec {U : OpenSubgroup S.LevelClassGroup} (h : ∀ g, IsOfFinOrder g → g ∈ U) (g a) : coset (U, g) (ClassGroupModTorsion.mk S a) = if a / g ∈ U then 1 else 0 := by
  obtain ⟨V, rfl⟩ := tors_iff.1 h
  rw [coset_eq (ind_coset V g), ind_coset]

theorem hasMass_coset (μ : Iwasawa O (ClassGroupModTorsion S)) : HasMass μ fun c => integral μ (coset c) := fun _ _ _ h => congrArg _ (coset_eq h)

def preEq (V : OpenSubgroup (ClassGroupModTorsion S)) : S.LevelClassGroup ⧸ (pre V).toSubgroup ≃* ClassGroupModTorsion S ⧸ V.toSubgroup :=
  QuotientGroup.liftEquiv _ (φ := (QuotientGroup.mk' _).comp (ClassGroupModTorsion.mk S).toMonoidHom) (QuotientGroup.mk_surjective.comp mk_surj)
    (Subgroup.ext fun g => (QuotientGroup.eq_one_iff (N := V.toSubgroup) (ClassGroupModTorsion.mk S g)).symm)

theorem rigid_coeff {Z Y : Iwasawa O (ClassGroupModTorsion S)} {z y} (hz : HasMass Z z) (hy : HasMass Y y) {V : OpenSubgroup (ClassGroupModTorsion S)} {ω : LocallyConstant (ClassGroupModTorsion S) ℤ}
    {w : S.LevelClassGroup ⧸ (pre V).toSubgroup → ℤ} (e : ∀ a, ω (ClassGroupModTorsion.mk S a) = w a) (g) :
    ∑ᶠ h, (w h - w (g / h)) • y (pre V, (g / h).out) • z (pre V, h.out) = (proj V (wt ω Z * Y)).coeff (preEq V g) - (proj V (Z * wt ω Y)).coeff (preEq V g) := by
  have := Fintype.ofFinite (ClassGroupModTorsion S ⧸ V.toSubgroup)
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ (pre V).toSubgroup)
  have m {Z : Iwasawa O (ClassGroupModTorsion S)} {z} (hz : HasMass Z z) (h : S.LevelClassGroup ⧸ (pre V).toSubgroup) : z (pre V, h.out) = (proj V Z).coeff (preEq V h) := by
    rw [hz _ _ _ (ind_coset V _), integral_ind]; exact congrArg _ (congrArg (preEq V) h.out_eq')
  have k (Z : Iwasawa O (ClassGroupModTorsion S)) (h) : (proj V (wt ω Z)).coeff (preEq V h) = w h • (proj V Z).coeff (preEq V h) := by
    rw [← integral_ind, ← integral_ind, integral_wt, ← map_zsmul]
    refine congrArg _ (LocallyConstant.ext (mk_surj.forall.2 fun a => ?_))
    rw [LocallyConstant.mul_apply, LocallyConstant.smul_apply, ind_apply, e]
    split_ifs with c
    · rw [(preEq V).injective (a₁ := a) c]; rfl
    · simp
  rw [map_mul, map_mul, MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    ← Finset.sum_sub_distrib, finsum_eq_sum_of_fintype]
  refine Fintype.sum_bijective _ (preEq V).bijective _ _ fun h => ?_
  rw [inv_mul_eq_div, ← map_div, k, k, m hz, m hy]
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_sub]; ring

variable {D : Setting p} {S : D.K.Lev}

theorem isRigid_iff {Z Y : Iwasawa O (ClassGroupModTorsion S)} {z y} (hz : HasMass Z z) (hy : HasMass Y y) : IsRigid S z y ↔ IsRig Z Y := by
  refine ⟨fun H ω c => integral_bijective.1 (AddMonoidHom.ext fun φ => ?_), fun H U t => ?_⟩
  · obtain ⟨V, i, j⟩ : ∃ V, Integral.Inv V φ ∧ Integral.Inv V ω := ⟨_, (exists_inv φ).choose_spec.mono inf_le_left, (exists_inv ω).choose_spec.mono inf_le_right⟩
    obtain ⟨w, e⟩ : ∃ w : S.LevelClassGroup ⧸ (pre V).toSubgroup → ℤ, ∀ a, ω (ClassGroupModTorsion.mk S a) = w a :=
      ⟨fun h => ω (Quotient.out (preEq V h)), fun a => j _ _ (QuotientGroup.out_eq' (preEq V a)).symm⟩
    rw [integral_eq i, integral_eq i]
    congr 1; ext g
    obtain ⟨g, rfl⟩ := (preEq V).surjective g
    rw [← sub_eq_zero, ← rigid_coeff hz hy e]
    exact H _ (tors_iff.2 ⟨V, rfl⟩) w (fun a b h => by rw [← e, ← e]; exact c a b h) g
  · obtain ⟨V, rfl⟩ := tors_iff.1 t
    intro w c g
    obtain ⟨ω, e⟩ : ∃ ω : LocallyConstant (ClassGroupModTorsion S) ℤ, ∀ a, ω (ClassGroupModTorsion.mk S a) = w a :=
      ⟨⟨_, ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp (w ∘ (preEq V).symm)⟩, fun a => congrArg w ((preEq V).symm_apply_apply a)⟩
    rw [rigid_coeff hz hy e, H ω fun a b h => (e _).trans ((c a b h).trans (e _).symm), sub_self]

theorem _root_.ArtinAllFields.EF.Rat.LinkedModules.IsRigid.imp {N N' : Type} [AddCommGroup N] [Module O N] [AddCommGroup N'] [Module O' N'] {z : _ → N} {y : _ → O} {z' : _ → N'} {y' : _ → O'}
    (H : IsRigid S z y) (𝔊 : AddSubgroup (N × N')) (zero : ∀ b, (0, b) ∈ 𝔊 → b = 0)
    (mem : ∀ U : OpenSubgroup S.LevelClassGroup, (∀ g, IsOfFinOrder g → g ∈ U) → ∀ g h, (y (U, g) • z (U, h), y' (U, g) • z' (U, h)) ∈ 𝔊) : IsRigid S z' y' := fun U t w c g => by
  have := Fintype.ofFinite (S.LevelClassGroup ⧸ U.toSubgroup)
  apply zero
  rw [← H U t w c g, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, prod_mk_sum]
  exact sum_mem fun h _ => 𝔊.zsmul_mem (mem U t _ _) _

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
