import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismAction

noncomputable section

namespace PadicSections
namespace G
namespace PicZeroMapGaloisAction

open B UltralimitFunctionField

variable {k1 KK F1 F : Type} [Field k1] [Field KK] [Field F1] [Field F]
  [Algebra k1 KK] [Algebra k1 F1] [Algebra KK F] [Algebra F1 F] [Algebra k1 F]
  [IsScalarTower k1 KK F] [IsScalarTower k1 F1 F]

def mapDegreeZeroDivisor {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F'] [Algebra K' F']
    (hdeg1 : ∀ V : HPlace K F, V.deg = 1) (hdeg : ∀ V : HPlace K' F', V.deg = 1)
    (e : HPlace K F → HPlace K' F') : DegreeZeroDivisors K F →+ DegreeZeroDivisors K' F' :=
  ((Finsupp.mapDomain.addMonoidHom e).comp (DegreeZeroDivisors K F).subtype).codRestrict (DegreeZeroDivisors K' F') fun D =>
    AddMonoidHom.mem_ker.2 (by
      show HDiv.deg (Finsupp.mapDomain e (D : HDiv K F)) = 0
      rw [PrincipalUnderConstantExtension.deg_map hdeg1 hdeg]
      exact AddMonoidHom.mem_ker.1 D.2)

theorem coe_mapDegreeZeroDivisor {K F K' F' : Type} [Field K] [Field F] [Algebra K F] [Field K'] [Field F']
    [Algebra K' F'] (hdeg1 : ∀ V : HPlace K F, V.deg = 1) (hdeg : ∀ V : HPlace K' F', V.deg = 1)
    (e : HPlace K F → HPlace K' F') (D : DegreeZeroDivisors K F) :
    ((mapDegreeZeroDivisor hdeg1 hdeg e D : DegreeZeroDivisors K' F') : HDiv K' F') = Finsupp.mapDomain e (D : HDiv K F) := rfl

def act (hdeg : ∀ V : HPlace KK F, V.deg = 1) (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) :
    PicardZero KK F →+ PicardZero KK F :=
  QuotientAddGroup.map _ _ (mapDegreeZeroDivisor hdeg hdeg (galoisActPlace σ hσ)) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, coe_mapDegreeZeroDivisor]
    exact PicardDescentAutomorphisms.mapDomain_galoisActPlace_mem_prin σ hσ (AddSubgroup.mem_addSubgroupOf.1 hD)

theorem act_mk (hdeg : ∀ V : HPlace KK F, V.deg = 1) (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F)
    (D : DegreeZeroDivisors KK F) :
    act hdeg σ hσ (QuotientAddGroup.mk D) = QuotientAddGroup.mk (mapDegreeZeroDivisor hdeg hdeg (galoisActPlace σ hσ) D) :=
  rfl

def phi (hM : IsModel k1 KK F1 F) (g : ℤ) (hg : IsGenus k1 F1 g)
    (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x))
    (hdeg1 : ∀ V : HPlace k1 F1, V.deg = 1) (hdeg : ∀ V : HPlace KK F, V.deg = 1) :
    PicardZero k1 F1 →+ PicardZero KK F :=
  QuotientAddGroup.map _ _ (mapDegreeZeroDivisor hdeg1 hdeg e) fun D hD => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf, coe_mapDegreeZeroDivisor]
    exact (PrincipalUnderConstantExtension.mapDomain_mem_prin_iff hM g hg e he D (AddMonoidHom.mem_ker.1 D.2)).2
      (AddSubgroup.mem_addSubgroupOf.1 hD)

theorem phi_mk (hM : IsModel k1 KK F1 F) (g : ℤ) (hg : IsGenus k1 F1 g)
    (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x))
    (hdeg1 : ∀ V : HPlace k1 F1, V.deg = 1) (hdeg : ∀ V : HPlace KK F, V.deg = 1) (D : DegreeZeroDivisors k1 F1) :
    phi hM g hg e he hdeg1 hdeg (QuotientAddGroup.mk D) = QuotientAddGroup.mk (mapDegreeZeroDivisor hdeg1 hdeg e D) :=
  rfl

theorem phi_inj (hM : IsModel k1 KK F1 F) (g : ℤ) (hg : IsGenus k1 F1 g)
    (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x))
    (hdeg1 : ∀ V : HPlace k1 F1, V.deg = 1) (hdeg : ∀ V : HPlace KK F, V.deg = 1) :
    Function.Injective (phi hM g hg e he hdeg1 hdeg) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [phi_mk, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, coe_mapDegreeZeroDivisor] at hx
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact (PrincipalUnderConstantExtension.mapDomain_mem_prin_iff hM g hg e he D (AddMonoidHom.mem_ker.1 D.2)).1 hx

theorem act_phi (hM : IsModel k1 KK F1 F) (g : ℤ) (hg : IsGenus k1 F1 g)
    (e : HPlace k1 F1 → HPlace KK F) (he : ∀ x, Over x (e x))
    (hdeg1 : ∀ V : HPlace k1 F1, V.deg = 1) (hdeg : ∀ V : HPlace KK F, V.deg = 1)
    (σ : F ≃ₐ[F1] F) (hσ : σ ∈ GG KK F1 F) (x : PicardZero k1 F1) :
    act hdeg σ hσ (phi hM g hg e he hdeg1 hdeg x) = phi hM g hg e he hdeg1 hdeg x := by
  have hC1 := place_extension_of_linearDisjoint (linearIndependent_algebraMap_model hM) hM
  have hfix : galoisActPlace σ hσ ∘ e = e := funext fun x =>
    (hC1.1 x).unique (PicardDescentAutomorphisms.over_act σ hσ (he x)) (he x)
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [phi_mk, act_mk]
    congr 1
    apply Subtype.ext
    rw [coe_mapDegreeZeroDivisor, coe_mapDegreeZeroDivisor, ← Finsupp.mapDomain_comp, hfix]

end PicZeroMapGaloisAction
end G
end PadicSections
