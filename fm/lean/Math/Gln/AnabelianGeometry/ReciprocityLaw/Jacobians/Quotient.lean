import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Action
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.ConstantExtension
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.TateBasis
import Gln.AnabelianGeometry.ReciprocityLaw.Motives.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory MonObj ProPGrothendieck.FW

theorem quotientOfJacobian_of (hJac : JacobianExists) (hFal : FaltingsHolds) (hObjectMapSurjective : OntoSimple)
    (hCurveProperty : CurveThroughOrigin) (hTor : TorsionOfJacobian) (hHom : HomIsCorrespondence) :
    Motives.QuotientOfJacobian := by
  classical
  intro K k _ _ _ τ A hA ℓ _ T
  let _ : Algebra K k := (τ.toRingHom.comp (algebraMap K _)).toAlgebra
  let τ' : AlgebraicClosure K ≃ₐ[K] k := { τ with commutes' _ := rfl }
  have : IsAlgClosed k := .of_ringEquiv _ _ τ
  have : IsAlgClosure K k := ⟨‹_›, τ'.isAlgebraic⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  obtain ⟨F₀, _, _, β, hF₀, ⟨V, hV⟩, hβ⟩ := hCurveProperty K A hA.1
  obtain ⟨F, _, _, _, _, _, _, _⟩ := ConstantExtension.exists_isPushout k V hV
  obtain ⟨J, α, a, hJ, hAlb⟩ := hJac K k F₀ F hF₀ ⟨V, hV⟩
  obtain ⟨π, c, hπ, rfl⟩ := hAlb A β
  obtain ⟨U⟩ := (hFal K ℓ).tate J
  obtain ⟨q, hq, hqρ⟩ := hObjectMapSurjective K ℓ J A U T π hπ
    (fun h => hβ ⟨c, by rw [h, MonObj.comp_one, _root_.one_mul]⟩) hA
  obtain ⟨S, hS⟩ := hF₀.1
  have hgen := ConstantExtension.adjoin_image_eq_top k F hS
  rw [← Finset.coe_image] at hgen
  have hF : Fn k F := ⟨⟨_, hgen⟩, (ConstantExtension.trdeg_eq K k F₀ F).trans hF₀.2⟩
  let C : Fam k :=
    { r := 1, F _ := F, J _ := S.image (algebraMap F₀ F), A := ∅, gen _ := ⟨hgen, hF.2⟩ }
  obtain ⟨b, hb⟩ := exists_isTateBasis hTor hF hJ U τ'
  let e : To k F ≃+ C.T := (AddEquiv.funUnique (Fin 1) (To k F)).symm
  refine ⟨J, U, q, C, e.toAddMonoidHom.comp b, hq, hqρ, rfl,
    ⟨fun v => e.map_eq_zero_iff.trans (hb.ker v), fun x n hx => ?_⟩, fun σ => ?_,
    fun f M hf hM => ?_⟩
  · obtain ⟨v, hv⟩ := hb.range (e.symm x) n (congrFun hx _)
    exact ⟨v, e.eq_symm_apply.1 hv⟩
  · obtain ⟨s, hs, hs₀⟩ := ConstantExtension.exists_algEquiv F₀ F (τ'.autCongr σ)
    have hov (i) : C.Ov i (τ.symm.trans (σ.toRingEquiv.trans τ)) s.toRingEquiv :=
      ⟨hs, Finset.forall_mem_image.2 fun z _ => hs₀ z⟩
    obtain ⟨u, hu⟩ := exists_galoisAction_torsion (X := C) (by simp [C]) fun i => ⟨_, hov i⟩
    refine ⟨u, hu, fun v => funext fun i => ?_⟩
    exact ((hb.gal σ s hs (TateBasis.mapPoint_eq_self _ s hs₀ α) v _).1
      (ph_symm_of_galoisAction hu (hov i) (e (b v)))).symm
  · obtain ⟨φ, hφ, hφf⟩ := hHom K k F F J J _ _ a a f hF hF hJ hJ
    refine ⟨1, e.toAddMonoidHom.comp (φ.comp e.symm.toAddMonoidHom), one_ne_zero,
      ⟨fun _ _ => φ, fun _ _ => hφ, fun x _ => (Fin.sum_univ_one fun i => φ (x i)).symm⟩,
      fun v => ?_⟩
    rw [Nat.cast_one, _root_.one_smul]
    exact congrArg e (hb.hom hb hφf hM v).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
