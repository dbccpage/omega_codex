import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Lift
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem pt_agree_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hB : GensAtEveryPrime T V B U) {L : Type} [Field L] (f f' : T.KK →+* L)
    (hq : ∀ s : Qb p, f (algebraMap (Qb p) T.KK s) = f' (algebraMap (Qb p) T.KK s))
    (hb : ∀ b ∈ B, f b = f' b) : ∀ a ∈ T.M V, f a = f' a := by
  intro a ha
  let E : IntermediateField (Qb p) T.KK := (f.eqLocusField f').toIntermediateField hq
  have hle : IntermediateField.adjoin (Qb p) (B : Set T.KK) ≤ E :=
    IntermediateField.adjoin_le_iff.mpr fun b hb' => hb b hb'
  exact hle (hB.2.2.1 a ha)

theorem pt_lift_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (T : Pre0AtEveryPrime A) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)} (hB : GensAtEveryPrime T V B U) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T G io) (σ : RingAut G.CC) (u : padicInertiaSubgroup p) (hu : u ∈ U)
    (hσ : ∀ a, σ (G.io a) = G.io ((u : padicAbsGaloisGroup p) • a)) (hσB : ∀ b ∈ B, σ (io b) = io b) :
    ∃ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ V ∧ (((e : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p) ∧
      ∀ a, σ (io a) = io (T.act e a) := by
  classical
  obtain ⟨hfd, hgal, hγ, -⟩ := hg X A T V hV
  obtain ⟨e0, he0V, he0u, he0B⟩ := hB.2.2.2 u hu
  have hinv : ∀ b ∈ B, T.act e0⁻¹ b = b := fun b hb => by
    conv_lhs => rw [← he0B b hb]
    rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  let ψ : T.KK →+* G.CC := (σ.toRingHom.comp (io.comp (T.act e0⁻¹ : T.KK ≃+* T.KK).toRingHom))
  have hψq : ∀ s : Qb p, ψ (algebraMap (Qb p) T.KK s) = io (algebraMap (Qb p) T.KK s) := fun s => by
    show σ (io (T.act e0⁻¹ (algebraMap (Qb p) T.KK s))) = _
    rw [T.semi, hio, hσ, hio]
    congr 1
    refine (padicAbsGalois_smul_coe _ _).trans ?_
    have : (((e0⁻¹ : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right : padicAbsGaloisGroup p) = (u : padicAbsGaloisGroup p)⁻¹ := by rw [← he0u]; simp
    rw [this]
    exact congrArg (algebraMap (Qb p) ℂ_[p]) ((u : padicAbsGaloisGroup p).apply_symm_apply s)
  have hψB : ∀ b ∈ B, ψ b = io b := fun b hb => by
    show σ (io (T.act e0⁻¹ b)) = _
    rw [hinv b hb, hσB b hb]
  have hMV := pt_agree_atEveryPrime T hB ψ io hψq hψB
  let _ : Algebra T.KK G.CC := io.toAlgebra
  have : Normal (T.M V) T.KK := IsGalois.to_normal
  let ι : T.KK →ₐ[T.M V] G.CC := { ψ with commutes' := fun r => hMV r r.2 }
  let γ0 : T.KK →ₐ[T.M V] T.KK := ι.restrictNormal T.KK
  have hγ0 : ∀ a, io (γ0 a) = ψ a := fun a => ι.restrictNormal_commutes T.KK a
  let γ : T.KK ≃ₐ[T.M V] T.KK := AlgEquiv.ofBijective γ0 (γ0.normal_bijective (T.M V) T.KK T.KK)
  obtain ⟨d, ⟨hdD, hdV⟩, hd⟩ := (hγ γ).exists
  let e : T.E := ⟨SemidirectProduct.inl d, hdD⟩ * e0
  refine ⟨e, ?_, ?_, fun a => ?_⟩
  · show (SemidirectProduct.inl d * (e0 : ArithSemidirectProduct₂AtEveryPrime A)).left ∈ V
    simpa using V.mul_mem hdV he0V
  · show (((SemidirectProduct.inl d * (e0 : ArithSemidirectProduct₂AtEveryPrime A)).right : A.G1) : padicAbsGaloisGroup p) = _
    simpa using he0u
  · have h1 : σ (io a) = ψ (T.act e0 a) := by
      show σ (io a) = σ (io (T.act e0⁻¹ (T.act e0 a)))
      rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [h1, ← hγ0, show γ0 (T.act e0 a) = γ (T.act e0 a) from rfl, hd, geometricAction_eq_act_inl_atEveryPrime T hdD]
    show io (T.act ⟨SemidirectProduct.inl d, hdD⟩ (T.act e0 a)) = io (T.act (⟨SemidirectProduct.inl d, hdD⟩ * e0) a)
    rw [map_mul]
    rfl

theorem pt_lift_uniq_atEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (σ : RingAut G.CC)
    (e e' : T.E) (h : ∀ a, σ (io a) = io (T.act e a)) (h' : ∀ a, σ (io a) = io (T.act e' a)) : e = e' :=
  T.faith (RingEquiv.ext fun a => io.injective ((h a).symm.trans (h' a)))

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
