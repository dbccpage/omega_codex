import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.LiftModOpenSubgroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.LiftFactorisation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.Lift

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem pt_fact_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (hGs : GeneratorsOpenStabiliserAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n)
    (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₃AtEveryPrime T G io) (S : gaussFieldSetting p G.CC) (Ar : GaussFieldAbelConverse.GaussFieldArithmeticForm S)
    (hAio : Ar.io = G.io) (res : isometricAutFixing Ar.H →* Ar.U) (hres : GaussFieldAbelConverse.IsRes Ar res)
    (h5 : ∀ V : Subgroup (padicInertiaSubgroup p), IsOpen (V : Set (padicInertiaSubgroup p)) → ∃ T1 : Finset G.CC,
      finsetAlgebraicOver Ar.H T1 ∧ ∀ σ : isometricAutFixing Ar.H, (∀ s ∈ T1, σ.1 s = s) → (res σ : padicInertiaSubgroup p) ∈ V)
    (hUle : Ar.U ≤ X.H0)
    (hMalg : ∀ V : Subgroup X.F, IsOpen (V : Set X.F) → ∀ b ∈ T.M V, isAlgebraicOverSubfield Ar.H (io b))
    (E : isometricAutFixing Ar.H → T.E)
    (hEu : ∀ σ, ((((E σ : T.E) : ArithSemidirectProduct₂AtEveryPrime A).right : A.G1) : padicAbsGaloisGroup p) =
      (((res σ : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
    (hEa : ∀ σ a, σ.1 (io a) = io (T.act (E σ) a)) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    factorsThroughFiniteQuotient Ar.H fun σ => (QuotientGroup.mk ((E σ : ArithSemidirectProduct₂AtEveryPrime A).left) : X.F ⧸ W) := by
  classical
  obtain ⟨W', hW'o, hW'⟩ := pt_unif_atEveryPrime A Ar.U Ar.U_open hUle W hW
  obtain ⟨B2, U2, -, hB2⟩ := hGs X A T W' ∅ hW'o (by simp)
  obtain ⟨T1, hT1a, hT1⟩ := h5 U2 hB2.1
  refine ⟨T1 ∪ B2.image io, fun s hs => ?_, fun σ τ hστ => ?_⟩
  · rcases Finset.mem_union.mp hs with hs | hs
    · exact hT1a s hs
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hs
      exact hMalg W' hW'o b (hB2.2.1 b hb)
  · let ε : isometricAutFixing Ar.H := σ⁻¹ * τ
    have hε : ∀ s ∈ T1 ∪ B2.image io, ε.1 s = s := by
      intro s hs
      change σ.1.symm (τ.1 s) = s
      rw [← hστ s hs]
      exact σ.1.symm_apply_apply s
    have hεU : (res ε : padicInertiaSubgroup p) ∈ U2 := hT1 ε fun s hs => hε s (Finset.mem_union_left _ hs)
    have hεres : ∀ a, ε.1 (G.io a) = G.io ((((res ε : Ar.U) : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • a) := by
      intro a
      have := hres ε a
      rw [hAio] at this
      exact this
    obtain ⟨e2, he2W, -, he2a⟩ := pt_lift_atEveryPrime hg T hW'o hB2 G io hio ε.1 (res ε) hεU hεres
      (fun b hb => hε _ (Finset.mem_union_right _ (Finset.mem_image_of_mem io hb)))
    have hEε : E ε = e2 := pt_lift_uniq_atEveryPrime T G io ε.1 _ _ (hEa ε) he2a
    have hEτ : E τ = E σ * E ε := by
      refine pt_lift_uniq_atEveryPrime T G io τ.1 _ _ (hEa τ) fun a => ?_
      have hτ : σ * ε = τ := mul_inv_cancel_left σ τ
      rw [← hτ]
      show σ.1 (ε.1 (io a)) = _
      rw [hEa ε, hEa σ, map_mul]
      rfl
    show (QuotientGroup.mk _ : X.F ⧸ W) = QuotientGroup.mk _
    rw [QuotientGroup.eq, hEτ]
    show ((E σ : ArithSemidirectProduct₂AtEveryPrime A).left)⁻¹ * ((E σ : ArithSemidirectProduct₂AtEveryPrime A) * (E ε : ArithSemidirectProduct₂AtEveryPrime A)).left ∈ W
    rw [SemidirectProduct.mul_left, inv_mul_cancel_left]
    let u : X.H0 := ⟨(res σ : padicInertiaSubgroup p), hUle (res σ).2⟩
    rw [A.res u _ (hEu σ), hEε]
    exact hW' u (res σ).2 _ he2W

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
