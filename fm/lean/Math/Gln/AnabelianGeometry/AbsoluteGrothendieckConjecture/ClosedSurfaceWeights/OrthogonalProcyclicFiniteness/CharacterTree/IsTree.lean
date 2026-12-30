import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.Construction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.StoneWeierstrass

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem characterTree_stoneWeierstrass_holds : locallyConstantStoneWeierstrass p := by
  intro X _ _ S h1 hadd hmul hsmul hsep f
  exact stoneWeierstrass_locallyConstant_zmod ⟨h1, hadd, hmul, hsmul⟩ hsep f

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ)

theorem tr_chi_add (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (a b : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (a + b) = edgeCharacter p hd hμ y e a + edgeCharacter p hd hμ y e b := by
  unfold edgeCharacter
  rw [oA_add]
  simp only [LocallyConstant.add_apply, Prod.snd_add]
  ring

theorem tr_chi_smul (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (s : ZMod p) (a : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (s • a) = s * edgeCharacter p hd hμ y e a := by
  unfold edgeCharacter
  rw [oA_smul]
  simp only [LocallyConstant.smul_apply, Prod.smul_snd, smul_eq_mul]
  ring

theorem tr_chi_one (y : Fin k → ZMod p) (e : procyclicCosetSpace c) :
    edgeCharacter p hd hμ y e (1, 0) = 1 := by
  unfold edgeCharacter
  rw [oA_one]
  simp

def vertexEval (y y' : Fin k → ZMod p) (a : affineFunctionSpace p c) : locallyConstantModP p (characterVertex p hd hμ y y') where
  toFun v := v.1 a
  isLocallyConstant :=
    (IsLocallyConstant.iff_continuous _).2 ((continuous_apply a).comp continuous_subtype_val)

theorem tr_ev_apply (y y' : Fin k → ZMod p) (a : affineFunctionSpace p c) (v : characterVertex p hd hμ y y') :
    vertexEval p hd hμ y y' a v = v.1 a := rfl

end

theorem charactersFormTree_holds : charactersFormTree p := by
  intro F _ _ _ _ _ _ g a0 b0 k c H d μ mul ν κ y y' hd hμ hs hq hr
  set VT := characterVertex p hd.1 hμ y y'
  have hv : ∀ v : VT, (∀ a b, v.1 (a + b) = v.1 a + v.1 b) ∧
      (∀ (s : ZMod p) a, v.1 (s • a) = s * v.1 a) ∧ v.1 (1, 0) = 1 ∧
      ∀ a b, v.1 (mul a b) = v.1 a * v.1 b := by
    rintro ⟨v, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact ⟨tr_chi_add p hd.1 hμ y e, tr_chi_smul p hd.1 hμ y e, tr_chi_one p hd.1 hμ y e,
        treeCharacter_mul p hd.1 hμ hs hq y (fun i => (hr i).2.1) e⟩
    · exact ⟨tr_chi_add p hd.1 hμ y' e, tr_chi_smul p hd.1 hμ y' e,
        tr_chi_one p hd.1 hμ y' e, treeCharacter_mul p hd.1 hμ hs hq y' (fun i => (hr i).2.2) e⟩
  let S : Set (locallyConstantModP p VT) := {f | ∃ a, ∀ v, f v = v.1 a}
  have hS : isFunctionSubalgebra p S := by
    refine ⟨⟨(1, 0), fun v => ?_⟩, ?_, ?_, ?_⟩
    · rw [(hv v).2.2.1]; rfl
    · rintro f h ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨a + b, fun v => by
        rw [(hv v).1, LocallyConstant.add_apply, ha, hb]⟩
    · rintro f h ⟨a, ha⟩ ⟨b, hb⟩
      exact ⟨mul a b, fun v => by
        rw [(hv v).2.2.2, LocallyConstant.mul_apply, ha, hb]⟩
    · rintro s f ⟨a, ha⟩
      exact ⟨s • a, fun v => by
        rw [(hv v).2.1, LocallyConstant.smul_apply, ha, smul_eq_mul]⟩
  have hsep : ∀ v w : VT, v ≠ w → ∃ f ∈ S, f v ≠ f w := by
    intro v w hvw
    have h1 : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
    exact ⟨vertexEval p hd.1 hμ y y' a, ⟨a, fun _ => rfl⟩, ha⟩
  have hall : ∀ f, f ∈ S := stoneWeierstrass_locallyConstant_zmod hS hsep
  have hne : ∀ e : procyclicCosetSpace c, y' e.1 - y e.1 ≠ 0 := fun e => sub_ne_zero.2 (hr e.1).1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Continuous.subtype_mk (continuous_treeCharacter p hd.1 hμ y) _
  · exact Continuous.subtype_mk (continuous_treeCharacter p hd.1 hμ y') _
  · intro x e
    apply Subtype.ext
    funext a
    exact (congrFun (treeCharacter_actA_inv p hd.1 hμ y x e) a).symm
  · intro x e
    apply Subtype.ext
    funext a
    exact (congrFun (treeCharacter_actA_inv p hd.1 hμ y' x e) a).symm
  · rintro ⟨v, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩
    · exact Or.inl ⟨e, rfl⟩
    · exact Or.inr ⟨e, rfl⟩
  · intro f hf
    obtain ⟨a, ha⟩ := hall f
    have h2 : a.2 = 0 := by
      ext e
      have h3 := hf e
      rw [ha, ha] at h3
      change edgeCharacter p hd.1 hμ y' e a = edgeCharacter p hd.1 hμ y e a at h3
      unfold edgeCharacter at h3
      have h4 : (y' e.1 - y e.1) * a.2 e = 0 := by linear_combination h3
      simpa using (mul_eq_zero.1 h4).resolve_left (hne e)
    refine ⟨a.1, fun v => ?_⟩
    rw [ha]
    rcases v with ⟨v, ⟨e, rfl⟩ | ⟨e, rfl⟩⟩ <;>
    · show edgeCharacter p hd.1 hμ _ e a = a.1
      simp [edgeCharacter, edgeShiftedAffineValue, h2, edgeShiftedValue_zero]
  · intro h
    let w : locallyConstantModP p (procyclicCosetSpace c) := edgeOrbitConst p c (fun i => (y' i - y i)⁻¹)
    refine ⟨vertexEval p hd.1 hμ y y' ((0 : ZMod p), w * h), fun e => ?_⟩
    change edgeCharacter p hd.1 hμ y' e ((0 : ZMod p), w * h) - edgeCharacter p hd.1 hμ y e ((0 : ZMod p), w * h) = h e
    unfold edgeCharacter
    have hw : (w * h) e = (y' e.1 - y e.1)⁻¹ * h e := rfl
    simp only [hw]
    calc _ = (y' e.1 - y e.1) * ((y' e.1 - y e.1)⁻¹ * h e) := by ring
      _ = h e := by rw [← mul_assoc, mul_inv_cancel₀ (hne e), one_mul]

end
end AbsoluteGrothendieck.ProcyclicUniformWeights.CharacterTree
