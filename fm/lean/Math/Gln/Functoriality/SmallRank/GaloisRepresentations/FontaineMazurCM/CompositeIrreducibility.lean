import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.DualImage
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingSteps
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.U
namespace GenericPrimeChange

theorem disj_mono {k N M M' : Fld} (hM : M ≤ M') (h : LinearlyDisjointFromGalois k N M') : LinearlyDisjointFromGalois k N M := fun g hg => by
  obtain ⟨a, ha, hb⟩ := h g hg
  exact ⟨a, ha, (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).1 hb z (hM hz)⟩

theorem closure_ex (M : Fld) [FiniteDimensional ℚ M] : ∃ X : Fld, FiniteDimensional ℚ X ∧ GalOver ⊥ X ∧ M ≤ X := by
  let C : Fld := IntermediateField.normalClosure ℚ M Qb
  have le : M ≤ C := fun z hz => AlgHom.fieldRange_le_normalClosure M.val ⟨⟨z, hz⟩, rfl⟩
  have nq : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have nn : Normal ℚ (IntermediateField.normalClosure ℚ M Qb) := normalClosure.normal ℚ M Qb
  have fN : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ M Qb) := inferInstance
  refine ⟨C, fN, ⟨bot_le, fun g _ h hh => ?_⟩, le⟩
  have key : ∀ (s : G) (z : Qb), z ∈ C → s z ∈ C := fun s z hz =>
    IntermediateField.normal_iff_forall_map_le.1 nn (s : Qb →ₐ[ℚ] Qb) ⟨z, hz, rfl⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (key g⁻¹ z hz)
  simp only [AlgEquiv.mul_apply]
  rw [h2]
  simp

theorem hypotheses_false_of_genericPrime {b : Prop} {l : ℕ} [Fact l.Prime] {k : Fld} {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {q q' : ℕ}
    (h : HypQ b k ι R q) (g : L.IsDecomposedGenericPrime k (red R) q') : HypQ False k ι R q' :=
  ⟨h.rep, h.unr, h.det, h.box, h.img, g, False.elim⟩

theorem hypotheses_change_genericPrime {b : Prop} {l : ℕ} [Fact l.Prime] {k : Fld} {ι : Ql l ≃+* ℂ} {R : Rep 2 (Ol l)} {q q' : ℕ}
    (h : HypQ b k ι R q) (g : L.IsDecomposedGenericPrime k (red R) q') : HypQ b k ι R q' :=
  ⟨h.rep, h.unr, h.det, h.box, h.img, g, h.pure⟩

theorem irr_two (kp : TotallyRealModularity.UnramifiedExtensionKeepsSLTwo) (hI : ImIrr) {l : ℕ} [Fact l.Prime] {k K₁ K₂ : Fld} [NumberField K₁] [NumberField K₂]
    {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (h5 : 5 < l) (t : Two l k K₁ K₂) (rep : IsRep (Gal k) R)
    (det : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1) (res : TotallyRealModularity.IsBigResidualCyclotomicDet k r) (dual : TotallyRealModularity.DualRed (Gal k) R r) :
    Irr (Gal (K₁ ⊔ K₂)) (red R) := by
  have g : GalOver k (K₁ ⊔ K₂) := ⟨t.g₁.1.trans le_sup_left, fun x hx h hh => mem_Gal_sup.2
    ⟨t.g₁.2 x hx h (mem_Gal_sup.1 hh).1, t.g₂.2 x hx h (mem_Gal_sup.1 hh).2⟩⟩
  have le : Gal (K₁ ⊔ K₂) ≤ Gal k := Gal_anti g.1
  have r2 := (kp l k (K₁ ⊔ K₂) r h5.le (IntermediateField.finiteDimensional_sup K₁ K₂) g
    (AutomorphyLiftingStatement.unram_sup t.ur.1 t.ur.2) res).1
  obtain ⟨i, X, hX⟩ := dual
  have im := ModularityOverCMFields.ModelFieldAutomorphy.imG l (K₁ ⊔ K₂) r R r2 ⟨i, X, fun a ha => hX a (le ha)⟩
  exact TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left (hI l _ (red R) h5 (fun a ha b hb => rep.1.red a (le ha) b (le hb))
    (fun a ha => ModularityOverCMFields.LiftingChainCMField.det_one ha.2 (det a (le ha.1))) (Or.inl im))

end GenericPrimeChange
end ModularityOverCMFields.U
