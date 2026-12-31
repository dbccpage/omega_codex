import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.PlaceLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Converse

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower AbsoluteGrothendieck.LocalLinesDensityOne.T1
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}
  {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {π : GaM M →* X.F} {ac : X.F →* RingAut (KernelFixedField₃ π)}
  {b : Fin X.n → Place (Qb p) M} {S : Finset (Place (Qb p) M)} {ε : ℕ → Qb p}
  (t : M) [Fact (Transcendental (Qb p) t)]

theorem exists_compatibleActions_of_section (hP : Plc_Cut p) {s : A.G1 →* RingAut (AlgebraicClosure M)} (hπ : CurveSurfaceGroup.Grp p S π) (hε : CurveSurfaceGroup.Eps p ε)
    (hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x) (hs : CurveSurfaceGroup.Sec p M s) (hj : CurveSurfaceGroup.IsConjugationAction₂ p s π A.ρ1) (ha : Acts π ac) :
    ∃ r : A.G1 →* RingAut (CoverFieldWithCoordinate π t), compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction ac t) r := by
  obtain ⟨k1, k2, k3, -⟩ := (hP M X.F X.n X.x b S π ε hπ hε hC).2 ac ha
  have hi : ∀ (σ : A.G1) (z : AlgebraicClosure M), s σ (s σ⁻¹ z) = z := fun σ z => by
    rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hcj : ∀ (σ : A.G1) (γ : ClassGroupPTorsion.GaM M), ∃ γ' : ClassGroupPTorsion.GaM M, ∀ z, γ' (s σ z) = s σ (γ z) := fun σ γ =>
    CurveSurfaceGroup.as_conj (M := M) (s σ) (fun z => by
      obtain ⟨z', hz'⟩ := hs.2.1 σ⁻¹ z
      exact ⟨z', by rw [← hz', hi]⟩) γ
  obtain ⟨r, hr⟩ := CurveSurfaceGroup.as_restr (M := KernelFixedField₃ π) s fun σ z => ⟨⟨s σ z, by
    rw [IntermediateField.mem_fixedField_iff]
    intro γ' hγ'
    obtain ⟨γ, h1⟩ := hcj σ⁻¹ γ'
    have h2 : π γ = 1 := by rw [hj _ _ _ h1, (MonoidHom.mem_ker.1 hγ' : π γ' = 1), map_one]
    have h3 := (IntermediateField.mem_fixedField_iff _ _).1 z.2 γ h2
    have h4 := hi σ⁻¹ z
    rw [inv_inv] at h4
    have h5 := h1 (s σ z)
    rw [h4, h3] at h5
    rw [← hi σ (γ' _), ← h5]⟩, rfl⟩
  have hr' : ∀ (σ : A.G1) (z : KernelFixedField₃ π), ((r σ z : KernelFixedField₃ π) : AlgebraicClosure M) = s σ z := fun σ z => (hr σ z).symm
  have hq : ∀ c : Qb p, ((algebraMap (Qb p) (KernelFixedField₃ π) c : KernelFixedField₃ π) : AlgebraicClosure M) =
      algebraMap M (AlgebraicClosure M) (algebraMap (Qb p) M c) :=
    fun c => IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c
  have e1 : ∀ (σ : A.G1) (d : X.F), ac (A.ρ1 σ d) * r σ = r σ * ac d := fun σ d =>
    RingEquiv.ext fun z => Subtype.ext (by
      obtain ⟨γ, rfl⟩ := hπ.2.1 d
      obtain ⟨γ', h1⟩ := hcj σ γ
      rw [RingAut.mul_apply, RingAut.mul_apply, ← hj σ γ γ' h1, ha, hr', hr', ha, h1])
  have e2 : ∀ (σ : A.G1) (c : Qb p),
      r σ (algebraMap (Qb p) (KernelFixedField₃ π) c) = algebraMap (Qb p) (KernelFixedField₃ π) ((σ : padicAbsGaloisGroup p) c) := fun σ c =>
    Subtype.ext (by rw [hr', hq, hq, hs.1])
  refine ⟨r, e1, k1, k2, k3, e2, fun z => ?_⟩
  obtain ⟨U, h1, h2⟩ := hs.2.2 (show KernelFixedField₃ π from z)
  exact ⟨U, h1, fun σ hσ => Subtype.ext ((hr' σ z).trans (h2 σ hσ))⟩

theorem cuspPlaceStabilizers_of_acts (hP : Plc_Cut p) (hπ : CurveSurfaceGroup.Grp p S π) (hε : CurveSurfaceGroup.Eps p ε) (hC : CurveSurfaceGroup.IsCuspGeneratorFamily p ε S π b X.x)
    (ha : Acts π ac) : cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π t) (coordinateFieldAction ac t) (bt t b) := by
  obtain ⟨-, -, -, k4, k5, k6⟩ := (hP M X.F X.n X.x b S π ε hπ hε hC).2 ac ha
  refine ⟨fun c => k4 (b c), k5, fun O => ?_, fun O c hc => ?_⟩
  · obtain ⟨V, e1, e2, -⟩ := k6 O
    by_cases hV : V ∈ S
    · obtain ⟨c, rfl⟩ := (hC.2.1 V).1 hV
      exact Or.inr ⟨c, e1⟩
    · exact Or.inl (e2 hV)
  · obtain ⟨V, e1, -, e2⟩ := k6 O
    exact e2 c (Subtype.ext (e1.symm.trans hc))

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.SectionWeightOneForms
