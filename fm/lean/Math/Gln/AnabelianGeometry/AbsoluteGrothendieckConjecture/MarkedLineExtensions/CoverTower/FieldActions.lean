import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.CoverTower.CoordinateField

namespace AbsoluteGrothendieck.LocalLinesDensityOne.T1
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover AbsoluteGrothendieck.ProPCurveIsomorphisms.CurveTower
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {ι : Kb k →+* Qb p}
  {X : Ctx p} {A : Arith X} {q : Uab pr M →* X.F} {s : A.G1 →* E} {cb : Fin X.n → Fin (m + 3)} {tb : Fin X.n → E}
  {Mf : Type} [Field Mf] [Algebra (RatFunc (Qb p)) Mf] [FiniteDimensional (RatFunc (Qb p)) Mf] [Algebra (Qb p) Mf]
  [IsScalarTower (Qb p) (RatFunc (Qb p)) Mf] {π1 : GaM Mf →* X.F} {κ' : Gam pr p ι →* MulAut X.F}
  {ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)} {a1 : X.F →* RingAut (KernelFixedField₃ π1)} {κ : E →* MulAut X.F}
  {b : Fin X.n → Place (Qb p) Mf} {S : Finset (Place (Qb p) Mf)} {ε1 : ℕ → Qb p} {g : ℕ} {a : A.G1 →* RingAut Mf}

def sG (hC : Cov pr x p ι M q A.ρ1 s X.x cb tb) : A.G1 →* Gam pr p ι where
  toFun τ := ⟨(s τ, (τ : padicAbsGaloisGroup p)), hC.so τ⟩
  map_one' := Subtype.ext (Prod.ext (map_one s) rfl)
  map_mul' a b := Subtype.ext (Prod.ext (map_mul s a b) rfl)

def coordinateFieldAction (a1 : X.F →* RingAut (KernelFixedField₃ π1)) (t : Mf) : X.F →* RingAut (CoverFieldWithCoordinate π1 t) := a1
def rt (ac : Gam pr p ι →* RingAut (KernelFixedField₃ π1)) (hC : Cov pr x p ι M q A.ρ1 s X.x cb tb) (t : Mf) :
    A.G1 →* RingAut (CoverFieldWithCoordinate π1 t) := ac.comp (sG hC)

variable (t : Mf) [Fact (Transcendental (Qb p) t)] {y : Fin (m + 2) → ℚ_[p]}

theorem compatibleActions_fieldWithCoordinate (hPl : Plc_Cut p) (hcw : IsCurveW p A.ρ1 X.x g Mf b S π1 a ε1) (ha : Acts π1 a1)
    (hC : Cov pr x p ι M q A.ρ1 s X.x cb tb) (hκ : IsConjugationAction q κ) (hK : Kap pr p ι M q κ') (hD : IsInducingFieldAction p pr ι A.ρ1 π1 κ' ac)
    (hT : IsGaloisFieldOverLine pr x p ι (CoverQuotientKernel pr M q) ac (algebraMap Mf (KernelFixedField₃ π1) t) y) :
    compatibleActions (FieldWithCoordinate t) (A := A) (coordinateFieldAction a1 t) (rt ac hC t) := by
  obtain ⟨h1, h2, h3⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hcw
  obtain ⟨k1, k2, k3, -⟩ := (hPl Mf X.F X.n X.x b S π1 ε1 h1 h2 h3).2 a1 ha
  have hk : ∀ (σ : A.G1) (d : X.F), κ' (sG hC σ) d = A.ρ1 σ d := fun σ d => by
    rw [fd_kap hC hκ hK]
    exact conjugationAction_section_eq hC hκ σ d
  refine ⟨fun σ d => RingEquiv.ext fun z => ?_, k1, k2, k3, fun σ c => hT.semi (sG hC σ) c, fun z => ?_⟩
  · have := fieldAction_conj_compatible hD h1.2.1 ha (sG hC σ) d z
    rw [hk] at this
    exact this.symm
  · obtain ⟨N, U, -, hU, h⟩ := hD.2.2 z
    exact ⟨U, hU, fun σ hσ => h (sG hC σ) σ 1 N.one_mem hσ rfl fun v => by rw [hk]; group⟩

def bt (b : Fin X.n → Place (Qb p) Mf) : Fin X.n → Place (Qb p) (FieldWithCoordinate t) := b

theorem cuspPlaceStabilizers_of_curve (hPl : Plc_Cut p) (hcw : IsCurveW p A.ρ1 X.x g Mf b S π1 a ε1) (ha : Acts π1 a1) :
    cuspPlaceStabilizers (p := p) (X := X) (M := FieldWithCoordinate t) (K := CoverFieldWithCoordinate π1 t) (coordinateFieldAction a1 t) (bt t b) := by
  obtain ⟨h1, h2, h3⟩ := ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hcw
  obtain ⟨-, -, -, k4, k5, k6⟩ := (hPl Mf X.F X.n X.x b S π1 ε1 h1 h2 h3).2 a1 ha
  refine ⟨fun c => k4 (b c), k5, fun O => ?_, fun O c hc => ?_⟩
  · obtain ⟨V, e1, e2, -⟩ := k6 O
    by_cases hV : V ∈ S
    · obtain ⟨c, rfl⟩ := (h3.2.1 V).1 hV
      exact Or.inr ⟨c, e1⟩
    · exact Or.inl (e2 hV)
  · obtain ⟨V, e1, -, e2⟩ := k6 O
    exact e2 c (Subtype.ext (e1.symm.trans hc))

end
end AbsoluteGrothendieck.LocalLinesDensityOne.T1
