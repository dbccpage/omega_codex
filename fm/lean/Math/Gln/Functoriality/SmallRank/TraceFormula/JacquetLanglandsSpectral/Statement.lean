import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.Statement
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.ProductTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.EllipticOrbitalIntegrals
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.PolarCoordinates
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.Statement
import Gln.Functoriality.SmallRank.TraceFormula.EulerPoincarePairs.AbelTransform
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AutomorphicKernel AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ cp Op LC BiInv doubleCosetIndicator₄ opR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section defs
variable {F : Type} [Field F] [NumberField F]
def zI (s : RP F → ℝ) : AdelicGL2₂ F := ((fun w => dg (s w) 0, 1), 1)
abbrev iF (F : Type) [Field F] [NumberField F] : FiniteAdelicGL2 F →* AdelicGL2₂ F := MonoidHom.inr _ _
structure Hol (φ : AdelicGL2₂ F → ℂ) : Prop where
  cont : Continuous φ
  inv : ∀ γ g, φ (rationalToAdelicGL₄ F _ γ * g) = φ g
  cen : ∀ s g, φ (zI s * g) = φ g
  bdd : ∃ C, ∀ g, ‖φ g‖ ≤ C
  cusp : SymplecticTransfer.Cuspidal (ΓA F) (AdelicUnipotentRadicals F 2) φ
  wt : ∀ w, Wt (jR w) 2 φ
  sm : ∀ w g, AutomorphicRepresentationsGL.SmoothG fun h => φ (g * jR w h)
  hol : ∀ w, dS (jR w) (-1) φ = 0
def HolomorphicFormsOfLevel (K : Subgroup (FiniteAdelicGL2 F)) : Submodule ℂ (AdelicGL2₂ F → ℂ) :=
  Submodule.span ℂ {φ | Hol φ ∧ ∀ k ∈ K, ∀ g, φ (g * iF F k) = φ g}
variable (F) in
def SHa : Submodule ℂ (AdelicGL2₂ F → ℂ) := ⨆ K ∈ {K : Subgroup (FiniteAdelicGL2 F) | IsOpen (K : Set (FiniteAdelicGL2 F))}, HolomorphicFormsOfLevel K
def Stab (W : Submodule ℂ (AdelicGL2₂ F → ℂ)) : Prop := ∀ g, ∀ φ ∈ W, SymplecticTransfer.rt (iF F g) φ ∈ W
def ConstH (τ : Submodule ℂ (AdelicGL2₂ F → ℂ)) : Prop := τ ≤ SHa F ∧ τ ≠ ⊥ ∧ Stab τ ∧ ∀ τ' ≤ τ, Stab τ' → τ' = ⊥ ∨ τ' = τ
def HasTraceOnFiniteSpace {H : Type} [Group H] (i : FiniteAdelicGL2 F →* H) (mf : Measure (FiniteAdelicGL2 F)) (V : Submodule ℂ (H → ℂ)) (f : FiniteAdelicGL2 F → ℂ) (c : ℂ) : Prop :=
  FiniteDimensional ℂ V ∧ ∃ B : V →ₗ[ℂ] V, (∀ φ x, (B φ).1 x = ∫ h, f h * φ.1 (x * i h) ∂mf) ∧ LinearMap.trace ℂ V B = c
def KernelConstantTermVanishes (φ : AdelicGL2₂ F → ℂ) : Prop := ∀ U ∈ AdelicUnipotentRadicals F 2, ∀ ν : Measure U, ν.IsHaarMeasure → ∀ x y,
  ∑' p : Fˣ × Fˣ × ℤ, ∫ u, φ (x * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1 * y) ∂ν = 0
variable (v : Pl F)
def nv (x : Fv F v) : GLv (Fin 2) v := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
scoped instance (priority := high) mFv : MeasurableSpace (Fv F v) := borel _
def LocalSatakeTransform (x : GLv (Fin 2) v → ℂ) (m : Fin 2 → ℤ) : ℂ := (SymplecticTransfer.qv v : ℂ) ^ (-((m 0 : ℂ) - m 1) / 2) *
  ∫ y : Fv F v, x (SymplecticTransfer.tμ 2 v m * nv v y) ∂SymplecticTransfer.normalizedAddHaar _ {y | ‖y‖ ≤ 1}
def IsSphericalTestFunction (x : GLv (Fin 2) v → ℂ) : Prop := IsLocallyConstantCompactSupport₂ x ∧ BiInv (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) x
def HasPowerSumSatakeTransform (h : ℕ) (x : GLv (Fin 2) v → ℂ) : Prop := IsSphericalTestFunction v x ∧
  ∀ m, LocalSatakeTransform v x m = (if m = ![(h : ℤ), 0] then 1 else 0) + if m = ![0, (h : ℤ)] then 1 else 0
def off (g : FiniteAdelicGL2 F) : FiniteAdelicGL2 F := g * (localToFiniteAdelicGL2 v (cp v g))⁻¹
def tensorAtPlace (f : FiniteAdelicGL2 F → ℂ) (y : GLv (Fin 2) v → ℂ) (g : FiniteAdelicGL2 F) : ℂ := f (off v g) * y (cp v g)
def iteratedConvolution₂ (μ : Measure (GLv (Fin 2) v)) (y x : GLv (Fin 2) v → ℂ) (n : ℕ) : GLv (Fin 2) v → ℂ := (fun z => cv μ z x)^[n] y
structure PositiveLevelUnit (α : Fˣ) (h : ℕ) (f : FiniteAdelicGL2 F → ℂ) : Prop where
  pos : ∀ w : RP F, 0 < AutomorphicRepresentationsGL.reE w (α : F)
  val : ‖algebraMap F (Fv F v) (α : F)‖ = (SymplecticTransfer.qv v ^ h)⁻¹
  unit : ∀ u ≠ v, ‖algebraMap F (Fv F u) (α : F)‖ = 1
  lev : ∀ k ∈ IntegralLevelAwayFrom (∅ : Finset (Pl F)), ∀ g, f (g * (k * off v (rationalToAdelicGL₄ F _ (diagonalUnit₄ α 1)).2 * k⁻¹)) = f g ∧
    f (g * (k * off v (rationalToAdelicGL₄ F _ (diagonalUnit₄ 1 α)).2 * k⁻¹)) = f g
variable {v}
def lg (α : Fˣ) (w : RP F) : ℝ := Real.log (AutomorphicRepresentationsGL.reE w (α : F))
def lvP (α : Fˣ) : ℂ[X] := ∏ ε : RP F → Bool, (X - C (2 * Real.cosh (∑ w, sg (ε w) * lg α w / 2) : ℝ)).map (algebraMap ℝ ℂ)
end defs
def IsFixedVectorProjection {H : Type} [Group H] [TopologicalSpace H] (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (Z : Set H) (P : π.E →L[ℂ] π.E) : Prop :=
  IsSelfAdjoint P ∧ (∀ x, ∀ z ∈ Z, π.ρ z (P x) = P x) ∧ ∀ x, (∀ z ∈ Z, π.ρ z x = x) → P x = x
def ProductGroupSeparation : Prop := ∀ (G H H' : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [Group H'] [TopologicalSpace H'] (j : G →* H) (j' : G →* H') (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (π' : LocalHarmonicAnalysis.UnitaryContinuousRep H'), Continuous j → Continuous j' →
  (∃ P, IsFixedVectorProjection π (Set.range j) P) ∧ ∀ P P', IsFixedVectorProjection π (Set.range j) P → IsFixedVectorProjection π' (Set.range j') P' →
  (∀ B : π.E →L[ℂ] π.E, (∀ g, Commute B (π.L (j g))) → Commute B P) ∧ P * P = P ∧
  ∀ T T' (t : G → ℂ), (∀ g, HasTr (π.L (j g) * T) (t g) ∧ HasTr (π'.L (j' g) * T') (t g)) →
    ∃ c, HasTr (P * T) c ∧ HasTr (P' * T') c
def MassConvolution : Prop := ForAllHaarMeasures fun μ => ∀ κ, Pol μ κ → ∀ f f', IsPair f → IsPair f' → IsContinuousCompactSupport₈ (mt κ f) ∧
  (∀ s, mt κ (fun b => cv μ (f b) (f' b)) s = ∫ s', mt κ f s' * mt κ f' (s - s')) ∧
  (∀ s₀ s, mt κ (fun b g => f b (dg s₀ 0 * g)) s = mt κ f (s₀ + s)) ∧
  ∃ ε, SmP ε ∧ (∀ b, adj (ε b) = ε b) ∧ ∫ s, mass (ε false) s ≠ 0
def SatakeTransformFacts : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (μ : Measure (GLv (Fin 2) v)), μ.IsHaarMeasure →
  μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 → (∀ h, 0 < h → ∃ x, HasPowerSumSatakeTransform v h x) ∧ ∀ x, IsSphericalTestFunction v x → (Function.support (LocalSatakeTransform v x)).Finite ∧
  (∀ y, IsSphericalTestFunction v y → IsSphericalTestFunction v (cv μ y x) ∧ ∀ m, LocalSatakeTransform v (cv μ y x) m = ∑ᶠ m', LocalSatakeTransform v y m' * LocalSatakeTransform v x (m - m')) ∧
  ∀ (ρ : Rp (GLv (Fin 2) v)) α, ρ.Good → AutomorphicRepresentationsGL.HeckeM ρ α → ∀ y, (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k y = y) →
    opR μ ρ x y = (∑ᶠ m, LocalSatakeTransform v x m * ∏ i, α i ^ m i) • y
def ExistsPositiveLevelElement : Prop := ForAllTotallyReal fun F _ _ => ∀ (v : Pl F) (K : Subgroup (FiniteAdelicGL2 F)), IsOpen (K : Set (FiniteAdelicGL2 F)) → ∃ (α : Fˣ) (h : ℕ), 0 < h ∧
  (∀ f : FiniteAdelicGL2 F → ℂ, (∀ k ∈ K, ∀ g, f (g * k) = f g) → PositiveLevelUnit v α h f) ∧
  ∀ a b : ℂ, ‖a * b‖ = 1 → ‖a‖ ^ 2 < SymplecticTransfer.qv v → ‖b‖ ^ 2 < SymplecticTransfer.qv v → (lvP α).eval (a ^ h + b ^ h) ≠ 0
def ForAllFundamentalDomains (P : ∀ (F : Type) [Field F] [NumberField F] [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ] (D : Set (AdelicGL2₂ F)),
    IsFundamentalDomain (ΓA F) D m.μ → Prop) : Prop := ForAllTotallyReal fun F _ _ => ∀ [LG (AdelicGL2₂ F)] [Countable (ΓA F)] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ]
  (D : Set (AdelicGL2₂ F)) (hD : IsFundamentalDomain (ΓA F) D m.μ), P F m D hD
def KernelCuspidality : Prop := ForAllFundamentalDomains fun F _ _ _ _ m _ D _ => ∀ φ : AdelicGL2₂ F → ℂ, IsContinuousCompactSupport₈ φ → KernelConstantTermVanishes φ →
  (∀ x, (fun y => conj (AutomorphicKernel (ΓA F) φ x y)) ∈ SymplecticTransfer.C2 (ΓA F) (AdelicUnipotentRadicals F 2) m.μ D) ∧ (∀ z : AdelicGL2₂ F, KernelConstantTermVanishes fun g => φ (z * g)) ∧
  ∀ a, IsContinuousCompactSupport₈ a → KernelConstantTermVanishes (cv m.μ a φ) ∧ KernelConstantTermVanishes (cv m.μ φ a)
def ConstantTermVanishingFamily : Prop := ForAllTotallyReal fun F _ _ => ∀ (v : Pl F) (μ : Measure (GLv (Fin 2) v)) (α : Fˣ) (h : ℕ) (f : FiniteAdelicGL2 F → ℂ) x y
  (J : Type) [Fintype J] (a : J → ℂ) (n : J → ℕ) (r : J → RP F → ℝ) (B : RP F → ℝ × ℝ → ℂ) (b : RP F → Bool)
  (t : J → RP F → RealGL2 → ℂ), μ.IsHaarMeasure → μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 → 0 < h → PositiveLevelUnit v α h f → IsLocallyConstantCompactSupport₂ f → HasPowerSumSatakeTransform v h x → IsSphericalTestFunction v y →
  (∀ (R : Type) [CommRing R] [Algebra ℂ R] (σ : RP F → Multiplicative ℝ →* R),
    ∑ j, a j • ((∏ w, σ w (.ofAdd (lg α w / 2)) + ∏ w, σ w (.ofAdd (-(lg α w / 2)))) ^ n j *
      ∏ w, (σ w (.ofAdd (r j w)) + σ w (.ofAdd (-r j w)))) = 0) →
  (∀ j w, HasWeightType₂ (kw (b w)) (kw (b w)) (t j w) ∧
    ∀ s ρ, AbelTransform₂ (t j w) s ρ = B w (s - n j * lg α w, ρ - r j w) + B w (s - n j * lg α w, ρ + r j w)) →
  KernelConstantTermVanishes (∑ j, tn (t j) (a j • tensorAtPlace v f (iteratedConvolution₂ v μ y x (n j))))
def TensorFunctionCalculus : Prop := ForAllTotallyReal fun F _ _ => ∀ [LG (AdelicGL2₂ F)] [LG RealGL2] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] (a : RP F → RealGL2 → ℂ) f,
  (∀ w, IsContinuousCompactSupport₈ (a w)) → IsContinuousCompactSupport₈ f → IsContinuousCompactSupport₈ (tn a f) ∧ adj (tn a f) = tn (fun w => adj (a w)) (adj f) ∧
  (∀ a' f', (∀ w, IsContinuousCompactSupport₈ (a' w)) → IsContinuousCompactSupport₈ f' → cv m.μ (tn a f) (tn a' f') = tn (fun w => cv (m.mw w) (a w) (a' w)) (cv m.mf f f')) ∧
  ∀ (π : LocalHarmonicAnalysis.UnitaryContinuousRep (AdelicGL2₂ F)) (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w)) w e, IsContinuousCompactSupport₈ e →
    Op (π.comp (jR w) (hc w)) (m.mw w) e * Op π m.μ (tn a f) = Op π m.μ (tn (Function.update a w (cv (m.mw w) e (a w))) f) ∧
    Op π m.μ (tn a f) * Op (π.comp (jR w) (hc w)) (m.mw w) e = Op π m.μ (tn (Function.update a w (cv (m.mw w) (a w) e)) f) ∧
    star (Op (π.comp (jR w) (hc w)) (m.mw w) e) = Op (π.comp (jR w) (hc w)) (m.mw w) (adj e) ∧
    ∀ w' e', w' ≠ w → IsContinuousCompactSupport₈ e' →
      Commute (Op (π.comp (jR w) (hc w)) (m.mw w) e) (Op (π.comp (jR w') (hc w')) (m.mw w') e')
def SL2InvariantCuspFormVanishing : Prop := ForAllTotallyReal fun F _ _ => ∀ (φ : AdelicGL2₂ F → ℂ) (w : RP F), Continuous φ → (∀ γ g, φ (rationalToAdelicGL₄ F _ γ * g) = φ g) →
  SymplecticTransfer.Cuspidal (ΓA F) (AdelicUnipotentRadicals F 2) φ → (∀ g (h : RealGL2), h.val.det = 1 → φ (g * jR w h) = φ g) → φ = 0
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula InnerProductSpace
open MeasureTheory Filter Matrix Complex Topology
open SimpleTraceFormula (cv adj HasTr IsotypicProjection₂ Iso onM)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
def tU (G : Type) [Group G] [TopologicalSpace G] : SymplecticTransfer.URep G where
  E := ℂ
  ρ := 1
  cont := fun _ => continuous_const
  nontriv := inferInstance
  irr := fun W _ _ => eq_bot_or_eq_top W
section
variable {G : Type} [Group G] [TopologicalSpace G] (π : LocalHarmonicAnalysis.UnitaryContinuousRep G)
def GroupInvariantVectors : Submodule ℂ π.E where
  carrier := {x | ∀ g, π.ρ g x = x}
  add_mem' h h' g := by simp [h g, h' g]
  zero_mem' g := by simp
  smul_mem' c x h g := by simp [h g]
theorem isClosed_fixedVectors : IsClosed (GroupInvariantVectors π : Set π.E) := by
  have : (GroupInvariantVectors π : Set π.E) = ⋂ g, {x | π.ρ g x = x} := by ext x; simp [GroupInvariantVectors]
  rw [this]
  exact isClosed_iInter fun g => isClosed_eq (π.ρ g).continuous continuous_id
theorem iso_eq : Iso (tU G) π = GroupInvariantVectors π := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (iSup_le fun j => ?_) (isClosed_fixedVectors π)
    rintro _ ⟨u, rfl⟩ g
    have := j.2 g u
    change π.ρ g (j.1 u) = j.1 u
    exact this.symm.trans rfl
  · intro x hx
    apply Submodule.le_topologicalClosure
    let T : ℂ →L[ℂ] π.E := (ContinuousLinearMap.id ℂ ℂ).smulRight x
    have hT : T ∈ LocalHarmonicAnalysis.BoundedIntertwiners (tU G) π (MonoidHom.id G) := fun g u => by
      change (show ℂ from u) • x = π.ρ g ((show ℂ from u) • x)
      rw [map_smul, hx g]
    refine Submodule.mem_iSup_of_mem ⟨T, hT⟩ ⟨(show (tU G).E from (1 : ℂ)), ?_⟩
    change (1 : ℂ) • x = x
    rw [one_smul]
theorem isFixedVectorProjection_univ : IsFixedVectorProjection π Set.univ (IsotypicProjection₂ (tU G) π) := by
  have : CompleteSpace (Iso (tU G) π) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine ⟨?_, ?_, ?_⟩
  · exact isSelfAdjoint_starProjection _
  · intro x z _
    have : IsotypicProjection₂ (tU G) π x ∈ Iso (tU G) π := Submodule.starProjection_apply_mem _ _
    rw [iso_eq] at this
    exact this z
  · intro x h
    have : x ∈ Iso (tU G) π := by rw [iso_eq]; exact fun g => h g trivial
    exact Submodule.starProjection_eq_self_iff.2 this
end
section
variable {G H : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
theorem inv_range (j : G →* H) (hj : Continuous j) (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (P : π.E →L[ℂ] π.E) :
    IsFixedVectorProjection π (Set.range j) P ↔ IsFixedVectorProjection (π.comp j hj) Set.univ P := by
  constructor
  · rintro ⟨a, b, c⟩
    exact ⟨a, fun x z _ => b x _ ⟨z, rfl⟩, fun x h => c x (by rintro _ ⟨g, rfl⟩; exact h g trivial)⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, by rintro x _ ⟨g, rfl⟩; exact b x g trivial, fun x h => c x fun g _ => h _ ⟨g, rfl⟩⟩
theorem inv_unique {π : LocalHarmonicAnalysis.UnitaryContinuousRep G} {P Q : π.E →L[ℂ] π.E} (hP : IsFixedVectorProjection π Set.univ P) (hQ : IsFixedVectorProjection π Set.univ Q) : P = Q := by
  have key : ∀ {P Q : π.E →L[ℂ] π.E}, IsFixedVectorProjection π Set.univ P → IsFixedVectorProjection π Set.univ Q → P * Q = Q := fun hP hQ => by
    ext x
    exact hP.2.2 _ fun z hz => hQ.2.1 x z hz
  have a := key hP hQ
  have b := key hQ hP
  have c := congrArg star b
  rw [star_mul, hP.1.star_eq, hQ.1.star_eq] at c
  exact c.symm.trans a |>.symm ▸ rfl
end
theorem productGroupSeparation_of_separation (S : SimpleTraceFormula.IsotypicSeparation) : ProductGroupSeparation := by
  intro G H H' _ _ _ _ _ _ _ j j' π π' hj hj'
  have e : ∀ {H : Type} [Group H] [TopologicalSpace H] (j : G →* H) (hj : Continuous j) (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) (P : π.E →L[ℂ] π.E),
      IsFixedVectorProjection π (Set.range j) P → P = IsotypicProjection₂ (tU G) (π.comp j hj) := fun j hj π P h =>
    inv_unique (π := π.comp j hj) ((inv_range j hj π P).1 h) (isFixedVectorProjection_univ _)
  refine ⟨⟨_, (inv_range j hj π _).2 (isFixedVectorProjection_univ _)⟩, fun P P' hP hP' => ?_⟩
  obtain rfl := e j hj π P hP
  obtain rfl := e j' hj' π' P' hP'
  have s := S G (tU G)
  refine ⟨fun B hB => s.1 (π.comp j hj) B hB, ?_, fun T T' t h => s.2.2.1 (π.comp j hj) (π'.comp j' hj') T T' t h⟩
  have : CompleteSpace (Iso (tU G) (π.comp j hj)) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  exact (Submodule.isIdempotentElem_starProjection _).eq
end QuaternionJacquetLanglands.S1
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Polynomial Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG AutomorphicKernel AdelicUnipotentRadicals HasTr IsLocallyConstantCompactSupport₂ cp Op LC BiInv doubleCosetIndicator₄ opR trR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
section defs
variable {F : Type} [Field F] [NumberField F]
def IsCompactOpenSubgroup (K : Subgroup (FiniteAdelicGL2 F)) : Prop := IsOpen (K : Set (FiniteAdelicGL2 F)) ∧ IsCompact (K : Set (FiniteAdelicGL2 F))
def eK (mf : Measure (FiniteAdelicGL2 F)) (K : Subgroup (FiniteAdelicGL2 F)) (g : FiniteAdelicGL2 F) : ℂ := doubleCosetIndicator₄ K 1 g / mf.real K
def Eps (ε : RP F → Bool → RealGL2 → ℂ) : Prop := ∀ w, SmP (ε w) ∧ (∀ b, adj (ε w b) = ε w b) ∧ ∫ s, mass (ε w false) s ≠ 0
def sq (μ : Measure RealGL2) (ε : Bool → RealGL2 → ℂ) (b : Bool) : RealGL2 → ℂ := cv μ (ε b) (ε b)
def snd (μ : Measure RealGL2) (ε t : Bool → RealGL2 → ℂ) (b : Bool) : RealGL2 → ℂ := cv μ (sq μ ε b) (cv μ (t b) (sq μ ε b))
end defs
def TensorSmoothing : Prop := ForAllFundamentalDomains fun F _ _ _ _ m _ _ hD => ∀ (a a' : RP F → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ),
  (∀ w, AutomorphicRepresentationsGL.SmoothG (a w) ∧ HasCompactSupport (a w) ∧ IsContinuousCompactSupport₈ (a' w)) → IsLocallyConstantCompactSupport₂ f →
  SimpleTraceFormula.IsSmoothingFunction (AdelicUnipotentRadicals F 2) hD (tn (fun w => cv (m.mw w) (a w) (a' w)) f)
def CuspidalHolomorphicVectors : Prop := ForAllFundamentalDomains fun F _ _ _ _ m _ D hD => ∀ [LG RealGL2] [∀ w, IsTwoSidedHaarMeasure (m.mw w)] (hc : ∀ w : RP F, Continuous (jR (ι := Fin 2) w))
  (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F)) (P : (LC (AdelicUnipotentRadicals F 2) hD).E →L[ℂ] (LC (AdelicUnipotentRadicals F 2) hD).E), Eps ε → IsCompactOpenSubgroup K →
  IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P →
  let π := LC (AdelicUnipotentRadicals F 2) hD
  let S := fun b : RP F → Bool => P * Op π m.μ (tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K))
  let e := fun w => Op (π.comp (jR w) (hc w)) (m.mw w) (dL 1 (ε w false))
  (∀ b w (l : ℂ) x, b w = false → l ≠ 0 → S b x = l • x → e w x = 0 → x = 0) ∧
  (∀ (l : ℂ) x, l ≠ 0 → S (fun _ => true) x = l • x → (∀ w, star (e w) x = 0) →
    ∃ φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), φ.1 ∈ HolomorphicFormsOfLevel K ∧ x = EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) φ) ∧
  (∀ φ ∈ HolomorphicFormsOfLevel K, Hol φ ∧ (∀ k ∈ K, ∀ g, φ (g * iF F k) = φ g) ∧ φ ∈ LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2)) ∧
  ∀ φ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), φ.1 ∈ HolomorphicFormsOfLevel K → let x := EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) φ
    P x = x ∧ (∀ w, star (e w) x = 0) ∧ ∀ (t : RP F → Bool → RealGL2 → ℂ) f, (∀ w, IsPair (t w)) → IsLocallyConstantCompactSupport₂ f → BiInv K f →
      ∃ ψ : LocalHarmonicAnalysis.C2S (ΓA F) m.μ D (AdelicUnipotentRadicals F 2), ψ.1 ∈ HolomorphicFormsOfLevel K ∧ (∀ y, ψ.1 y = ∫ h, f h * φ.1 (y * iF F h) ∂m.mf) ∧
        Op π m.μ (tn (fun w => t w true) f) x = (∏ w, ∫ s, mt (m.κ w) (t w) s) • EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) ψ
def GL2SpectralSide : Prop := ForAllFundamentalDomains fun F _ _ _ _ m _ _ hD => ∀ (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F)) P (J : Type) [Fintype J]
  (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ) (c : (RP F → Bool) → ℂ), Eps ε → IsCompactOpenSubgroup K →
  IsFixedVectorProjection (LC (AdelicUnipotentRadicals F 2) hD) (Set.range zI) P → (∀ j, (∀ w, SmP (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j)) →
  (∀ b, HasTr (P * Op (LC (AdelicUnipotentRadicals F 2) hD) m.μ (∑ j, tn (fun w => snd (m.mw w) (ε w) (t j w) (b w)) (f j))) (c b)) →
  ∃ c₁ : J → ℂ, (∀ j, HasTraceOnFiniteSpace (iF F) m.mf (HolomorphicFormsOfLevel K) (f j) (c₁ j)) ∧ ∑ b : RP F → Bool, (∏ w, sg (b w) : ℝ) * c b =
    ∑ j, (∏ w, ∫ s, mt (m.κ w) (snd (m.mw w) (ε w) (t j w)) s) * c₁ j
def QuaternionSpectralSide : Prop := ForAllTotallyReal fun F _ _ => ∀ (Q : Quat F) [LG (RealCenterTimesFiniteGL2 F)] [Countable Q.ΓD] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ'] (D : Set (RealCenterTimesFiniteGL2 F))
  (hD : IsFundamentalDomain Q.ΓD D m.μ') (K : Subgroup (FiniteAdelicGL2 F)) P (J : Type) [Fintype J] (a : J → RP F → ℝ → ℂ)
  (f : J → FiniteAdelicGL2 F → ℂ) (c : ℂ), (∃ A, IsCompact A ∧ D ⊆ A) → IsCompactOpenSubgroup K → IsFixedVectorProjection (LC ∅ hD) (Set.range fun s => (s, 1)) P →
  (∀ j, (∀ w, IsContinuousCompactSupport₈ (a j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j)) → HasTr (P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) c →
  ∃ c₂ : J → ℂ, (∀ j, HasTraceOnFiniteSpace (MonoidHom.id _) m.mf (FormsOfLevel₃ Q.Γ ℂ K) (f j) (c₂ j)) ∧ c = ∑ j, (∏ w, ∫ s, a j w s) * c₂ j
def CuspidalKernelTraceIdentity : Prop := ForAllTotallyReal fun F _ _ => 1 < Module.finrank ℚ F → ∀ (Q : Quat F) (mf : Measure (FiniteAdelicGL2 F)) (K : Subgroup (FiniteAdelicGL2 F))
  (J : Type) [Fintype J] (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ), mf.IsHaarMeasure → IsCompactOpenSubgroup K →
  (∀ j, (∀ w, SmP (t j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j) ∧ Reg (f j)) →
  (∀ b : RP F → Bool, KernelConstantTermVanishes (∑ j, tn (fun w => t j w (b w)) (f j))) →
  ∃ c₁ c₂ : J → ℂ, (∀ j, HasTraceOnFiniteSpace (iF F) mf (HolomorphicFormsOfLevel K) (f j) (c₁ j) ∧ HasTraceOnFiniteSpace (MonoidHom.id _) mf (FormsOfLevel₃ Q.Γ ℂ K) (f j) (c₂ j)) ∧
    ∑ j, (∏ w, ∫ s, mass (t j w false) s) * c₁ j =
      (-1) ^ Fintype.card (RP F) * ∑ j, (∏ w, ∫ s, mass (t j w false) s) * c₂ j
def HeckeTraceIdentity : Prop := ForAllTotallyReal fun F _ _ => 1 < Module.finrank ℚ F → ∀ (Q : Quat F) (mf : Measure (FiniteAdelicGL2 F)) (K : Subgroup (FiniteAdelicGL2 F))
  (v u : Pl F) (μ : Measure (GLv (Fin 2) v)) (α : Fˣ) (h : ℕ) (f : FiniteAdelicGL2 F → ℂ) x y, mf.IsHaarMeasure → IsCompactOpenSubgroup K → μ.IsHaarMeasure →
  μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 → 0 < h → PositiveLevelUnit v α h f → IsLocallyConstantCompactSupport₂ f → HasPowerSumSatakeTransform v h x → IsSphericalTestFunction v y → u ≠ v →
  (∀ g, f g ≠ 0 → (cp u g).val.charpoly.Separable) → (∀ n, BiInv K (tensorAtPlace v f (iteratedConvolution₂ v μ y x n))) →
  ∃ c, HasTraceOnFiniteSpace (iF F) mf (HolomorphicFormsOfLevel K) (fun g => (lvP α).sum fun n a => a * tensorAtPlace v f (iteratedConvolution₂ v μ y x n) g) c ∧
    HasTraceOnFiniteSpace (MonoidHom.id _) mf (FormsOfLevel₃ Q.Γ ℂ K) (fun g => (lvP α).sum fun n a => a * tensorAtPlace v f (iteratedConvolution₂ v μ y x n) g)
      ((-1) ^ Fintype.card (RP F) * c)
def HolomorphicFormsFiniteDimensional : Prop := ForAllTotallyReal fun F _ _ => ∀ K : Subgroup (FiniteAdelicGL2 F), IsCompactOpenSubgroup K → FiniteDimensional ℂ (HolomorphicFormsOfLevel K)
def HolomorphicFormsSemisimple : Prop := ForAllTotallyReal fun F _ _ => Stab (SHa F) ∧ (∀ φ, φ ∈ SHa F ↔ ∃ K, IsCompactOpenSubgroup K ∧ φ ∈ HolomorphicFormsOfLevel K) ∧
  (∀ (K : Subgroup (FiniteAdelicGL2 F)) φ, IsOpen (K : Set (FiniteAdelicGL2 F)) → (φ ∈ HolomorphicFormsOfLevel K ↔ φ ∈ SHa F ∧ ∀ k ∈ K, SymplecticTransfer.rt (iF F k) φ = φ)) ∧
  (∀ W ≤ SHa F, Stab W → W ≤ sSup {τ | ConstH τ ∧ τ ≤ W} ∧ ∃ W' ≤ SHa F, Stab W' ∧ Disjoint W W' ∧ W ⊔ W' = SHa F) ∧
  ∀ τ, ConstH τ → ∃ (ρ : Rp (FiniteAdelicGL2 F)) (j : ρ.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)), Function.Injective j ∧ LinearMap.range j = τ ∧
    (∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (iF F g) (j y)) ∧ ρ.Good ∧ SymplecticTransfer.Admis ρ.π
def WeightTwoOfHolomorphic : Prop := ForAllTotallyReal fun F _ _ => ∀ (π : Cusp F (Fin 2)) φ, Hol φ → φ ≠ 0 → φ ∈ π.1 → IsWeightTwo π
def HolomorphicOfWeightTwo : Prop := ForAllTotallyReal fun F _ _ => ∀ π : Cusp F (Fin 2), IsWeightTwo π → π.1 ⊓ SHa F ≠ ⊥
def HolomorphicConstituents : Prop := ForAllTotallyReal fun F _ _ => (∀ τ : Submodule ℂ (AdelicGL2₂ F → ℂ), ConstH τ → ∃ π : Cusp F (Fin 2), τ = π.1 ⊓ SHa F) ∧
  (∀ π : Cusp F (Fin 2), π.1 ⊓ SHa F ≠ ⊥ → ConstH (π.1 ⊓ SHa F) ∧ ∀ v, (π.loc v).Good ∧
    Has ((iF F).comp (localToFiniteAdelicGL2 v)) (π.1 ⊓ SHa F) (π.loc v)) ∧
  ∀ π π' : Cusp F (Fin 2), π.1 ⊓ SHa F ≠ ⊥ → π.1 ⊓ SHa F = π'.1 ⊓ SHa F → π = π'
def QuaternionSatakeParameters : Prop := ForAllTotallyRealQuaternion fun F _ _ Q => ∀ σ v (ρ : Rp (GLv (Fin 2) v)), Const Q.Γ σ → ¬ FactorsThroughDet σ → Loc (F := F) σ v ρ → ρ.Sph →
  ∃ α, AutomorphicRepresentationsGL.HeckeM ρ α ∧ ‖α 0 * α 1‖ = 1 ∧ ∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
section e
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] {m : Measure G} [IsTwoSidedHaarMeasure m]
  {J : Subgroup G}
def e1 (m : Measure G) (J : Subgroup G) (x : G) : ℂ := (m.real J : ℂ)⁻¹ * (J : Set G).indicator 1 x
variable (o : IsOpen (J : Set G)) (c : IsCompact (J : Set G))
include o c
theorem vol_ne : (m.real J : ℂ) ≠ 0 := by
  have := ENNReal.toReal_pos (o.measure_pos m ⟨1, J.one_mem⟩).ne' (c.measure_lt_top (μ := m)).ne
  exact_mod_cast this.ne'
theorem locallyConstantCompact_idempotent : IsLocallyConstantCompactSupport₂ (e1 m J) := ⟨((IsLocallyConstant.iff_isOpen_fiber_apply).2 fun x => by
    by_cases h : x ∈ J
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hy' : y ∈ J := by
        by_contra n; simp [e1, h, n, (vol_ne (m := m) o c).symm] at hy
      filter_upwards [o.mem_nhds hy'] with z hz
      simp [e1, h, show z ∈ J from hz]
    · refine isOpen_iff_mem_nhds.2 fun y hy => ?_
      have hy' : y ∉ J := by
        intro n; simp [e1, h, n, vol_ne (m := m) o c] at hy
      filter_upwards [(J.isClosed_of_isOpen o).isOpen_compl.mem_nhds hy'] with z hz
      simp [e1, h, show z ∉ J from hz]),
  HasCompactSupport.intro c fun x hx => by simp [e1, hx]⟩
theorem convolution_e1_of_right_invariant {F : G → ℂ} (h : ∀ k ∈ J, ∀ x, F (x * k) = F x) : cv m F (e1 m J) = F := by
  ext x
  rw [cv, ← integral_mul_left_eq_self _ x]
  have : ∀ y, F (x * y) * e1 m J ((x * y)⁻¹ * x) = (J : Set G).indicator (fun _ => F x * (m.real J : ℂ)⁻¹) y := fun y => by
    by_cases hy : y ∈ J <;> simp [e1, hy, h]
  simp only [this]
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, mul_left_comm, mul_inv_cancel₀ (vol_ne o c), mul_one]
end e
theorem exists_contDiff_extension_to_matrices {a : RealGL2 → ℂ} (h1 : AutomorphicRepresentationsGL.SmoothG a) (h2 : HasCompactSupport a) :
    ∃ Ψ : (Fin 2 → Fin 2 → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) Ψ ∧ ∀ g : RealGL2, a g = Ψ fun i j => g.val i j := by
  obtain ⟨F, hF, hFa⟩ := h1
  let U : Set (Fin 2 → Fin 2 → ℝ) := {x | (Matrix.of x).det ≠ 0}
  have hU : IsOpen U :=
    isOpen_ne_fun (Continuous.matrix_det (A := fun x : Fin 2 → Fin 2 → ℝ => Matrix.of x) continuous_id) continuous_const
  let ent : RealGL2 → (Fin 2 → Fin 2 → ℝ) := fun g i j => g.val i j
  have ce : Continuous ent := continuous_pi fun i => continuous_pi fun j =>
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℝ)).matrix_elem i j
  let C := ent '' tsupport a
  have hC : IsClosed C := (h2.image ce).isClosed
  let Ψ : (Fin 2 → Fin 2 → ℝ) → ℂ := fun x => if (Matrix.of x).det ≠ 0 then F x else 0
  have z : ∀ x ∉ C, Ψ x = 0 := fun x hx => by
    by_cases d : (Matrix.of x).det ≠ 0
    · simp only [Ψ, if_pos d]
      have := hFa (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) d)
      rw [← show (fun i j => (GeneralLinearGroup.mkOfDetNeZero (Matrix.of x) d).val i j) = x from rfl, ← this]
      exact image_eq_zero_of_notMem_tsupport fun hm => hx ⟨_, hm, rfl⟩
    · simp [Ψ, d]
  refine ⟨Ψ, contDiff_iff_contDiffAt.2 fun x => ?_, fun g => ?_⟩
  · by_cases hx : x ∈ U
    · refine (hF.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hx] with y hy
      simp only [Ψ, if_pos (show (Matrix.of y).det ≠ 0 from hy)]
    · have hxC : x ∉ C := fun ⟨g, _, hg⟩ => hx (by
        rw [← hg]; show (Matrix.of fun i j => g.val i j).det ≠ 0
        exact g.isUnit.map Matrix.detMonoidHom |>.ne_zero)
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds hxC] with y hy
      exact z y hy
  · have d : (Matrix.of fun i j => g.val i j).det ≠ 0 := g.isUnit.map Matrix.detMonoidHom |>.ne_zero
    simp only [Ψ, if_pos d]
    exact hFa g
end QuaternionJacquetLanglands.S1
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex NumberField Topology
open SimpleTraceFormula (cv adj IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ BiInv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ jR)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.S1
theorem continuous_of_smooth_of_hasCompactSupport {a : RealGL2 → ℂ} (h1 : AutomorphicRepresentationsGL.SmoothG a) (h2 : HasCompactSupport a) : Continuous a := by
  obtain ⟨Ψ, hΨ, e⟩ := exists_contDiff_extension_to_matrices h1 h2
  have ce : Continuous fun g : RealGL2 => fun i j => g.val i j := continuous_pi fun i => continuous_pi fun j =>
    (Units.continuous_val (M := Matrix (Fin 2) (Fin 2) ℝ)).matrix_elem i j
  rw [show a = fun g => Ψ fun i j => g.val i j from funext e]
  exact hΨ.continuous.comp ce
variable {F : Type} [Field F] [NumberField F]
theorem isEmpty_complexPlaces_of_isTotallyReal [IsTotallyReal F] : IsEmpty (CP F) :=
  ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
theorem smI_prod_of_smooth_compactSupport [IsTotallyReal F] {a : RP F → RealGL2 → ℂ} (h : ∀ w, AutomorphicRepresentationsGL.SmoothG (a w) ∧ HasCompactSupport (a w)) :
    SimpleTraceFormula.SmI (fun y : SimpleTraceFormula.ArchimedeanGL₄ F 2 => ∏ w, a w (y.1 w)) := by
  have := isEmpty_complexPlaces_of_isTotallyReal (F := F)
  choose Ψ hΨ hΨa using fun w => exists_contDiff_extension_to_matrices (h w).1 (h w).2
  refine ⟨HasCompactSupport.intro ((isCompact_univ_pi fun w => (h w).2).prod
      ((Set.subsingleton_of_subsingleton (s := (Set.univ : Set (CP F → GL (Fin 2) ℂ)))).isCompact)) fun y hy => ?_,
    fun x => ∏ w, Ψ w (x.1 w), contDiff_prod fun w _ => (hΨ w).comp ((contDiff_apply ℝ _ w).comp contDiff_fst),
    fun g => ?_⟩
  · simp only [Set.mem_prod, Set.mem_univ, and_true, Set.mem_pi, true_implies, not_forall] at hy
    obtain ⟨w, hw⟩ := hy
    exact Finset.prod_eq_zero (Finset.mem_univ w) (image_eq_zero_of_notMem_tsupport hw)
  · exact Finset.prod_congr rfl fun w _ => hΨa w (g.1 w)
theorem tensorSmoothing_of_tensorFunctionCalculus (sf : SimpleTraceFormula.AdelicGroupProperties) (ad : SimpleTraceFormula.AdmissibleTestFunctions) (sm : SimpleTraceFormula.SmoothedCuspFormsBounded₂) (op : SimpleTraceFormula.SmoothOperatorCalculus) (pr : TensorFunctionCalculus) (hS : RealGL2BasicProperties) : TensorSmoothing := by
  intro F _ _ _ _ _ m _ D hD a a' f h hf
  have s := sf F 2
  have : LG RealGL2 := hS.1
  have : ∀ w, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  have := s.lgF
  have : IsTwoSidedHaarMeasure m.mf := s.uhF _ m.hf
  obtain ⟨K, Ko, Kc, Kb⟩ := (op _ m.mf s.tdF).1 f hf
  have le := locallyConstantCompact_idempotent (m := m.mf) Ko Kc
  have fe : cv m.mf f (e1 m.mf K) = f := convolution_e1_of_right_invariant Ko Kc fun k hk x => (Kb k hk x).2
  have ca : ∀ w, IsContinuousCompactSupport₈ (a w) := fun w => ⟨continuous_of_smooth_of_hasCompactSupport (h w).1 (h w).2.1, (h w).2.1⟩
  have P := pr F m a f ca ⟨hf.1.continuous, hf.2⟩
  have P' := pr F m a' (e1 m.mf K) (fun w => (h w).2.2) ⟨le.1.continuous, le.2⟩
  have cvq := P.2.2.1 a' (e1 m.mf K) (fun w => (h w).2.2) ⟨le.1.continuous, le.2⟩
  rw [fe] at cvq
  rw [← cvq]
  have hc : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have fin := (s.fd two_pos _ hc m.μ inferInstance).2 D hD
  have A := ad (AdelicGL2₂ F) (ΓA F) m.μ D (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD fin (s.disc two_pos _ hc)
  exact A.2.2.2.2.1 _ _ P.1.1 P.1.2 P'.1.1 P'.1.2 fun φ hφ =>
    sm F 2 (Real.log 2) m.μ D hD two_pos hc _ f (smI_prod_of_smooth_compactSupport fun w => ⟨(h w).1, (h w).2.1⟩) hf φ hφ
end QuaternionJacquetLanglands.S1
end
end
section
open scoped Classical
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalParts
section ring
variable {R : Type} [CommRing R]
theorem e00 (g : GL (Fin 2) R) (h : g.val 1 0 = 0) : (g.val)⁻¹ 0 0 * g.val 0 0 = 1 := by
  have := congrFun₂ (Units.inv_mul g) 0 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using this
theorem e11 (g : GL (Fin 2) R) (h : g.val 1 0 = 0) : g.val 1 1 * (g.val)⁻¹ 1 1 = 1 := by
  have := congrFun₂ (Units.mul_inv g) 1 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h] using this
def triangularDiagonalPart (g : GL (Fin 2) R) : GL (Fin 2) R :=
  if h : g.val 1 0 = 0 then ⟨!![g.val 0 0, 0; 0, g.val 1 1], !![(g.val)⁻¹ 0 0, 0; 0, (g.val)⁻¹ 1 1],
    by simp [Matrix.mul_fin_two, one_fin_two, mul_comm (g.val 0 0), e00 g h, e11 g h],
    by simp [Matrix.mul_fin_two, one_fin_two, mul_comm _ (g.val 1 1), e00 g h, e11 g h]⟩ else 1
def IsDiagonalGL2 (g : GL (Fin 2) R) : Prop := g.val 0 1 = 0 ∧ g.val 1 0 = 0
theorem isDiagonalGL2_mul {g h : GL (Fin 2) R} (hg : IsDiagonalGL2 g) (hh : IsDiagonalGL2 h) : IsDiagonalGL2 (g * h) := by
  simp [IsDiagonalGL2, Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2, hh.1, hh.2]
theorem isDiagonalGL2_scalar (z : Rˣ) : IsDiagonalGL2 (GeneralLinearGroup.scalar (Fin 2) z) := by
  simp [IsDiagonalGL2, GeneralLinearGroup.scalar]
theorem diagonalPart_mul_unipotent (e u : GL (Fin 2) R) (he : IsDiagonalGL2 e) (hu : u.val 0 0 = 1 ∧ u.val 1 0 = 0 ∧ u.val 1 1 = 1) :
    (e * u).val 1 0 = 0 ∧ triangularDiagonalPart (e * u) = e := by
  have hm : (e * u).val 1 0 = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, he.2, hu.2.1]
  refine ⟨hm, Units.ext ?_⟩
  rw [triangularDiagonalPart, dif_pos hm]
  change !![(e * u).val 0 0, 0; 0, (e * u).val 1 1] = e.val
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, he.1, he.2, hu.1, hu.2.1, hu.2.2]
theorem cont_diag {X : Type} [TopologicalSpace X] [TopologicalSpace R] [IsTopologicalRing R] {a b : X → R}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x => !![a x, 0; 0, b x] := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [ha, hb, continuous_const]
theorem continuousOn_diagonalPart₂ [TopologicalSpace R] [IsTopologicalRing R] :
    ContinuousOn (triangularDiagonalPart (R := R)) {g | g.val 1 0 = 0} := by
  rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
  have hv : Continuous fun x : {g : GL (Fin 2) R | g.val 1 0 = 0} => (x.1 : Matrix (Fin 2) (Fin 2) R) :=
    Units.continuous_val.comp continuous_subtype_val
  have hi : Continuous fun x : {g : GL (Fin 2) R | g.val 1 0 = 0} => (x.1.val)⁻¹ :=
    (Units.continuous_coe_inv.comp continuous_subtype_val).congr fun x => Matrix.coe_units_inv x.1
  constructor
  · refine (cont_diag (hv.matrix_elem 0 0) (hv.matrix_elem 1 1)).congr fun x => ?_
    show _ = ((triangularDiagonalPart x.1 : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R)
    rw [triangularDiagonalPart, dif_pos (show (x.1 : GL (Fin 2) R).val 1 0 = 0 from x.2)]
  · refine (cont_diag (hi.matrix_elem 0 0) (hi.matrix_elem 1 1)).congr fun x => ?_
    show _ = (↑(triangularDiagonalPart x.1 : GL (Fin 2) R)⁻¹ : Matrix (Fin 2) (Fin 2) R)
    rw [triangularDiagonalPart, dif_pos (show (x.1 : GL (Fin 2) R).val 1 0 = 0 from x.2)]
    rfl
end ring
section glob
variable {F : Type} [Field F] [NumberField F]
def wt0 : Fin 2 → ℤ := fun a => if a ≤ 0 then 1 else 0
theorem eq_unipotentRadical_of_mem {U : Subgroup (AdelicGL2₂ F)} (hU : U ∈ SimpleTraceFormula.AdelicUnipotentRadicals F 2) : U = AutomorphicRepresentationsGL.adelicUnipotentRadical F (Fin 2) wt0 := by
  obtain ⟨c, ⟨b, hb⟩, rfl⟩ := hU
  have : c = 0 := by fin_cases c <;> fin_cases b <;> simp_all
  subst this; rfl
theorem entries_of_mem_unipotentRadical {A : Type} [CommRing A] {M : Matrix (Fin 2) (Fin 2) A} (h : SymplecticTransfer.Rad wt0 M) :
    M 0 0 = 1 ∧ M 1 0 = 0 ∧ M 1 1 = 1 :=
  ⟨by simpa using h 0 0 le_rfl, by simpa using h 1 0 (by simp [wt0]), by simpa using h 1 1 le_rfl⟩
def AdelicDiagonalPart (g : AdelicGL2₂ F) : AdelicGL2₂ F := ((fun w => triangularDiagonalPart (g.1.1 w), fun w => triangularDiagonalPart (g.1.2 w)), triangularDiagonalPart g.2)
def AdelicUpperTriangularSet : Set (AdelicGL2₂ F) := {g | (∀ w, (g.1.1 w).val 1 0 = 0) ∧ (∀ w, (g.1.2 w).val 1 0 = 0) ∧ g.2.val 1 0 = 0}
theorem ent_cont {A X : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace X]
    {f : X → GL (Fin 2) A} (hf : Continuous f) : Continuous fun x => (f x).val 1 0 :=
  (Units.continuous_val.comp hf).matrix_elem 1 0
theorem isClosed_adelicBorel : IsClosed (AdelicUpperTriangularSet (F := F)) := by
  simp only [AdelicUpperTriangularSet, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter fun w => isClosed_eq (ent_cont ((continuous_apply w).comp continuous_fst.fst))
    continuous_const).inter ((isClosed_iInter fun w => isClosed_eq
      (ent_cont ((continuous_apply w).comp continuous_fst.snd)) continuous_const).inter
      (isClosed_eq (ent_cont continuous_snd) continuous_const))
theorem continuousOn_Dg : ContinuousOn (AdelicDiagonalPart (F := F)) AdelicUpperTriangularSet := by
  refine ContinuousOn.prodMk (ContinuousOn.prodMk (continuousOn_pi.2 fun w => ?_) (continuousOn_pi.2 fun w => ?_)) ?_
  · exact continuousOn_diagonalPart₂.comp ((continuous_apply w).comp continuous_fst.fst).continuousOn fun g hg => hg.1 w
  · exact continuousOn_diagonalPart₂.comp ((continuous_apply w).comp continuous_fst.snd).continuousOn fun g hg => hg.2.1 w
  · exact continuousOn_diagonalPart₂.comp continuous_snd.continuousOn fun g hg => hg.2.2
theorem latticeElement_eq (γ : GL (Fin 2) F) (k : ℤ) : el γ k = rationalToAdelicGL₄ F _ γ * scA (aI (Real.log 2) ^ k) := by
  rw [el]; congr 1; exact (map_zpow (AutomorphicRepresentationsGL.scH (K := F) (ι := Fin 2)) _ k).symm
theorem isDiagonalGL2_map_diagonalUnit {A : Type} [CommRing A] (f : F →+* A) (a b : Fˣ) : IsDiagonalGL2 (GeneralLinearGroup.map f (diagonalUnit₄ a b)) := by
  simp [IsDiagonalGL2, diagonalUnit₄]
theorem el_dia_components_diagonal (a b : Fˣ) (k : ℤ) : (∀ w, IsDiagonalGL2 ((el (diagonalUnit₄ a b) k).1.1 w)) ∧ (∀ w, IsDiagonalGL2 ((el (diagonalUnit₄ a b) k).1.2 w)) ∧
    IsDiagonalGL2 (el (diagonalUnit₄ a b) k).2 := by
  rw [latticeElement_eq]
  exact ⟨fun w => isDiagonalGL2_mul (isDiagonalGL2_map_diagonalUnit _ a b) (isDiagonalGL2_scalar _), fun w => isDiagonalGL2_mul (isDiagonalGL2_map_diagonalUnit _ a b) (isDiagonalGL2_scalar _),
    isDiagonalGL2_mul (isDiagonalGL2_map_diagonalUnit _ a b) (isDiagonalGL2_scalar _)⟩
theorem el_dia_mul_mem_Bs_and_Dg_eq (a b : Fˣ) (k : ℤ) {u : AdelicGL2₂ F} (hu : u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical F (Fin 2) wt0) :
    el (diagonalUnit₄ a b) k * u ∈ AdelicUpperTriangularSet ∧ AdelicDiagonalPart (el (diagonalUnit₄ a b) k * u) = el (diagonalUnit₄ a b) k := by
  obtain ⟨h1, h2, h3⟩ := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 hu
  obtain ⟨d1, d2, d3⟩ := el_dia_components_diagonal a b k
  exact ⟨⟨fun w => (diagonalPart_mul_unipotent _ _ (d1 w) (entries_of_mem_unipotentRadical (h1 w))).1, fun w => (diagonalPart_mul_unipotent _ _ (d2 w) (entries_of_mem_unipotentRadical (h2 w))).1,
    (diagonalPart_mul_unipotent _ _ d3 (entries_of_mem_unipotentRadical h3)).1⟩, Prod.ext (Prod.ext (funext fun w => (diagonalPart_mul_unipotent _ _ (d1 w) (entries_of_mem_unipotentRadical (h1 w))).2)
      (funext fun w => (diagonalPart_mul_unipotent _ _ (d2 w) (entries_of_mem_unipotentRadical (h2 w))).2)) (diagonalPart_mul_unipotent _ _ d3 (entries_of_mem_unipotentRadical h3)).2⟩
theorem latticeElement_mem₂ (γ : GL (Fin 2) F) (k : ℤ) : el γ k ∈ ΓA F :=
  mul_mem (Subgroup.mem_sup_left ⟨γ, rfl⟩) (zpow_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)) k)
theorem l2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
theorem latticeElement_diagonal_injective (S : SimpleTraceFormula.Soft F 2) : Function.Injective fun p : Fˣ × Fˣ × ℤ => el (diagonalUnit₄ p.1 p.2.1) p.2.2 := by
  intro p q h
  dsimp only at h
  obtain ⟨r, -, hr⟩ := (S.mem two_pos _ l2 (el (diagonalUnit₄ p.1 p.2.1) p.2.2)).1 (latticeElement_mem₂ _ _)
  have e := (hr (diagonalUnit₄ p.1 p.2.1, p.2.2) rfl).trans (hr (diagonalUnit₄ q.1 q.2.1, q.2.2) h).symm
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  have a := congrArg (fun g : GL (Fin 2) F => g.val 0 0) h1
  have b := congrArg (fun g : GL (Fin 2) F => g.val 1 1) h1
  simp only [diagonalUnit₄] at a b h2
  exact Prod.ext (Units.ext (by simpa using a)) (Prod.ext (Units.ext (by simpa using b)) h2)
theorem finite_torus_meet_compact_mod_unipotentRadical (S : SimpleTraceFormula.Soft F 2) {C : Set (AdelicGL2₂ F)} (hC : IsCompact C) :
    {p : Fˣ × Fˣ × ℤ | ∃ u ∈ AutomorphicRepresentationsGL.adelicUnipotentRadical F (Fin 2) wt0, el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u ∈ C}.Finite := by
  have K : IsCompact (AdelicDiagonalPart '' (C ∩ AdelicUpperTriangularSet)) :=
    (hC.inter_right isClosed_adelicBorel).image_of_continuousOn (continuousOn_Dg.mono Set.inter_subset_right)
  have fin := S.disc two_pos (Real.log 2) l2 _ K
  refine (fin.preimage (latticeElement_diagonal_injective S).injOn).subset fun p ⟨u, hu, hc⟩ => ⟨⟨_, ⟨hc, (el_dia_mul_mem_Bs_and_Dg_eq _ _ _ hu).1⟩,
    (el_dia_mul_mem_Bs_and_Dg_eq _ _ _ hu).2⟩, latticeElement_mem₂ _ _⟩
end glob
end QuaternionJacquetLanglands.DiagonalParts
end
end
section
open scoped Classical ComplexConjugate
open MeasureTheory Filter Matrix NumberField Topology
open AutomorphicRepresentationsGL (GA rationalToAdelicGL₄ scA aI)
open SimpleTraceFormula (AutomorphicKernel)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalParts
variable {F : Type} [Field F] [NumberField F]
theorem algInj : Function.Injective (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) := by
  have : Nontrivial (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := by
    obtain ⟨v⟩ : Nonempty (AdelicSymplecticBasics.Pl F) := by
      obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
      exact ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩⟩
    exact (AutomorphicRepresentationsGL.ev v).domain_nontrivial
  exact (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)).injective
theorem latticeElement_mul (γ γ' : GL (Fin 2) F) (k k' : ℤ) : el γ k * el γ' k' = el (γ * γ') (k + k') := by
  rw [latticeElement_eq, latticeElement_eq, latticeElement_eq, map_mul, _root_.zpow_add, AutomorphicRepresentationsGL.adelicScalar_mul]
  have := AutomorphicRepresentationsGL.adelicScalar_comm (aI (Real.log 2) ^ k) (rationalToAdelicGL₄ F (Fin 2) γ')
  calc _ = rationalToAdelicGL₄ F _ γ * (scA (aI (Real.log 2) ^ k) * rationalToAdelicGL₄ F _ γ') * scA (aI (Real.log 2) ^ k') := by
        simp only [mul_assoc]
    _ = _ := by rw [this]; simp only [mul_assoc]
theorem latticeElement_one : el (1 : GL (Fin 2) F) 0 = 1 := by simp [el]
theorem latticeElement_inv (γ : GL (Fin 2) F) (k : ℤ) : (el γ k)⁻¹ = el γ⁻¹ (-k) :=
  (eq_inv_of_mul_eq_one_right (by rw [latticeElement_mul, mul_inv_cancel, add_neg_cancel, latticeElement_one])).symm
theorem d_ne (γ : GL (Fin 2) F) (h : γ.val 1 0 = 0) : γ.val 0 0 * γ.val 1 1 ≠ 0 := by
  have := (GeneralLinearGroup.det γ).ne_zero
  rwa [GeneralLinearGroup.val_det_apply, det_fin_two, h, mul_zero, sub_zero] at this
theorem inv_apply_one_zero_eq_zero (γ : GL (Fin 2) F) (h : γ.val 1 0 = 0) : (γ⁻¹).val 1 0 = 0 := by
  have h00 := left_ne_zero_of_mul (d_ne γ h)
  have := congrFun₂ (Units.inv_mul γ) 1 0
  simp [Matrix.mul_apply, Fin.sum_univ_two, h, h00] at this
  simpa using this
def RationalBorelTimesPowers : Subgroup (ΓA F) where
  carrier := {s | ∃ γ : GL (Fin 2) F, ∃ k : ℤ, γ.val 1 0 = 0 ∧ s.1 = el γ k}
  one_mem' := ⟨1, 0, by simp, by rw [latticeElement_one]; rfl⟩
  mul_mem' := by
    rintro a b ⟨γ, k, h, ha⟩ ⟨γ', k', h', hb⟩
    exact ⟨γ * γ', k + k', by simp [Matrix.mul_apply, Fin.sum_univ_two, h, h'], by
      rw [Subgroup.coe_mul, ha, hb, latticeElement_mul]⟩
  inv_mem' := by
    rintro a ⟨γ, k, h, ha⟩
    exact ⟨γ⁻¹, -k, inv_apply_one_zero_eq_zero γ h, by rw [Subgroup.coe_inv, ha, latticeElement_inv]⟩
abbrev U0 (F : Type) [Field F] [NumberField F] : Subgroup (AdelicGL2₂ F) := AutomorphicRepresentationsGL.adelicUnipotentRadical F (Fin 2) wt0
theorem tU (S : SimpleTraceFormula.Soft F 2) {t : AdelicGL2₂ F} (ht : t ∈ U0 F) (hg : t ∈ ΓA F) :
    ∃ η : GL (Fin 2) F, η.val 1 0 = 0 ∧ ∃ j, t = el η j := by
  obtain ⟨⟨η, j⟩, e, -⟩ := (S.mem two_pos _ l2 t).1 hg
  refine ⟨η, ?_, j, e⟩
  have h3 := (entries_of_mem_unipotentRadical (AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.1 ht).2.2).2.1
  have e2 : t.2 = GeneralLinearGroup.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) η := by
    rw [show t = el η j from e, latticeElement_eq]; simp [AutomorphicRepresentationsGL.rationalToAdelicGL₄, AutomorphicRepresentationsGL.scA, AutomorphicRepresentationsGL.aI]
  rw [e2] at h3
  exact (map_eq_zero_iff _ algInj).1 (by simpa using h3)
def Φ (S : SimpleTraceFormula.Soft F 2) (pt : (Fˣ × Fˣ × ℤ) × (U0 F).subgroupOf (ΓA F)) : RationalBorelTimesPowers (F := F) :=
  ⟨⟨el (diagonalUnit₄ pt.1.1 pt.1.2.1) pt.1.2.2, latticeElement_mem₂ _ _⟩ * pt.2.1, by
    obtain ⟨η, hη, j, e⟩ := tU S (Subgroup.mem_subgroupOf.1 pt.2.2) pt.2.1.2
    exact ⟨diagonalUnit₄ pt.1.1 pt.1.2.1 * η, pt.1.2.2 + j, by simp [diagonalUnit₄, Matrix.mul_apply, Fin.sum_univ_two, hη], by
      rw [Subgroup.coe_mul, e, latticeElement_mul]⟩⟩
theorem Φ_inj (S : SimpleTraceFormula.Soft F 2) : Function.Injective (Φ S) := by
  rintro ⟨p, t⟩ ⟨p', t'⟩ h
  have h' : el (diagonalUnit₄ p.1 p.2.1) p.2.2 * t.1.1 = el (diagonalUnit₄ p'.1 p'.2.1) p'.2.2 * t'.1.1 :=
    congrArg (fun s : RationalBorelTimesPowers (F := F) => s.1.1) h
  have hp : p = p' := latticeElement_diagonal_injective S (by
    have a := (el_dia_mul_mem_Bs_and_Dg_eq p.1 p.2.1 p.2.2 (Subgroup.mem_subgroupOf.1 t.2)).2
    have b := (el_dia_mul_mem_Bs_and_Dg_eq p'.1 p'.2.1 p'.2.2 (Subgroup.mem_subgroupOf.1 t'.2)).2
    rw [h'] at a; exact a.symm.trans b)
  subst hp
  exact Prod.ext rfl (Subtype.ext (Subtype.ext (mul_left_cancel h')))
theorem radOf {A : Type} [CommRing A] (f : F →+* A) (η : GL (Fin 2) F) (h0 : η.val 0 0 = 1) (h1 : η.val 1 0 = 0)
    (h2 : η.val 1 1 = 1) : SymplecticTransfer.Rad wt0 (GeneralLinearGroup.map f η).val := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [wt0]
theorem Φ_surj (S : SimpleTraceFormula.Soft F 2) : Function.Surjective (Φ S) := by
  rintro ⟨s, γ, k, h, e⟩
  have d := d_ne γ h
  let a := Units.mk0 (γ.val 0 0) (left_ne_zero_of_mul d)
  let b := Units.mk0 (γ.val 1 1) (right_ne_zero_of_mul d)
  let η := (diagonalUnit₄ a b)⁻¹ * γ
  have hv : η.val = !![(γ.val 0 0)⁻¹ * γ.val 0 0, (γ.val 0 0)⁻¹ * γ.val 0 1; 0, (γ.val 1 1)⁻¹ * γ.val 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [η, a, b, diagonalUnit₄, Matrix.mul_apply, Fin.sum_univ_two, h]
  have h0 : η.val 0 0 = 1 := by rw [hv]; simp [left_ne_zero_of_mul d]
  have h1 : η.val 1 0 = 0 := by rw [hv]; simp
  have h2 : η.val 1 1 = 1 := by rw [hv]; simp [right_ne_zero_of_mul d]
  have hη : rationalToAdelicGL₄ F _ η ∈ U0 F := AutomorphicRepresentationsGL.mem_adelicUnipotentRadical.2 ⟨fun w => radOf _ η h0 h1 h2, fun w => radOf _ η h0 h1 h2,
    radOf _ η h0 h1 h2⟩
  refine ⟨((a, b, k), ⟨⟨rationalToAdelicGL₄ F _ η, Subgroup.mem_sup_left ⟨η, rfl⟩⟩, Subgroup.mem_subgroupOf.2 hη⟩),
    Subtype.ext (Subtype.ext ?_)⟩
  show el (diagonalUnit₄ a b) k * rationalToAdelicGL₄ F _ η = s.1
  rw [e, show rationalToAdelicGL₄ F _ η = el η 0 by simp [el], latticeElement_mul, add_zero]
  simp [η]
set_option synthInstance.maxHeartbeats 400000 in
theorem cuspidal_kernel_of_constantTerm_vanishes (S : SimpleTraceFormula.Soft F 2) [SimpleTraceFormula.LG (AdelicGL2₂ F)] [Countable (ΓA F)] {φ : AdelicGL2₂ F → ℂ} (c : Continuous φ)
    (s : HasCompactSupport φ) (h0 : KernelConstantTermVanishes φ) (x : AdelicGL2₂ F) : SymplecticTransfer.Cuspidal (ΓA F) (SimpleTraceFormula.AdelicUnipotentRadicals F 2) (AutomorphicKernel (ΓA F) φ x) := by
  have hΓ : ∀ Q : Set (AdelicGL2₂ F), IsCompact Q → (Q ∩ (ΓA F : Set (AdelicGL2₂ F))).Finite := S.disc two_pos _ l2
  intro U hU ν E q g
  have hc : IsClosed (U : Set (AdelicGL2₂ F)) := S.closed U hU
  have h0U := h0 U hU ν q.1
  have hU0 := eq_unipotentRadical_of_mem hU
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := q.1
  obtain ⟨Fi, hF⟩ := SimpleTraceFormula.SimpleTraceFormulaKernel.exists_finset_vanishing_of_isCompact hΓ s (isCompact_singleton (x := x⁻¹))
    (hK.image (continuous_subtype_val.mul (continuous_const (y := g))))
  have hE := ae_restrict_mem₀ q.2.1.nullMeasurableSet
  have z : ∀ δ ∉ Fi, ∫ u in E, φ (x⁻¹ * δ * (u.1 * g)) ∂ν = 0 := fun δ hδ =>
    integral_eq_zero_of_ae (hE.mono fun u hu => hF _ rfl _ ⟨u, hEK hu, rfl⟩ δ hδ)
  rw [integral_congr_ae (f := fun u : U => AutomorphicKernel (ΓA F) φ x (u.1 * g))
    (g := fun u => ∑ δ ∈ Fi, φ (x⁻¹ * δ * (u.1 * g)))
    (hE.mono fun u hu => tsum_eq_sum (hF _ rfl _ ⟨u, hEK hu, rfl⟩)),
    integral_finsetSum _ fun (δ : ΓA F) _ => LocalHarmonicAnalysis.q_int q (φ := fun t => φ (x⁻¹ * δ * t)) (c.comp (continuous_const_mul _)) g,
    ← tsum_eq_sum (L := .unconditional _) z]
  have sc : Summable fun δ : ΓA F => ∫ u in E, φ (x⁻¹ * δ * (u.1 * g)) ∂ν := summable_of_ne_finset_zero z
  refine SimpleTraceFormula.SimpleTraceFormulaKernel.sum_coset RationalBorelTimesPowers sc fun r => ?_
  have hi : Function.Injective fun pt => r * ((Φ S pt : RationalBorelTimesPowers (F := F)) : ΓA F) :=
    (mul_right_injective r).comp (Subtype.val_injective.comp (Φ_inj S))
  have sr : Summable fun pt : (Fˣ × Fˣ × ℤ) × (U0 F).subgroupOf (ΓA F) =>
      ∫ u in E, φ (x⁻¹ * ((r * (Φ S pt : ΓA F) : ΓA F) : AdelicGL2₂ F) * (u.1 * g)) ∂ν := sc.comp_injective hi
  refine (Equiv.tsum_eq (Equiv.ofBijective (Φ S) ⟨Φ_inj S, Φ_surj S⟩) (fun s : RationalBorelTimesPowers (F := F) =>
    ∫ u in E, φ (x⁻¹ * ((r * (s : ΓA F) : ΓA F) : AdelicGL2₂ F) * (u.1 * g)) ∂ν)).symm.trans ?_
  refine (sr.tsum_prod).trans ?_
  have : Countable ((ΓA F).subgroupOf U) := (Function.Injective.countable
    (f := fun t : (ΓA F).subgroupOf U => (⟨t.1.1, t.2⟩ : ΓA F)) fun a b e =>
      Subtype.ext (Subtype.ext (congrArg (fun t : ΓA F => t.1) e)))
  have hm : ∀ a : AdelicGL2₂ F, a ∈ U ↔ a ∈ U0 F := fun a => by rw [hU0]
  let e : (ΓA F).subgroupOf U ≃ (U0 F).subgroupOf (ΓA F) := ⟨fun t => ⟨⟨t.1.1, t.2⟩,
      Subgroup.mem_subgroupOf.2 ((hm _).1 t.1.2)⟩,
    fun t => ⟨⟨t.1.1, (hm _).2 t.2⟩, t.1.2⟩, fun _ => rfl, fun _ => rfl⟩
  refine (tsum_congr fun p => ?_).trans (h0U (x⁻¹ * r) g)
  have cs : HasCompactSupport fun u : U => φ (x⁻¹ * r * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1 * g) :=
    (s.comp_homeomorph ((Homeomorph.mulLeft (x⁻¹ * r * el (diagonalUnit₄ p.1 p.2.1) p.2.2)).trans
      (Homeomorph.mulRight g))).comp_isClosedEmbedding hc.isClosedEmbedding_subtypeVal
  rw [q.2.1.integral_eq_tsum'' _ (Continuous.integrable_of_hasCompactSupport (by fun_prop) cs)]
  refine (e.tsum_eq _).symm.trans (tsum_congr fun t => integral_congr_ae (.of_forall fun u => congrArg φ ?_))
  show x⁻¹ * (r.1 * (el (diagonalUnit₄ p.1 p.2.1) p.2.2 * t.1.1)) * (u.1 * g) =
    x⁻¹ * r * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * (t.1.1 * u.1) * g
  simp only [mul_assoc]
theorem conj_kernel_mem_cuspidalL2 (S : SimpleTraceFormula.Soft F 2) [SimpleTraceFormula.LG (AdelicGL2₂ F)] [Countable (ΓA F)] {μ : Measure (AdelicGL2₂ F)} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {D : Set (AdelicGL2₂ F)}
    (hD : IsFundamentalDomain (ΓA F) D μ) {φ : AdelicGL2₂ F → ℂ} (c : Continuous φ) (s : HasCompactSupport φ) (h0 : KernelConstantTermVanishes φ)
    (x : AdelicGL2₂ F) : (fun y => conj (AutomorphicKernel (ΓA F) φ x y)) ∈ SymplecticTransfer.C2 (ΓA F) (SimpleTraceFormula.AdelicUnipotentRadicals F 2) μ D := by
  have hΓ : ∀ Q : Set (AdelicGL2₂ F), IsCompact Q → (Q ∩ (ΓA F : Set (AdelicGL2₂ F))).Finite := S.disc two_pos _ l2
  have hf : μ D < ⊤ := (S.fd two_pos _ l2 μ inferInstance).2 D hD
  have : IsFiniteMeasure (μ.restrict D) := ⟨by simpa using hf⟩
  have ct := Complex.continuous_conj.comp (SimpleTraceFormula.SimpleTraceFormulaKernel.continuous_Kr hΓ c s x)
  obtain ⟨C, hC⟩ := SimpleTraceFormula.SimpleTraceFormulaKernel.exists_norm_Kr_le hΓ c s x
  exact ⟨ct, fun γ hγ y => congrArg _ (UnitaryTraceComparison.Tr.K_r φ hγ x y), .of_bound ct.aestronglyMeasurable C
    (.of_forall fun y => by rw [Complex.norm_conj]; exact hC y),
    fun U hU ν E q g => by rw [integral_conj, cuspidal_kernel_of_constantTerm_vanishes S c s h0 x U hU ν E q g, map_zero]⟩
end QuaternionJacquetLanglands.DiagonalParts
end
end
section
open scoped Classical ComplexConjugate Pointwise
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (AutomorphicKernel cv)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace QuaternionJacquetLanglands.DiagonalParts
section abs
variable {H P : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [SimpleTraceFormula.LG H]
theorem tsum_integral_integral_translates_eq_zero (μ : Measure H) [μ.IsHaarMeasure] {U : Subgroup H} (hU : IsClosed (U : Set H)) (ν : Measure U)
    [ν.IsHaarMeasure] (e : P → H) (fin : ∀ C : Set H, IsCompact C → {p | ∃ u ∈ U, e p * u ∈ C}.Finite)
    {φ w : H → ℂ} (cφ : IsContinuousCompactSupport₈ φ) (cw : IsContinuousCompactSupport₈ w) {A B : H → H} (cA : Continuous A) (cB : Continuous B)
    (h0 : ∀ h, ∑' p, ∫ u, φ (A h * e p * u.1 * B h) ∂ν = 0) :
    ∑' p, ∫ u, ∫ h, w h * φ (A h * e p * u.1 * B h) ∂μ ∂ν = 0 := by
  have : LocallyCompactSpace U := hU.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have Kw : IsCompact (tsupport w) := cw.2
  have hC : IsCompact (((A '' tsupport w)⁻¹ * tsupport φ) * (B '' tsupport w)⁻¹) :=
    ((Kw.image cA).inv.mul cφ.2).mul (Kw.image cB).inv
  set C := ((A '' tsupport w)⁻¹ * tsupport φ) * (B '' tsupport w)⁻¹ with hCd
  have mem : ∀ p h (u : U), h ∈ tsupport w → φ (A h * e p * u.1 * B h) ≠ 0 → e p * u.1 ∈ C := fun p h u hh n => by
    have h1 : (A h)⁻¹ ∈ (A '' tsupport w)⁻¹ := Set.inv_mem_inv.2 ⟨h, hh, rfl⟩
    have h2 : (B h)⁻¹ ∈ (B '' tsupport w)⁻¹ := Set.inv_mem_inv.2 ⟨h, hh, rfl⟩
    have := Set.mul_mem_mul (Set.mul_mem_mul h1 (subset_tsupport φ n)) h2
    convert this using 1
    simp only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left]
  set Pf := (fin C hC).toFinset with hPf
  have z : ∀ p ∉ Pf, ∀ h ∈ tsupport w, ∀ u : U, φ (A h * e p * u.1 * B h) = 0 := fun p hp h hh u =>
    not_not.1 fun n => hp ((Set.Finite.mem_toFinset _).2 ⟨u.1, u.2, mem p h u hh n⟩)
  have z' : ∀ p ∉ Pf, ∀ h (u : U), w h * φ (A h * e p * u.1 * B h) = 0 := fun p hp h u => by
    by_cases hh : h ∈ tsupport w
    · rw [z p hp h hh u, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]
  have int : ∀ p, Integrable (Function.uncurry fun (u : U) h => w h * φ (A h * e p * u.1 * B h)) (ν.prod μ) := fun p => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (cw.1.comp continuous_snd).mul (cφ.1.comp
        ((((cA.comp continuous_snd).mul continuous_const).mul (continuous_subtype_val.comp continuous_fst)).mul
          (cB.comp continuous_snd)))
    · have K1 : IsCompact ((Subtype.val : U → H) ⁻¹' ({(e p)⁻¹} * C)) :=
        hU.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_singleton.mul hC)
      refine HasCompactSupport.intro (K1.prod Kw) fun x hx => ?_
      by_cases hh : x.2 ∈ tsupport w
      · by_cases n : φ (A x.2 * e p * x.1.1 * B x.2) = 0
        · simp [Function.uncurry, n]
        · exact absurd ⟨⟨_, rfl, _, mem p x.2 x.1 hh n, by simp⟩, hh⟩ hx
      · simp [Function.uncurry, image_eq_zero_of_notMem_tsupport hh]
  rw [tsum_eq_sum (s := Pf) fun p hp => by simp [z' p hp]]
  have sw : ∀ p, ∫ u, ∫ h, w h * φ (A h * e p * u.1 * B h) ∂μ ∂ν =
      ∫ h, w h * ∫ u, φ (A h * e p * u.1 * B h) ∂ν ∂μ := fun p => by
    rw [integral_integral_swap (int p)]
    exact integral_congr_ae (.of_forall fun h => integral_const_mul _ _)
  have ih : ∀ p, Integrable (fun h => w h * ∫ u, φ (A h * e p * u.1 * B h) ∂ν) μ := fun p =>
    (int p).integral_prod_right.congr (.of_forall fun h => by
      show ∫ u : U, w h * φ (A h * e p * u.1 * B h) ∂ν = _
      exact integral_const_mul _ _)
  rw [Finset.sum_congr rfl fun p _ => sw p, ← integral_finsetSum _ fun p _ => ih p]
  refine integral_eq_zero_of_ae (.of_forall fun h => ?_)
  show ∑ p ∈ Pf, w h * ∫ u, φ (A h * e p * u.1 * B h) ∂ν = 0
  by_cases hh : h ∈ tsupport w
  · rw [← Finset.mul_sum, ← tsum_eq_sum (L := .unconditional _) (s := Pf) fun p hp => by simp [z p hp h hh], h0, mul_zero]
  · simp [image_eq_zero_of_notMem_tsupport hh]
end abs
section glob
variable {F : Type} [Field F] [NumberField F] [SimpleTraceFormula.LG (AdelicGL2₂ F)] {μ : Measure (AdelicGL2₂ F)} [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] {φ : AdelicGL2₂ F → ℂ}
theorem finite_latticeElement_mul_unipotent_mem_compact (S : SimpleTraceFormula.Soft F 2) {U : Subgroup (AdelicGL2₂ F)} (hU : U ∈ SimpleTraceFormula.AdelicUnipotentRadicals F 2) (C : Set (AdelicGL2₂ F)) (hC : IsCompact C) :
    {p : Fˣ × Fˣ × ℤ | ∃ u ∈ U, el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u ∈ C}.Finite := by
  rw [eq_unipotentRadical_of_mem hU]; exact finite_torus_meet_compact_mod_unipotentRadical S hC
theorem kernelConstantTermVanishes_convolution_left (S : SimpleTraceFormula.Soft F 2) (cφ : IsContinuousCompactSupport₈ φ) (h0 : KernelConstantTermVanishes φ) {a : AdelicGL2₂ F → ℂ} (ca : IsContinuousCompactSupport₈ a) : KernelConstantTermVanishes (cv μ a φ) := by
  intro U hU ν hν x y
  have := tsum_integral_integral_translates_eq_zero μ (S.closed U hU) ν (fun p : Fˣ × Fˣ × ℤ => el (diagonalUnit₄ p.1 p.2.1) p.2.2) (finite_latticeElement_mul_unipotent_mem_compact S hU) cφ ca
    (A := fun h => h⁻¹ * x) (B := fun _ => y) (by fun_prop) continuous_const fun h => h0 U hU ν hν (h⁻¹ * x) y
  refine (tsum_congr fun p => integral_congr_ae (.of_forall fun u => ?_)).trans this
  refine integral_congr_ae (.of_forall fun h => ?_)
  show a h * φ (h⁻¹ * (x * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1 * y)) = a h * φ (h⁻¹ * x * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1 * y)
  simp only [mul_assoc]
theorem kernelConstantTermVanishes_convolution_right (S : SimpleTraceFormula.Soft F 2) (cφ : IsContinuousCompactSupport₈ φ) (h0 : KernelConstantTermVanishes φ) {a : AdelicGL2₂ F → ℂ} (ca : IsContinuousCompactSupport₈ a) : KernelConstantTermVanishes (cv μ φ a) := by
  intro U hU ν hν x y
  have cw : IsContinuousCompactSupport₈ fun h : AdelicGL2₂ F => a (h⁻¹ * y) := ⟨ca.1.comp (continuous_inv.mul continuous_const),
    ca.2.comp_homeomorph ((Homeomorph.inv _).trans (Homeomorph.mulRight y))⟩
  have := tsum_integral_integral_translates_eq_zero μ (S.closed U hU) ν (fun p : Fˣ × Fˣ × ℤ => el (diagonalUnit₄ p.1 p.2.1) p.2.2) (finite_latticeElement_mul_unipotent_mem_compact S hU) cφ cw
    (A := fun _ => x) (B := fun h => h) continuous_const continuous_id fun h => h0 U hU ν hν x h
  refine (tsum_congr fun p => integral_congr_ae (.of_forall fun u => ?_)).trans this
  show ∫ h, φ h * a (h⁻¹ * (x * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1 * y)) ∂μ = _
  rw [← integral_mul_left_eq_self _ (x * el (diagonalUnit₄ p.1 p.2.1) p.2.2 * u.1)]
  refine integral_congr_ae (.of_forall fun h => ?_)
  show φ _ * a _ = a _ * φ _
  rw [mul_comm]
  congr 2
  group
end glob
end QuaternionJacquetLanglands.DiagonalParts
namespace QuaternionJacquetLanglands
theorem lv1 (hS : SimpleTraceFormula.AdelicGroupProperties) : KernelCuspidality := by
  intro F _ _ _ _ _ m _ D hD φ hφ h0
  have S := hS F 2
  have := m.hμ
  exact ⟨fun x => DiagonalParts.conj_kernel_mem_cuspidalL2 S hD hφ.1 hφ.2 h0 x, fun z U hU ν hν x y => by
      simpa only [mul_assoc] using h0 U hU ν hν (z * x) y,
    fun a ha => ⟨DiagonalParts.kernelConstantTermVanishes_convolution_left S hφ h0 ha, DiagonalParts.kernelConstantTermVanishes_convolution_right S hφ h0 ha⟩⟩
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Topology
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC HasTr IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ finiteRankTrace₃)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace QuaternionSpectralTraces

section lin
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
theorem finiteRankTrace_eq_trace_of_injective (T : Module.End ℂ E) (ι : V →ₗ[ℂ] E) (hi : Function.Injective ι) (S : Module.End ℂ V)
    (hT : ∀ v, T (ι v) = ι (S v)) (hR : ∀ x, T x ∈ LinearMap.range ι) : finiteRankTrace₃ T = LinearMap.trace ℂ V S := by
  have le : LinearMap.range T ≤ LinearMap.range ι := by rintro _ ⟨x, rfl⟩; exact hR x
  have : FiniteDimensional ℂ (LinearMap.range ι) := LinearMap.finiteDimensional_range ι
  have := Submodule.finiteDimensional_of_le le
  have h1 : finiteRankTrace₃ T = LinearMap.trace ℂ (LinearMap.range ι) (T.restrict fun x _ => hR x) :=
    LinearMap.trace_comp_comm' (Submodule.inclusion le) (T.rangeRestrict ∘ₗ (LinearMap.range ι).subtype)
  rw [h1, ← LinearMap.trace_conj' S (LinearEquiv.ofInjective ι hi)]
  congr 1
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := (LinearEquiv.ofInjective ι hi).surjective y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  simp [LinearMap.restrict_apply, hT]
end lin

section top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
theorem continuous_of_right_invariant_open {K : Subgroup G} (hK : IsOpen (K : Set G)) {X : Type} [TopologicalSpace X] {ψ : G → X}
    (h : ∀ k ∈ K, ∀ x, ψ (x * k) = ψ x) : Continuous ψ := continuous_iff_continuousAt.2 fun x => by
  have t : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by simpa using (continuous_const_mul x⁻¹).tendsto x
  refine (continuousAt_const (y := ψ x)).congr ?_
  filter_upwards [t.eventually (hK.mem_nhds K.one_mem)] with y hy
  rw [← h _ hy x, mul_inv_cancel_left]
end top

theorem doubleCosetFunction_one_eq_indicator {G : Type} [Group G] (K : Subgroup G) : doubleCosetIndicator₄ K 1 = (K : Set G).indicator 1 := by
  funext x
  unfold SimpleTraceFormula.doubleCosetIndicator₄
  by_cases h : x ∈ K
  · rw [Set.indicator_of_mem (show x ∈ (K : Set G) from h), if_pos ⟨x, h, 1, K.one_mem, by rw [mul_one, mul_one]⟩]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ (K : Set G) from h), if_neg]
    rintro ⟨a, ha, b, hb, rfl⟩
    exact h (by simpa using K.mul_mem ha hb)

theorem ex_bump : ∃ b : ℝ → ℂ, Continuous b ∧ HasCompactSupport b ∧ ∫ s, b s = 1 := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun s => (φ.normed volume s : ℂ), Complex.continuous_ofReal.comp φ.continuous_normed,
    φ.hasCompactSupport_normed.comp_left Complex.ofReal_zero, ?_⟩
  rw [integral_complex_ofReal, φ.integral_normed]
  simp

variable {F : Type} [Field F] [NumberField F]

def eH : RealCenterTimesFiniteGL2 F ≃ₜ (RP F → ℝ) × FiniteAdelicGL2 F where
  toFun g := (g.1.toAdd, g.2)
  invFun p := (Multiplicative.ofAdd p.1, p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_toAdd.comp continuous_fst).prodMk continuous_snd
  continuous_invFun := (continuous_ofAdd.comp continuous_fst).prodMk continuous_snd

theorem continuousCompactSupport_quaternionPureTensor [LG (FiniteAdelicGL2 F)] {a : RP F → ℝ → ℂ} {f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (hf : IsContinuousCompactSupport₈ f) :
    IsContinuousCompactSupport₈ (quaternionPureTensor a f) := by
  have hG : IsContinuousCompactSupport₈ fun p : (RP F → ℝ) × FiniteAdelicGL2 F => (∏ w, a w (p.1 w)) * f p.2 := by
    refine ⟨(continuous_finsetProd _ fun w _ => (ha w).1.comp ((continuous_apply w).comp continuous_fst)).mul
      (hf.1.comp continuous_snd), HasCompactSupport.intro
        ((isCompact_univ_pi fun w => (ha w).2.isCompact).prod hf.2.isCompact) ?_⟩
    rintro ⟨s, h⟩ hp
    simp only [Set.mem_prod, Set.mem_univ_pi, not_and_or, not_forall] at hp
    rcases hp with ⟨w, hw⟩ | hh
    · rw [Finset.prod_eq_zero (Finset.mem_univ w) (image_eq_zero_of_notMem_tsupport (f := a w) hw), zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport (f := f) hh, mul_zero]
  exact ⟨hG.1.comp eH.continuous, hG.2.comp_homeomorph eH⟩

theorem integral_quaternionPureTensor [LG (RealCenterTimesFiniteGL2 F)] [LG (FiniteAdelicGL2 F)] (m : CompatibleHaarMeasures F) (a : RP F → ℝ → ℂ) (f : FiniteAdelicGL2 F → ℂ) :
    ∫ g, quaternionPureTensor a f g ∂m.μ' = (∏ w, ∫ s, a w s) * ∫ h, f h ∂m.mf := by
  have := m.hf
  have : SigmaCompactSpace (FiniteAdelicGL2 F) := inferInstance
  have : SigmaFinite m.mf := inferInstance
  have e : MeasurableEmbedding (eH (F := F)) := eH.toMeasurableEquiv.measurableEmbedding
  have h1 := e.integral_map (μ := m.μ') (fun p : (RP F → ℝ) × FiniteAdelicGL2 F => (∏ w, a w (p.1 w)) * f p.2)
  have h2 : m.μ'.map eH = (volume : Measure (RP F → ℝ)).prod m.mf := m.pr'
  rw [h2] at h1
  rw [← integral_fintype_prod_volume_eq_prod, ← integral_prod_mul]
  exact h1.symm

section eK
variable [LG (FiniteAdelicGL2 F)] {mf : Measure (FiniteAdelicGL2 F)} [mf.IsHaarMeasure] {K : Subgroup (FiniteAdelicGL2 F)}
theorem continuousCompactSupport_normalizedIndicator (hK : IsCompactOpenSubgroup K) : IsContinuousCompactSupport₈ (eK mf K) := by
  refine ⟨continuous_of_right_invariant_open hK.1 fun k hk x => ?_, HasCompactSupport.intro hK.2 fun x hx => ?_⟩
  · simp only [eK, doubleCosetFunction_one_eq_indicator, Set.indicator, SetLike.mem_coe, K.mul_mem_cancel_right hk, Pi.one_apply]
  · simp [eK, doubleCosetFunction_one_eq_indicator, Set.indicator_of_notMem hx]

theorem integral_normalizedIndicator (hK : IsCompactOpenSubgroup K) : ∫ h, eK mf K h ∂mf = 1 := by
  have hp : 0 < mf.real K := ENNReal.toReal_pos (hK.1.measure_pos mf ⟨1, K.one_mem⟩).ne' hK.2.measure_lt_top.ne
  simp only [eK]
  rw [integral_div, doubleCosetFunction_one_eq_indicator, show (K : Set (FiniteAdelicGL2 F)).indicator (1 : FiniteAdelicGL2 F → ℂ) = (K : Set (FiniteAdelicGL2 F)).indicator fun _ => (1 : ℂ)
    from rfl, integral_indicator_const (1 : ℂ) hK.1.measurableSet, Complex.real_smul, mul_one,
    div_self (Complex.ofReal_ne_zero.2 hp.ne')]

theorem mem_of_normalizedIndicator_ne_zero (x : FiniteAdelicGL2 F) (hx : eK mf K x ≠ 0) : x ∈ K := by
  by_contra h
  exact hx (by simp [eK, doubleCosetFunction_one_eq_indicator, Set.indicator_of_notMem (show x ∉ (K : Set (FiniteAdelicGL2 F)) from h)])
end eK
end QuaternionSpectralTraces
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Topology
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC HasTr IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ finiteRankTrace₃)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace QuaternionSpectralTraces
variable {F : Type} [Field F] [NumberField F] (Q : Quat F)

def lift (ψ : FiniteAdelicGL2 F → ℂ) (g : RealCenterTimesFiniteGL2 F) : ℂ := ψ g.2

theorem snd_mem {γ : RealCenterTimesFiniteGL2 F} (h : γ ∈ Q.ΓD) : γ.2 ∈ Q.Γ := by
  have : Q.rat.range ⊔ Subgroup.zpowers (aD F (Real.log 2)) ≤ Q.Γ.comap (MonoidHom.snd _ _) :=
    sup_le (by rintro _ ⟨d, rfl⟩; exact ⟨d, rfl⟩)
      ((Subgroup.zpowers_le).2 (show (aD F (Real.log 2)).2 ∈ Q.Γ from Q.Γ.one_mem))
  exact this h

theorem rat_mem (d : Q.Dˣ) : Q.rat d ∈ Q.ΓD :=
  Subgroup.mem_sup_left (show Q.rat d ∈ Q.rat.range from ⟨d, rfl⟩)

variable [LG (RealCenterTimesFiniteGL2 F)] [Countable Q.ΓD] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ'] {D : Set (RealCenterTimesFiniteGL2 F)}

theorem lift_mem [LG (FiniteAdelicGL2 F)] {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) (hA : ∃ A, IsCompact A ∧ D ⊆ A)
    {ψ : FiniteAdelicGL2 F → ℂ} (hψ : ψ ∈ FormsOfLevel₃ Q.Γ ℂ K) : lift ψ ∈ LocalHarmonicAnalysis.C2S Q.ΓD m.μ' D ∅ := by
  obtain ⟨A, hA, hDA⟩ := hA
  have hψ' : (∀ γ ∈ Q.Γ, ∀ x, ψ (γ * x) = ψ x) ∧ ∀ k ∈ K, ∀ x, ψ (x * k) = ψ x := hψ
  have c : Continuous (lift ψ) := (continuous_of_right_invariant_open hK.1 hψ'.2).comp continuous_snd
  obtain ⟨C, hC⟩ := hA.exists_bound_of_continuousOn c.continuousOn
  have : IsFiniteMeasure (m.μ'.restrict A) := ⟨by rw [Measure.restrict_apply_univ]; exact hA.measure_lt_top⟩
  show Continuous (lift ψ) ∧ (∀ γ ∈ Q.ΓD, ∀ g, lift ψ (γ * g) = lift ψ g) ∧ MemLp (lift ψ) 2 (m.μ'.restrict D) ∧
    SymplecticTransfer.Cuspidal Q.ΓD ∅ (lift ψ)
  refine ⟨c, fun γ hγ g => hψ'.1 _ (snd_mem Q hγ) g.2, ?_, ?_⟩
  · exact (MemLp.of_bound c.aestronglyMeasurable C
      ((ae_restrict_iff' hA.measurableSet).2 (.of_forall hC))).mono_measure (Measure.restrict_mono hDA le_rfl)
  · intro U hU
    exact absurd hU (Set.notMem_empty U)

variable (hD : IsFundamentalDomain Q.ΓD D m.μ')

def LiftToContinuousForms [LG (FiniteAdelicGL2 F)] {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) (hA : ∃ A, IsCompact A ∧ D ⊆ A) :
    FormsOfLevel₃ Q.Γ ℂ K →ₗ[ℂ] LocalHarmonicAnalysis.C2S Q.ΓD m.μ' D ∅ where
  toFun ψ := ⟨lift ψ.1, lift_mem Q m hK hA ψ.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def iota [LG (FiniteAdelicGL2 F)] {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) (hA : ∃ A, IsCompact A ∧ D ⊆ A) :
    FormsOfLevel₃ Q.Γ ℂ K →ₗ[ℂ] (LC ∅ hD).E :=
  EisensteinContinuation.N.jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) ∘ₗ LiftToContinuousForms Q m hK hA

theorem iota_inj [LG (FiniteAdelicGL2 F)] {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) (hA : ∃ A, IsCompact A ∧ D ⊆ A) :
    Function.Injective (iota Q m hD hK hA) := by
  intro ψ ψ' h
  have := congrArg Subtype.val (EisensteinContinuation.N.hilbertEmbedding_injective (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD h)
  exact Subtype.ext (funext fun x => congrFun this (1, x))

theorem fixed [LG (FiniteAdelicGL2 F)] (hADM : SimpleTraceFormula.AdmissibleTestFunctions) (hfin : m.μ' D < ⊤)
    (hdisc : ∀ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A → (A ∩ (Q.ΓD : Set (RealCenterTimesFiniteGL2 F))).Finite) {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K)
    (hA : ∃ A, IsCompact A ∧ D ⊆ A) (x : (LC ∅ hD).E) (hz : ∀ s, (LC ∅ hD).ρ (s, 1) x = x)
    (hk : ∀ k ∈ K, (LC ∅ hD).ρ (1, k) x = x) : ∃ ψ, x = iota Q m hD hK hA ψ := by
  have := m.hf
  have hadm := hADM (RealCenterTimesFiniteGL2 F) Q.ΓD m.μ' D ∅ hD hfin hdisc
  obtain ⟨b, bc, bs, bi⟩ := ex_bump
  set Ψ := quaternionPureTensor (fun _ => b) (eK m.mf K) with hΨd
  have hΨ : IsContinuousCompactSupport₈ Ψ := continuousCompactSupport_quaternionPureTensor (fun _ => ⟨bc, bs⟩) (continuousCompactSupport_normalizedIndicator hK)
  have hop : Op (LC ∅ hD) m.μ' Ψ x = x := by
    have hi : Integrable Ψ m.μ' := hΨ.1.integrable_of_hasCompactSupport hΨ.2
    rw [SimpleTraceFormula.Op, dif_pos hi]
    show ∫ g, Ψ g • (LC ∅ hD).ρ g x ∂m.μ' = x
    have e : ∀ g, Ψ g • (LC ∅ hD).ρ g x = Ψ g • x := fun g => by
      by_cases h : Ψ g = 0
      · simp [h]
      · have hk' : g.2 ∈ K := mem_of_normalizedIndicator_ne_zero (mf := m.mf) g.2 fun e => h (by simp [hΨd, quaternionPureTensor, e])
        rw [show g = (g.1, 1) * (1, g.2) from Prod.ext (mul_one g.1).symm (one_mul g.2).symm, LocalHarmonicAnalysis.UnitaryContinuousRep.mul,
          hk _ hk', hz]
    rw [integral_congr_ae (.of_forall e), integral_smul_const, hΨd, integral_quaternionPureTensor, bi, Finset.prod_const_one, one_mul,
      integral_normalizedIndicator hK, one_smul]
  obtain ⟨f, ef, -⟩ := (hadm.2.2.2.2.2.1 hA Ψ hΨ.1 hΨ.2).2 x
  rw [hop] at ef
  have inv : ∀ z, (LC ∅ hD).ρ z x = x → ∀ g, f.1 (g * z) = f.1 g := fun z hz g => by
    have h1 : EisensteinContinuation.N.π0 (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) z (EisensteinContinuation.N.jH _ f) = EisensteinContinuation.N.jH _ f := by rw [ef]; exact hz
    rw [EisensteinContinuation.N.π0_j _ hD] at h1
    exact congrFun (congrArg Subtype.val (EisensteinContinuation.N.hilbertEmbedding_injective _ hD h1)) g
  have hf : f.1 ∈ SymplecticTransfer.C2 Q.ΓD ∅ m.μ' D := f.2
  have hl : f.1 = lift fun h => f.1 (1, h) := funext fun g => by
    have := inv (g.1, 1) (hz _) (1, g.2)
    rw [show ((1 : Multiplicative (RP F → ℝ)), g.2) * (g.1, 1) = g from
      Prod.ext (one_mul g.1) (mul_one g.2)] at this
    exact this
  refine ⟨⟨fun h => f.1 (1, h), fun γ hγ h => ?_, fun k hk' h => ?_⟩, ?_⟩
  · obtain ⟨d, rfl⟩ := hγ
    have e1 := hf.2.1 _ (rat_mem Q d) (1, h)
    have e2 := inv ((Q.rat d).1, 1) (hz _) (1, Q.u d * h)
    rw [show ((1 : Multiplicative (RP F → ℝ)), Q.u d * h) * ((Q.rat d).1, 1) = Q.rat d * (1, h) from
      Prod.ext (by simp) (by simp; rfl)] at e2
    exact e2.symm.trans e1
  · have := inv (1, k) (hk k hk') (1, h)
    rw [show ((1 : Multiplicative (RP F → ℝ)), h) * (1, k) = (1, h * k) from Prod.ext (one_mul 1) rfl] at this
    exact this
  · rw [← ef]
    exact congrArg (EisensteinContinuation.N.jH _) (Subtype.ext hl)
end QuaternionSpectralTraces
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Topology
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure Op LC HasTr IsLocallyConstantCompactSupport₂ BiInv doubleCosetIndicator₄ finiteRankTrace₃)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
namespace QuaternionSpectralTraces
variable {F : Type} [Field F] [NumberField F] (Q : Quat F)

theorem sum_cc {X J : Type} [TopologicalSpace X] [Fintype J] {g : J → X → ℂ} (hc : ∀ j, IsContinuousCompactSupport₈ (g j)) : IsContinuousCompactSupport₈ (∑ j, g j) := by
  refine ⟨?_, HasCompactSupport.finset_sum fun j _ => (hc j).2⟩
  rw [show (∑ j, g j) = fun x => ∑ j, g j x from funext fun x => Finset.sum_apply _ _ _]
  exact continuous_finsetSum _ fun j _ => (hc j).1

section B
variable [LG (FiniteAdelicGL2 F)] (mf : Measure (FiniteAdelicGL2 F)) [mf.IsHaarMeasure] {K : Subgroup (FiniteAdelicGL2 F)}

theorem integrable_mul_formsOfLevel_translate (hK : IsCompactOpenSubgroup K) {f : FiniteAdelicGL2 F → ℂ} (hf : IsLocallyConstantCompactSupport₂ f ∧ BiInv K f) {ψ : FiniteAdelicGL2 F → ℂ} (hψ : ψ ∈ FormsOfLevel₃ Q.Γ ℂ K) (x : FiniteAdelicGL2 F) :
    Integrable (fun h => f h * ψ (x * h)) mf := by
  have hψ' : (∀ γ ∈ Q.Γ, ∀ x, ψ (γ * x) = ψ x) ∧ ∀ k ∈ K, ∀ x, ψ (x * k) = ψ x := hψ
  exact (hf.1.1.continuous.mul ((continuous_of_right_invariant_open hK.1 hψ'.2).comp (continuous_const_mul x))).integrable_of_hasCompactSupport
    hf.1.2.mul_right

def LevelConvolutionOperator (hK : IsCompactOpenSubgroup K) {f : FiniteAdelicGL2 F → ℂ} (hf : IsLocallyConstantCompactSupport₂ f ∧ BiInv K f) : FormsOfLevel₃ Q.Γ ℂ K →ₗ[ℂ] FormsOfLevel₃ Q.Γ ℂ K where
  toFun ψ := ⟨fun x => ∫ h, f h * ψ.1 (x * h) ∂mf, by
    have hψ' : (∀ γ ∈ Q.Γ, ∀ x, ψ.1 (γ * x) = ψ.1 x) ∧ ∀ k ∈ K, ∀ x, ψ.1 (x * k) = ψ.1 x := ψ.2
    refine ⟨fun γ hγ x => by simp only [mul_assoc, hψ'.1 γ hγ], fun k hk x => ?_⟩
    have e : ∀ h, f (k * h) = f h := fun h => (hf.2 k hk h).1
    calc ∫ h, f h * ψ.1 (x * k * h) ∂mf = ∫ h, f (k * h) * ψ.1 (x * (k * h)) ∂mf := by simp only [mul_assoc, e]
      _ = _ := integral_mul_left_eq_self (fun h => f h * ψ.1 (x * h)) k⟩
  map_add' ψ ψ' := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_add, Pi.add_apply, mul_add]
    exact integral_add (integrable_mul_formsOfLevel_translate Q mf hK hf ψ.2 x) (integrable_mul_formsOfLevel_translate Q mf hK hf ψ'.2 x))
  map_smul' c ψ := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ c]
    exact integral_const_mul c _)
end B

section conv
variable [LG (RealCenterTimesFiniteGL2 F)] [Countable Q.ΓD] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ'] {D : Set (RealCenterTimesFiniteGL2 F)} (hD : IsFundamentalDomain Q.ΓD D m.μ')
  [LG (FiniteAdelicGL2 F)] {K : Subgroup (FiniteAdelicGL2 F)} (hK : IsCompactOpenSubgroup K) (hA : ∃ A, IsCompact A ∧ D ⊆ A)
  {J : Type} [Fintype J] (a : J → RP F → ℝ → ℂ) (f : J → FiniteAdelicGL2 F → ℂ)
  (hj : ∀ j, (∀ w, IsContinuousCompactSupport₈ (a j w)) ∧ IsLocallyConstantCompactSupport₂ (f j) ∧ BiInv K (f j))

def Sop : Module.End ℂ (FormsOfLevel₃ Q.Γ ℂ K) :=
  have := m.hf
  ∑ j, (∏ w, ∫ s, a j w s) • LevelConvolutionOperator Q m.mf hK (hj j).2

theorem iota_z (ψ : FormsOfLevel₃ Q.Γ ℂ K) (s : Multiplicative (RP F → ℝ)) :
    (LC ∅ hD).ρ (s, 1) (iota Q m hD hK hA ψ) = iota Q m hD hK hA ψ := by
  show EisensteinContinuation.N.π0 (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) (s, 1) (EisensteinContinuation.N.jH _ (LiftToContinuousForms Q m hK hA ψ)) = _
  rw [EisensteinContinuation.N.π0_j _ hD]
  exact congrArg (EisensteinContinuation.N.jH _) (Subtype.ext (funext fun g =>
    congrArg ψ.1 (show (g * ((s, 1) : RealCenterTimesFiniteGL2 F)).2 = g.2 from mul_one g.2)))

include hj in
theorem continuousCompactSupport_quaternionPureTensor_family : ∀ j, IsContinuousCompactSupport₈ (quaternionPureTensor (a j) (f j)) := fun j =>
  continuousCompactSupport_quaternionPureTensor (hj j).1 ⟨(hj j).2.1.1.continuous, (hj j).2.1.2⟩

theorem op_iota (ψ : FormsOfLevel₃ Q.Γ ℂ K) :
    Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) (iota Q m hD hK hA ψ) =
      iota Q m hD hK hA (Sop Q m hK a f hj ψ) := by
  have := m.hf
  have hΦ := sum_cc (continuousCompactSupport_quaternionPureTensor_family a f hj)
  have hi : Integrable (∑ j, quaternionPureTensor (a j) (f j)) m.μ' := hΦ.1.integrable_of_hasCompactSupport hΦ.2
  rw [SimpleTraceFormula.Op, dif_pos hi]
  show ∫ g, (∑ j, quaternionPureTensor (a j) (f j)) g • (LC ∅ hD).ρ g (EisensteinContinuation.N.jH _ (LiftToContinuousForms Q m hK hA ψ)) ∂m.μ' = _
  obtain ⟨h, e⟩ := EisensteinContinuation.N.integral_smul_rep_jH_eq_jH_conv (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant hD) hD m.μ' continuous_id hΦ.1 hΦ.2 (LiftToContinuousForms Q m hK hA ψ)
  refine e.trans (congrArg (EisensteinContinuation.N.jH _) (Subtype.ext (funext fun g => ?_)))
  change ∫ x, (∑ j, quaternionPureTensor (a j) (f j)) x * lift ψ.1 (g * id x) ∂m.μ' = (Sop Q m hK a f hj ψ).1 g.2
  have e1 : ∀ x, (∑ j, quaternionPureTensor (a j) (f j)) x * lift ψ.1 (g * id x) =
      ∑ j, quaternionPureTensor (a j) (fun h => f j h * ψ.1 (g.2 * h)) x := fun x => by
    simp only [Finset.sum_apply, Finset.sum_mul, quaternionPureTensor, lift, id, Prod.snd_mul, mul_assoc]
  have hint : ∀ j, Integrable (quaternionPureTensor (a j) (fun h => f j h * ψ.1 (g.2 * h))) m.μ' := fun j => by
    have hψ' : (∀ γ ∈ Q.Γ, ∀ x, ψ.1 (γ * x) = ψ.1 x) ∧ ∀ k ∈ K, ∀ x, ψ.1 (x * k) = ψ.1 x := ψ.2
    have := continuousCompactSupport_quaternionPureTensor (a := a j) (f := fun h => f j h * ψ.1 (g.2 * h)) (hj j).1
      ⟨(hj j).2.1.1.continuous.mul ((continuous_of_right_invariant_open hK.1 hψ'.2).comp (continuous_const_mul g.2)), (hj j).2.1.2.mul_right⟩
    exact this.1.integrable_of_hasCompactSupport this.2
  rw [integral_congr_ae (.of_forall e1), integral_finsetSum _ fun j _ => hint j]
  simp only [Sop, LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_quaternionPureTensor]
  rfl
end conv

theorem quaternionSpectralSide_of_traceCalculus (hSEP : ProductGroupSeparation) (hSS : FormsAdmissibleSemisimple) (hLat : QuaternionUnitsCocompactLattice) (hN : SimpleTraceFormula.TraceCalculus) (hADM : SimpleTraceFormula.AdmissibleTestFunctions) (hT : SimpleTraceFormula.AdelicGroupProperties) : QuaternionSpectralSide := by
  intro F _ _ _ Q _ _ m _ D hD K P J _ a f c hA hK hP hj hc
  have : LG (FiniteAdelicGL2 F) := (hT F 2).lgF
  have := m.hf
  have hfin : m.μ' D < ⊤ := by
    obtain ⟨A, hAc, hDA⟩ := hA
    exact (measure_mono hDA).trans_lt hAc.measure_lt_top
  have hdisc := ((hLat F Q).2.2 (Real.log 2) (Real.log_pos one_lt_two)).2.1
  have hfd : FiniteDimensional ℂ (FormsOfLevel₃ Q.Γ ℂ K) := (hSS F Q).2.1 K hK.1
  have hadm := hADM (RealCenterTimesFiniteGL2 F) Q.ΓD m.μ' D ∅ hD hfin hdisc
  obtain ⟨-, hsep⟩ := hSEP (Multiplicative (RP F → ℝ)) (RealCenterTimesFiniteGL2 F) (RealCenterTimesFiniteGL2 F) (MonoidHom.inl _ _) (MonoidHom.inl _ _)
    (LC ∅ hD) (LC ∅ hD) (continuous_id.prodMk continuous_const) (continuous_id.prodMk continuous_const)
  obtain ⟨hcomm, -, -⟩ := hsep P P hP hP
  have hΦ := sum_cc (continuousCompactSupport_quaternionPureTensor_family a f hj)
  have hiΦ : Integrable (∑ j, quaternionPureTensor (a j) (f j)) m.μ' := hΦ.1.integrable_of_hasCompactSupport hΦ.2
  have hR : ∀ v, (P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) v ∈ LinearMap.range (iota Q m hD hK hA) := fun v => by
    suffices hfix : ∀ k ∈ K, (LC ∅ hD).ρ (1, k) ((P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) v) =
        (P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) v by
      obtain ⟨ψ, e⟩ := fixed Q m hD hADM hfin hdisc hK hA ((P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) v)
        (fun s => hP.2.1 _ _ ⟨s, rfl⟩) hfix
      exact ⟨ψ, e.symm⟩
    intro k hk
    have hΦk : (fun x => (∑ j, quaternionPureTensor (a j) (f j)) ((1, k)⁻¹ * x)) = ∑ j, quaternionPureTensor (a j) (f j) := funext fun x => by
      have e : ∀ j y, f j (k⁻¹ * y) = f j y := fun j y => ((hj j).2.2 _ (K.inv_mem hk) y).1
      simp only [Finset.sum_apply, quaternionPureTensor, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, inv_one, one_mul, e]
    have h1 : (LC ∅ hD).L (1, k) * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) =
        Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) := by
      rw [← (((hadm.2.1 _ _ hiΦ hiΦ).2.2 (LC ∅ hD)).2.2 (1, k)).1, hΦk]
    have h2 : Commute ((LC ∅ hD).L (1, k)) P := hcomm _ fun s => ContinuousLinearMap.ext fun y => by
      show (LC ∅ hD).ρ (1, k) ((LC ∅ hD).ρ (s, 1) y) = (LC ∅ hD).ρ (s, 1) ((LC ∅ hD).ρ (1, k) y)
      rw [← LocalHarmonicAnalysis.UnitaryContinuousRep.mul, ← LocalHarmonicAnalysis.UnitaryContinuousRep.mul]
      exact congrArg (fun z => (LC ∅ hD).ρ z y) (Prod.ext ((one_mul s).trans (mul_one s).symm)
        ((mul_one k).trans (one_mul k).symm))
    calc (LC ∅ hD).ρ (1, k) ((P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) v)
        = ((LC ∅ hD).L (1, k) * (P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)))) v := rfl
      _ = (P * ((LC ∅ hD).L (1, k) * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)))) v := by
        rw [← mul_assoc, h2.eq, mul_assoc]
      _ = _ := by rw [h1]
  have hι : ∀ ψ, (P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j))) (iota Q m hD hK hA ψ) =
      iota Q m hD hK hA (Sop Q m hK a f hj ψ) := fun ψ => by
    show P (Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) (iota Q m hD hK hA ψ)) = _
    rw [op_iota]
    refine hP.2.2 _ ?_
    rintro _ ⟨s, rfl⟩
    exact iota_z Q m hD hK hA _ s
  have hle : LinearMap.range (((P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) : (LC ∅ hD).E →L[ℂ] (LC ∅ hD).E)) : (LC ∅ hD).E →ₗ[ℂ] (LC ∅ hD).E) ≤
      LinearMap.range (iota Q m hD hK hA) := by
    rintro _ ⟨x, rfl⟩
    exact hR x
  have : FiniteDimensional ℂ (LinearMap.range (iota Q m hD hK hA)) := LinearMap.finiteDimensional_range _
  have e1 := (hN (LC ∅ hD).E).1 _ _ _ hc ((hN (LC ∅ hD).E).2.2.2.2.1 _ (Submodule.finiteDimensional_of_le hle))
  have e2 := finiteRankTrace_eq_trace_of_injective (((P * Op (LC ∅ hD) m.μ' (∑ j, quaternionPureTensor (a j) (f j)) : (LC ∅ hD).E →L[ℂ] (LC ∅ hD).E)) : (LC ∅ hD).E →ₗ[ℂ] (LC ∅ hD).E)
    (iota Q m hD hK hA) (iota_inj Q m hD hK hA) (Sop Q m hK a f hj) hι hR
  refine ⟨fun j => LinearMap.trace ℂ _ (LevelConvolutionOperator Q m.mf hK (hj j).2), fun j => ⟨hfd, LevelConvolutionOperator Q m.mf hK (hj j).2,
    fun φ x => rfl, rfl⟩, ?_⟩
  rw [e1, e2]
  simp only [Sop, map_sum, map_smul, smul_eq_mul]
end QuaternionSpectralTraces
end QuaternionJacquetLanglands
end
end
section
open scoped Classical SimpleTraceFormula
open MeasureTheory Filter Matrix NumberField Topology
open SimpleTraceFormula (cv IsTwoSidedHaarMeasure LG IsLocallyConstantCompactSupport₂ cp BiInv doubleCosetIndicator₄ opR trR)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (RP Cusp Fixes Iw)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands
def CharacterIndependenceAtLevel : Prop := ∀ (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ],
  LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G → ∀ (K : Subgroup G) (ι : Type) [Fintype ι] (ρ : ι → Rp G) (c : ι → ℂ), IsOpen (K : Set G) → IsCompact (K : Set G) →
  (∀ k, (ρ k).Good ∧ SymplecticTransfer.Admis (ρ k).π ∧ Fixes (ρ k) K) → (∀ k k', AutomorphicRepresentationsGL.IsIsomorphicRep (ρ k) (ρ k') → k = k') →
  (∀ f, IsLocallyConstantCompactSupport₂ f → BiInv K f → ∑ k, c k * trR μ (ρ k) f = 0) → c = 0
section defs
variable {F : Type} [Field F] [NumberField F]
def tensorUnramifiedOutside (S : Finset (Pl F)) (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ) (g : FiniteAdelicGL2 F) : ℂ :=
  (∏ w ∈ S, f w (cp w g)) * if ∀ w ∉ S, cp w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) then 1 else 0
variable (V : Rp (FiniteAdelicGL2 F))
def StV (W : Submodule ℂ V.Y) : Prop := ∀ g, ∀ y ∈ W, V.π g y ∈ W
def IsIrreducibleSubrep (W : Submodule ℂ V.Y) : Prop := W ≠ ⊥ ∧ StV V W ∧ ∀ W' ≤ W, StV V W' → W' = ⊥ ∨ W' = W
def Nice : Prop := SymplecticTransfer.Smooth V.π ∧ SymplecticTransfer.Admis V.π ∧ ∀ W, StV V W → W ≤ sSup {W' | IsIrreducibleSubrep V W' ∧ W' ≤ W} ∧
  ∃ W', StV V W' ∧ IsCompl W W'
def IsLocalComponentOfSubrep (W : Submodule ℂ V.Y) (w : Pl F) (ρ : Rp (GLv (Fin 2) w)) : Prop := ρ.Good ∧
  ∃ j : ρ.Y →ₗ[ℂ] V.Y, j ≠ 0 ∧ (∀ y, j y ∈ W) ∧ ∀ g y, j (ρ.π g y) = V.π (localToFiniteAdelicGL2 w g) (j y)
def Cnt (u : Pl F) (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)) (n : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (τ : I → Submodule ℂ V.Y) (a : I → Rp (GLv (Fin 2) u)), iSupIndep τ ∧
    (∀ i, IsIrreducibleSubrep V (τ i) ∧ (∀ w ≠ u, IsLocalComponentOfSubrep V (τ i) w (ρ w)) ∧ IsLocalComponentOfSubrep V (τ i) u (a i) ∧ Fixes (a i) (Iw u 2)) ∧
    (∀ W b, IsIrreducibleSubrep V W → (∀ w ≠ u, IsLocalComponentOfSubrep V W w (ρ w)) → IsLocalComponentOfSubrep V W u b → Fixes b (Iw u 2) → W ≤ ⨆ i, τ i) ∧
    (∀ i, 0 < Module.finrank ℂ (Representation.invariants ((a i).π.comp (Iw u 2).subtype))) ∧
    n = ∑ i, Module.finrank ℂ (Representation.invariants ((a i).π.comp (Iw u 2).subtype))
variable {V}
def IwahoriTraceIdentity (V₁ V₂ : Rp (FiniteAdelicGL2 F)) (ε : ℂ) (mf : Measure (FiniteAdelicGL2 F)) (u v : Pl F) (K : ∀ w : Pl F, Subgroup (GLv (Fin 2) w))
    (μ : Measure (GLv (Fin 2) v)) (p : GLv (Fin 2) v → ℂ) : Prop :=
  ∀ (S : Finset (Pl F)) (f : ∀ w : Pl F, GLv (Fin 2) w → ℂ) (y : GLv (Fin 2) v → ℂ) (m : ℕ), u ∈ S → v ∈ S →
    (∀ w ∉ S, K w = SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) → (∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w) ∧ BiInv (K w) (f w)) → IsSphericalTestFunction v y → f v = cv μ y p → 0 < m →
    f u = doubleCosetIndicator₄ (Iw u 2) (SymplecticTransfer.tμ 2 u ![(m : ℤ), 0]) → trR mf V₁ (tensorUnramifiedOutside S f) = ε * trR mf V₂ (tensorUnramifiedOutside S f)
end defs
def TensorFunctionTrace : Prop := ∀ (F : Type) [Field F] [NumberField F] (mf : Measure (FiniteAdelicGL2 F)) (μ : ∀ w : Pl F, Measure (GLv (Fin 2) w))
  (S : Finset (Pl F)), mf.IsHaarMeasure → (∀ w, (μ w).IsHaarMeasure) → ∃ c : ℝ, 0 < c ∧
  ∀ f : ∀ w : Pl F, GLv (Fin 2) w → ℂ, (∀ w ∈ S, IsLocallyConstantCompactSupport₂ (f w)) → IsLocallyConstantCompactSupport₂ (tensorUnramifiedOutside S f) ∧
  ∀ (τ : Rp (FiniteAdelicGL2 F)) (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)), τ.Good → SymplecticTransfer.Admis τ.π → (∀ w, IsLocalComponentOfRep τ w (ρ w)) →
    (∀ w ∉ S, (ρ w).Sph) → trR mf τ (tensorUnramifiedOutside S f) = c * ∏ w ∈ S, trR (μ w) (ρ w) (f w)
def KeyProposition : Prop := ∀ (F : Type) [Field F] [NumberField F] (V₁ V₂ : Rp (FiniteAdelicGL2 F)) (ε : ℂ) (mf : Measure (FiniteAdelicGL2 F)) (u v : Pl F)
  (K : ∀ w : Pl F, Subgroup (GLv (Fin 2) w)) (μ : Measure (GLv (Fin 2) v)) (p : GLv (Fin 2) v → ℂ)
  (ρ : ∀ w : Pl F, Rp (GLv (Fin 2) w)), Nice V₁ → Nice V₂ → mf.IsHaarMeasure → μ.IsHaarMeasure → μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 →
  u ≠ v → Lev K → K u = Iw u 2 → K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → IsSphericalTestFunction v p → (∀ w ≠ u, (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π ∧ Fixes (ρ w) (K w)) →
  opR μ (ρ v) p ≠ 0 → IwahoriTraceIdentity V₁ V₂ ε mf u v K μ p → ∃ n₁ n₂ : ℕ, Cnt V₁ u ρ n₁ ∧ Cnt V₂ u ρ n₂ ∧ (n₁ : ℂ) = ε * n₂
def TraceIdentityOnModels : Prop := ForAllTotallyReal fun F _ _ => 1 < Module.finrank ℚ F → ∀ Q : Quat F,
  ∃ (V₁ V₂ : Rp (FiniteAdelicGL2 F)) (j₁ : V₁.Y →ₗ[ℂ] (AdelicGL2₂ F → ℂ)) (j₂ : V₂.Y →ₗ[ℂ] (FiniteAdelicGL2 F → ℂ)) (ε : ℂ), ‖ε‖ = 1 ∧ Nice V₁ ∧ Nice V₂ ∧
    Function.Injective j₁ ∧ LinearMap.range j₁ = SHa F ∧ (∀ g y, j₁ (V₁.π g y) = SymplecticTransfer.rt (iF F g) (j₁ y)) ∧
    Model (FormsOfOpenLevel Q.Γ ℂ) V₂ j₂ ∧
    ∀ (mf : Measure (FiniteAdelicGL2 F)) (u v : Pl F) (K : ∀ w : Pl F, Subgroup (GLv (Fin 2) w)) (μ : Measure (GLv (Fin 2) v)),
      mf.IsHaarMeasure → μ.IsHaarMeasure → μ (SymplecticTransfer.IntegralGLSubgroup v (Fin 2)) = 1 → u ≠ v → Lev K → K u = Iw u 2 →
      K v = SymplecticTransfer.IntegralGLSubgroup v (Fin 2) → ∃ p, IsSphericalTestFunction v p ∧ IwahoriTraceIdentity V₁ V₂ ε mf u v K μ p ∧
        ∀ (ρ : Rp (GLv (Fin 2) v)) α, ρ.Good → AutomorphicRepresentationsGL.HeckeM ρ α → ‖α 0 * α 1‖ = 1 → (∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv v) → opR μ ρ p ≠ 0
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj AutomorphicKernel HasTr Op LC Adm IsSmoothingFunction LG IsTwoSidedHaarMeasure)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalKernelTraces
section abs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)}

theorem kernel_sum_mul (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (φ : ι → H → ℂ) (hs : ∀ i, HasCompactSupport (φ i)) (x y : H) :
    AutomorphicKernel Γ (fun g => ∑ i, c i * φ i g) x y = ∑ i, c i * AutomorphicKernel Γ (φ i) x y := by
  have sm : ∀ i ∈ Finset.univ, Summable fun δ : Γ => c i * φ i (x⁻¹ * δ * y) := fun i _ => by
    obtain ⟨F, hF⟩ := SimpleTraceFormula.SimpleTraceFormulaKernel.exists_finset_vanishing_of_isCompact hΓ (hs i) (isCompact_singleton (x := x⁻¹)) (isCompact_singleton (x := y))
    exact summable_of_ne_finset_zero fun δ hδ => by rw [hF _ rfl _ rfl δ hδ, mul_zero]
  simp only [AutomorphicKernel]
  rw [Summable.tsum_finsetSum sm]
  exact Finset.sum_congr rfl fun i _ => tsum_mul_left

theorem cusp_comb (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {ι : Type} [Fintype ι] (c : ι → ℂ)
    (φ : ι → H → ℂ) (hs : ∀ i, HasCompactSupport (φ i))
    (h : ∀ i x, (fun y => conj (AutomorphicKernel Γ (φ i) x y)) ∈ SymplecticTransfer.C2 Γ 𝒩 μ D) (x : H) :
    (fun y => conj (AutomorphicKernel Γ (fun g => ∑ i, c i * φ i g) x y)) ∈ SymplecticTransfer.C2 Γ 𝒩 μ D := by
  have e : (fun y => conj (AutomorphicKernel Γ (fun g => ∑ i, c i * φ i g) x y)) =
      ∑ i, conj (c i) • fun y => conj (AutomorphicKernel Γ (φ i) x y) := by
    funext y; rw [kernel_sum_mul hΓ c φ hs]; simp [map_sum, Finset.sum_apply]
  rw [e]
  exact (LocalHarmonicAnalysis.C2S Γ μ D 𝒩).sum_mem fun i _ => (LocalHarmonicAnalysis.C2S Γ μ D 𝒩).smul_mem _ (h i x)

variable (hD : IsFundamentalDomain Γ D μ)

theorem smoothing_smul₂ (A : SimpleTraceFormula.AdmissibleTestFunctions) (hf : μ D < ⊤) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {a : H → ℂ}
    (c : ℂ) (h : IsSmoothingFunction 𝒩 hD a) : IsSmoothingFunction 𝒩 hD (c • a) := by
  have := (A H Γ μ D 𝒩 hD hf hΓ).2.2.2.1 a a (c - 1) h h
  convert this using 1; funext g; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem adm_of (A : SimpleTraceFormula.AdmissibleTestFunctions) (hf : μ D < ⊤) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {ι : Type}
    [Fintype ι] (c : ι → ℂ) (a κ : ι → H → ℂ) {φ : H → ℂ}
    (hs : ∀ i, IsSmoothingFunction 𝒩 hD (a i) ∧ IsSmoothingFunction 𝒩 hD (adj (κ i))) (he : ∀ g, φ g = ∑ i, c i * cv μ (a i) (κ i) g)
    (hc : Continuous φ) (hcs : HasCompactSupport φ) (hk : ∀ x, (fun y => conj (AutomorphicKernel Γ φ x y)) ∈ SymplecticTransfer.C2 Γ 𝒩 μ D) :
    Adm 𝒩 hD φ := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨hc, ((A H Γ μ D 𝒩 hD hf hΓ).1 φ hc hcs).1, ⟨Fintype.card ι, fun k => c (e k) • a (e k),
    fun k => κ (e k), fun k => ⟨smoothing_smul₂ hD A hf hΓ _ (hs _).1, (hs _).2⟩, .of_forall fun g => ?_⟩, hk⟩
  rw [he g]
  refine (e.sum_comp (fun i => c i * cv μ (a i) (κ i) g)).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  simp only [cv, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem hasTrace_eq_integral_kernel (S : SimpleTraceFormula.TwistedKernelTraceFormula) (hf : μ D < ⊤) (hΓ : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) {φ : H → ℂ}
    (h : Adm 𝒩 hD φ) : Integrable φ μ ∧ (∃ C, ∀ x y, ‖AutomorphicKernel Γ φ x y‖ ≤ C) ∧
      HasTr (Op (LC 𝒩 hD) μ φ) (∫ x in D, AutomorphicKernel Γ φ x x ∂μ) := by
  obtain ⟨I, hI, hS⟩ := S H Γ μ D 𝒩 hD hf hΓ (ContinuousMulEquiv.refl H)
    ⟨by rw [show ⇑(ContinuousMulEquiv.refl H) = id from rfl, Measure.map_id], fun _ => Iff.rfl,
      fun _ _ _ => Iff.rfl⟩
  have e : ∀ v, I v = v := fun v =>
    (EisensteinContinuation.N.denseRange_jH (LocalHarmonicAnalysis.cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD)).induction_on v (isClosed_eq I.continuous continuous_id)
      fun f => hI.fn f f rfl
  obtain ⟨i, b, t⟩ := hS φ h
  refine ⟨i, b, ?_⟩
  convert t using 1
  · ext v
    exact (e _).symm
  · rfl

theorem hasTr_smul (N : SimpleTraceFormula.TraceCalculus) {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} {c : ℂ} (a : ℂ) (h : HasTr T c) : HasTr (a • T) (a * c) := by
  have z : HasTr (0 : E →L[ℂ] E) 0 :=
    ⟨0, 0, by simp [summable_zero], by simp [summable_zero], by simp [hasSum_zero], by simp [hasSum_zero]⟩
  simpa using (N E).2.1 T 0 c 0 a h z
end abs

section grp
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (m : Measure G) [IsTwoSidedHaarMeasure m]

theorem int_cc {a b : G → ℂ} (ha : IsContinuousCompactSupport₈ a) (hb : Continuous b) (x : G) : Integrable (fun y => a y * b (y⁻¹ * x)) m :=
  (ha.1.mul (hb.comp (continuous_inv.mul continuous_const))).integrable_of_hasCompactSupport ha.2.mul_right

theorem convolution_sum_right {ι : Type} [Fintype ι] {a : G → ℂ} {g : ι → G → ℂ} (ha : IsContinuousCompactSupport₈ a) (hg : ∀ i, Continuous (g i)) :
    cv m a (∑ i, g i) = ∑ i, cv m a (g i) := by
  ext x
  simp only [cv, Finset.sum_apply, Finset.mul_sum]
  exact integral_finsetSum _ fun i _ => int_cc m ha (hg i) x

theorem convolution_sum_left {ι : Type} [Fintype ι] {a : G → ℂ} {g : ι → G → ℂ} (ha : Continuous a) (hg : ∀ i, IsContinuousCompactSupport₈ (g i)) :
    cv m (∑ i, g i) a = ∑ i, cv m (g i) a := by
  ext x
  simp only [cv, Finset.sum_apply, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => int_cc m (hg i) ha x

theorem cc_of_LCC {f : G → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : IsContinuousCompactSupport₈ f := ⟨h.1.continuous, h.2⟩

theorem cc_left {a : G → ℂ} (h : IsContinuousCompactSupport₈ a) (g : G) : IsContinuousCompactSupport₈ fun x => a (g⁻¹ * x) :=
  ⟨h.1.comp (continuous_const.mul continuous_id), h.2.comp_homeomorph (Homeomorph.mulLeft g⁻¹)⟩

theorem cc_adj {a : G → ℂ} (h : IsContinuousCompactSupport₈ a) : IsContinuousCompactSupport₈ (adj a) := ⟨SimpleTraceFormula.TensorTestFunction.adj_cont h.1, SimpleTraceFormula.TensorTestFunction.adj_cs h.2⟩

theorem continuousCompactSupport_convolution {a b : G → ℂ} (ha : IsContinuousCompactSupport₈ a) (hb : IsContinuousCompactSupport₈ b) : IsContinuousCompactSupport₈ (cv m a b) := SimpleTraceFormula.TensorTestFunction.continuous_hasCompactSupport_convolution m ha.1 ha.2 hb.1 hb.2

end grp
section ek
variable {F : Type} [Field F] [NumberField F] [LG (FiniteAdelicGL2 F)] (m : Measure (FiniteAdelicGL2 F)) [IsTwoSidedHaarMeasure m]
  {K : Subgroup (FiniteAdelicGL2 F)} (o : IsOpen (K : Set (FiniteAdelicGL2 F))) (c : IsCompact (K : Set (FiniteAdelicGL2 F)))

theorem normalizedIndicator_eq_idempotent : eK m K = SimpleTraceFormula.TensorTestFunction.eJ m K := funext fun g => by
  have : (∃ a ∈ K, ∃ b ∈ K, g = a * 1 * b) ↔ g ∈ K :=
    ⟨fun ⟨a, ha, b, hb, e⟩ => by rw [e, mul_one]; exact K.mul_mem ha hb, fun h => ⟨g, h, 1, K.one_mem, by simp⟩⟩
  unfold eK SimpleTraceFormula.doubleCosetIndicator₄
  by_cases h : g ∈ K
  · rw [if_pos (this.2 h)]; simp [SimpleTraceFormula.TensorTestFunction.eJ, h, div_eq_inv_mul]
  · rw [if_neg fun e => h (this.1 e)]; simp [SimpleTraceFormula.TensorTestFunction.eJ, h]

include o c in
theorem normalizedIndicator_continuousCompactSupport : IsContinuousCompactSupport₈ (eK m K) := normalizedIndicator_eq_idempotent m ▸ cc_of_LCC (SimpleTraceFormula.TensorTestFunction.lcc_eJ o c)

include o c in
theorem locallyConstantCompactSupport_normalizedIndicator : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (eK m K) := normalizedIndicator_eq_idempotent m ▸ SimpleTraceFormula.TensorTestFunction.lcc_eJ o c

theorem adj_normalizedIndicator : adj (eK m K) = eK m K := by rw [normalizedIndicator_eq_idempotent]; exact SimpleTraceFormula.TensorTestFunction.adjoint_subgroupIdempotent

include o c in
theorem convolution_eK_right {f : FiniteAdelicGL2 F → ℂ} (h : ∀ k ∈ K, ∀ x, f (x * k) = f x) : cv m f (eK m K) = f := by
  rw [normalizedIndicator_eq_idempotent]; exact SimpleTraceFormula.TensorTestFunction.cv_eJ_eq_self_of_right_invariant o c h

include o c in
theorem convolution_eK_left {f : FiniteAdelicGL2 F → ℂ} (h : ∀ k ∈ K, ∀ x, f (k * x) = f x) : cv m (eK m K) f = f := by
  ext x
  rw [normalizedIndicator_eq_idempotent, cv]
  have : ∀ y, SimpleTraceFormula.TensorTestFunction.eJ m K y * f (y⁻¹ * x) = (K : Set (FiniteAdelicGL2 F)).indicator (fun _ => (m.real K : ℂ)⁻¹ * f x) y :=
    fun y => by
      by_cases hy : y ∈ K
      · simp [SimpleTraceFormula.TensorTestFunction.eJ, hy, h _ (K.inv_mem hy)]
      · simp [SimpleTraceFormula.TensorTestFunction.eJ, hy]
  simp only [this]
  rw [integral_indicator_const _ o.measurableSet, Complex.real_smul, ← mul_assoc,
    mul_inv_cancel₀ (SimpleTraceFormula.TensorTestFunction.vol_ne o c), one_mul]
end ek

section cen
theorem scalarExp_eq_exp_half (s : ℝ) : dg s 0 = AutomorphicRepresentationsGL.matrixExpGL !![(1 / 2 : ℝ), 0; 0, 1 / 2] s := Units.ext (by
  rw [AutomorphicRepresentationsGL.CM.exp_D]
  show !![Real.exp (s / 2 + 0), 0; 0, Real.exp (s / 2 - 0)] = _
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf)

theorem scalarExp_add (s t : ℝ) : dg (s + t) 0 = dg s 0 * dg t 0 := by simp only [scalarExp_eq_exp_half, AutomorphicRepresentationsGL.Loc.expG_add]
theorem scalarExp_neg (s : ℝ) : dg (-s) 0 = (dg s 0)⁻¹ := by simp only [scalarExp_eq_exp_half, AutomorphicRepresentationsGL.Loc.expG_neg]
theorem scalarExp_zero : dg 0 0 = 1 := by
  rw [scalarExp_eq_exp_half]; exact Units.ext (by rw [AutomorphicRepresentationsGL.CM.exp_D]; simp [one_fin_two])
theorem continuous_scalarExp₂ : Continuous fun s => dg s 0 := by
  simp only [scalarExp_eq_exp_half]; exact AutomorphicRepresentationsGL.Loc.continuous_expG _

variable (F : Type) [Field F] [NumberField F]
def realCenterHom : Multiplicative (RP F → ℝ) →* AdelicGL2₂ F where
  toFun s := zI (Multiplicative.toAdd s)
  map_one' := by
    simp only [zI, toAdd_one, Pi.zero_apply, scalarExp_zero]; rfl
  map_mul' a b := by
    simp only [zI, toAdd_mul, Pi.add_apply, scalarExp_add, Prod.mk_mul_mk, mul_one]; rfl

theorem continuous_jz : Continuous (realCenterHom F) := by
  show Continuous fun s : Multiplicative (RP F → ℝ) => zI (Multiplicative.toAdd s)
  exact ((continuous_pi fun w => continuous_scalarExp₂.comp ((continuous_apply w).comp continuous_toAdd)).prodMk
    continuous_const).prodMk continuous_const

theorem range_centerHom_eq_range_realCenter : Set.range (realCenterHom F) = Set.range (zI (F := F)) :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨s, h⟩ => ⟨Multiplicative.ofAdd s, h⟩⟩

variable {F}
theorem jz_inv_mul_real_component (s : Multiplicative (RP F → ℝ)) (x : AdelicGL2₂ F) (w : RP F) :
    ((realCenterHom F s)⁻¹ * x).1.1 w = dg (-(Multiplicative.toAdd s w)) 0 * x.1.1 w := by
  rw [scalarExp_neg]; rfl
theorem jz_inv_mul_finite_component (s : Multiplicative (RP F → ℝ)) (x : AdelicGL2₂ F) : ((realCenterHom F s)⁻¹ * x).2 = x.2 := by
  show (1 : FiniteAdelicGL2 F)⁻¹ * x.2 = x.2; simp
end cen

section sgn
theorem sum_sign_prod_eq_prod_sub {W : Type} [Fintype W] [DecidableEq W] (x : W → Bool → ℂ) :
    ∑ b : W → Bool, ((∏ w, sg (b w) : ℝ) : ℂ) * ∏ w, x w (b w) = ∏ w, (x w true - x w false) := by
  have : ∀ w, x w true - x w false = ∑ b : Bool, ((sg b : ℝ) : ℂ) * x w b := fun w => by
    simp [sg]; ring
  simp only [this, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib, Complex.ofReal_prod]

theorem tn_sub_eq_signed_sum {F : Type} [Field F] [NumberField F] (x : RP F → Bool → RealGL2 → ℂ) (f : FiniteAdelicGL2 F → ℂ) (g : AdelicGL2₂ F) :
    tn (fun w => x w true - x w false) f g =
      ∑ b : RP F → Bool, ((∏ w, sg (b w) : ℝ) : ℂ) * tn (fun w => x w (b w)) f g := by
  simp only [tn, Pi.sub_apply, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  exact (sum_sign_prod_eq_prod_sub fun w b => x w b (g.1.1 w)).symm
end sgn

section pair
theorem isPair_hasWeightType (hS : RealGL2BasicProperties) {f : Bool → RealGL2 → ℂ} (h : IsPair f) (b : Bool) : HasWeightType₂ (kw b) (kw b) (f b) := by
  obtain ⟨G, hG, e⟩ := h; rw [e]; exact hS.2.2.2.1 G hG b
theorem pair_cc (hS : RealGL2BasicProperties) {f : Bool → RealGL2 → ℂ} (h : IsPair f) (b : Bool) : IsContinuousCompactSupport₈ (f b) := (isPair_hasWeightType hS h b).cc
theorem isPair_of_smoothPair₂ (hS : RealGL2BasicProperties) {f : Bool → RealGL2 → ℂ} (h : SmP f) : IsPair f := (hS.2.2.2.2.1 f h).1
end pair
end CuspidalKernelTraces
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj AutomorphicKernel HasTr Op LC Adm IsSmoothingFunction LG IsTwoSidedHaarMeasure)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalKernelTraces

theorem cc_comb {X : Type} [TopologicalSpace X] {ι : Type} (s : Finset ι) (c : ι → ℂ) {φ : ι → X → ℂ}
    (h : ∀ i, IsContinuousCompactSupport₈ (φ i)) : IsContinuousCompactSupport₈ fun x => ∑ i ∈ s, c i * φ i x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, HasCompactSupport.zero⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have a : HasCompactSupport ((fun _ => c i) * φ i) := HasCompactSupport.mul_left (h i).2
    exact ⟨(continuous_const.mul (h i).1).add ih.1, a.add ih.2⟩

theorem cc_sum {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] {φ : ι → X → ℂ} (h : ∀ i, IsContinuousCompactSupport₈ (φ i)) :
    IsContinuousCompactSupport₈ (∑ i, φ i) := by
  have e : (∑ i, φ i) = fun x => ∑ i, (1 : ι → ℂ) i * φ i x := by
    funext x; simp [Finset.sum_apply]
  rw [e]; exact cc_comb _ _ h

abbrev signProduct {W : Type} [Fintype W] (b : W → Bool) : ℂ := ((∏ w, sg (b w) : ℝ) : ℂ)

section gl
variable {F : Type} [Field F] [NumberField F] (m : CompatibleHaarMeasures F) (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F))
  {J : Type} [Fintype J] (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ)

def SmoothingTensor (b : RP F → Bool) : AdelicGL2₂ F → ℂ := tn (fun w => sq (m.mw w) (ε w) (b w)) (eK m.mf K)
def P0 (b : RP F → Bool) : AdelicGL2₂ F → ℂ := ∑ j, tn (fun w => t j w (b w)) (f j)
def SmoothedTensorSum (b : RP F → Bool) : AdelicGL2₂ F → ℂ := ∑ j, tn (fun w => snd (m.mw w) (ε w) (t j w) (b w)) (f j)

theorem pureTensor_center_inv_mul (a : RP F → RealGL2 → ℂ) (f₀ : FiniteAdelicGL2 F → ℂ) (s : Multiplicative (RP F → ℝ)) (x : AdelicGL2₂ F) :
    tn a f₀ ((realCenterHom F s)⁻¹ * x) = tn (fun w h => a w (dg (-(Multiplicative.toAdd s w)) 0 * h)) f₀ x := by
  simp only [tn, jz_inv_mul_real_component, jz_inv_mul_finite_component]

def TranslatedPairs (s : Multiplicative (RP F → ℝ)) (j : J) (w : RP F) : Bool → RealGL2 → ℂ := fun β h =>
  snd (m.mw w) (ε w) (t j w) β (dg (-(Multiplicative.toAdd s w)) 0 * h)

theorem psi_eq (s : Multiplicative (RP F → ℝ)) (x : AdelicGL2₂ F) :
    ∑ b, signProduct b * SmoothedTensorSum m ε t f b ((realCenterHom F s)⁻¹ * x) =
      (∑ j, tn (fun w => TranslatedPairs m ε t s j w true - TranslatedPairs m ε t s j w false) (f j)) x := by
  simp only [SmoothedTensorSum, Finset.sum_apply, pureTensor_center_inv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (tn_sub_eq_signed_sum (TranslatedPairs m ε t s j) _ _).symm

variable [LG (AdelicGL2₂ F)] [LG RealGL2] [∀ w : RP F, IsTwoSidedHaarMeasure (m.mw w)] [IsTwoSidedHaarMeasure m.μ] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf]

theorem sq_cc (hS : RealGL2BasicProperties) (hε : ∀ w, SmP (ε w)) (w : RP F) (β : Bool) : IsContinuousCompactSupport₈ (sq (m.mw w) (ε w) β) :=
  continuousCompactSupport_convolution _ (pair_cc hS (isPair_of_smoothPair₂ hS (hε w)) β) (pair_cc hS (isPair_of_smoothPair₂ hS (hε w)) β)

variable [NumberField.IsTotallyReal F]

theorem Pb_eq_convolution (hP : TensorFunctionCalculus) (hS : RealGL2BasicProperties) (hε : ∀ w, SmP (ε w)) (hK : IsCompactOpenSubgroup K) (ht : ∀ j w, SmP (t j w))
    (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (b : RP F → Bool) :
    SmoothedTensorSum m ε t f b = cv m.μ (SmoothingTensor m ε K b) (cv m.μ (P0 t f b) (SmoothingTensor m ε K b)) := by
  have cS := fun w => sq_cc m ε hS hε w (b w)
  have cE := normalizedIndicator_continuousCompactSupport m.mf hK.1 hK.2
  have cT : ∀ j w, IsContinuousCompactSupport₈ (t j w (b w)) := fun j w => pair_cc hS (isPair_of_smoothPair₂ hS (ht j w)) _
  have cF := fun j => cc_of_LCC (hf j).1
  have cTS : ∀ j w, IsContinuousCompactSupport₈ (cv (m.mw w) (t j w (b w)) (sq (m.mw w) (ε w) (b w))) := fun j w => continuousCompactSupport_convolution _ (cT j w) (cS w)
  have e : ∀ j, tn (fun w => snd (m.mw w) (ε w) (t j w) (b w)) (f j) =
      cv m.μ (SmoothingTensor m ε K b) (cv m.μ (tn (fun w => t j w (b w)) (f j)) (SmoothingTensor m ε K b)) := fun j => by
    rw [SmoothingTensor, (hP F m _ _ (cT j) (cF j)).2.2.1 _ _ cS cE, convolution_eK_right m.mf hK.1 hK.2 fun k hk x => ((hf j).2 k hk x).2,
      (hP F m _ _ cS cE).2.2.1 _ _ (cTS j) (cF j), convolution_eK_left m.mf hK.1 hK.2 fun k hk x => ((hf j).2 k hk x).1]
    rfl
  have cEb : IsContinuousCompactSupport₈ (SmoothingTensor m ε K b) := (hP F m _ _ cS cE).1
  have cP : ∀ j, IsContinuousCompactSupport₈ (tn (fun w => t j w (b w)) (f j)) := fun j => (hP F m _ _ (cT j) (cF j)).1
  rw [SmoothedTensorSum, P0, Finset.sum_congr rfl fun j _ => e j, convolution_sum_left m.μ cEb.1 cP,
    convolution_sum_right m.μ cEb fun j => (continuousCompactSupport_convolution m.μ (cP j) cEb).1]

theorem adj_smoothingTensor (hP : TensorFunctionCalculus) (hS : RealGL2BasicProperties) (hε : ∀ w, SmP (ε w)) (hε' : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K)
    (b : RP F → Bool) : adj (SmoothingTensor m ε K b) = SmoothingTensor m ε K b := by
  rw [SmoothingTensor, (hP F m _ _ (fun w => sq_cc m ε hS hε w (b w)) (normalizedIndicator_continuousCompactSupport m.mf hK.1 hK.2)).2.1, adj_normalizedIndicator]
  congr 1; funext w
  rw [sq, SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, hε']

variable [Countable (ΓA F)] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ)

theorem Pb_left_translate_eq_convolution (hP : TensorFunctionCalculus) (hS : RealGL2BasicProperties) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hL : KernelCuspidality) (hM : TensorSmoothing) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q : Set (AdelicGL2₂ F), IsCompact Q → (Q ∩ ΓA F).Finite) (hε : ∀ w, SmP (ε w))
    (hε' : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K) (ht : ∀ j w, SmP (t j w))
    (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (b : RP F → Bool) (hc : KernelConstantTermVanishes (P0 t f b)) (g : AdelicGL2₂ F) :
    IsContinuousCompactSupport₈ (fun x => SmoothedTensorSum m ε t f b (g⁻¹ * x)) ∧
    (∀ x, (fun y => conj (AutomorphicKernel (ΓA F) (fun x => SmoothedTensorSum m ε t f b (g⁻¹ * x)) x y)) ∈ SymplecticTransfer.C2 (ΓA F) (SimpleTraceFormula.AdelicUnipotentRadicals F 2) m.μ D) ∧
    IsSmoothingFunction (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD (fun x => SmoothingTensor m ε K b (g⁻¹ * x)) ∧
    IsSmoothingFunction (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD (adj (cv m.μ (P0 t f b) (SmoothingTensor m ε K b))) ∧
    ∀ x, SmoothedTensorSum m ε t f b (g⁻¹ * x) =
      cv m.μ (fun y => SmoothingTensor m ε K b (g⁻¹ * y)) (cv m.μ (P0 t f b) (SmoothingTensor m ε K b)) x := by
  have cS := fun w => sq_cc m ε hS hε w (b w)
  have cE := normalizedIndicator_continuousCompactSupport m.mf hK.1 hK.2
  have cEb : IsContinuousCompactSupport₈ (SmoothingTensor m ε K b) := (hP F m _ _ cS cE).1
  have cP0 : IsContinuousCompactSupport₈ (P0 t f b) := cc_sum fun j => (hP F m _ _ (fun w => pair_cc hS (isPair_of_smoothPair₂ hS (ht j w)) _)
    (cc_of_LCC (hf j).1)).1
  have cK := continuousCompactSupport_convolution m.μ cP0 cEb
  have rep := Pb_eq_convolution m ε K t f hP hS hε hK ht hf b
  have cPb : IsContinuousCompactSupport₈ (SmoothedTensorSum m ε t f b) := rep ▸ continuousCompactSupport_convolution m.μ cEb cK
  have L := hL F m D hD
  have c1 := ((L _ cP0 hc).2.2 _ cEb).2
  have c2 : KernelConstantTermVanishes (SmoothedTensorSum m ε t f b) := by rw [rep]; exact ((L _ cK c1).2.2 _ cEb).1
  have c3 : KernelConstantTermVanishes fun x => SmoothedTensorSum m ε t f b (g⁻¹ * x) := (L _ cPb c2).2.1 g⁻¹
  have cT := cc_left cPb g
  have sE : IsSmoothingFunction (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD (SmoothingTensor m ε K b) := hM F m D hD (fun w => ε w (b w)) (fun w => ε w (b w)) (eK m.mf K)
    (fun w => ⟨(hS.2.2.2.2.1 _ (hε w)).2 _, (pair_cc hS (isPair_of_smoothPair₂ hS (hε w)) _).2,
      pair_cc hS (isPair_of_smoothPair₂ hS (hε w)) _⟩) (locallyConstantCompactSupport_normalizedIndicator m.mf hK.1 hK.2)
  have A := hA (AdelicGL2₂ F) (ΓA F) m.μ D (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD hfin hΓ
  have iP : Integrable (adj (P0 t f b)) m.μ := (cc_adj cP0).1.integrable_of_hasCompactSupport (cc_adj cP0).2
  refine ⟨cT, (L _ cT c3).1, (A.2.2.1 _ _ sE iP).2 g, ?_, fun x => ?_⟩
  · rw [SimpleTraceFormula.TensorTestFunction.adjoint_convolution₂, adj_smoothingTensor m ε K hP hS hε hε' hK]; exact (A.2.2.1 _ _ sE iP).1
  · rw [rep]; exact congrFun (SimpleTraceFormula.TensorTestFunction.convolution_translate_left (m := m.μ) _ _ g) x

theorem psi_adm (hP : TensorFunctionCalculus) (hS : RealGL2BasicProperties) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hL : KernelCuspidality) (hM : TensorSmoothing) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q : Set (AdelicGL2₂ F), IsCompact Q → (Q ∩ ΓA F).Finite) (hε : ∀ w, SmP (ε w))
    (hε' : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K) (ht : ∀ j w, SmP (t j w))
    (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (hc : ∀ b, KernelConstantTermVanishes (P0 t f b)) (g : AdelicGL2₂ F) :
    Adm (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD (fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b (g⁻¹ * x)) := by
  have h := fun b => Pb_left_translate_eq_convolution m ε K t f hD hP hS hA hL hM hfin hΓ hε hε' hK ht hf b (hc b) g
  have cc := cc_comb Finset.univ (signProduct (W := RP F)) fun b => (h b).1
  exact adm_of hD hA hfin hΓ signProduct (fun b x => SmoothingTensor m ε K b (g⁻¹ * x)) (fun b => cv m.μ (P0 t f b) (SmoothingTensor m ε K b))
    (fun b => ⟨(h b).2.2.1, (h b).2.2.2.1⟩)
    (fun x => Finset.sum_congr rfl fun b _ => by rw [(h b).2.2.2.2 x]) cc.1 cc.2
    (cusp_comb hΓ signProduct _ (fun b => (h b).1.2) fun b => (h b).2.1)

theorem adm_Pb (hP : TensorFunctionCalculus) (hS : RealGL2BasicProperties) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hL : KernelCuspidality) (hM : TensorSmoothing) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q : Set (AdelicGL2₂ F), IsCompact Q → (Q ∩ ΓA F).Finite) (hε : ∀ w, SmP (ε w))
    (hε' : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K) (ht : ∀ j w, SmP (t j w))
    (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (b : RP F → Bool) (hc : KernelConstantTermVanishes (P0 t f b)) :
    Adm (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD (SmoothedTensorSum m ε t f b) := by
  have h := Pb_left_translate_eq_convolution m ε K t f hD hP hS hA hL hM hfin hΓ hε hε' hK ht hf b hc 1
  have := adm_of hD hA hfin hΓ (fun _ : Unit => 1) (fun _ x => SmoothingTensor m ε K b (1⁻¹ * x))
    (fun _ => cv m.μ (P0 t f b) (SmoothingTensor m ε K b)) (fun _ => ⟨h.2.2.1, h.2.2.2.1⟩)
    (fun x => by simpa using h.2.2.2.2 x) h.1.1 h.1.2 h.2.1
  simpa only [inv_one, one_mul] using this
end gl

section mass
theorem exists_integral_mt_snd_eq_const_mul (hS : RealGL2BasicProperties) (hM : AbelMultiplicativity) (μ : Measure RealGL2) (hμ : μ.IsHaarMeasure) {κ : ℝ} (hκ₀ : 0 < κ) (hκ : Pol μ κ)
    {ε : Bool → RealGL2 → ℂ} (hε : IsPair ε) (hm : ∫ s, mass (ε false) s ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ t, IsPair t → ∫ s, mt κ (snd μ ε t) s = C * ∫ s, mass (t false) s := by
  set k : ℂ := (κ : ℂ) / (2 * (Real.pi : ℂ)) with hk
  have k0 : k ≠ 0 := div_ne_zero (by exact_mod_cast hκ₀.ne') (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
  have e1 : ∀ g : Bool → RealGL2 → ℂ, ∫ s, mt κ g s = k * ∫ s, mass (g false) s := fun g => by
    simp only [mt]; rw [integral_const_mul]
  have hC := hS.2.2.2.2.2.2.2.2.2 μ hμ
  have M := fun (f f' : RealGL2 → ℂ) (a : HasWeightType₂ (kw false) (kw false) f) (b : HasWeightType₂ (kw false) (kw false) f') =>
    (hM μ hμ κ hκ false f f' a b).2.2
  have T := isPair_hasWeightType hS hε false
  have Sq := M _ _ T T
  have TS := hC _ _ _ _ _ T T
  refine ⟨k ^ 5 * (∫ s, mass (ε false) s) ^ 4, mul_ne_zero (pow_ne_zero _ k0) (pow_ne_zero _ hm), fun t ht => ?_⟩
  have Tt := isPair_hasWeightType hS ht false
  have A := M _ _ Tt TS
  have B := M _ _ TS (hC _ _ _ _ _ Tt TS)
  rw [e1, show snd μ ε t false = cv μ (cv μ (ε false) (ε false)) (cv μ (t false) (cv μ (ε false) (ε false))) from rfl, B, A, Sq]
  simp only [← hk]
  ring
end mass
end CuspidalKernelTraces
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj AutomorphicKernel HasTr Op LC Adm IsSmoothingFunction LG IsTwoSidedHaarMeasure)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalKernelTraces
theorem sf {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] (μ : Measure G) [IsTwoSidedHaarMeasure μ] : SFinite μ :=
  inferInstance

section quaternion_facts_hold
variable {F : Type} [Field F] [NumberField F] (m : CompatibleHaarMeasures F)

theorem quaternionPureTensor_continuousCompactSupport [LG (RealCenterTimesFiniteGL2 F)] {a : RP F → ℝ → ℂ} {e : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w)) (he : IsContinuousCompactSupport₈ e) : IsContinuousCompactSupport₈ (quaternionPureTensor a e) := by
  refine ⟨(continuous_finsetProd _ fun w _ => (ha w).1.comp ((continuous_apply w).comp
    (continuous_toAdd.comp continuous_fst))).mul (he.1.comp continuous_snd), ?_⟩
  have hc : IsCompact ((Multiplicative.ofAdd '' Set.pi Set.univ fun w => tsupport (a w)) ×ˢ tsupport e) :=
    ((isCompact_univ_pi fun w => (ha w).2).image continuous_ofAdd).prod he.2
  refine HasCompactSupport.intro hc fun y hy => ?_
  by_cases h2 : y.2 ∈ tsupport e
  · have h1 : y.1 ∉ Multiplicative.ofAdd '' Set.pi Set.univ fun w => tsupport (a w) := fun h => hy ⟨h, h2⟩
    have : ∃ w, Multiplicative.toAdd y.1 w ∉ tsupport (a w) := by
      by_contra n
      simp only [not_exists, not_not] at n
      exact h1 ⟨Multiplicative.toAdd y.1, fun w _ => n w, rfl⟩
    obtain ⟨w, hw⟩ := this
    rw [quaternionPureTensor, Finset.prod_eq_zero (Finset.mem_univ w) (show a w (Multiplicative.toAdd y.1 w) = 0 from
      image_eq_zero_of_notMem_tsupport hw), zero_mul]
  · rw [quaternionPureTensor, image_eq_zero_of_notMem_tsupport h2, mul_zero]

theorem convolution_quaternionPureTensor [LG (RealCenterTimesFiniteGL2 F)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] {a a' : RP F → ℝ → ℂ} {e f : FiniteAdelicGL2 F → ℂ} (ha : ∀ w, IsContinuousCompactSupport₈ (a w))
    (ha' : ∀ w, IsContinuousCompactSupport₈ (a' w)) (he : IsContinuousCompactSupport₈ e) (hf : IsContinuousCompactSupport₈ f) :
    cv m.μ' (quaternionPureTensor a e) (quaternionPureTensor a' f) = quaternionPureTensor (fun w s => ∫ s', a w s' * a' w (s - s')) (cv m.mf e f) := by
  ext g
  have := sf m.mf
  let P : RealCenterTimesFiniteGL2 F → (RP F → ℝ) × FiniteAdelicGL2 F := fun y => (Multiplicative.toAdd y.1, y.2)
  have mP : Measurable P := (continuous_toAdd.comp continuous_fst).measurable.prodMk continuous_snd.measurable
  let h : RP F → ℝ → ℂ := fun w u => a w u * a' w (Multiplicative.toAdd g.1 w - u)
  let B : FiniteAdelicGL2 F → ℂ := fun x => e x * f (x⁻¹ * g.2)
  let Φ : (RP F → ℝ) × FiniteAdelicGL2 F → ℂ := fun z => (∏ w, h w (z.1 w)) * B z.2
  have cΦ : Continuous Φ := (continuous_finsetProd _ fun w _ => ((ha w).1.comp
    ((continuous_apply w).comp continuous_fst)).mul ((ha' w).1.comp (continuous_const.sub
    ((continuous_apply w).comp continuous_fst)))).mul ((he.1.comp continuous_snd).mul
    (hf.1.comp (continuous_snd.inv.mul continuous_const)))
  have e1 : ∀ y : RealCenterTimesFiniteGL2 F, quaternionPureTensor a e y * quaternionPureTensor a' f (y⁻¹ * g) = Φ (P y) := fun y => by
    have : ∀ w, Multiplicative.toAdd (y⁻¹ * g).1 w = Multiplicative.toAdd g.1 w - Multiplicative.toAdd y.1 w :=
      fun w => by
        show (-Multiplicative.toAdd y.1 + Multiplicative.toAdd g.1) w = _
        simp [sub_eq_neg_add]
    simp only [quaternionPureTensor, this, Φ, P, h, B, Finset.prod_mul_distrib, Prod.snd_mul, Prod.snd_inv]
    ring
  rw [cv]
  simp only [e1]
  rw [← integral_map mP.aemeasurable (by rw [m.pr']; exact cΦ.aestronglyMeasurable), m.pr']
  have := integral_prod_mul (μ := (volume : Measure (RP F → ℝ))) (ν := m.mf) (fun u => ∏ w, h w (u w)) B
  rw [show (∫ z, Φ z ∂(volume : Measure (RP F → ℝ)).prod m.mf) = _ from this,
    integral_fintype_prod_volume_eq_prod h]
  rfl

variable (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F)) {J : Type} [Fintype J]
  (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ)

def MatchingQuaternionKernel : RealCenterTimesFiniteGL2 F → ℂ := ∑ j, quaternionPureTensor (fun w => mt (m.κ w) (snd (m.mw w) (ε w) (t j w))) (f j)
def QuaternionSquareTestFunction : RealCenterTimesFiniteGL2 F → ℂ := quaternionPureTensor (fun w => mt (m.κ w) fun β => sq (m.mw w) (ε w) β) (eK m.mf K)
def QuaternionTensorFunction (j : J) : RealCenterTimesFiniteGL2 F → ℂ := quaternionPureTensor (fun w => mt (m.κ w) fun β => cv (m.mw w) (t j w β) (sq (m.mw w) (ε w) β)) (f j)

theorem pairs (hS : RealGL2BasicProperties) (hC : PairConvolutionClosed) (hε : ∀ w, SmP (ε w)) (ht : ∀ j w, SmP (t j w)) (j : J) (w : RP F) :
    IsPair (fun β => sq (m.mw w) (ε w) β) ∧ IsPair (fun β => cv (m.mw w) (t j w β) (sq (m.mw w) (ε w) β)) ∧
      IsPair (snd (m.mw w) (ε w) (t j w)) := by
  have h := (m.hw w).1
  have a := hC _ h _ _ (isPair_of_smoothPair₂ hS (hε w)) (isPair_of_smoothPair₂ hS (hε w))
  have b := hC _ h _ _ (isPair_of_smoothPair₂ hS (ht j w)) a
  exact ⟨a, b, hC _ h _ _ a b⟩

variable [LG (RealCenterTimesFiniteGL2 F)] [LG (FiniteAdelicGL2 F)] [IsTwoSidedHaarMeasure m.mf] [IsTwoSidedHaarMeasure m.μ']

theorem quaternionPureTensor_mt_eq_convolution (hS : RealGL2BasicProperties) (hC : PairConvolutionClosed) (hX : MassConvolution) (hε : ∀ w, SmP (ε w)) (hK : IsCompactOpenSubgroup K) (ht : ∀ j w, SmP (t j w))
    (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (j : J) :
    quaternionPureTensor (fun w => mt (m.κ w) (snd (m.mw w) (ε w) (t j w))) (f j) = cv m.μ' (QuaternionSquareTestFunction m ε K) (QuaternionTensorFunction m ε t f j) := by
  have X := fun w => hX _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε ht j w).1
    (pairs m ε t hS hC hε ht j w).2.1
  rw [QuaternionSquareTestFunction, QuaternionTensorFunction, convolution_quaternionPureTensor m (fun w => (X w).1) (fun w => (hX _ (m.hw w).1 _ (m.hw w).2.2 _ _
    (pairs m ε t hS hC hε ht j w).2.1 (pairs m ε t hS hC hε ht j w).1).1) (normalizedIndicator_continuousCompactSupport m.mf hK.1 hK.2) (cc_of_LCC (hf j).1),
    convolution_eK_left m.mf hK.1 hK.2 fun k hk x => ((hf j).2 k hk x).1]
  congr 1; funext w s
  exact (X w).2.1 s

variable {Q : Quat F} [Countable Q.ΓD] {D' : Set (RealCenterTimesFiniteGL2 F)} (hD' : IsFundamentalDomain Q.ΓD D' m.μ')

theorem adm_Ph_left_translate (hS : RealGL2BasicProperties) (hC : PairConvolutionClosed) (hX : MassConvolution) (hA : SimpleTraceFormula.AdmissibleTestFunctions) [∀ w : RP F, IsTwoSidedHaarMeasure (m.mw w)]
    (hcp : ∃ A, IsCompact A ∧ D' ⊆ A) (hfin : m.μ' D' < ⊤)
    (hΓ : ∀ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A → (A ∩ Q.ΓD).Finite) (hε : ∀ w, SmP (ε w)) (hK : IsCompactOpenSubgroup K)
    (ht : ∀ j w, SmP (t j w)) (hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j)) (g : RealCenterTimesFiniteGL2 F) :
    Adm (∅ : Set (Subgroup (RealCenterTimesFiniteGL2 F))) hD' (fun y => MatchingQuaternionKernel m ε t f (g⁻¹ * y)) := by
  have A := hA (RealCenterTimesFiniteGL2 F) Q.ΓD m.μ' D' ∅ hD' hfin hΓ
  have sm : ∀ a : RealCenterTimesFiniteGL2 F → ℂ, IsContinuousCompactSupport₈ a → IsSmoothingFunction ∅ hD' a := fun a h => A.2.2.2.2.2.1 hcp a h.1 h.2
  have X := fun (j : J) w => hX _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε ht j w).1
    (pairs m ε t hS hC hε ht j w).2.1
  have Y := fun (j : J) w => hX _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε ht j w).2.1
    (pairs m ε t hS hC hε ht j w).1
  have Z := fun (j : J) w => hX _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε ht j w).2.2
    (pairs m ε t hS hC hε ht j w).1
  have cB : ∀ j, IsContinuousCompactSupport₈ (QuaternionTensorFunction m ε t f j) := fun j => quaternionPureTensor_continuousCompactSupport (fun w => (Y j w).1) (cc_of_LCC (hf j).1)
  have cP : IsContinuousCompactSupport₈ (MatchingQuaternionKernel m ε t f) := cc_sum fun j => quaternionPureTensor_continuousCompactSupport (fun w => (Z j w).1) (cc_of_LCC (hf j).1)
  have cT := cc_left cP g
  by_cases hJ : Nonempty J
  · obtain ⟨j₀⟩ := hJ
    have cE : IsContinuousCompactSupport₈ (QuaternionSquareTestFunction m ε K) := quaternionPureTensor_continuousCompactSupport (fun w => (X j₀ w).1) (normalizedIndicator_continuousCompactSupport m.mf hK.1 hK.2)
    refine adm_of hD' hA hfin hΓ (fun _ : J => 1) (fun _ y => QuaternionSquareTestFunction m ε K (g⁻¹ * y)) (QuaternionTensorFunction m ε t f)
      (fun j => ⟨sm _ (cc_left cE g), sm _ (cc_adj (cB j))⟩) (fun y => ?_) cT.1 cT.2 fun x =>
      (A.1 _ cT.1 cT.2).2 (fun U h => absurd h (Set.notMem_empty U)) (fun U h => absurd h (Set.notMem_empty U)) x
    simp only [MatchingQuaternionKernel, Finset.sum_apply, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [quaternionPureTensor_mt_eq_convolution m ε K t f hS hC hX hε hK ht hf j]
    exact congrFun (SimpleTraceFormula.TensorTestFunction.convolution_translate_left (m := m.μ') _ _ g) y
  · have : IsEmpty J := not_nonempty_iff.1 hJ
    refine adm_of hD' hA hfin hΓ (fun _ : J => 1) (fun _ _ => 0) (fun _ _ => 0) (fun j => isEmptyElim j)
      (fun y => by simp [MatchingQuaternionKernel]) cT.1 cT.2 fun x =>
      (A.1 _ cT.1 cT.2).2 (fun U h => absurd h (Set.notMem_empty U)) (fun U h => absurd h (Set.notMem_empty U)) x

theorem Ph_central_shift_eq_sum (hS : RealGL2BasicProperties) (hC : PairConvolutionClosed) (hX : MassConvolution) (hε : ∀ w, SmP (ε w)) (ht : ∀ j w, SmP (t j w))
    (s : Multiplicative (RP F → ℝ)) (y : RealCenterTimesFiniteGL2 F) :
    MatchingQuaternionKernel m ε t f ((MonoidHom.inl _ (FiniteAdelicGL2 F) s)⁻¹ * y) = (∑ j, quaternionPureTensor (fun w => mt (m.κ w) (TranslatedPairs m ε t s j w)) (f j)) y := by
  simp only [MatchingQuaternionKernel, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h2 : ((MonoidHom.inl _ (FiniteAdelicGL2 F) s)⁻¹ * y).2 = y.2 := by
    show (1 : FiniteAdelicGL2 F)⁻¹ * y.2 = y.2
    simp
  have h1 : ∀ w, mt (m.κ w) (snd (m.mw w) (ε w) (t j w)) (Multiplicative.toAdd ((MonoidHom.inl _ (FiniteAdelicGL2 F) s)⁻¹ * y).1 w) =
      mt (m.κ w) (TranslatedPairs m ε t s j w) (Multiplicative.toAdd y.1 w) := fun w =>
    ((hX _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε ht j w).2.2
      (pairs m ε t hS hC hε ht j w).2.2).2.2.1 (-(Multiplicative.toAdd s w)) (Multiplicative.toAdd y.1 w)).symm
  simp only [quaternionPureTensor, h1, h2]
end quaternion_facts_hold
end CuspidalKernelTraces
end QuaternionJacquetLanglands
end
end
section
open scoped ComplexConjugate Classical ENNReal SimpleTraceFormula
open MeasureTheory Filter Matrix Complex
open SimpleTraceFormula (cv adj AutomorphicKernel HasTr Op LC Adm IsSmoothingFunction LG IsTwoSidedHaarMeasure)
open AutomorphicRepresentationsGL (RP)
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalKernelTraces

theorem Op_comb {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {μ : Measure H} [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (π : LocalHarmonicAnalysis.UnitaryContinuousRep H) {ι : Type} [Fintype ι] (c : ι → ℂ) {a : ι → H → ℂ}
    (ha : ∀ i, Integrable (a i) μ) : Op π μ (fun x => ∑ i, c i * a i x) = ∑ i, c i • Op π μ (a i) := by
  rw [SimpleTraceFormula.SimpleTraceFormulaKernel.Op_sum π _ fun i => (ha i).const_mul (c i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext v
  rw [ContinuousLinearMap.smul_apply, SimpleTraceFormula.SimpleTraceFormulaKernel.Op_eq π ((ha i).const_mul (c i)), SimpleTraceFormula.SimpleTraceFormulaKernel.Op_eq π (ha i), ← integral_smul]
  simp only [mul_smul]

section tr
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem tr_comb (N : SimpleTraceFormula.TraceCalculus) (P : E →L[ℂ] E) {ι : Type} [Fintype ι] (c cb : ι → ℂ) (X : ι → E →L[ℂ] E)
    (h : ∀ i, HasTr (P * X i) (cb i)) {d : ℂ} (hd : HasTr (P * ∑ i, c i • X i) d) : d = ∑ i, c i * cb i := by
  have e : P * ∑ i, c i • X i = ∑ i, c i • (P * X i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_smul_comm _ _ _
  rw [e] at hd
  exact (N E).1 _ _ _ hd (SimpleTraceFormula.SimpleTraceFormulaKernel.hasTr_sum N _ _ _ fun i => hasTr_smul N (c i) (h i))

theorem tr_sgn (N : SimpleTraceFormula.TraceCalculus) {P X : E →L[ℂ] E} {a c : ℂ} (ha : a * a = 1) (h : HasTr (P * (a • X)) c) :
    HasTr (P * X) (a * c) := by
  have := hasTr_smul N a h
  rwa [mul_smul_comm, smul_smul, ha, one_smul] at this
end tr

theorem fin_alg {J : Type} [Fintype J] (A M c₁ c₂ : J → ℂ) {C a c : ℂ} (n0 : C ≠ 0) (ha : a * a = 1)
    (hA : ∀ j, A j = C * M j) (e1 : c = ∑ j, A j * c₁ j) (e2 : a * c = ∑ j, A j * c₂ j) :
    ∑ j, M j * c₁ j = a * ∑ j, M j * c₂ j := by
  refine mul_left_cancel₀ n0 ?_
  simp only [hA, mul_assoc, ← Finset.mul_sum] at e1 e2
  rw [← e1, mul_left_comm, ← e2, ← mul_assoc, ha, one_mul]

theorem sgn_sq (d : ℕ) : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by
  rw [← mul_pow]; simp

section core
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {Q : Quat F} [LG (AdelicGL2₂ F)] [LG (FiniteAdelicGL2 F)]
  [LG RealGL2] [Countable (ΓA F)] [LG (RealCenterTimesFiniteGL2 F)] [Countable Q.ΓD] (m : CompatibleHaarMeasures F) [IsTwoSidedHaarMeasure m.μ] [IsTwoSidedHaarMeasure m.μ'] [IsTwoSidedHaarMeasure m.mf]
  [∀ w : RP F, IsTwoSidedHaarMeasure (m.mw w)] {D : Set (AdelicGL2₂ F)} (hD : IsFundamentalDomain (ΓA F) D m.μ) {D' : Set (RealCenterTimesFiniteGL2 F)}
  (hD' : IsFundamentalDomain Q.ΓD D' m.μ') (ε : RP F → Bool → RealGL2 → ℂ) (K : Subgroup (FiniteAdelicGL2 F)) {J : Type} [Fintype J]
  (t : J → RP F → Bool → RealGL2 → ℂ) (f : J → FiniteAdelicGL2 F → ℂ)

theorem one_tr (hMC : MassConvolution) (hLV : KernelCuspidality) (hP : TensorFunctionCalculus) (hSm : TensorSmoothing) (hG : GeometricSidesEqual) (hC : PairConvolutionClosed) (hS : RealGL2BasicProperties)
    (hSTF : SimpleTraceFormula.TwistedKernelTraceFormula) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hN : SimpleTraceFormula.TraceCalculus) (hd : 1 < Module.finrank ℚ F) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q' : Set (AdelicGL2₂ F), IsCompact Q' → (Q' ∩ ΓA F).Finite) (hfin' : m.μ' D' < ⊤)
    (hΓ' : ∀ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A → (A ∩ Q.ΓD).Finite) (hcp : ∃ A, IsCompact A ∧ D' ⊆ A)
    (hε : ∀ w, SmP (ε w)) (hadj : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K)
    (hj : ∀ j, (∀ w, SmP (t j w)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j) ∧ Reg (f j)) (hc : ∀ b, KernelConstantTermVanishes (P0 t f b))
    (s : Multiplicative (RP F → ℝ)) :
    HasTr ((LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD).L (realCenterHom F s) * Op (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) m.μ fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b x)
      (∫ x in D, AutomorphicKernel (ΓA F) (fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b ((realCenterHom F s)⁻¹ * x)) x x ∂m.μ) ∧
    HasTr ((LC ∅ hD').L (MonoidHom.inl _ (FiniteAdelicGL2 F) s) *
        (((-1 : ℂ) ^ Fintype.card (RP F)) • Op (LC ∅ hD') m.μ' (MatchingQuaternionKernel m ε t f)))
      (∫ x in D, AutomorphicKernel (ΓA F) (fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b ((realCenterHom F s)⁻¹ * x)) x x ∂m.μ) := by
  have ht : ∀ j w, SmP (t j w) := fun j w => (hj j).1 w
  have hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j) := fun j => ⟨(hj j).2.1, (hj j).2.2.1⟩
  have admψ := psi_adm m ε K t f hD hP hS hA hLV hSm hfin hΓ hε hadj hK ht hf hc
  have admφ := adm_Ph_left_translate m ε K t f hD' hS hC hMC hA hcp hfin' hΓ' hε hK ht hf
  have iψ : Integrable (fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b x) m.μ := by
    simpa only [inv_one, one_mul] using (hasTrace_eq_integral_kernel hD hSTF hfin hΓ (admψ 1)).1
  have iφ : Integrable (MatchingQuaternionKernel m ε t f) m.μ' := by
    simpa only [inv_one, one_mul] using (hasTrace_eq_integral_kernel hD' hSTF hfin' hΓ' (admφ 1)).1
  have s1 := hasTrace_eq_integral_kernel hD hSTF hfin hΓ (admψ (realCenterHom F s))
  have s2 := hasTrace_eq_integral_kernel hD' hSTF hfin' hΓ' (admφ (MonoidHom.inl _ (FiniteAdelicGL2 F) s))
  have e1 : (fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b ((realCenterHom F s)⁻¹ * x)) =
      ∑ j, tn (fun w => TranslatedPairs m ε t s j w true - TranslatedPairs m ε t s j w false) (f j) := funext (psi_eq m ε t f s)
  have e2 : (fun y => MatchingQuaternionKernel m ε t f ((MonoidHom.inl _ (FiniteAdelicGL2 F) s)⁻¹ * y)) =
      ∑ j, quaternionPureTensor (fun w => mt (m.κ w) (TranslatedPairs m ε t s j w)) (f j) :=
    funext (Ph_central_shift_eq_sum m ε t f hS hC hMC hε ht s)
  have g := hG F hd Q m D D' J (TranslatedPairs m ε t s) f hD hD' (fun j => ⟨fun w => hS.2.2.2.2.2.2.2.1 _ _
    (pairs m ε t hS hC hε ht j w).2.2, (hj j).2.1, (hj j).2.2.2⟩)
    (by
      obtain ⟨B, hB⟩ := s1.2.1
      exact ⟨B, fun x => by rw [← e1]; exact hB x x⟩)
  rw [← e1, ← e2] at g
  refine ⟨?_, ?_⟩
  · rw [← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_left _ iψ]; exact s1.2.2
  · rw [mul_smul_comm, ← SimpleTraceFormula.SimpleTraceFormulaKernel.Op_left _ iφ, g]
    exact hasTr_smul hN _ s2.2.2

theorem sep_step (hMC : MassConvolution) (hSep : ProductGroupSeparation) (hLV : KernelCuspidality) (hP : TensorFunctionCalculus) (hSm : TensorSmoothing) (hG : GeometricSidesEqual) (hC : PairConvolutionClosed)
    (hS : RealGL2BasicProperties) (hSTF : SimpleTraceFormula.TwistedKernelTraceFormula) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hN : SimpleTraceFormula.TraceCalculus) (hd : 1 < Module.finrank ℚ F) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q' : Set (AdelicGL2₂ F), IsCompact Q' → (Q' ∩ ΓA F).Finite) (hfin' : m.μ' D' < ⊤)
    (hΓ' : ∀ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A → (A ∩ Q.ΓD).Finite) (hcp : ∃ A, IsCompact A ∧ D' ⊆ A)
    (hε : ∀ w, SmP (ε w)) (hadj : ∀ w β, adj (ε w β) = ε w β) (hK : IsCompactOpenSubgroup K)
    (hj : ∀ j, (∀ w, SmP (t j w)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j) ∧ Reg (f j)) (hc : ∀ b, KernelConstantTermVanishes (P0 t f b)) :
    ∃ P P' c, IsFixedVectorProjection (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) (Set.range zI) P ∧ IsFixedVectorProjection (LC ∅ hD') (Set.range fun s => (s, 1)) P' ∧
      HasTr (P * Op (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) m.μ fun x => ∑ b, signProduct b * SmoothedTensorSum m ε t f b x) c ∧
      HasTr (P' * (((-1 : ℂ) ^ Fintype.card (RP F)) • Op (LC ∅ hD') m.μ' (MatchingQuaternionKernel m ε t f))) c := by
  have cj : Continuous (MonoidHom.inl (Multiplicative (RP F → ℝ)) (FiniteAdelicGL2 F)) :=
    continuous_id.prodMk continuous_const
  obtain ⟨P, hP1⟩ := (hSep _ _ _ (realCenterHom F) (MonoidHom.inl _ (FiniteAdelicGL2 F)) (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) (LC ∅ hD') (continuous_jz F) cj).1
  obtain ⟨P', hP2⟩ := (hSep _ _ _ (MonoidHom.inl _ (FiniteAdelicGL2 F)) (realCenterHom F) (LC ∅ hD') (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) cj (continuous_jz F)).1
  obtain ⟨c, hc1, hc2⟩ := ((hSep _ _ _ (realCenterHom F) (MonoidHom.inl _ (FiniteAdelicGL2 F)) (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) (LC ∅ hD') (continuous_jz F)
    cj).2 P P' hP1 hP2).2.2 _ _ _ (one_tr m hD hD' ε K t f hMC hLV hP hSm hG hC hS hSTF hA hN hd hfin hΓ hfin' hΓ'
      hcp hε hadj hK hj hc)
  exact ⟨P, P', c, range_centerHom_eq_range_realCenter F ▸ hP1, hP2, hc1, hc2⟩

include hD hD' in
theorem core (hMC : MassConvolution) (hSep : ProductGroupSeparation) (hLV : KernelCuspidality) (hP : TensorFunctionCalculus) (hSm : TensorSmoothing) (hSp : GL2SpectralSide) (hSD : QuaternionSpectralSide) (hG : GeometricSidesEqual)
    (hC : PairConvolutionClosed) (hS : RealGL2BasicProperties) (hSTF : SimpleTraceFormula.TwistedKernelTraceFormula) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hN : SimpleTraceFormula.TraceCalculus) (hAM : AbelMultiplicativity)
    (hd : 1 < Module.finrank ℚ F) (hfin : m.μ D < ⊤)
    (hΓ : ∀ Q' : Set (AdelicGL2₂ F), IsCompact Q' → (Q' ∩ ΓA F).Finite) (hfin' : m.μ' D' < ⊤)
    (hΓ' : ∀ A : Set (RealCenterTimesFiniteGL2 F), IsCompact A → (A ∩ Q.ΓD).Finite) (hcp : ∃ A, IsCompact A ∧ D' ⊆ A)
    (hε : Eps ε) (hK : IsCompactOpenSubgroup K)
    (hj : ∀ j, (∀ w, SmP (t j w)) ∧ SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j) ∧ Reg (f j)) (hc : ∀ b, KernelConstantTermVanishes (P0 t f b)) :
    ∃ c₁ c₂ : J → ℂ, (∀ j, HasTraceOnFiniteSpace (iF F) m.mf (HolomorphicFormsOfLevel K) (f j) (c₁ j) ∧ HasTraceOnFiniteSpace (MonoidHom.id _) m.mf (FormsOfLevel₃ Q.Γ ℂ K) (f j) (c₂ j)) ∧
      ∑ j, (∏ w, ∫ s, mass (t j w false) s) * c₁ j =
        (-1) ^ Fintype.card (RP F) * ∑ j, (∏ w, ∫ s, mass (t j w false) s) * c₂ j := by
  have hε₁ := fun w => (hε w).1
  have ht : ∀ j w, SmP (t j w) := fun j w => (hj j).1 w
  have hf : ∀ j, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (f j) ∧ SimpleTraceFormula.BiInv K (f j) := fun j => ⟨(hj j).2.1, (hj j).2.2.1⟩
  obtain ⟨P, P', c, hP1, hP2, hc1, hc2⟩ := sep_step m hD hD' ε K t f hMC hSep hLV hP hSm hG hC hS hSTF hA hN hd hfin
    hΓ hfin' hΓ' hcp hε₁ (fun w => (hε w).2.1) hK hj hc
  have admb := fun b => adm_Pb m ε K t f hD hP hS hA hLV hSm hfin hΓ hε₁ (fun w => (hε w).2.1) hK ht hf b (hc b)
  have hb : ∀ b, ∃ c, HasTr (P * Op (LC (SimpleTraceFormula.AdelicUnipotentRadicals F 2) hD) m.μ (SmoothedTensorSum m ε t f b)) c := fun b => by
    obtain ⟨c, h, -⟩ := (hN _).2.2.1 _ P _ (hasTrace_eq_integral_kernel hD hSTF hfin hΓ (admb b)).2.2
    exact ⟨c, h⟩
  choose cb hcb using hb
  obtain ⟨c₁, hc₁, e₁⟩ := hSp F m D hD ε K P J t f cb hε hK hP1 (fun j => ⟨ht j, (hj j).2.1, (hj j).2.2.1⟩) hcb
  rw [Op_comb _ _ fun b => (hasTrace_eq_integral_kernel hD hSTF hfin hΓ (admb b)).1] at hc1
  have hc3 := tr_comb hN P signProduct cb _ hcb hc1
  have hc4 := tr_sgn hN (sgn_sq (Fintype.card (RP F))) hc2
  obtain ⟨c₂, hc₂, e₂⟩ := hSD F Q m D' hD' K P' J _ f _ hcp hK hP2
    (fun j => ⟨fun w => (hMC _ (m.hw w).1 _ (m.hw w).2.2 _ _ (pairs m ε t hS hC hε₁ ht j w).2.2
      (pairs m ε t hS hC hε₁ ht j w).2.2).1, (hj j).2.1, (hj j).2.2.1⟩) hc4
  have hM := fun w => exists_integral_mt_snd_eq_const_mul hS hAM _ (m.hw w).1 (m.hw w).2.1 (m.hw w).2.2 (isPair_of_smoothPair₂ hS (hε₁ w)) (hε w).2.2
  choose C hC0 hCt using hM
  have n0 : (∏ w, C w) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hC0 w
  refine ⟨c₁, c₂, fun j => ⟨hc₁ j, hc₂ j⟩, fin_alg _ _ c₁ c₂ n0 (sgn_sq _) (fun j => ?_) (hc3.trans e₁) e₂⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => hCt w _ (isPair_of_smoothPair₂ hS (ht j w))
end core

theorem ti0 (hX : CompatibleMeasuresExist) (hMC : MassConvolution) (hSep : ProductGroupSeparation) (hLV : KernelCuspidality) (hP : TensorFunctionCalculus) (hSm : TensorSmoothing) (hSp : GL2SpectralSide) (hSD : QuaternionSpectralSide)
    (hG : GeometricSidesEqual) (hC : PairConvolutionClosed) (hS : RealGL2BasicProperties) (hLat : QuaternionUnitsCocompactLattice) (hSTF : SimpleTraceFormula.TwistedKernelTraceFormula) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hN : SimpleTraceFormula.TraceCalculus)
    (hT : SimpleTraceFormula.AdelicGroupProperties) (hAM : AbelMultiplicativity) : CuspidalKernelTraceIdentity := by
  intro F _ _ _ hd Q mf K J _ t f hmf hK hj hct
  have sf := hT F 2
  have : LG (AdelicGL2₂ F) := sf.lgA
  have : LG (FiniteAdelicGL2 F) := sf.lgF
  have : LG RealGL2 := hS.1
  have : Countable (ΓA F) := sf.cnt (Real.log 2)
  obtain ⟨lgD, uhD, hLc⟩ := hLat F Q
  have := lgD
  have c2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨cntD, discD, -, D', -, ⟨A, cA, sA⟩, fdD'⟩ := hLc (Real.log 2) c2
  have : Countable Q.ΓD := cntD
  obtain ⟨m, rfl⟩ := hX F mf hmf
  have : IsTwoSidedHaarMeasure m.μ := sf.uhA _ m.hμ
  have : IsTwoSidedHaarMeasure m.μ' := uhD _ m.hμ'
  have : IsTwoSidedHaarMeasure m.mf := sf.uhF _ m.hf
  have : ∀ w : RP F, IsTwoSidedHaarMeasure (m.mw w) := fun w => hS.2.1 _ (m.hw w).1
  obtain ⟨⟨D, hD⟩, fin⟩ := sf.fd two_pos _ c2 m.μ m.hμ
  have hD' : IsFundamentalDomain Q.ΓD D' m.μ' := fdD' m.μ'
  have pz : IsPair (fG 0) := ⟨0, ⟨continuous_const, HasCompactSupport.zero⟩, fun _ => rfl⟩
  have ex := fun w : RP F => (hMC _ (m.hw w).1 _ (m.hw w).2.2 _ _ pz pz).2.2.2
  choose ε hε hadj hmass using ex
  exact core m hD hD' ε K t f hMC hSep hLV hP hSm hSp hSD hG hC hS hSTF hA hN hAM hd (fin D hD)
    (sf.disc two_pos _ c2) (lt_of_le_of_lt (measure_mono sA) cA.measure_lt_top) discD ⟨A, cA, sA⟩
    (fun w => ⟨hε w, hadj w, hmass w⟩) hK hj hct
end QuaternionJacquetLanglands.CuspidalKernelTraces
end
end
section
noncomputable section
namespace QuaternionJacquetLanglands.CuspidalKernelTraces

theorem cuspidalKernelTraceIdentity_of_cocompactLattice (hX : CompatibleMeasuresExist) (hMC : MassConvolution) (hSep : ProductGroupSeparation) (hLV : KernelCuspidality) (hP : TensorFunctionCalculus) (hSm : TensorSmoothing) (hSp : GL2SpectralSide) (hSD : QuaternionSpectralSide)
    (hG : GeometricSidesEqual) (hC : PairConvolutionClosed) (hS : RealGL2BasicProperties) (hLat : QuaternionUnitsCocompactLattice) (hSTF : SimpleTraceFormula.TwistedKernelTraceFormula) (hA : SimpleTraceFormula.AdmissibleTestFunctions) (hN : SimpleTraceFormula.TraceCalculus)
    (hT : SimpleTraceFormula.AdelicGroupProperties) : CuspidalKernelTraceIdentity :=
  ti0 hX hMC hSep hLV hP hSm hSp hSD hG hC hS hLat hSTF hA hN hT
    (QuaternionJacquetLanglands.abelMultiplicativity_of_abelInjectivity hS QuaternionJacquetLanglands.IwasawaHaarMeasure₂.iwasawaIntegration_holds QuaternionJacquetLanglands.abelTransformEquality_holds (QuaternionJacquetLanglands.AbelTransformInjectivity.abelInjectivity_of_abelTransformEquality hS QuaternionJacquetLanglands.abelTransformEquality_holds))
end QuaternionJacquetLanglands.CuspidalKernelTraces
end
end
