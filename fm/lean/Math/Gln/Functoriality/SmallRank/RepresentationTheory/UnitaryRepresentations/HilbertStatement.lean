import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.CuspidalUnitaryRepresentation
import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.SchurLemma
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.VolumeAndSpectrum
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.FixedVectorProjection
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.CompactQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormSeparation.HeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
structure UnitaryContinuousRep (H : Type) [Group H] [TopologicalSpace H] where
  E : Type
  [nac : NormedAddCommGroup E]
  [innerProductStructure : InnerProductSpace ℂ E]
  [cpl : CompleteSpace E]
  ρ : H →* (E ≃ₗᵢ[ℂ] E)
  cont : ∀ x, Continuous fun g => ρ g x
attribute [instance] UnitaryContinuousRep.nac UnitaryContinuousRep.innerProductStructure UnitaryContinuousRep.cpl
section defs
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
abbrev ur (σ : URep H) : UnitaryContinuousRep H := { E := σ.E, ρ := σ.ρ, cont := σ.cont }
def UnitaryContinuousRep.IsClosedInvariant (π : UnitaryContinuousRep H) (W : Submodule ℂ π.E) : Prop := IsClosed (W : Set π.E) ∧ ∀ g, ∀ x ∈ W, π.ρ g x ∈ W
abbrev UnitaryContinuousRep.toURep (π : UnitaryContinuousRep H) (hn : Nontrivial π.E) (hi : ∀ W, π.IsClosedInvariant W → W = ⊥ ∨ W = ⊤) : URep H :=
  { E := π.E, ρ := π.ρ, cont := π.cont, nontriv := hn, irr := fun W a b => hi W ⟨a, b⟩ }
abbrev UnitaryContinuousRep.comp (π : UnitaryContinuousRep H) (j : G →* H) (hj : Continuous j) : UnitaryContinuousRep G :=
  { E := π.E, ρ := π.ρ.comp j, cont := fun x => (π.cont x).comp hj }
abbrev unitaryPullback (σ : URep H) (j : G →* H) (hj : Continuous j) (hs : Function.Surjective j) : URep G :=
  { E := σ.E, ρ := σ.ρ.comp j, cont := fun x => (σ.cont x).comp hj, nontriv := σ.nontriv
    irr := fun W a b => σ.irr W a fun g x hx => by obtain ⟨g, rfl⟩ := hs g; exact b g x hx }
theorem UnitaryContinuousRep.mul (π : UnitaryContinuousRep H) (g h : H) (x : π.E) : π.ρ (g * h) x = π.ρ g (π.ρ h x) := by rw [map_mul]; rfl
theorem UnitaryContinuousRep.one (π : UnitaryContinuousRep H) (x : π.E) : π.ρ 1 x = x := by rw [map_one]; rfl
def UnitaryContinuousRep.subρ (π : UnitaryContinuousRep H) {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) : H →* (W ≃ₗᵢ[ℂ] W) where
  toFun g := { toFun := fun x => ⟨π.ρ g x, h.2 g _ x.2⟩
               invFun := fun x => ⟨π.ρ g⁻¹ x, h.2 _ _ x.2⟩
               map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
               map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
               left_inv := fun x => Subtype.ext (by simp only [← π.mul, inv_mul_cancel, π.one])
               right_inv := fun x => Subtype.ext (by simp only [← π.mul, mul_inv_cancel, π.one])
               norm_map' := fun x => (π.ρ g).norm_map x }
  map_one' := LinearIsometryEquiv.ext fun x => Subtype.ext (π.one x)
  map_mul' g h := LinearIsometryEquiv.ext fun x => Subtype.ext (π.mul g h x)
abbrev UnitaryContinuousRep.sub (π : UnitaryContinuousRep H) {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) : UnitaryContinuousRep H :=
  { E := W, cpl := h.1.completeSpace_coe, ρ := π.subρ h, cont := fun x => (π.cont x.1).subtype_mk _ }
def UnitaryContinuousRep.IrrSub (π : UnitaryContinuousRep H) (W : Submodule ℂ π.E) : Prop := π.IsClosedInvariant W ∧ W ≠ ⊥ ∧ ∀ W' ≤ W, π.IsClosedInvariant W' → W' = ⊥ ∨ W' = W
def BoundedIntertwiners (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) : Submodule ℂ (A.E →L[ℂ] π.E) where
  carrier := {T | ∀ g u, T (A.ρ g u) = π.ρ (j g) (T u)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h h' g u => by simp [h g u, h' g u]
  smul_mem' := fun c _ h g u => by simp [h g u]
def UnitaryContinuousRep.Disc (π : UnitaryContinuousRep H) : Prop := ∀ x : π.E, x ≠ 0 → ∃ T : π.E →L[ℂ] π.E, IsCompactOperator T ∧ T x ≠ 0 ∧
  ∀ B : π.E →L[ℂ] π.E, (∀ g y, B (π.ρ g y) = π.ρ g (B y)) → ∀ y, B (T y) = T (B y)
def HasCompactOpenSubgroupBasis (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ U
variable [MeasurableSpace H]
def CompactApproximateIdentity (π : UnitaryContinuousRep H) (μ : Measure H) : Prop := ∀ U ∈ 𝓝 (1 : H), ∃ α : H → ℝ, Continuous α ∧
  HasCompactSupport α ∧ Function.support α ⊆ U ∧ (∀ x, 0 ≤ α x) ∧ ∫ x, α x ∂μ = 1 ∧
  IsCompactOperator fun v : π.E => ∫ x, (α x : ℂ) • π.ρ x v ∂μ
variable [OpensMeasurableSpace H] [SecondCountableTopology H]
theorem UnitaryContinuousRep.op_int (π : UnitaryContinuousRep H) {μ : Measure H} {α : H → ℂ} (hα : Integrable α μ) (v : π.E) :
    Integrable (fun x => α x • π.ρ x v) μ :=
  (hα.norm.mul_const ‖v‖).mono' (hα.1.smul (π.cont v).aestronglyMeasurable)
    (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
def UnitaryContinuousRep.op (π : UnitaryContinuousRep H) (μ : Measure H) {α : H → ℂ} (hα : Integrable α μ) : π.E →L[ℂ] π.E :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, α x • π.ρ x v ∂μ
      map_add' := fun v w => by
        simp only [map_add, smul_add]; exact integral_add (π.op_int hα v) (π.op_int hα w)
      map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply, smul_comm (α _) c, integral_smul] }
    (∫ x, ‖α x‖ ∂μ) fun v => by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hα.norm.mul_const _)
        (.of_forall fun x => by rw [norm_smul, LinearIsometryEquiv.norm_map])
end defs
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
open EisensteinContinuation.N
def hsρ (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) : H →* (HS hσ ≃ₗᵢ[ℂ] HS hσ) where
  toFun g := { toFun := π0 hσ g
               invFun := π0 hσ g⁻¹
               map_add' := map_add _
               map_smul' := map_smul _
               left_inv := fun x => by simp only [← π0_mul hσ hD, inv_mul_cancel, π0_one hσ hD]
               right_inv := fun x => by simp only [← π0_mul hσ hD, mul_inv_cancel, π0_one hσ hD]
               norm_map' := π0_norm hσ hD g }
  map_one' := LinearIsometryEquiv.ext (π0_one hσ hD)
  map_mul' g h := LinearIsometryEquiv.ext (π0_mul hσ hD g h)
abbrev lTwoClosureRep (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) : UnitaryContinuousRep H :=
  { E := HS hσ, ρ := hsρ hσ hD, cont := π0_cont hσ hD }
abbrev hsURep (hσ : CuspRep Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ)
    (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) : URep H :=
  (lTwoClosureRep hσ.1 hD).toURep (by
    have : Nontrivial σ := Submodule.nontrivial_iff_ne_bot.2 hσ.2.1
    exact (hilbertEmbedding_injective hσ.1 hD).nontrivial) fun W h => irr hσ.1 hD hΓ hσ.2.2 W h.1 h.2
def back (hσ : ClosedInv Γ 𝒩 μ D σ) (Z : Submodule ℂ (HS hσ)) : Submodule ℂ (H → ℂ) :=
  (Z.comap (jH hσ)).map σ.subtype
end hs
section alg
variable {A B Y : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup Y] [Module ℂ Y]
def PD (ip : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) : Prop :=
  (∀ x, x ≠ 0 → 0 < (ip x x).re) ∧ ∀ x y, ip y x = starRingEnd ℂ (ip x y)
def IsOrthonormalForForm (ip : A →ₗ⋆[ℂ] A →ₗ[ℂ] ℂ) {m : ℕ} (e : Fin m → A) : Prop := ∀ a b, ip (e a) (e b) = if a = b then 1 else 0
def AreIsomorphicRepresentations {G : Type} [Group G] (π : Representation ℂ G A) (π' : Representation ℂ G B) : Prop :=
  ∃ e : A ≃ₗ[ℂ] B, ∀ g x, e (π g x) = π' g (e x)
end alg
section flath
variable {H G1 G2 : Type} [Group H] [TopologicalSpace H] [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2]
structure Gen2 (j1 : G1 →* H) (j2 : G2 →* H) : Prop where
  c1 : Continuous j1
  c2 : Continuous j2
  comm : ∀ a b, j1 a * j2 b = j2 b * j1 a
  surj : ∀ h, ∃ a b, h = j1 a * j2 b
structure Fl (j1 : G1 →* H) (j2 : G2 →* H) : Prop extends Gen2 j1 j2 where
  lg : HasCompactOpenSubgroupBasis G2
  nb : ∀ J : Subgroup G2, IsOpen (J : Set G2) → {h | ∃ a, ∃ b ∈ J, h = j1 a * j2 b} ∈ 𝓝 (1 : H)
def OpenFixedVectors (π : UnitaryContinuousRep H) (j2 : G2 →* H) : Submodule ℂ π.E where
  carrier := {x | ∀ᶠ h in 𝓝 (1 : G2), π.ρ (j2 h) x = x}
  zero_mem' := .of_forall fun _ => map_zero _
  add_mem' := fun h h' => (h.and h').mono fun _ e => by rw [map_add, e.1, e.2]
  smul_mem' := fun c _ h => h.mono fun _ e => by rw [map_smul, e]
theorem conj_ev {p : G2 → Prop} (h : ∀ᶠ k in 𝓝 (1 : G2), p k) (b : G2) : ∀ᶠ k in 𝓝 (1 : G2), p (b⁻¹ * k * b) :=
  ((show Continuous fun k : G2 => b⁻¹ * k * b by fun_prop).tendsto' 1 1 (by simp)).eventually h
def SmoothVectorRep (π : UnitaryContinuousRep H) (j2 : G2 →* H) : Representation ℂ G2 (OpenFixedVectors π j2) where
  toFun b := (π.ρ (j2 b)).toLinearEquiv.toLinearMap.restrict fun x hx => (conj_ev hx b).mono fun k e => by
    have := congrArg (π.ρ (j2 b)) e
    rwa [← π.mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, π.mul] at this
  map_one' := LinearMap.ext fun x => Subtype.ext (by show π.ρ (j2 1) x = x; rw [map_one, π.one])
  map_mul' a b := LinearMap.ext fun x => Subtype.ext (by
    show π.ρ (j2 (a * b)) x = π.ρ (j2 a) (π.ρ (j2 b) x); rw [map_mul, π.mul])
def JSp (E : URep G1) (π : UnitaryContinuousRep H) (j1 : G1 →* H) (j2 : G2 →* H) : Submodule ℂ (E.E →L[ℂ] π.E) where
  carrier := {T | T ∈ BoundedIntertwiners E π j1 ∧ ∀ᶠ h in 𝓝 (1 : G2), ∀ u, π.ρ (j2 h) (T u) = T u}
  zero_mem' := ⟨zero_mem _, .of_forall fun _ _ => map_zero _⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, (h.2.and h'.2).mono fun _ e u => by simp [e.1 u, e.2 u]⟩
  smul_mem' := fun c _ h => ⟨Submodule.smul_mem _ c h.1, h.2.mono fun _ e u => by simp [e u]⟩
variable {j1 : G1 →* H} {j2 : G2 →* H}
def UnitaryMultiplicityRepresentation (f : Gen2 j1 j2) (E : URep G1) (π : UnitaryContinuousRep H) : Representation ℂ G2 (JSp E π j1 j2) where
  toFun b :=
    { toFun := fun T => ⟨(π.ρ (j2 b)).toContinuousLinearEquiv.toContinuousLinearMap.comp T.1, fun g u => by
        show π.ρ _ (T.1 _) = π.ρ _ (π.ρ _ (T.1 u))
        rw [T.2.1, ← π.mul, ← π.mul, f.comm],
        (conj_ev T.2.2 b).mono fun k e u => by
          have := congrArg (π.ρ (j2 b)) (e u)
          rwa [← π.mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left, map_mul, π.mul] at this⟩
      map_add' := fun _ _ => Subtype.ext (ContinuousLinearMap.comp_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (ContinuousLinearMap.comp_smul _ _ _) }
  map_one' := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
    show π.ρ (j2 1) (T.1 u) = T.1 u; rw [map_one, π.one])
  map_mul' a b := LinearMap.ext fun T => Subtype.ext (ContinuousLinearMap.ext fun u => by
    show π.ρ (j2 (a * b)) _ = π.ρ (j2 a) (π.ρ (j2 b) (T.1 u)); rw [map_mul, π.mul]; rfl)
structure FlathSmoothTensorDecomposition (f : Gen2 j1 j2) (π : UnitaryContinuousRep H) (E : URep G1)
    (ip : JSp E π j1 j2 →ₗ⋆[ℂ] JSp E π j1 j2 →ₗ[ℂ] ℂ) : Prop where
  adm : Admis (UnitaryMultiplicityRepresentation f E π)
  irr : Irred (UnitaryMultiplicityRepresentation f E π)
  pd : PD ip
  inv : ∀ g x y, ip (UnitaryMultiplicityRepresentation f E π g x) (UnitaryMultiplicityRepresentation f E π g y) = ip x y
  inner_eq : ∀ (j j' : JSp E π j1 j2) u u', ⟪j.1 u, j'.1 u'⟫_ℂ = ip j j' * ⟪u, u'⟫_ℂ
  basis : ∀ J : Subgroup G2, IsOpen (J : Set G2) → ∃ (m : ℕ) (e : Fin m → JSp E π j1 j2), IsOrthonormalForForm ip e ∧
    (∀ a, e a ∈ LB.fx (UnitaryMultiplicityRepresentation f E π) J) ∧ (∀ j ∈ LB.fx (UnitaryMultiplicityRepresentation f E π) J, ∑ a, ip (e a) j • e a = j) ∧
    ∀ x, (∀ k ∈ J, π.ρ (j2 k) x = x) → ∑ a, (e a).1 (ContinuousLinearMap.adjoint (e a).1 x) = x
  dens : ∀ (A : Module.End ℂ (JSp E π j1 j2)) (S : Finset (JSp E π j1 j2)), ∃ c : G2 →₀ ℂ,
    ∀ j ∈ S, ∀ u, (c.sum fun h z => z • π.ρ (j2 h) (j.1 u)) = (A j).1 u
  contr : ∀ u, ∃ κ : OpenFixedVectors π j2 →ₗ[ℂ] JSp E π j1 j2, (∀ j x, ip j (κ x) = ⟪j.1 u, x.1⟫_ℂ) ∧
    ∀ h x, κ (SmoothVectorRep π j2 h x) = UnitaryMultiplicityRepresentation f E π h (κ x)
  iso : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G2 Y), Smooth τ → Irred τ →
    ∀ φ : Y →ₗ[ℂ] π.E, φ ≠ 0 → (∀ h y, φ (τ h y) = π.ρ (j2 h) (φ y)) → AreIsomorphicRepresentations τ (UnitaryMultiplicityRepresentation f E π)
  span : ∀ S : Finset (OpenFixedVectors π j2), ∃ (m : ℕ) (u : Fin m → E.E) (κ : Fin m → OpenFixedVectors π j2 →ₗ[ℂ] JSp E π j1 j2),
    Orthonormal ℂ u ∧ (∀ i h x, κ i (SmoothVectorRep π j2 h x) = UnitaryMultiplicityRepresentation f E π h (κ i x)) ∧
    (∀ i j x, ip j (κ i x) = ⟪j.1 (u i), x.1⟫_ℂ) ∧
    ∀ x ∈ Submodule.span ℂ {y | ∃ h, ∃ s ∈ S, y = SmoothVectorRep π j2 h s}, ∑ i, (κ i x).1 (u i) = x.1
variable {U Y : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
def AlgebraicIntertwiners (υ : Representation ℂ G1 U) (τ : Representation ℂ H Y) (j1 : G1 →* H) : Submodule ℂ (U →ₗ[ℂ] Y) where
  carrier := {T | ∀ g u, T (υ g u) = τ (j1 g) (T u)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun h h' g u => by simp [h g u, h' g u]
  smul_mem' := fun c _ h g u => by simp [h g u]
def AlgebraicMultiplicityRepresentation (f : Gen2 j1 j2) (υ : Representation ℂ G1 U) (τ : Representation ℂ H Y) :
    Representation ℂ G2 (AlgebraicIntertwiners υ τ j1) where
  toFun b :=
    { toFun := fun T => ⟨τ (j2 b) ∘ₗ T.1, fun g u => by
        show τ _ (T.1 _) = τ _ (τ _ (T.1 u))
        rw [T.2, ← LB.pi_mul, ← LB.pi_mul, f.comm]⟩
      map_add' := fun _ _ => Subtype.ext (LinearMap.comp_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (LinearMap.comp_smul _ _ _) }
  map_one' := LinearMap.ext fun T => Subtype.ext (by show τ (j2 1) ∘ₗ T.1 = T.1; rw [map_one, map_one]; rfl)
  map_mul' a b := LinearMap.ext fun T => Subtype.ext (by
    show τ (j2 (a * b)) ∘ₗ T.1 = τ (j2 a) ∘ₗ τ (j2 b) ∘ₗ T.1; rw [map_mul, map_mul]; rfl)
structure IsLocalProductBoth (j1 : G1 →* H) (j2 : G2 →* H) : Prop extends Gen2 j1 j2 where
  lg1 : HasCompactOpenSubgroupBasis G1
  lg2 : HasCompactOpenSubgroupBasis G2
  nb : ∀ (J1 : Subgroup G1) (J2 : Subgroup G2), IsOpen (J1 : Set G1) → IsOpen (J2 : Set G2) →
    {h | ∃ a ∈ J1, ∃ b ∈ J2, h = j1 a * j2 b} ∈ 𝓝 (1 : H)
structure IsotypicTensorDecomposition₂ (f : Gen2 j1 j2) (τ : Representation ℂ H Y) (ipY : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ) (υ : Representation ℂ G1 U)
    (ipU : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) (ip : AlgebraicIntertwiners υ τ j1 →ₗ⋆[ℂ] AlgebraicIntertwiners υ τ j1 →ₗ[ℂ] ℂ) : Prop where
  admU : Admis υ
  pdU : PD ipU
  invU : ∀ g x y, ipU (υ g x) (υ g y) = ipU x y
  adm : Admis (AlgebraicMultiplicityRepresentation f υ τ)
  irr : Irred (AlgebraicMultiplicityRepresentation f υ τ)
  pd : PD ip
  inv : ∀ g x y, ip (AlgebraicMultiplicityRepresentation f υ τ g x) (AlgebraicMultiplicityRepresentation f υ τ g y) = ip x y
  inner_eq : ∀ (j j' : AlgebraicIntertwiners υ τ j1) u u', ipY (j.1 u) (j'.1 u') = ip j j' * ipU u u'
  split : ∀ S : Finset Y, ∃ (m : ℕ) (ι : Fin m → AlgebraicIntertwiners υ τ j1) (q : Fin m → Y →ₗ[ℂ] U), IsOrthonormalForForm ip ι ∧
    (∀ a g y, q a (τ (j1 g) y) = υ g (q a y)) ∧ (∀ a u y, ipU u (q a y) = ipY ((ι a).1 u) y) ∧
    (∀ a b u, q a ((ι b).1 u) = if a = b then u else 0) ∧ ∀ y ∈ S, ∑ a, (ι a).1 (q a y) = y
  contr : ∀ u, ∃ κ : Y →ₗ[ℂ] AlgebraicIntertwiners υ τ j1, (∀ j y, ip j (κ y) = ipY (j.1 u) y) ∧
    ∀ h y, κ (τ (j2 h) y) = AlgebraicMultiplicityRepresentation f υ τ h (κ y)
  bij : Function.Bijective (TensorProduct.lift (AlgebraicIntertwiners υ τ j1).subtype)
  iso : ∀ (U' : Type) [AddCommGroup U'] [Module ℂ U'] (υ' : Representation ℂ G1 U'), Irred υ' →
    AlgebraicIntertwiners υ' τ j1 ≠ ⊥ → AreIsomorphicRepresentations υ' υ
end flath
section st
variable (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
def StDisc : Prop := ∀ π : UnitaryContinuousRep H, π.Disc → (∀ W, π.IsClosedInvariant W → W ≠ ⊥ → ∃ V ≤ W, π.IrrSub V) ∧
  ∀ A : URep H, FiniteDimensional ℂ (BoundedIntertwiners A π (MonoidHom.id H))
def GelfandNaimarkSegalProperty : Prop := ∀ (A : URep H) (H' : Type) [Group H'] [TopologicalSpace H'] (π : UnitaryContinuousRep H') (j : H →* H') (a : A.E)
  (x : π.E), a ≠ 0 → (∀ g, ⟪x, π.ρ (j g) x⟫_ℂ = A.co a a g) →
  ∃ T : A.E →ₗᵢ[ℂ] π.E, T a = x ∧ ∀ g u, T (A.ρ g u) = π.ρ (j g) (T u)
def UnitaryFlathProperty [MeasurableSpace H] [OpensMeasurableSpace H] : Prop := ∀ (G1 G2 : Type) [Group G1] [TopologicalSpace G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] (j1 : G1 →* H) (j2 : G2 →* H) (f : Fl j1 j2) (π : URep H)
  (μ : Measure H) [IsFiniteMeasureOnCompacts μ], CompactApproximateIdentity (ur π) μ →
  (∃ E : URep G1, JSp E (ur π) j1 j2 ≠ ⊥) ∧
  ∀ E : URep G1, BoundedIntertwiners E (ur π) j1 ≠ ⊥ → ∃ ip, FlathSmoothTensorDecomposition f.toGen2 (ur π) E ip
def MultiplicitySpaceIrreducible : Prop := ∀ (G1 G2 : Type) [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2]
  (j1 : G1 →* H) (j2 : G2 →* H), Gen2 j1 j2 → ∀ (E : URep H) (A : URep G1), BoundedIntertwiners A (ur E) j1 ≠ ⊥ →
  ∃ (B : URep G2) (Φ : B.E ≃ₗ[ℂ] BoundedIntertwiners A (ur E) j1), (∀ h b u, (Φ (B.ρ h b)).1 u = E.ρ (j2 h) ((Φ b).1 u)) ∧
    ∀ b b' u u', ⟪(Φ b).1 u, (Φ b').1 u'⟫_ℂ = ⟪b, b'⟫_ℂ * ⟪u, u'⟫_ℂ
def SmoothFlathProperty : Prop := ∀ (G1 G2 : Type) [Group G1] [TopologicalSpace G1] [IsTopologicalGroup G1] [Group G2]
  [TopologicalSpace G2] [IsTopologicalGroup G2] (j1 : G1 →* H) (j2 : G2 →* H) (f : IsLocalProductBoth j1 j2) (Y : Type)
  [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ H Y) (ipY : Y →ₗ⋆[ℂ] Y →ₗ[ℂ] ℂ), Admis τ → Irred τ →
  PD ipY → (∀ g x y, ipY (τ g x) (τ g y) = ipY x y) →
  (∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (υ : Representation ℂ G1 U), Irred υ ∧ AlgebraicIntertwiners υ τ j1 ≠ ⊥) ∧
  ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (υ : Representation ℂ G1 U), Irred υ → AlgebraicIntertwiners υ τ j1 ≠ ⊥ →
    ∃ ipU ip, IsotypicTensorDecomposition₂ f.toGen2 τ ipY υ ipU ip
end st
def UEq {H : Type} [Group H] [TopologicalSpace H] (E E' : URep H) : Prop :=
  ∃ e : E.E ≃ₗᵢ[ℂ] E'.E, ∀ g x, e (E.ρ g x) = E'.ρ g (e x)
def ProductGroupComponentsProperty : Prop := ∀ (I : Type) [Fintype I] [DecidableEq I] (G : I → Type) [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)] (H : Type) [Group H] [TopologicalSpace H] (p : (∀ i, G i) →* H),
  Function.Surjective p → ∀ (A : ∀ i, URep (G i)) (a : ∀ i, (A i).E), (∀ i, a i ≠ 0) →
  (∀ E : URep H, (∀ i, ∃ x : E.E, ∀ g, E.co x x (p (Pi.mulSingle i g)) = (A i).co (a i) (a i) g) →
    ∃ x : E.E, x ≠ 0 ∧ ∀ g, E.co x x (p g) = ∏ i, (A i).co (a i) (a i) (g i)) ∧
  ∀ E E' : URep H, (∀ i, ∃ x : E.E, ∀ g, E.co x x (p (Pi.mulSingle i g)) = (A i).co (a i) (a i) g) →
    (∀ i, ∃ x : E'.E, ∀ g, E'.co x x (p (Pi.mulSingle i g)) = (A i).co (a i) (a i) g) → UEq E E'
def DiscreteSpectralDecomposition (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] : Prop :=
  ∀ (Γ : Subgroup H) [Countable Γ] (μ : Measure H) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (D : Set H)
  (𝒩 : Set (Subgroup H)) (hD : IsFundamentalDomain Γ D μ), (∀ K : Set H, IsCompact K → (K ∩ Γ).Finite) →
  μ D < ⊤ → Smoother Γ 𝒩 μ D → (∀ σ (hσ : ClosedInv Γ 𝒩 μ D σ), CompactApproximateIdentity (lTwoClosureRep hσ hD) μ ∧
    (σ ≠ ⊥ → ∃ σ' ≤ σ, CuspRep Γ 𝒩 μ D σ')) ∧ SpecAbs Γ 𝒩 μ D
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open ContinuousLinearMap (adjoint)
section gen
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem adj_tw (T : E →L[ℂ] F) (u : E ≃ₗᵢ[ℂ] E) (v : F ≃ₗᵢ[ℂ] F) (h : ∀ x, T (u x) = v (T x)) (y : F) :
    adjoint T (v y) = u (adjoint T y) := ext_inner_left ℂ fun z => by
  obtain ⟨z, rfl⟩ := u.surjective z
  rw [ContinuousLinearMap.adjoint_inner_right, h, v.inner_map_map, u.inner_map_map,
    ContinuousLinearMap.adjoint_inner_right]
theorem proj_comm (W : Submodule ℂ E) [W.HasOrthogonalProjection] (B : E →L[ℂ] E) (h1 : ∀ x ∈ W, B x ∈ W)
    (h2 : ∀ x ∈ Wᗮ, B x ∈ Wᗮ) (y : E) : W.starProjection (B y) = B (W.starProjection y) :=
  Submodule.eq_starProjection_of_mem_orthogonal (h1 _ (W.starProjection_apply_mem y))
    (by rw [← map_sub]; exact h2 _ (W.sub_starProjection_mem_orthogonal y))
theorem commute_adjoint_of_adjoint_commute {T B : E →L[ℂ] E} (h : ∀ y, adjoint B (T y) = T (adjoint B y)) (y) :
    B (adjoint T y) = adjoint T (B y) := ext_inner_left ℂ fun z => by
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, ← h,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
theorem eig_abs (W : Submodule ℂ E) [W.HasOrthogonalProjection] {S T : E →L[ℂ] E} (Sc : IsCompactOperator S)
    (Ss : ∀ a b, ⟪S a, b⟫_ℂ = ⟪T a, T b⟫_ℂ) (Ss' : ∀ a b, ⟪a, S b⟫_ℂ = ⟪T a, T b⟫_ℂ)
    (P : ∀ y, W.starProjection (S y) = S (W.starProjection y)) {x} (hx : x ∈ W) (Tx : T x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y ∈ W, y ≠ 0 ∧ S y = c • y := by
  have c2 : IsCompactOperator (S ∘L W.starProjection) := Sc.comp_clm _
  have s2 : (S ∘L W.starProjection).IsSymmetric := fun a b => by
    show ⟪S (W.starProjection a), b⟫_ℂ = ⟪a, S (W.starProjection b)⟫_ℂ
    rw [← P b, ← W.inner_starProjection_left_eq_right, Ss, Ss']
  have n2 : S ∘L W.starProjection ≠ 0 := fun e => Tx (inner_self_eq_zero (𝕜 := ℂ).1 (by
    have := congrArg (fun A => A x) e
    simp only [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.2 hx] at this
    rw [← Ss, this]; exact inner_zero_left _))
  by_contra hh
  refine n2 ((ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero c2 s2).1 fun c hc => ?_)
  by_contra c0
  obtain ⟨y, hy⟩ := hc.exists_hasEigenvector
  have e : S (W.starProjection y) = c • y := hy.apply_eq_smul
  have yW : y ∈ W := (W.smul_mem_iff c0).1 (by rw [← e, ← P]; exact W.starProjection_apply_mem _)
  rw [Submodule.starProjection_eq_self_iff.2 yW] at e
  exact hh ⟨c, c0, y, yW, hy.2, e⟩
theorem exists_finiteDimensional_stable_inf_ne_bot (W : Submodule ℂ E) [W.HasOrthogonalProjection] {T : E →L[ℂ] E} (Tc : IsCompactOperator T)
    {x} (hx : x ∈ W) (Tx : T x ≠ 0) (Q : (E →L[ℂ] E) → Prop) (hQ : ∀ B, Q B → Q (adjoint B)) (hP : Q W.starProjection)
    (Tb : ∀ B, Q B → ∀ y, B (T y) = T (B y)) :
    ∃ L : Submodule ℂ E, FiniteDimensional ℂ L ∧ W ⊓ L ≠ ⊥ ∧ ∀ B, Q B → ∀ y ∈ L, B y ∈ L := by
  obtain ⟨S, hS⟩ : ∃ S : E →L[ℂ] E, ∀ y, S y = adjoint T (T y) := ⟨adjoint T ∘L T, fun _ => rfl⟩
  have Sb : ∀ B, Q B → ∀ y, B (S y) = S (B y) := fun B hB y => by
    rw [hS, hS, commute_adjoint_of_adjoint_commute (Tb _ (hQ B hB)), Tb B hB]
  have Sc : IsCompactOperator S := by
    rw [show (S : E → E) = adjoint T ∘ T from funext hS]; exact Tc.clm_comp (adjoint T)
  obtain ⟨c, c0, y, yW, y0, e⟩ := eig_abs W (T := T) Sc
    (fun a b => by rw [hS, ContinuousLinearMap.adjoint_inner_left])
    (fun a b => by rw [hS, ContinuousLinearMap.adjoint_inner_right]) (Sb _ hP) hx Tx
  refine ⟨_, ContinuousLinearMap.finite_dimensional_eigenspace Sc c c0,
    (Submodule.ne_bot_iff _).2 ⟨y, ⟨yW, Module.End.mem_eigenspace_iff.2 e⟩, y0⟩, fun B hB z hz => ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hz ⊢
  exact (Sb B hB z).symm.trans (by rw [show S z = c • z from hz, map_smul])
end gen
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
theorem UnitaryContinuousRep.adj (π : UnitaryContinuousRep H) (g : H) (x y : π.E) : ⟪π.ρ g x, y⟫_ℂ = ⟪x, π.ρ g⁻¹ y⟫_ℂ := by
  rw [← (π.ρ g).inner_map_map x, ← π.mul, mul_inv_cancel, π.one]
def UnitaryContinuousRep.L (π : UnitaryContinuousRep H) (g : H) : π.E →L[ℂ] π.E := (π.ρ g).toContinuousLinearEquiv
theorem UnitaryContinuousRep.L_apply (π : UnitaryContinuousRep H) (g x) : π.L g x = π.ρ g x := rfl
theorem UnitaryContinuousRep.orth_inv (π : UnitaryContinuousRep H) {W : Submodule ℂ π.E} {g : H} (h : ∀ x ∈ W, π.ρ g⁻¹ x ∈ W) :
    ∀ x ∈ Wᗮ, π.ρ g x ∈ Wᗮ := fun x hx => (Submodule.mem_orthogonal' _ _).2 fun u hu => by
  rw [π.adj]; exact (Submodule.mem_orthogonal' _ _).1 hx _ (h u hu)
theorem UnitaryContinuousRep.IsClosedInvariant.orth {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) : π.IsClosedInvariant Wᗮ :=
  ⟨W.isClosed_orthogonal, fun g => π.orth_inv (h.2 _)⟩
theorem UnitaryContinuousRep.IsClosedInvariant.inf {π : UnitaryContinuousRep H} {W W' : Submodule ℂ π.E} (h : π.IsClosedInvariant W) (h' : π.IsClosedInvariant W') : π.IsClosedInvariant (W ⊓ W') :=
  ⟨h.1.inter h'.1, fun g x hx => ⟨h.2 g x hx.1, h'.2 g x hx.2⟩⟩
theorem UnitaryContinuousRep.IsClosedInvariant.hop {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) : W.HasOrthogonalProjection :=
  have := h.1.completeSpace_coe
  inferInstance
theorem UnitaryContinuousRep.IsClosedInvariant.proj {π : UnitaryContinuousRep H} {W : Submodule ℂ π.E} (h : π.IsClosedInvariant W) [W.HasOrthogonalProjection] (g y) :
    W.starProjection (π.ρ g y) = π.ρ g (W.starProjection y) := proj_comm W (π.L g) (h.2 g) (h.orth.2 g) y
theorem total (σ : URep H) (P : Set σ.E) (hP : ∀ g, ∀ x ∈ P, σ.ρ g x ∈ Submodule.span ℂ P) {x} (hx : x ∈ P)
    (h0 : x ≠ 0) {y} (hy : ∀ s ∈ P, ⟪s, y⟫_ℂ = 0) : y = 0 := by
  have inv : ∀ g, ∀ x ∈ Submodule.span ℂ P, σ.ρ g x ∈ Submodule.span ℂ P := fun g x hx =>
    (Submodule.span_le (p := (Submodule.span ℂ P).comap ((ur σ).L g).toLinearMap)).2 (hP g) hx
  rcases σ.irr (Submodule.span ℂ P)ᗮ (Submodule.isClosed_orthogonal _) (fun g => (ur σ).orth_inv (inv _)) with h | h
  · refine (Submodule.eq_bot_iff _).1 h y ((Submodule.mem_orthogonal' _ _).2 fun u hu => ?_)
    exact (Submodule.span_le (p := LinearMap.ker (innerSL ℂ y).toLinearMap)).2
      (fun s hs => inner_eq_zero_symm.1 (hy s hs)) hu
  · exact (h0 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (h ▸ Submodule.mem_top : x ∈ _) x
      (Submodule.subset_span hx)))).elim
def UnitaryContinuousRep.cyc (π : UnitaryContinuousRep H) (x : π.E) : Submodule ℂ π.E := (Submodule.span ℂ (Set.range fun g => π.ρ g x)).topologicalClosure
theorem UnitaryContinuousRep.cyc_le {π : UnitaryContinuousRep H} {W} (h : π.IsClosedInvariant W) {x} (hx : x ∈ W) : π.cyc x ≤ W :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact h.2 g x hx)) h.1
theorem UnitaryContinuousRep.orb_cyc (π : UnitaryContinuousRep H) (x g) : π.ρ g x ∈ π.cyc x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨g, rfl⟩)
theorem UnitaryContinuousRep.mem_cyc (π : UnitaryContinuousRep H) (x) : x ∈ π.cyc x := by simpa only [π.one] using π.orb_cyc x 1
theorem UnitaryContinuousRep.cyc_ci (π : UnitaryContinuousRep H) (x) : π.IsClosedInvariant (π.cyc x) := ⟨Submodule.isClosed_topologicalClosure _, fun g =>
  Submodule.topologicalClosure_minimal (t := (π.cyc x).comap (π.L g).toLinearMap) _ (Submodule.span_le.2 (by
    rintro _ ⟨k, rfl⟩; show π.ρ g (π.ρ k x) ∈ π.cyc x; rw [← π.mul]; exact π.orb_cyc x _))
    ((Submodule.isClosed_topologicalClosure _).preimage (π.L g).continuous)⟩
theorem hom_inner {A : URep G} {π : UnitaryContinuousRep H} {j : G →* H} {T T'} (h : T ∈ BoundedIntertwiners A π j) (h' : T' ∈ BoundedIntertwiners A π j) :
    ∃ c : ℂ, (∀ u, adjoint T (T' u) = c • u) ∧ ∀ u u', ⟪T u, T' u'⟫_ℂ = c * ⟪u, u'⟫_ℂ := by
  obtain ⟨c, hc⟩ := WhittakerFunctionals.schur_op A (adjoint T ∘L T') fun g x => by
    show adjoint T (T' _) = _
    rw [h' g, adj_tw T _ _ (h g)]; rfl
  exact ⟨c, hc, fun u u' => by
    rw [← ContinuousLinearMap.adjoint_inner_right, show adjoint T (T' u') = _ from hc u', inner_smul_right]⟩
theorem hom_orth {A : URep G} {π : UnitaryContinuousRep H} {j : G →* H} {T T'} (h : T ∈ BoundedIntertwiners A π j) (h' : T' ∈ BoundedIntertwiners A π j)
    {a} (ha : a ≠ 0) (e : ⟪T a, T' a⟫_ℂ = 0) (u u') : ⟪T u, T' u'⟫_ℂ = 0 := by
  obtain ⟨c, -, hc⟩ := hom_inner h h'
  rw [hc, mul_eq_zero, or_iff_left (inner_self_ne_zero.2 ha)] at e
  rw [hc, e, zero_mul]
theorem hom_zero {A : URep G} {π : UnitaryContinuousRep H} {j : G →* H} {T} (h : T ∈ BoundedIntertwiners A π j) {a} (ha : a ≠ 0) (e : T a = 0) :
    T = 0 := ContinuousLinearMap.ext fun u => inner_self_eq_zero.1 (hom_orth h h ha (by rw [e, inner_zero_left]) u u)
theorem UnitaryContinuousRep.Disc.eig {π : UnitaryContinuousRep H} (hd : π.Disc) {W} (hW : π.IsClosedInvariant W) (h0 : W ≠ ⊥) : ∃ (L : Submodule ℂ π.E),
    FiniteDimensional ℂ L ∧ W ⊓ L ≠ ⊥ ∧
    ∀ B : π.E →L[ℂ] π.E, (∀ g y, B (π.ρ g y) = π.ρ g (B y)) → ∀ y ∈ L, B y ∈ L := by
  obtain ⟨x, hx, x0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨T, Tc, Tx, Tb⟩ := hd x x0
  have := hW.hop
  exact exists_finiteDimensional_stable_inf_ne_bot W Tc hx Tx _ (fun B hB g => adj_tw B _ _ (hB g)) hW.proj Tb
theorem UnitaryContinuousRep.Disc.gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete {π : UnitaryContinuousRep H} (hd : π.Disc) {W} (hW : π.IsClosedInvariant W) (h0 : W ≠ ⊥) : ∃ V ≤ W, π.IrrSub V := by
  classical
  obtain ⟨L, fd, hL, hB⟩ := hd.eig hW h0
  have ex : ∃ k, ∃ V ≤ W, π.IsClosedInvariant V ∧ V ⊓ L ≠ ⊥ ∧ Module.finrank ℂ (V ⊓ L : Submodule ℂ π.E) = k :=
    ⟨_, W, le_rfl, hW, hL, rfl⟩
  obtain ⟨V, VW, hV, V0, Vk⟩ := Nat.find_spec ex
  have mn : ∀ V' ≤ V, π.IsClosedInvariant V' → V' ⊓ L ≠ ⊥ → V' ⊓ L = V ⊓ L := fun V' le h h0 =>
    have := Submodule.finiteDimensional_of_le (inf_le_right : V ⊓ L ≤ L)
    Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ le) (Vk ▸ Nat.find_min' ex ⟨V', le.trans VW, h, h0, rfl⟩)
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 V0
  have cV := UnitaryContinuousRep.cyc_le hV hv.1
  refine ⟨π.cyc v, cV.trans VW, π.cyc_ci v, (Submodule.ne_bot_iff _).2 ⟨v, π.mem_cyc v, v0⟩, fun V' le h => ?_⟩
  have := h.hop
  by_cases z : V'.starProjection v = 0
  · have := (UnitaryContinuousRep.cyc_le h.orth ((Submodule.starProjection_apply_eq_zero_iff _).1 z))
    exact .inl (eq_bot_iff.2 ((le_inf le_rfl (le.trans this)).trans (V'.inf_orthogonal_eq_bot).le))
  · have := mn V' (le.trans cV) h ((Submodule.ne_bot_iff _).2 ⟨_, ⟨V'.starProjection_apply_mem v,
      hB _ h.proj v hv.2⟩, z⟩)
    exact .inr (le_antisymm le (UnitaryContinuousRep.cyc_le h (this.ge hv).1))
theorem hom_range {A : URep G} {π : UnitaryContinuousRep H} {j : G →* H} {T} (h : T ∈ BoundedIntertwiners A π j) :
    IsClosed (Set.range T) := by
  obtain ⟨c, -, hc⟩ := hom_inner h h
  by_cases z : c = 0
  · have : T = 0 := ContinuousLinearMap.ext fun u => inner_self_eq_zero (𝕜 := ℂ).1 (by rw [hc, z, zero_mul])
    simp [this]
  have k : ∀ u, ‖u‖ ≤ (√‖c‖)⁻¹ * ‖T u‖ := fun u => by
    have := congrArg norm (hc u u)
    rw [norm_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    simp only [norm_pow, norm_algebraMap', norm_norm] at this
    have p : 0 < √‖c‖ := Real.sqrt_pos.2 (norm_pos_iff.2 z)
    rw [le_inv_mul_iff₀ p, ← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero, mul_pow,
      Real.sq_sqrt (norm_nonneg _), this]
  exact (T.antilipschitz_of_bound (K := ⟨_, by positivity⟩) k).isClosed_range T.uniformContinuous
theorem UnitaryContinuousRep.Disc.mult {π : UnitaryContinuousRep H} (hd : π.Disc) (A : URep H) : FiniteDimensional ℂ (BoundedIntertwiners A π (MonoidHom.id H)) := by
  by_cases h : BoundedIntertwiners A π (MonoidHom.id H) = ⊥
  · rw [h]; infer_instance
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨L, fd, hL, hB⟩ := hd.eig (W := LinearMap.range T.toLinearMap) ⟨hom_range hT, by
    rintro g _ ⟨u, rfl⟩; exact ⟨_, hT g u⟩⟩ (fun e => T0 (by
      rw [LinearMap.range_eq_bot] at e; exact ContinuousLinearMap.coe_injective e))
  obtain ⟨_, ⟨⟨u, rfl⟩, hu⟩, u0⟩ := (Submodule.ne_bot_iff _).1 hL
  have a0 : adjoint T (T u) ≠ 0 := fun e => u0 (inner_self_eq_zero (𝕜 := ℂ).1 (by
    show ⟪T u, T u⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, e, inner_zero_right]))
  let ev : BoundedIntertwiners A π (MonoidHom.id H) →ₗ[ℂ] L :=
    { toFun := fun T' => ⟨T'.1 (adjoint T (T u)), hB (T'.1 ∘L adjoint T) (fun g y => by
        show T'.1 (adjoint T _) = _
        rw [adj_tw T _ (π.ρ g) (hT g), T'.2 g]; rfl) _ hu⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective ev ((injective_iff_map_eq_zero _).2 fun T' e =>
    Subtype.ext (hom_zero T'.2 a0 (congrArg Subtype.val e)))
theorem stDisc [IsTopologicalGroup H] : StDisc H := fun π hd => ⟨fun W => hd.gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete, hd.mult⟩
abbrev UnitaryContinuousRep.IrrSub.irreducibleSubrep {π : UnitaryContinuousRep H} {V} (h : π.IrrSub V) : URep H :=
  (π.sub h.1).toURep (Submodule.nontrivial_iff_ne_bot.2 h.2.1) fun W hW => by
    rcases h.2.2 (W.map V.subtype) (V.map_subtype_le W) ⟨h.1.1.isClosedEmbedding_subtypeVal.isClosedMap _ hW.1, by
      rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hW.2 g x hx, rfl⟩⟩ with e | e
    · exact .inl (eq_bot_iff.2 fun x hx => Subtype.ext (e.le ⟨x, hx, rfl⟩ : x.1 ∈ (⊥ : Submodule ℂ π.E)))
    · exact .inr (eq_top_iff.2 fun x _ => by
        obtain ⟨y, hy, e⟩ := e.ge x.2
        exact (Subtype.ext e : y = x) ▸ hy)
theorem gns (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) (a : A.E) (x : π.E) (ha : a ≠ 0)
    (h : ∀ g, ⟪x, π.ρ (j g) x⟫_ℂ = A.co a a g) :
    ∃ T : A.E →ₗᵢ[ℂ] π.E, T a = x ∧ ∀ g u, T (A.ρ g u) = π.ρ (j g) (T u) := by
  let p := Finsupp.linearCombination ℂ fun g => A.ρ g a
  let q := Finsupp.linearCombination ℂ fun g => π.ρ (j g) x
  have ip : ∀ f f', ⟪q f, q f'⟫_ℂ = ⟪p f, p f'⟫_ℂ := fun f f' => by
    simp only [p, q, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right]
    refine Finset.sum_congr rfl fun g _ => congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [π.adj, ← π.mul, ← map_inv, ← map_mul, h, (ur A).adj, ← (ur A).mul]; rfl
  have nm : ∀ f, ‖q f‖ = ‖p f‖ := fun f => by rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), ip, ← norm_eq_sqrt_re_inner]
  have dn : DenseRange p := by
    have := (A.irr _ ((ur A).cyc_ci a).1 ((ur A).cyc_ci a).2).resolve_left
      ((Submodule.ne_bot_iff _).2 ⟨a, (ur A).mem_cyc a, ha⟩)
    rw [UnitaryContinuousRep.cyc, ← Finsupp.range_linearCombination] at this
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 this
  let T := q.extendOfNorm p
  have Tp : ∀ f, T (p f) = q f := LinearMap.extendOfNorm_eq dn ⟨1, fun f => by rw [nm, one_mul]⟩
  have To : ∀ g, T (A.ρ g a) = π.ρ (j g) x := fun g => by simpa [p, q] using Tp (Finsupp.single g 1)
  refine ⟨⟨T.toLinearMap, fun u => dn.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_⟩,
    by simpa using To 1, fun g u => dn.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_⟩
  · exact (congrArg norm (Tp f)).trans (nm f)
  · show T _ = π.ρ _ (T _)
    simp only [p, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [← (ur A).mul, To, To, map_mul, π.mul]
theorem gelfandNaimarkSegalProperty_holds [IsTopologicalGroup H] : GelfandNaimarkSegalProperty H := fun A _ _ _ π j a x => gns A π j a x
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
def homEv (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) (a : A.E) : BoundedIntertwiners A π j →ₗ[ℂ] π.E where
  toFun T := T.1 a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def MEv (A : URep G) (π : UnitaryContinuousRep H) (j : G →* H) (a : A.E) : Submodule ℂ π.E := LinearMap.range (homEv A π j a)
variable {A : URep G} {π : UnitaryContinuousRep H} {j : G →* H} {a : A.E}
theorem isClosed_intertwinerValues (ha : a ≠ 0) : IsClosed (MEv A π j a : Set π.E) := by
  have c : IsClosed (BoundedIntertwiners A π j : Set (A.E →L[ℂ] π.E)) := by
    have : (BoundedIntertwiners A π j : Set (A.E →L[ℂ] π.E)) = ⋂ g, ⋂ u, {T | T (A.ρ g u) = π.ρ (j g) (T u)} := by
      ext; simp [BoundedIntertwiners]
    rw [this]
    exact isClosed_iInter fun g => isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop)
  have := c.completeSpace_coe
  have p := norm_pos_iff.2 ha
  let e : BoundedIntertwiners A π j →L[ℂ] π.E := (ContinuousLinearMap.apply ℂ π.E a).comp (BoundedIntertwiners A π j).subtypeL
  refine (e.antilipschitz_of_bound (K := ⟨‖a‖⁻¹, by positivity⟩) fun T => ?_).isClosed_range e.uniformContinuous
  refine T.1.opNorm_le_bound (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)) fun u => ?_
  obtain ⟨c, -, hc⟩ := hom_inner T.2 T.2
  have k : ∀ u, ‖T.1 u‖ ^ 2 = ‖c‖ * ‖u‖ ^ 2 := fun u => by
    have := congrArg norm (hc u u)
    rw [norm_mul, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    simpa only [norm_pow, norm_algebraMap', norm_norm] using this
  show ‖T.1 u‖ ≤ ‖a‖⁻¹ * ‖T.1 a‖ * ‖u‖
  rw [mul_assoc, le_inv_mul_iff₀ p, ← pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero, mul_pow,
    mul_pow, k, k]
  exact le_of_eq (by ring)
theorem intertwinerValues_map_mem (B : π.E →L[ℂ] π.E) (h : ∀ g y, B (π.ρ (j g) y) = π.ρ (j g) (B y)) :
    ∀ x ∈ MEv A π j a, B x ∈ MEv A π j a := by
  rintro _ ⟨T, rfl⟩
  exact ⟨⟨B ∘L T.1, fun g u => (congrArg B (T.2 g u)).trans (h g _)⟩, rfl⟩
theorem intertwinerValues_invariant_of_commute {h : H} (c : ∀ g, h * j g = j g * h) : ∀ x ∈ MEv A π j a, π.ρ h x ∈ MEv A π j a :=
  intertwinerValues_map_mem (π.L h) fun g y => by simp only [π.L_apply, ← π.mul, c]
theorem intertwinerValues_starProjection_comm [(MEv A π j a).HasOrthogonalProjection] {h : H} (c : ∀ g, h * j g = j g * h) (y) :
    (MEv A π j a).starProjection (π.ρ h y) = π.ρ h ((MEv A π j a).starProjection y) :=
  proj_comm _ (π.L h) (intertwinerValues_invariant_of_commute c) (π.orth_inv (intertwinerValues_invariant_of_commute fun g => (Commute.inv_left (c g)).eq)) y
theorem intertwinerValues_matrixCoefficient {x y} (hx : x ∈ MEv A π j a) (hy : y ∈ MEv A π j a) (g) :
    ⟪a, a⟫_ℂ * ⟪x, π.ρ (j g) y⟫_ℂ = A.co a a g * ⟪x, y⟫_ℂ := by
  obtain ⟨T, rfl⟩ := hx
  obtain ⟨T', rfl⟩ := hy
  obtain ⟨c, -, hc⟩ := hom_inner T.2 T'.2
  show _ * ⟪T.1 a, π.ρ _ (T'.1 a)⟫_ℂ = _ * ⟪T.1 a, T'.1 a⟫_ℂ
  rw [← T'.2, hc, hc, URep.co]; ring
theorem unitaryEquiv_of_coefficient_eq (E E' : URep H) {x : E.E} {x' : E'.E} (h0 : x ≠ 0) (h : ∀ g, E'.co x' x' g = E.co x x g) :
    UEq E E' := by
  obtain ⟨T, -, hT⟩ := gns E (ur E') (MonoidHom.id _) x x' h0 h
  have := (E'.irr (LinearMap.range T.toLinearMap) T.isometry.isClosedEmbedding.isClosed_range (by
    rintro g _ ⟨u, rfl⟩; exact ⟨_, hT g u⟩)).resolve_left ((Submodule.ne_bot_iff _).2
      ⟨T x, ⟨x, rfl⟩, fun e => h0 (T.injective (e.trans (map_zero _).symm))⟩)
  exact ⟨.ofSurjective T (LinearMap.range_eq_top.1 this), hT⟩
section two
variable {G1 G2 : Type} [Group G1] [TopologicalSpace G1] [Group G2] [TopologicalSpace G2] {j1 : G1 →* H} {j2 : G2 →* H}
theorem multiplicityEval_eq_zero_of_orthogonal (f : Gen2 j1 j2) (E : URep H) {A : URep G1} {a : A.E} (a0 : a ≠ 0) {w y : E.E} (w0 : w ≠ 0)
    (hw : ∀ c, E.ρ (j2 c) w ∈ MEv A (ur E) j1 a) (hy : y ∈ MEv A (ur E) j1 a) (o : ∀ c, ⟪y, E.ρ (j2 c) w⟫_ℂ = 0) :
    y = 0 := by
  refine total E (Set.range fun g => E.ρ g w) ?_ ⟨1, (ur E).one w⟩ w0 ?_
  · rintro g _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨g * k, (ur E).mul _ _ _⟩
  rintro _ ⟨g, rfl⟩
  obtain ⟨b, c, rfl⟩ := f.surj g
  have := intertwinerValues_matrixCoefficient hy (hw c) b
  rw [o, mul_zero, mul_eq_zero, or_iff_right (inner_self_ne_zero.2 a0), ← (ur E).mul] at this
  exact inner_eq_zero_symm.1 this
theorem intertwinerValues_irreducible (f : Gen2 j1 j2) (E : URep H) {A : URep G1} (h0 : BoundedIntertwiners A (ur E) j1 ≠ ⊥) {a : A.E} (a0 : a ≠ 0) :
    ((ur E).comp j2 f.c2).IrrSub (MEv A (ur E) j1 a) := by
  refine ⟨⟨isClosed_intertwinerValues (π := ur E) a0, fun g => intertwinerValues_invariant_of_commute (π := ur E) (h := j2 g) fun k => (f.comm k g).symm⟩,
    fun e => h0 (eq_bot_iff.2 fun T hT => ?_), fun W le hW => ?_⟩
  · exact hom_zero hT a0 ((Submodule.eq_bot_iff _).1 e _ ⟨⟨T, hT⟩, rfl⟩)
  refine or_iff_not_imp_left.2 fun w0 => le_antisymm le fun x hx => ?_
  obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff _).1 w0
  have := hW.hop
  have := multiplicityEval_eq_zero_of_orthogonal f E a0 w0 (fun c => le (hW.2 c w hw)) (sub_mem hx (le (W.starProjection_apply_mem x)))
    fun c => (Submodule.mem_orthogonal' _ _).1 (W.sub_starProjection_mem_orthogonal x) _ (hW.2 c w hw)
  rw [sub_eq_zero.1 this]; exact W.starProjection_apply_mem x
theorem exists_intertwinerValues_equiv_intertwiners (A : URep G1) (π : UnitaryContinuousRep H) (j1 : G1 →* H) {a : A.E} (a0 : a ≠ 0) :
    ∃ Φ : MEv A π j1 a ≃ₗ[ℂ] BoundedIntertwiners A π j1, (∀ b, (Φ b).1 a = b.1) ∧ ∀ b T, T.1 a = b.1 → Φ b = T := by
  have inj : Function.Injective (homEv A π j1 a) :=
    (injective_iff_map_eq_zero _).2 fun T e => Subtype.ext (hom_zero T.2 a0 e)
  have hΦ : ∀ b, ((LinearEquiv.ofInjective _ inj).symm b).1 a = b.1 := fun b =>
    congrArg Subtype.val ((LinearEquiv.ofInjective _ inj).apply_symm_apply b)
  exact ⟨(LinearEquiv.ofInjective _ inj).symm, hΦ, fun b T e => inj ((hΦ b).trans e.symm)⟩
end two
theorem multiplicitySpaceIrreducible_holds [IsTopologicalGroup H] : MultiplicitySpaceIrreducible H := fun G1 G2 _ _ _ _ j1 j2 f E A h0 => by
  have := A.nontriv
  obtain ⟨a, ha⟩ := exists_norm_eq A.E zero_le_one
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; simp)
  have aa : ⟪a, a⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  obtain ⟨Φ, hΦ, u⟩ := exists_intertwinerValues_equiv_intertwiners A (ur E) j1 a0
  refine ⟨(intertwinerValues_irreducible f E h0 a0).irreducibleSubrep, Φ, fun h b v => ?_, fun b b' u u' => ?_⟩
  · have m : (ur E).L (j2 h) ∘L (Φ b).1 ∈ BoundedIntertwiners A (ur E) j1 := fun g u => by
      show E.ρ _ ((Φ b).1 _) = E.ρ _ (E.ρ _ ((Φ b).1 u))
      rw [(Φ b).2, ← (ur E).mul, ← (ur E).mul, f.comm]
    exact congrArg (fun T : BoundedIntertwiners A (ur E) j1 => T.1 v)
      (u ((intertwinerValues_irreducible f E h0 a0).irreducibleSubrep.ρ h b) ⟨_, m⟩ (congrArg (E.ρ (j2 h)) (hΦ b)))
  · obtain ⟨c, -, hc⟩ := hom_inner (Φ b).2 (Φ b').2
    have := hc a a
    rw [hΦ, hΦ, aa, mul_one] at this
    rw [hc, ← this]; rfl
section pi
variable {I : Type} [Fintype I] [DecidableEq I] {G : I → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
theorem mul_mulSingle_comm_of_eq_one {k} {h : ∀ i, G i} (hk : h k = 1) (g : G k) : h * Pi.mulSingle k g = Pi.mulSingle k g * h :=
  funext fun i => by
    by_cases e : i = k
    · subst e; simp [hk]
    · simp [e]
theorem prod_co (p : (∀ i, G i) →* H) (hp : Function.Surjective p) (A : ∀ i, URep (G i)) (a : ∀ i, (A i).E)
    (a0 : ∀ i, a i ≠ 0) (E : URep H)
    (h : ∀ i, ∃ x : E.E, ∀ g, E.co x x (p (Pi.mulSingle i g)) = (A i).co (a i) (a i) g) :
    ∃ x : E.E, x ≠ 0 ∧ ∀ g, E.co x x (p g) = ∏ i, (A i).co (a i) (a i) (g i) := by
  let ι := fun i => p.comp (MonoidHom.mulSingle G i)
  let M := fun i => MEv (A i) (ur E) (ι i) (a i)
  have cm : ∀ {k} {h : ∀ i, G i}, h k = 1 → ∀ g, p h * ι k g = ι k g * p h := fun hk g =>
    (map_mul p _ _).symm.trans ((congrArg p (mul_mulSingle_comm_of_eq_one hk g)).trans (map_mul p _ _))
  have M0 : ∀ i, ∃ x ∈ M i, x ≠ 0 := fun i => by
    obtain ⟨x, hx⟩ := h i
    obtain ⟨T, -, hT⟩ := gns (A i) (ur E) (ι i) (a i) x (a0 i) hx
    exact ⟨T (a i), ⟨⟨T.toContinuousLinearMap, hT⟩, rfl⟩, fun e => a0 i (T.injective (e.trans (map_zero _).symm))⟩
  have ex : ∀ s : Finset I, ∃ x : E.E, x ≠ 0 ∧ ∀ i ∈ s, x ∈ M i := fun s => by
    induction s using Finset.induction_on with
    | empty => have := E.nontriv; simpa using exists_ne (0 : E.E)
    | insert k s hk ih =>
      obtain ⟨x, x0, hx⟩ := ih
      have := (isClosed_intertwinerValues (π := ur E) (j := ι k) (a0 k)).completeSpace_coe
      have : ∃ g, (M k).starProjection (E.ρ (ι k g) x) ≠ 0 := by
        by_contra! z
        obtain ⟨m, hm, m0⟩ := M0 k
        refine x0 (total E {y | ∃ g, ∃ m ∈ M k, y = E.ρ (ι k g) m} ?_ ⟨1, m, hm, by simp⟩ m0 ?_)
        · rintro h _ ⟨g, m, hm, rfl⟩
          obtain ⟨h, rfl⟩ := hp h
          refine Submodule.subset_span ⟨h k * g, _, intertwinerValues_invariant_of_commute (cm (h := Function.update h k 1) (by simp)) m hm, ?_⟩
          rw [← (ur E).mul, ← (ur E).mul]
          congr 2
          refine (map_mul p _ _).symm.trans ((congrArg p (funext fun i => ?_)).trans (map_mul p _ _))
          by_cases e : i = k
          · subst e; simp
          · simp [e]
        · rintro _ ⟨g, m, hm, rfl⟩
          rw [(ur E).adj, ← map_inv]
          exact (Submodule.mem_orthogonal _ _).1 ((Submodule.starProjection_apply_eq_zero_iff _).1 (z g⁻¹)) m hm
      obtain ⟨g, hg⟩ := this
      refine ⟨_, hg, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => by
        rw [e]; exact (M k).starProjection_apply_mem _) fun hi => ?_⟩
      have ne : i ≠ k := fun e => hk (e ▸ hi)
      exact intertwinerValues_map_mem _ (fun g => intertwinerValues_starProjection_comm (cm (h := Pi.mulSingle i g) (by simp [ne.symm]))) _
        (intertwinerValues_invariant_of_commute (π := ur E) (h := ι k g) (cm (h := Pi.mulSingle k g) (Pi.mulSingle_eq_of_ne ne _)) x (hx i hi))
  obtain ⟨x, x0, hx⟩ := ex Finset.univ
  have key : ∀ (g : ∀ i, G i) (s : Finset I), (∏ i ∈ s, ⟪a i, a i⟫_ℂ) * ⟪x, E.ρ (p (s.piecewise g 1)) x⟫_ℂ =
      (∏ i ∈ s, (A i).co (a i) (a i) (g i)) * ⟪x, x⟫_ℂ := fun g s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      have e : (insert k s).piecewise g 1 = Pi.mulSingle k (g k) * s.piecewise g 1 := funext fun i => by
        by_cases e : i = k
        · subst e; simp [hk]
        · simp [e, Finset.piecewise_insert_of_ne]
      have := intertwinerValues_matrixCoefficient (hx k (Finset.mem_univ k)) (intertwinerValues_invariant_of_commute (cm (h := s.piecewise g 1) (by simp [hk])) x
        (hx k (Finset.mem_univ k))) (g k)
      rw [e, map_mul, (ur E).mul, Finset.prod_insert hk, Finset.prod_insert hk, mul_assoc, mul_assoc, ← ih,
        mul_left_comm]
      exact (congrArg _ this).trans (mul_left_comm _ _ _)
  have xp := norm_pos_iff.2 x0
  have ap : 0 < ∏ i, ‖a i‖ := Finset.prod_pos fun i _ => norm_pos_iff.2 (a0 i)
  refine ⟨(((∏ i, ‖a i‖) / ‖x‖ : ℝ) : ℂ) • x, smul_ne_zero (by exact_mod_cast (div_pos ap xp).ne') x0, fun g => ?_⟩
  have := key g Finset.univ
  rw [Finset.piecewise_univ] at this
  simp only [inner_self_eq_norm_sq_to_K, Finset.prod_pow, Complex.coe_algebraMap] at this
  have xc : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast xp.ne'
  simp only [URep.co, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at this ⊢
  push_cast
  field_simp
  exact this.trans (mul_comm _ _)
end pi
theorem productGroupComponentsProperty_holds : ProductGroupComponentsProperty := fun I _ _ G _ _ H _ _ p hp A a a0 => ⟨prod_co p hp A a a0, fun E E' h h' => by
  obtain ⟨x, x0, hx⟩ := prod_co p hp A a a0 E h
  obtain ⟨x', -, hx'⟩ := prod_co p hp A a a0 E' h'
  exact unitaryEquiv_of_coefficient_eq E E' x0 (x' := x') fun g => by obtain ⟨g, rfl⟩ := hp g; rw [hx, hx']⟩
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
open ContinuousLinearMap (adjoint)
section gen
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
theorem near {X : Type} [MeasurableSpace X] {μ : Measure X} {a : X → ℝ} (ha : Integrable a μ) (h0 : ∀ x, 0 ≤ a x)
    (h1 : ∫ x, a x ∂μ = 1) {f : X → E} (hf : Integrable (fun x => (a x : ℂ) • f x) μ) {v} {δ : ℝ}
    (h : ∀ x, a x ≠ 0 → ‖f x - v‖ ≤ δ) : ‖∫ x, (a x : ℂ) • f x ∂μ - v‖ ≤ δ := by
  have ai' : Integrable (fun x => (a x : ℂ)) μ := ha.ofReal
  have e : v = ∫ x, (a x : ℂ) • v ∂μ := by rw [integral_smul_const, integral_complex_ofReal, h1]; simp
  rw [e, ← integral_sub hf (ai'.smul_const v), ← one_mul δ, ← h1, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha.mul_const δ) (.of_forall fun x => ?_)
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 x)]
  by_cases e : a x = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h x e) (h0 x)
theorem hs_compact (S : E →L[ℂ] F) {M : ℝ}
    (h : ∀ (k : ℕ) (e : Fin k → E), Orthonormal ℂ e → ∑ i, ‖S (e i)‖ ^ 2 ≤ M) : IsCompactOperator S := by
  set A : Set ℝ := {t | ∃ (k : ℕ) (e : Fin k → E), Orthonormal ℂ e ∧ t = ∑ i, ‖S (e i)‖ ^ 2}
  have bd : BddAbove A := ⟨M, by rintro _ ⟨k, e, he, rfl⟩; exact h k e he⟩
  have ne : A.Nonempty := ⟨_, 0, Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨_, ⟨k, e, he, rfl⟩, ht⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup A) (show 0 < (ε / 2) ^ 2 by positivity))
  set V := Submodule.span ℂ (Set.range e)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range e)
  have k1 : ∀ v ∈ Vᗮ, ‖v‖ = 1 → ‖S v‖ ≤ ε / 2 := fun v hv v1 => by
    have o : Orthonormal ℂ (Fin.cons v e : Fin (k + 1) → E) := by
      have z : ∀ i, ⟪e i, v⟫_ℂ = 0 := fun i => (Submodule.mem_orthogonal _ _).1 hv _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨fun i => Fin.cases v1 (fun i => he.1 i) i, fun i j => ?_⟩
      refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => inner_eq_zero_symm.1 (z j)) j) (fun i => ?_) i
      exact Fin.cases (fun _ => z i) (fun j h => he.2 fun e => h (congrArg _ e)) j
    have := le_csSup bd ⟨_, _, o, rfl⟩
    rw [Fin.sum_univ_succ] at this
    simp only [Fin.cons_zero, Fin.cons_succ] at this
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by linarith)
  have k2 : ∀ v ∈ Vᗮ, ‖S v‖ ≤ ε / 2 * ‖v‖ := fun v hv => by
    by_cases z : v = 0
    · simp [z]
    have p := norm_pos_iff.2 z
    have := k1 (((‖v‖⁻¹ : ℝ) : ℂ) • v) (Submodule.smul_mem _ _ hv) (by simp [norm_smul, p.ne'])
    rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_le_iff₀ p] at this
    linarith
  refine ⟨S ∘L V.starProjection, ?_, ?_⟩
  · exact (isCompactOperator_of_locallyCompactSpace_dom (V.orthogonalProjectionOnto)).clm_comp (S ∘L V.subtypeL)
  · rw [dist_eq_norm]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ ε / 2) fun x => ?_).trans_lt (by linarith)
    have := k2 _ (V.sub_starProjection_mem_orthogonal x)
    rw [map_sub] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Submodule.starProjection_orthogonal_val]
    exact Submodule.norm_starProjection_apply_le _ _
end gen
section
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [MeasurableSpace H]
  [OpensMeasurableSpace H] {μ : Measure H} [IsFiniteMeasureOnCompacts μ]
theorem CompactApproximateIdentity.disc_of {π : UnitaryContinuousRep H} (h : CompactApproximateIdentity π μ) (π' : UnitaryContinuousRep G) (ι : π'.E →ₗᵢ[ℂ] π.E) {U} (hU : U ∈ 𝓝 (1 : H))
    (hι : ∀ x ∈ U, ∃ g, ∀ z, π.ρ x (ι z) = ι (π'.ρ g z)) : π'.Disc := by
  intro v v0
  set i := ι.toContinuousLinearMap
  have ii : ∀ z, adjoint i (ι z) = z := fun z => ext_inner_left ℂ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_right]; exact ι.inner_map_map y z
  have c : ∀ z, Continuous fun x => adjoint i (π.ρ x (ι z)) := fun z => (adjoint i).continuous.comp (π.cont _)
  have vp := norm_pos_iff.2 v0
  have n : ∀ᶠ x in 𝓝 (1 : H), ‖adjoint i (π.ρ x (ι v)) - v‖ ≤ ‖v‖ / 2 :=
    (((c v).sub continuous_const).norm.tendsto' 1 0 (by simp [ii])).eventually_le_const (by positivity)
  obtain ⟨α, ac, as, aU, a0, a1, cp⟩ := h _ (inter_mem hU n)
  have ac' : Continuous fun x => (α x : ℂ) := Complex.continuous_ofReal.comp ac
  have as' : HasCompactSupport fun x => (α x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have it : ∀ z, Integrable (fun x => (α x : ℂ) • adjoint i (π.ρ x (ι z))) μ := fun z =>
    (ac'.smul (c z)).integrable_of_hasCompactSupport as'.smul_right
  let T : π'.E →ₗ[ℂ] π'.E :=
    { toFun := fun z => ∫ x, (α x : ℂ) • adjoint i (π.ρ x (ι z)) ∂μ
      map_add' := fun v w => by simp only [map_add, smul_add]; exact integral_add (it v) (it w)
      map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply, smul_comm (α _ : ℂ) c, integral_smul] }
  have Tc : IsCompactOperator T := by
    refine (congrArg IsCompactOperator (funext fun z => ?_)).mp ((cp.comp_clm i).clm_comp (adjoint i))
    simp only [Function.comp_apply]
    rw [← ContinuousLinearMap.integral_comp_comm _ (φ := fun x => (α x : ℂ) • π.ρ x (i z))
      ((ac'.smul (π.cont _)).integrable_of_hasCompactSupport as'.smul_right)]
    simp only [map_smul]; rfl
  refine ⟨ContinuousLinearMap.mkOfIsCompactOperator Tc, Tc, fun e => ?_, fun B hB z => ?_⟩
  · have := near (ac.integrable_of_hasCompactSupport as) a0 a1 (it v) fun x hx => (aU hx).2
    rw [show ∫ x, (α x : ℂ) • adjoint i (π.ρ x (ι v)) ∂μ = 0 from e, zero_sub, norm_neg] at this
    linarith
  · refine (B.integral_comp_comm (it z)).symm.trans (integral_congr_ae (.of_forall fun x => ?_))
    by_cases e : α x = 0
    · simp [e]
    obtain ⟨g, hg⟩ := hι x (aU e).1
    simp only [hg, ii, map_smul, hB]
theorem CompactApproximateIdentity.disc {π : UnitaryContinuousRep H} (h : CompactApproximateIdentity π μ) : π.Disc :=
  h.disc_of π LinearIsometry.id univ_mem fun x _ => ⟨x, fun _ => rfl⟩
end
section conv
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
open Pointwise
theorem conv_ex {a : H → ℝ} (ac : Continuous a) (as : HasCompactSupport a) (a0 : ∀ x, 0 ≤ a x) :
    ∃ c : H → ℝ, Continuous c ∧ HasCompactSupport c ∧ Function.support c ⊆ Function.support a * Function.support a ∧
      (∀ x, 0 ≤ c x) ∧ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : H → E),
      Continuous f → ∫ x, (c x : ℂ) • f x ∂μ = ∫ z, (a z : ℂ) • ∫ y, (a y : ℂ) • f (y * z) ∂μ ∂μ := by
  have sp : Function.support (fun x => ∫ z, a z * a (x * z⁻¹) ∂μ) ⊆ Function.support a * Function.support a :=
    fun x hx => by
      by_contra h
      refine hx (integral_eq_zero_of_ae (.of_forall fun z => ?_))
      by_contra e
      exact h ⟨_, right_ne_zero_of_mul e, _, left_ne_zero_of_mul e, by simp⟩
  have ac' : Continuous fun x => (a x : ℂ) := Complex.continuous_ofReal.comp ac
  have as' : HasCompactSupport fun x => (a x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  have e : ∀ x, ((∫ z, a z * a (x * z⁻¹) ∂μ : ℝ) : ℂ) = ∫ z, (a z : ℂ) * a (x * z⁻¹) ∂μ := fun x => by
    rw [← integral_complex_ofReal]; simp
  refine ⟨_, ?_, HasCompactSupport.intro' (as.mul as) (as.mul as).isClosed fun x hx => not_not.1 fun h =>
    hx (Set.mul_subset_mul (subset_tsupport _) (subset_tsupport _) (sp h)), sp,
    fun x => integral_nonneg fun z => mul_nonneg (a0 _) (a0 _), fun E _ _ _ f hf => ?_⟩
  · have := WhittakerL2Bounds.conv_cont (ν := μ) (j := fun z : H => z⁻¹) measurable_inv
      (ac'.integrable_of_hasCompactSupport as') ac' (WhittakerL2Bounds.LocallyBoundedOnSupport.of_bdd (ac'.bounded_above_of_compact_support as'))
    exact (Complex.continuous_re.comp this).congr fun x => by simp only [Function.comp, WhittakerL2Bounds.conv, ← e]; simp
  simp only [e, ← integral_smul_const]
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [mul_smul, integral_smul]
    rw [← integral_mul_right_eq_self _ z]; simp
  · refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro
      ((as.mul as).prod as) fun p hp => not_not.1 fun h => hp ?_)
    have h1 := left_ne_zero_of_smul h
    have h2 : a p.2 ≠ 0 := by simpa using left_ne_zero_of_mul h1
    have h3 : a (p.1 * p.2⁻¹) ≠ 0 := by simpa using right_ne_zero_of_mul h1
    exact ⟨⟨_, subset_tsupport _ h3, _, subset_tsupport _ h2, by simp⟩, subset_tsupport _ h2⟩
end conv
end LocalHarmonicAnalysis
end
end
section
open MeasureTheory Filter Topology
open scoped InnerProductSpace TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis
open SymplecticTransfer
section hs
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
  {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
open EisensteinContinuation.N
theorem q_int {U : Subgroup H} {ν E} (q : IsQ Γ U ν E) {φ : H → ℂ} (c : Continuous φ) (g) :
    IntegrableOn (fun u : U => φ (u.1 * g)) E ν := by
  obtain ⟨K, hK, hEK⟩ := q.2.2.2
  have := q.1
  exact ((c.comp (continuous_subtype_val.mul continuous_const)).continuousOn.integrableOn_compact hK).mono_set hEK
variable (Γ 𝒩 μ D) in
def C2S : Submodule ℂ (H → ℂ) where
  carrier := C2 Γ 𝒩 μ D
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl, MemLp.zero, fun _ _ _ _ _ _ => by simp⟩
  add_mem' := fun {a b} h h' => ⟨h.1.add h'.1, fun γ hγ g => by simp [h.2.1 γ hγ, h'.2.1 γ hγ], h.2.2.1.add h'.2.2.1,
    fun U hU ν E q g => by
      simp only [Pi.add_apply]
      rw [integral_add (q_int q h.1 g) (q_int q h'.1 g), h.2.2.2 U hU ν E q, h'.2.2.2 U hU ν E q, add_zero]⟩
  smul_mem' := fun c a h => ⟨h.1.const_smul c, fun γ hγ g => by simp [h.2.1 γ hγ], h.2.2.1.const_smul c,
    fun U hU ν E q g => by simp only [Pi.smul_apply, integral_smul, h.2.2.2 U hU ν E q g, smul_zero]⟩
theorem cuspidalL2Space_closed_invariant (hD : IsFundamentalDomain Γ D μ) : ClosedInv Γ 𝒩 μ D (C2S Γ μ D 𝒩) :=
  ⟨fun _ h => h, fun y φ h => ⟨h.1.comp (continuous_mul_const y), fun γ hγ g => by
      simp only [rt, mul_assoc, h.2.1 γ hγ],
    (WhittakerL2Bounds.eLpNorm_mul_right_restrict hD h.2.1 y).trans_lt h.2.2.1,
    fun U hU ν E q g => by simpa only [rt, mul_assoc] using h.2.2.2 U hU ν E q (g * y)⟩, fun _ h _ => h⟩
variable (hσ : ClosedInv Γ 𝒩 μ D σ) (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set H, IsCompact K → (K ∩ Γ).Finite)
theorem back_le (Z) : back hσ Z ≤ σ := Submodule.map_subtype_le _ _
theorem mem_back {Z} (φ : σ) : φ.1 ∈ back hσ Z ↔ jH hσ φ ∈ Z :=
  ⟨fun ⟨x, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨φ, h, rfl⟩⟩
theorem back_closed {Z} (hZ : (lTwoClosureRep hσ hD).IsClosedInvariant Z) : ClosedInv Γ 𝒩 μ D (back hσ Z) :=
  have le := back_le hσ Z
  ⟨fun _ h => hσ.1 (le h), fun g φ h => (mem_back hσ (rtL hσ g ⟨φ, le h⟩)).2
      (π0_j hσ hD g _ ▸ hZ.2 g _ ((mem_back hσ ⟨φ, le h⟩).1 h)), fun φ c h => by
    have m : φ ∈ σ := hσ.2.2 φ c fun δ hδ => let ⟨a, b, d⟩ := h δ hδ; ⟨a, le b, d⟩
    refine (mem_back hσ ⟨φ, m⟩).2 (hZ.1.closure_subset (Metric.mem_closure_iff.2 fun δ hδ => ?_))
    obtain ⟨a, b, d⟩ := h (ENNReal.ofReal δ) (by simpa using hδ)
    refine ⟨_, (mem_back hσ ⟨a, le b⟩).1 b, ?_⟩
    rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding]
    exact ENNReal.toReal_lt_of_lt_ofReal d⟩
def fwd (σ' : Submodule ℂ (H → ℂ)) : Submodule ℂ (HS hσ) := ((σ'.comap σ.subtype).map (jH hσ)).topologicalClosure
theorem fwd_ci {σ'} (h : IsRightInvariantSpace σ') : (lTwoClosureRep hσ hD).IsClosedInvariant (fwd hσ σ') := ⟨Submodule.isClosed_topologicalClosure _, fun g =>
  Submodule.topologicalClosure_minimal (t := (fwd hσ σ').comap (π0 hσ g).toLinearMap) _ (by
    rintro _ ⟨φ, hφ, rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨rtL hσ g φ, h g _ hφ, (π0_j hσ hD g φ).symm⟩)
    ((Submodule.isClosed_topologicalClosure _).preimage (π0 hσ g).continuous)⟩
theorem back_fwd {σ'} (le : σ' ≤ σ) (h : ClosedInv Γ 𝒩 μ D σ') : back hσ (fwd hσ σ') = σ' := by
  refine le_antisymm (fun φ hφ => h.2.2 φ (hσ.1 (back_le hσ _ hφ)) fun ε hε => ?_)
    fun φ hφ => (mem_back hσ ⟨φ, le hφ⟩).2 (Submodule.le_topologicalClosure _ ⟨⟨φ, le hφ⟩, hφ, rfl⟩)
  have m := back_le hσ _ hφ
  obtain ⟨δ, d0, d1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, d⟩ := Metric.mem_closure_iff.1 ((mem_back hσ ⟨φ, m⟩).1 hφ) δ (by exact_mod_cast d0)
  refine ⟨ψ, hψ, lt_trans ?_ d1⟩
  rw [dist_eq_norm, ← map_sub, norm_hilbertEmbedding] at d
  have fin : eLpNorm (φ - ψ.1) 2 (μ.restrict D) ≠ ⊤ := ((hσ.1 m).2.2.1.sub (hσ.1 ψ.2).2.2.1).eLpNorm_ne_top
  have d' : (eLpNorm (φ - ψ.1) 2 (μ.restrict D)).toReal < (δ : ENNReal).toReal := d
  exact (ENNReal.toReal_lt_toReal fin ENNReal.coe_ne_top).1 d'
include hΓ
theorem fwd_back {Z} (hZ : (lTwoClosureRep hσ hD).IsClosedInvariant Z) : fwd hσ (back hσ Z) = Z := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (by
    rintro _ ⟨φ, hφ, rfl⟩; exact (mem_back hσ φ).1 hφ) hZ.1) fun w hw => Metric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨V, hV, hVo, h1⟩ := mem_nhds_iff.1 (π0_near hσ hD w (δ / 2) (by positivity))
  obtain ⟨a, a1, a0, as, ar⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : H)))
    hVo.isClosed_compl (by simpa using h1)
  have ip : 0 < ∫ x, a x ∂μ := a.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero as
    (fun x => (ar x).1) (x := 1) (by rw [a1 rfl]; simp)
  set b : H → ℝ := fun x => (∫ x, a x ∂μ)⁻¹ * a x
  have bc : Continuous b := continuous_const.mul a.continuous
  have bs : HasCompactSupport b := as.mul_left
  have ac : Continuous fun x => (b x : ℂ) := Complex.continuous_ofReal.comp bc
  have as' : HasCompactSupport fun x => (b x : ℂ) := bs.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac as' w
  have := hZ.hop
  have it := integrable_smul_rep_apply hσ hD μ continuous_id ac as' w
  have mZ : IntegratedRepresentationOperator hσ hD μ continuous_id ac as' w ∈ Z := by
    rw [← Z.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro u hu
    refine (integral_inner it u).symm.trans ?_
    have : ∀ x, ⟪u, π0 hσ (id x) w⟫_ℂ = 0 := fun x => (Submodule.mem_orthogonal' _ _).1 hu _ (hZ.2 x w hw)
    simp only [inner_smul_right, this, mul_zero, integral_zero]
  refine ⟨_, ⟨⟨_, m⟩, (mem_back hσ ⟨_, m⟩).2 (e ▸ mZ), rfl⟩, ?_⟩
  rw [e, dist_comm, dist_eq_norm]
  refine (near (bc.integrable_of_hasCompactSupport bs) (fun x => mul_nonneg (inv_nonneg.2 ip.le) (ar x).1)
    (by rw [integral_const_mul, inv_mul_cancel₀ ip.ne']) it (δ := δ / 2)
    fun x hx => hV (not_not.1 fun h => hx (by simp [b, show a x = 0 from a0 h]))).trans_lt (by linarith)
theorem back_cusp {Z} (hZ : (lTwoClosureRep hσ hD).IrrSub Z) : CuspRep Γ 𝒩 μ D (back hσ Z) := by
  have b0 : fwd hσ ⊥ = ⊥ := by
    refine eq_bot_iff.2 (Submodule.topologicalClosure_minimal _ ?_ (by simp))
    rintro _ ⟨φ, hφ, rfl⟩
    rw [show φ = 0 from Subtype.ext hφ, map_zero]; exact zero_mem _
  refine ⟨back_closed hσ hD hZ.1, fun e => hZ.2.1 (by rw [← fwd_back hσ hD hΓ hZ.1, e, b0]), fun σ' le h => ?_⟩
  have le' := le.trans (back_le hσ Z)
  rcases hZ.2.2 (fwd hσ σ') (by
    rw [← fwd_back hσ hD hΓ hZ.1]
    exact Submodule.topologicalClosure_mono (Submodule.map_mono (Submodule.comap_mono le))) (fwd_ci hσ hD h.2.1)
    with e | e
  · refine .inl (eq_bot_iff.2 fun φ hφ => ?_)
    have := (mem_back hσ ⟨φ, le' hφ⟩).1 ((back_fwd hσ le' h).ge hφ)
    rw [e] at this
    exact congrArg Subtype.val (hilbertEmbedding_injective hσ hD (this.trans (map_zero _).symm))
  · exact .inr (by rw [← e, back_fwd hσ le' h])
theorem compactApproximateIdentity_of_smoother (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) : CompactApproximateIdentity (lTwoClosureRep hσ hD) μ := fun U hU => by
  obtain ⟨V, hV, hVU⟩ := exists_nhds_one_split hU
  obtain ⟨α, ac, as, aU, a0, a1, hb⟩ := hs V hV
  obtain ⟨c, cc, cs, cU, c0, hc⟩ := conv_ex (μ := μ) ac as a0
  have ac' : Continuous fun x => (α x : ℂ) := Complex.continuous_ofReal.comp ac
  have as' : HasCompactSupport fun x => (α x : ℂ) := as.comp_left (g := fun t : ℝ => (t : ℂ)) rfl
  refine ⟨c, cc, cs, cU.trans ?_, c0, ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩; exact hVU x (aU hx) y (aU hy)
  · have := hc ℂ (fun _ => 1) continuous_const
    simp only [smul_eq_mul, mul_one, integral_complex_ofReal, a1, Complex.ofReal_one] at this
    exact_mod_cast this
  obtain ⟨A, hA⟩ : ∃ A, A = IntegratedRepresentationOperator hσ hD μ continuous_id ac' as' := ⟨_, rfl⟩
  have Av : ∀ v, A v = ∫ x, (α x : ℂ) • π0 hσ x v ∂μ := fun v => by rw [hA]; rfl
  obtain ⟨M, hM⟩ := hs_bd hσ hf (A ∘L A) (fun g => ev hσ ac' as' g ∘L A) (fun v => by
    obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac' as' (A v)
    exact ⟨m, by rw [ContinuousLinearMap.comp_apply]; exact (e.trans (by rw [← hA])).symm⟩) fun v => by
      obtain ⟨m, e⟩ := ev_mem hσ hD hΓ ac' as' v
      obtain ⟨C, hC⟩ := hb _ (hσ.1 m)
      refine ⟨C, fun g => ?_⟩
      rw [ContinuousLinearMap.comp_apply, hA, ← e, ev_j hσ hD hΓ]
      exact hC g
  refine (congrArg IsCompactOperator (funext fun v => ?_)).mp (hs_compact _ hM)
  refine .trans ?_ (hc _ _ (π0_cont hσ hD v)).symm
  rw [ContinuousLinearMap.comp_apply, Av v, ← A.integral_comp_comm (φ := fun x => (α x : ℂ) • π0 hσ x v) (integrable_smul_rep_apply hσ hD μ continuous_id ac' as' v)]
  simp only [map_smul, π0_mul hσ hD]
  simp only [Av]
theorem exists_cusp (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) {Z} (hZ : (lTwoClosureRep hσ hD).IsClosedInvariant Z) (h0 : Z ≠ ⊥) :
    ∃ V ≤ Z, (lTwoClosureRep hσ hD).IrrSub V ∧ CuspRep Γ 𝒩 μ D (back hσ V) :=
  let ⟨V, le, h⟩ := (compactApproximateIdentity_of_smoother hσ hD hΓ hf hs).disc.gelfandGraevPiatetskiShapiro_irreducible_le_of_discrete hZ h0
  ⟨V, le, h, back_cusp hσ hD hΓ h⟩
omit hσ
include hD
theorem specAbs (hf : μ D < ⊤) (hs : Smoother Γ 𝒩 μ D) : SpecAbs Γ 𝒩 μ D := fun A hA h => by
  have hσ := cuspidalL2Space_closed_invariant (𝒩 := 𝒩) hD
  by_contra ne
  set v := jH hσ ⟨A, hA⟩
  have v0 : v ≠ 0 := fun e => ne (congrArg Subtype.val (hilbertEmbedding_injective hσ hD (e.trans (map_zero _).symm)))
  obtain ⟨V, le, hV, hc⟩ := exists_cusp hσ hD hΓ hf hs ((lTwoClosureRep hσ hD).cyc_ci v)
    ((Submodule.ne_bot_iff _).2 ⟨v, (lTwoClosureRep hσ hD).mem_cyc v, v0⟩)
  have : v ∈ Vᗮ := by
    rw [← fwd_back hσ hD hΓ hV.1, fwd, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    rintro _ ⟨φ, hφ, rfl⟩
    rw [inner_hilbertEmbedding, ← h _ hc φ hφ]
    exact integral_congr_ae ((jH_ae_eq_restrict hσ φ).mono fun y hy => by simp only [hy])
  exact hV.2.1 (eq_bot_iff.2 ((le_inf le_rfl (le.trans (UnitaryContinuousRep.cyc_le hV.1.orth this))).trans V.inf_orthogonal_eq_bot.le))
end hs
theorem discreteSpectralDecomposition_holds (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] : DiscreteSpectralDecomposition H :=
  fun Γ _ μ _ _ D 𝒩 hD hΓ hf hs => ⟨fun σ hσ => ⟨compactApproximateIdentity_of_smoother hσ hD hΓ hf hs, fun h0 => by
    have : Nontrivial σ := Submodule.nontrivial_iff_ne_bot.2 h0
    have := (EisensteinContinuation.N.hilbertEmbedding_injective hσ hD).nontrivial
    obtain ⟨V, -, -, h⟩ := exists_cusp hσ hD hΓ hf hs (Z := ⊤) ⟨isClosed_univ, fun _ _ _ => trivial⟩ top_ne_bot
    exact ⟨_, back_le hσ V, h⟩⟩, specAbs hD hΓ hf hs⟩
open NumberField AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem inSpec (m : SymplecticMeasureData F S0 n) (hs : SmG m) (hv : WhittakerFunctionals.InVol m) : InSpec m :=
  have := m.haar
  have := WhittakerFunctionals.right_of_lattice m.μ m.fd hv
  specAbs m.fd (fun _ => ΓG_inter) hv hs
theorem inSpecL' (l : LeviMeasureData F S0 n) (hn : 1 ≤ n) (hs : LeviSmoothingStatement F S0) (hv : GeneralLinearFiniteVolume F S0) : WhittakerFunctionals.InSpecL' l :=
  have := l.m.haar
  have : NeZero n := ⟨by omega⟩
  have := WhittakerFunctionals.right_of_lattice l.m.μ l.m.fd (hv _ l.m)
  ⟨hv _ l.m, specAbs l.m.fd E2.Γ1_fin (hv _ l.m) (hs _ l.m)⟩
end LocalHarmonicAnalysis
end
end
section
open Set Filter Topology MeasureTheory NormedSpace
open scoped Pointwise InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open SymplecticTransfer
structure LG (G A : Type) [Group G] [TopologicalSpace G] [NormedRing A] [NormedAlgebra ℝ A] where
  r : G →* A
  emb : IsEmbedding r
  g : Submodule ℝ A
  ex : g → ℝ → G
  r_ex : ∀ X t, r (ex X t) = exp (t • X.1)
  ad : ∀ x, ∀ X ∈ g, r x⁻¹ * X * r x ∈ g
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [NormedRing A] [NormedAlgebra ℝ A]
  [FiniteDimensional ℝ A]
  (L : LG G A)
namespace LG
instance instCompleteSpace : CompleteSpace A := FiniteDimensional.complete ℝ A
theorem ex_add (X s t) : L.ex X (s + t) = L.ex X s * L.ex X t := L.emb.injective (by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [map_mul, L.r_ex, L.r_ex, L.r_ex, add_smul, exp_add_of_commute ((Commute.refl X.1).smul_left s |>.smul_right t)])
theorem ex_zero (X) : L.ex X 0 = 1 := L.emb.injective (by rw [L.r_ex, zero_smul, exp_zero, map_one])
theorem ex_z (t) : L.ex 0 t = 1 := L.emb.injective (by simp [L.r_ex])
theorem ex_neg (X t) : L.ex (-X) t = (L.ex X t)⁻¹ := by
  have : L.ex (-X) t = L.ex X (-t) := L.emb.injective (by simp [L.r_ex])
  rw [this]; exact eq_inv_of_mul_eq_one_left (by rw [← ex_add, neg_add_cancel, ex_zero])
theorem ex_d (X t) : HasDerivAt (fun t => L.r (L.ex X t)) (L.r (L.ex X t) * X.1) t := by
  simp only [L.r_ex]; exact hasDerivAt_exp_smul_const _ _
theorem ex_c (X t) : L.r (L.ex X t) * X.1 = X.1 * L.r (L.ex X t) := by
  rw [L.r_ex]; exact (((Commute.refl X.1).smul_left t).exp_left).eq
theorem ex_cont (X) : Continuous (L.ex X) :=
  L.emb.continuous_iff.2 (continuous_iff_continuousAt.2 fun t => (L.ex_d X t).continuousAt)
theorem rr (x : G) : L.r x⁻¹ * L.r x = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem rr' (x : G) : L.r x * L.r x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
def Ad (x : G) (X : L.g) : L.g := ⟨L.r x⁻¹ * X.1 * L.r x, L.ad x _ X.2⟩
theorem Ad_ex (X t) : L.Ad (L.ex X t) X = X := Subtype.ext (by
  show _ * _ * _ = _
  rw [mul_assoc, ← ex_c, ← mul_assoc, rr, one_mul])
def Test (a : A → ℂ) : Prop := ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport fun g => a (L.r g)
def dv (X Y : L.g) (a : A → ℂ) (M : A) : ℂ := fderiv ℝ a M (X.1 * M + M * Y.1)
variable {L} {a : A → ℂ}
theorem Test.cont (h : L.Test a) : Continuous fun g => a (L.r g) := h.1.continuous.comp L.emb.continuous
theorem Test.hd (h : L.Test a) (X Y g t) : HasDerivAt (fun t => a (L.r (L.ex X t * g * L.ex Y t)))
    (L.dv X Y a (L.r (L.ex X t * g * L.ex Y t))) t := by
  have := (((L.ex_d X t).mul_const (L.r g)).mul (L.ex_d Y t))
  simp only [map_mul]
  refine HasDerivAt.congr_deriv ((h.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t this) ?_
  rw [LG.dv, L.ex_c X]; simp only [mul_assoc, Pi.mul_apply]
theorem Test.supp (h : L.Test a) (X Y) {g} (hg : g ∉ tsupport fun g => a (L.r g)) : L.dv X Y a (L.r g) = 0 := by
  have h1 := h.hd X Y g 0
  have c : Tendsto (fun t => L.ex X t * g * L.ex Y t) (𝓝 0) (𝓝 g) :=
    (((L.ex_cont X).mul continuous_const).mul (L.ex_cont Y)).tendsto' 0 g (by simp [ex_zero])
  have h2 : HasDerivAt (fun t => a (L.r (L.ex X t * g * L.ex Y t))) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (c.eventually (notMem_tsupport_iff_eventuallyEq.1 hg))
  simpa [ex_zero] using h1.unique h2
theorem Test.dv (h : L.Test a) (X Y) : L.Test (L.dv X Y a) :=
  ⟨(h.1.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply ((contDiff_const.mul contDiff_id).add (contDiff_id.mul contDiff_const)),
    HasCompactSupport.intro h.2 fun g hg => h.supp X Y hg⟩
theorem Test.sh (h : L.Test a) (x : G) : L.Test fun M => a (M * L.r x⁻¹) :=
  ⟨h.1.comp (contDiff_id.mul contDiff_const), by
    simp only [← map_mul]; exact h.2.comp_homeomorph (Homeomorph.mulRight x⁻¹)⟩
end LG
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
def Iso (ρ : G →* B →L[ℂ] B) : Prop := (∀ g x, ‖ρ g x‖ = ‖x‖) ∧ ∀ x, Continuous fun g => ρ g x
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] (ρ : G →* B →L[ℂ] B)
theorem rmul (g h x) : ρ (g * h) x = ρ g (ρ h x) := by rw [map_mul]; rfl
def op (a : A → ℂ) (x : B) : B := ∫ g, a (L.r g) • ρ g x ∂μ
def IsWeakLieDerivative (Y : L.g) (x z : B) : Prop := ∀ a, L.Test a → op L μ ρ a z = op L μ ρ (L.dv 0 (-Y) a) x
variable {L ρ} {a : A → ℂ}
theorem Iso.jc (h : Iso ρ) : Continuous fun p : G × B => ρ p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ 1 (fun g => LipschitzWith.of_dist_le_mul fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, h.1]; simp) h.2
theorem int_t (ha : L.Test a) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {f : G → Z} (hf : Continuous f) :
    Integrable (fun g => a (L.r g) • f g) μ := (ha.cont.smul hf).integrable_of_hasCompactSupport ha.2.smul_right
def opL (h : Iso ρ) (ha : L.Test a) : B →L[ℂ] B := LinearMap.mkContinuous
  { toFun := op L μ ρ a
    map_add' := fun v w => by
      simp only [op, map_add, smul_add]; exact integral_add (int_t μ ha (h.2 _)) (int_t μ ha (h.2 _))
    map_smul' := fun c v => by simp only [op, map_smul, RingHom.id_apply, smul_comm (a _) c, integral_smul] }
  (∫ g, ‖a (L.r g)‖ ∂μ) fun v => by
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le ((ha.cont.integrable_of_hasCompactSupport ha.2).norm.mul_const _)
      (.of_forall fun x => by rw [norm_smul, h.1])
theorem der_int (h : Iso ρ) (ha : L.Test a) (X Y x t) :
    HasDerivAt (fun t => ∫ g, a (L.r (L.ex X t * g * L.ex Y t)) • ρ g x ∂μ)
      (∫ g, L.dv X Y a (L.r (L.ex X t * g * L.ex Y t)) • ρ g x ∂μ) t := by
  obtain ⟨M, hM⟩ := (ha.dv X Y).cont.bounded_above_of_compact_support (ha.dv X Y).2
  have hC := (((isCompact_closedBall t 1).image (L.ex_cont X)).inv.mul ha.2).mul
    ((isCompact_closedBall t 1).image (L.ex_cont Y)).inv
  set C := (L.ex X '' Metric.closedBall t 1)⁻¹ * tsupport (fun g => a (L.r g)) * (L.ex Y '' Metric.closedBall t 1)⁻¹
  have c : ∀ {b}, L.Test b → ∀ s, Continuous fun g => b (L.r (L.ex X s * g * L.ex Y s)) • ρ g x := fun hb s =>
    (hb.cont.comp (by fun_prop)).smul (h.2 x)
  have mC : ∀ s ∈ Metric.ball t 1, ∀ g ∉ C, L.ex X s * g * L.ex Y s ∉ tsupport fun g => a (L.r g) := fun s hs g hg e =>
    hg ⟨_, ⟨(L.ex X s)⁻¹, inv_mem_inv.2 ⟨s, Metric.ball_subset_closedBall hs, rfl⟩, _, e, rfl⟩, (L.ex Y s)⁻¹,
      inv_mem_inv.2 ⟨s, Metric.ball_subset_closedBall hs, rfl⟩, by simp [mul_assoc]⟩
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t one_pos)
    (.of_forall fun s => (c ha s).aestronglyMeasurable) ((c ha t).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hC fun g hg => ?_)) (c (ha.dv X Y) t).aestronglyMeasurable
    (bound := C.indicator fun _ => M * ‖x‖) (.of_forall fun g s hs => ?_)
    ((integrable_indicator_iff hC.measurableSet).2 (integrableOn_const hC.measure_lt_top.ne))
    (.of_forall fun g s _ => (ha.hd X Y g s).smul_const _)).2
  · rw [image_eq_zero_of_notMem_tsupport (mC t (Metric.mem_ball_self one_pos) g hg), zero_smul]
  · by_cases e : g ∈ C
    · rw [indicator_of_mem e, norm_smul, h.1]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    · rw [indicator_of_notMem e, ha.supp X Y (mC s hs g e)]; simp
theorem op_r (a : A → ℂ) (k x) : op L μ ρ a (ρ k x) = op L μ ρ (fun M => a (M * L.r k⁻¹)) x := by
  rw [op, op, ← integral_mul_right_eq_self _ k⁻¹]
  simp only [← rmul, map_mul L.r, inv_mul_cancel_right]
theorem der_r (h : Iso ρ) (ha : L.Test a) (Y x t) : HasDerivAt (fun t => op L μ ρ a (ρ (L.ex Y t) x))
    (op L μ ρ (L.dv 0 (-Y) a) (ρ (L.ex Y t) x)) t := by
  have := der_int μ h ha 0 (-Y) x t
  simp only [L.ex_z, one_mul, L.ex_neg, map_mul] at this
  simp only [op_r]; exact this
theorem IsWeakLieDerivative.of_strong (h : Iso ρ) {Y x z} (hd : HasDerivAt (fun t => ρ (L.ex Y t) x) z 0) : IsWeakLieDerivative L μ ρ Y x z := fun a ha => by
  have h1 := ((opL μ h ha).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 := der_r μ h ha Y x 0
  rw [L.ex_zero, map_one] at h2
  exact h1.unique h2
variable {μ} in
theorem IsWeakLieDerivative.act {Y k x z} (h : IsWeakLieDerivative L μ ρ (L.Ad k Y) x z) : IsWeakLieDerivative L μ ρ Y (ρ k x) (ρ k z) := fun a ha => by
  rw [op_r, op_r, h _ (ha.sh k)]
  congr 1; funext M
  have := ((ha.1.differentiable (by simp) (M * L.r k⁻¹)).hasFDerivAt.comp M
    ((hasFDerivAt_id M).mul_const' (L.r k⁻¹))).fderiv
  simp only [LG.dv]
  refine (congrArg (fun T : A →L[ℝ] ℂ => T _) this).trans ?_
  simp [LG.Ad, mul_assoc, L.rr']
variable (L) in
theorem approx {U} (hU : U ∈ 𝓝 (1 : G)) : ∃ a : A → ℝ, L.Test (fun M => a M) ∧ (∀ M, 0 ≤ a M) ∧
    ∫ g, a (L.r g) ∂μ = 1 ∧ ∀ g, a (L.r g) ≠ 0 → g ∈ U := by
  obtain ⟨K, k1, k2⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV, s⟩ := mem_comap.1 (L.emb.isInducing.nhds_eq_comap 1 ▸ inter_mem hU k2)
  obtain ⟨δ, d0, hδ⟩ := Metric.mem_nhds_iff.1 hV
  let b : ContDiffBump (L.r 1) := ⟨δ / 2, δ, by positivity, by linarith⟩
  have sp : ∀ g, b (L.r g) ≠ 0 → g ∈ U ∩ K := fun g hg => s (hδ (b.support_eq ▸ hg))
  have cs : HasCompactSupport fun g => b (L.r g) := HasCompactSupport.intro k1 fun g hg => by
    by_contra e; exact hg (sp g e).2
  have p : 0 < ∫ g, b (L.r g) ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1)
    (b.continuous.comp L.emb.continuous) cs (fun _ => b.nonneg) (by
      rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; simp)
  refine ⟨fun M => (∫ g, b (L.r g) ∂μ)⁻¹ * b M, ⟨Complex.ofRealCLM.contDiff.comp (contDiff_const.mul b.contDiff),
    (cs.mul_left (f := fun _ => (∫ g, b (L.r g) ∂μ)⁻¹)).comp_left (g := Complex.ofReal) rfl⟩,
    fun M => mul_nonneg (inv_pos.2 p).le b.nonneg, by rw [integral_const_mul, inv_mul_cancel₀ p.ne'],
    fun g hg => (sp g (right_ne_zero_of_mul hg)).1⟩
variable (L) in
theorem approx' {I : Type} [Finite I] {f : I → G → B} (hf : ∀ i, Continuous (f i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, L.Test a ∧ ∀ i, ‖∫ g, a (L.r g) • f i g ∂μ - f i 1‖ ≤ δ := by
  obtain ⟨a, a1, a2, a3, a4⟩ := approx L μ (U := {g | ∀ i, ‖f i g - f i 1‖ ≤ δ}) (eventually_all.2 fun i =>
    (((hf i).sub continuous_const).norm.tendsto' 1 0 (by simp)).eventually_le_const hδ)
  have ia : Integrable (fun g => a (L.r g)) μ := by simpa using (a1.cont.integrable_of_hasCompactSupport (μ := μ) a1.2).re
  refine ⟨_, a1, fun i => ?_⟩
  have : ∫ g, ((a (L.r g) : ℝ) : ℂ) • f i g ∂μ - f i 1 = ∫ g, ((a (L.r g) : ℝ) : ℂ) • (f i g - f i 1) ∂μ := by
    simp only [smul_sub]
    rw [integral_sub (int_t μ a1 (hf i)) (int_t μ a1 continuous_const), integral_smul_const, integral_complex_ofReal, a3]
    simp
  rw [this]
  refine (norm_integral_le_of_norm_le (ia.mul_const δ) (.of_forall fun g => ?_)).trans_eq (by
    rw [integral_mul_const, a3, one_mul])
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (a2 _)]
  by_cases e : a (L.r g) = 0
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (a4 g e i) (a2 _)
theorem sep (h : Iso ρ) {v} (e : ∀ a, L.Test a → op L μ ρ a v = 0) : v = 0 :=
  norm_le_zero_iff.1 (le_of_forall_pos_le_add fun δ hδ => by
    obtain ⟨a, a1, a2⟩ := approx' L μ (f := fun _ : Unit => fun g => ρ g v) (fun _ => h.2 v) hδ
    have := a2 ()
    rw [show ∫ g, a (L.r g) • ρ g v ∂μ = 0 from e a a1] at this
    simpa using this)
variable {μ}
theorem IsWeakLieDerivative.uniq (h : Iso ρ) {Y x z z'} (e : IsWeakLieDerivative L μ ρ Y x z) (e' : IsWeakLieDerivative L μ ρ Y x z') : z = z' :=
  sub_eq_zero.1 (sep μ h fun a ha => ((opL μ h ha).map_sub z z').trans (sub_eq_zero.2 ((e a ha).trans (e' a ha).symm)))
theorem IsWeakLieDerivative.integral_weakLieDerivative_eq_sub (h : Iso ρ) {Y x z} (e : IsWeakLieDerivative L μ ρ Y x z) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, ρ (L.ex Y s) z = ρ (L.ex Y t) x - x := by
  have c : Continuous fun s => ρ (L.ex Y s) z := (h.2 z).comp (L.ex_cont Y)
  refine sub_eq_zero.1 (sep μ h (L := L) fun a ha => ((opL μ h ha).map_sub _ _).trans (sub_eq_zero.2 ?_))
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (f' := fun s => opL μ h ha (ρ (L.ex Y s) z)) (fun s _ => by
      have := der_r μ h ha Y x s
      rwa [← IsWeakLieDerivative.act (k := L.ex Y s) (Y := Y) (by rwa [L.Ad_ex]) a ha] at this)
    (((opL μ h ha).continuous.comp c).intervalIntegrable _ _)
  rw [(opL μ h ha).intervalIntegral_comp_comm (c.intervalIntegrable _ _), L.ex_zero, map_one] at this
  rw [this, map_sub]; rfl
variable (μ) in
theorem IsWeakLieDerivative.garding_weakDerivative (h : Iso ρ) (ha : L.Test a) (Y y) : IsWeakLieDerivative L μ ρ Y (op L μ ρ a y) (op L μ ρ (L.dv (-Y) 0 a) y) := by
  refine IsWeakLieDerivative.of_strong μ h ?_
  have := der_int μ h ha (-Y) 0 y 0
  simp only [L.ex_z, mul_one, L.ex_zero, one_mul] at this
  refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
  dsimp only
  rw [op, ← (ρ _).integral_comp_comm (int_t μ ha (h.2 y)), ← integral_mul_left_eq_self _ (L.ex Y t)⁻¹]
  simp only [map_smul, ← rmul, mul_inv_cancel_left, L.ex_neg]
theorem IsWeakLieDerivative.sum (h : Iso ρ) {I : Type} [Fintype I] (c : I → ℝ) {Y : I → L.g} {x} {z : I → B}
    (e : ∀ i, IsWeakLieDerivative L μ ρ (Y i) x (z i)) : IsWeakLieDerivative L μ ρ (∑ i, c i • Y i) x (∑ i, (c i : ℂ) • z i) := fun a ha => by
  refine (map_sum (opL μ h ha) _ _).trans ?_
  have : ∀ i, opL μ h ha ((c i : ℂ) • z i) = ∫ g, (c i : ℂ) • L.dv 0 (-Y i) a (L.r g) • ρ g x ∂μ := fun i => by
    rw [map_smul, integral_smul]; exact congrArg _ (e i a ha)
  simp only [this]
  refine (integral_finsetSum _ fun i _ => (int_t μ (ha.dv 0 (-Y i)) (h.2 x)).smul (c i : ℂ)).symm.trans
    (integral_congr_ae (.of_forall fun g => ?_))
  simp [LG.dv, Finset.mul_sum, smul_smul, ← Finset.sum_smul]
end LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
end
end
section
open Set Filter Topology MeasureTheory
open scoped Pointwise NNReal ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.StrongMultiplicityOne₂
open SymplecticTransfer EisensteinContinuation.N
variable {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {Γ : Subgroup X} [Countable Γ]
  {μ μ' : Measure X} [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {D D' : Set X} {𝒩 : Set (Subgroup X)}
  {σ σ' U : Submodule ℂ (X → ℂ)}
theorem nrm_tr (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Γ D' μ') : ∃ k : ℝ≥0∞, k ≠ 0 ∧ k ≠ ⊤ ∧
    ∀ f : X → ℂ, (∀ γ ∈ Γ, ∀ g, f (γ * g) = f g) → eLpNorm f 2 (μ.restrict D) = k * eLpNorm f 2 (μ'.restrict D') := by
  obtain ⟨c, c0, rfl⟩ := haar_eq_smul μ μ'
  have h := hD'.mono (ν := c • μ') Measure.smul_absolutelyContinuous
  refine ⟨(c : ℝ≥0∞) ^ (1 / 2 : ℝ≥0∞).toReal, by simp [c0], by simp [c0], fun f hf => ?_⟩
  have : eLpNorm f 2 ((c • μ').restrict D) = eLpNorm f 2 ((c • μ').restrict D') := by
    have hm := hD.aestronglyMeasurable_on_iff h (f := f) fun γ x => hf _ γ.2 x
    by_cases h0 : AEStronglyMeasurable f ((c • μ').restrict D')
    swap
    · rw [eLpNorm_of_not_aestronglyMeasurable h0, eLpNorm_of_not_aestronglyMeasurable (mt hm.1 h0)]
    rw [WhittakerL2Bounds.eL2 _ (hm.2 h0), WhittakerL2Bounds.eL2 _ h0,
      hD.setLIntegral_eq h _ fun γ x => by rw [show γ • x = γ.1 * x from rfl, hf _ γ.2]]
  rw [this, Measure.restrict_smul, ENNReal.smul_def, eLpNorm_smul_measure_of_ne_zero (by simp [c0]), smul_eq_mul]
theorem c2_tr (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Γ D' μ') {φ} (h : φ ∈ C2 Γ 𝒩 μ' D') :
    φ ∈ C2 Γ 𝒩 μ D := by
  obtain ⟨k, -, k1, hk⟩ := nrm_tr hD hD'
  exact ⟨h.1, h.2.1, by rw [memLp_iff, hk _ h.2.1]; exact ENNReal.mul_lt_top k1.lt_top h.2.2.1, h.2.2.2⟩
theorem ci_tr (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Γ D' μ') (h : ClosedInv Γ 𝒩 μ' D' σ) :
    ClosedInv Γ 𝒩 μ D σ := by
  obtain ⟨k, k0, k1, hk⟩ := nrm_tr hD' hD
  refine ⟨fun φ a => c2_tr hD hD' (h.1 a), h.2.1, fun φ a b => h.2.2 φ (c2_tr hD' hD a) fun ε e0 => ?_⟩
  obtain ⟨ψ, c, d⟩ := b (ε / k) (ENNReal.div_pos e0.ne' k1)
  refine ⟨ψ, c, ?_⟩
  rw [hk _ fun γ hγ g => by simp only [Pi.sub_apply, a.2.1 γ hγ, (h.1 c).2.1 γ hγ], mul_comm]
  exact (ENNReal.lt_div_iff_mul_lt (.inl k0) (.inl k1)).1 d
theorem cuspRep_change_fundamentalDomain (hD : IsFundamentalDomain Γ D μ) (hD' : IsFundamentalDomain Γ D' μ') (h : CuspRep Γ 𝒩 μ' D' σ) :
    CuspRep Γ 𝒩 μ D σ := ⟨ci_tr hD hD' h.1, h.2.1, fun τ a b => h.2.2 τ a (ci_tr hD' hD b)⟩
theorem eq_of_meet (h : CuspRep Γ 𝒩 μ D σ) (h' : CuspRep Γ 𝒩 μ D σ') {φ} (h0 : φ ≠ 0) (a : φ ∈ σ) (b : φ ∈ σ') :
    σ = σ' := by
  have c : ClosedInv Γ 𝒩 μ D (σ ⊓ σ') := ⟨fun φ a => h.1.1 a.1, fun g φ a => ⟨h.1.2.1 g φ a.1, h'.1.2.1 g φ a.2⟩,
    fun φ a b => ⟨h.1.2.2 φ a fun ε e => (b ε e).imp fun _ x => ⟨x.1.1, x.2⟩,
      h'.1.2.2 φ a fun ε e => (b ε e).imp fun _ x => ⟨x.1.2, x.2⟩⟩⟩
  have n : σ ⊓ σ' ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨φ, ⟨a, b⟩, h0⟩
  exact ((h.2.2 _ inf_le_left c).resolve_left n).symm.trans ((h'.2.2 _ inf_le_right c).resolve_left n)
variable [μ.IsMulRightInvariant]
theorem ext_iso (hD : IsFundamentalDomain Γ D μ) (hΓ : ∀ K : Set X, IsCompact K → (K ∩ Γ).Finite)
    (h : CuspRep Γ 𝒩 μ D σ) (h' : ClosedInv Γ 𝒩 μ D σ') {V : Type} [AddCommGroup V] [Module ℂ V] (i : V →ₗ[ℂ] σ)
    (T : V →ₗ[ℂ] σ') (h0 : ∃ v, i v ≠ 0) (eqv : ∀ g v, ∃ w, (i w).1 = rt g (i v).1 ∧ (T w).1 = rt g (T v).1)
    (nrm : ∀ v, eLpNorm (T v).1 2 (μ.restrict D) = eLpNorm (i v).1 2 (μ.restrict D)) :
    ∃ I : HS h.1 →L[ℂ] HS h', (∀ g x, I (π0 h.1 g x) = π0 h' g (I x)) ∧ Function.Injective I := by
  let e := jH h.1 ∘ₗ i
  have k : ∀ g v, ∃ w, e w = π0 h.1 g (e v) ∧ jH h' (T w) = π0 h' g (jH h' (T v)) := fun g v =>
    (eqv g v).imp fun w a => ⟨(congrArg (jH h.1) (Subtype.ext a.1)).trans (π0_j h.1 hD g _).symm,
      (congrArg (jH h') (Subtype.ext a.2)).trans (π0_j h' hD g _).symm⟩
  have d : DenseRange e := by
    have := (irr h.1 hD hΓ h.2.2 (LinearMap.range e).topologicalClosure (Submodule.isClosed_topologicalClosure _)
      fun g x hx => map_mem_closure (π0 h.1 g).continuous hx (by
        rintro _ ⟨v, rfl⟩; exact (k g v).imp fun _ a => a.1)).resolve_left fun z => by
      obtain ⟨v, hv⟩ := h0
      exact hv (hilbertEmbedding_injective h.1 hD ((z.le (Submodule.le_topologicalClosure _ ⟨v, rfl⟩)).trans (map_zero _).symm))
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 this
  have n : ∀ v, ‖(jH h' ∘ₗ T) v‖ = ‖e v‖ := fun v => by simp only [e, LinearMap.comp_apply, norm_hilbertEmbedding, nrm]
  have r := LinearMap.extendOfNorm_eq (f := jH h' ∘ₗ T) d ⟨1, fun v => by rw [n, one_mul]⟩
  set I := (jH h' ∘ₗ T).extendOfNorm e
  refine ⟨I, fun g x => d.induction_on (p := fun x => I (π0 h.1 g x) = π0 h' g (I x)) x
    (isClosed_eq (I.continuous.comp (π0 h.1 g).continuous) ((π0 h' g).continuous.comp I.continuous)) fun v => ?_,
    (injective_iff_map_eq_zero I).2 fun x hx => ?_⟩
  · obtain ⟨w, a, b⟩ := k g v
    rw [← a, r, r]; exact b
  · have : ‖I x‖ = ‖x‖ := d.induction_on (p := fun x => ‖I x‖ = ‖x‖) x (isClosed_eq (by fun_prop) (by fun_prop))
      fun v => by rw [r, n]
    rwa [hx, norm_zero, eq_comm, norm_eq_zero] at this
end LocalHarmonicAnalysis.StrongMultiplicityOne₂
end
end
