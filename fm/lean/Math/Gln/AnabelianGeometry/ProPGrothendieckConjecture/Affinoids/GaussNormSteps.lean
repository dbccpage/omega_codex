import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Affinoids.FixedFieldSteps
noncomputable section
namespace ProPGrothendieck.AffinoidCountableDescent.B
open Function Set Filter Topology Polynomial
section
variable {C : Type} [NormedField C] [IsUltrametricDist C]
def gn (f : TateAlgebraOneVar C) : ℝ := ⨆ n, ‖PowerSeries.coeff n f.1‖
def po : C[X] →+* TateAlgebraOneVar C := (coeToPowerSeries.ringHom (R := C)).codRestrict _ fun q => q.induction_on' (fun a b u v => by rw [map_add]; exact add_mem u v) fun n a => by
  rw [coeToPowerSeries.ringHom_apply, coe_monomial]; exact PowerSeries.isRestricted_monomial 1 n a
variable (C) (K : Type)
section
variable [Field K] [Algebra (TateFractionField C) K]
def tt : K := ja C K (po X)
def pk : C[X] →+* K := (ja C K).comp po
end
variable [NormedField K] [Algebra (TateFractionField C) K]
structure IsGaussCompletion : Prop where
  ul : IsUltrametricDist K
  cp : CompleteSpace K
  pt : ∀ f, ‖ja C K f‖ = gn f
  dn : DenseRange (algebraMap (TateFractionField C) K)
def ProperFractionClosure : Set K := closure {b | ∃ P Q : C[X], Q.Monic ∧ P.degree < Q.degree ∧ (∀ c, Q.IsRoot c → ‖c‖ ≤ 1) ∧ b = pk C K P / pk C K Q}
end
def IsOrthonormalFamily (K : Type) {L I : Type} [NormedField K] [NormedAddCommGroup L] [Module K L] [Fintype I] (e : I → L) : Prop := ∀ a : I → K, ‖∑ i, a i • e i‖ = ‖a‖
def GaussNormProperties : Prop := ForAllClosedCompleteFields fun _ _ C _ _ => (∀ f : TateAlgebraOneVar C, IsGreatest (range fun n => ‖PowerSeries.coeff n f.1‖) (gn f) ∧ (f ∈ IntegralTateSubring C ↔ gn f ≤ 1) ∧ (gn f = 0 ↔ f = 0) ∧ ∀ g, gn (f * g) = gn f * gn g ∧ gn (f + g) ≤ max (gn f) (gn g)) ∧
  (∀ c : C, gn (po (.C c)) = ‖c‖) ∧ ∃ (K : Type) (_ : NormedField K) (_ : Algebra (TateFractionField C) K), IsGaussCompletion C K
def WeierstrassPreparation : Prop := ForAllClosedCompleteFields fun _ _ C _ _ => ∀ f : TateAlgebraOneVar C, f ≠ 0 → ∃ (c : C) (P : C[X]) (u : (TateAlgebraOneVar C)ˣ), c ≠ 0 ∧ P.Monic ∧ (∀ a, P.IsRoot a → ‖a‖ ≤ 1) ∧ gn (u.1 - 1) < 1 ∧ gn (u⁻¹.1 - 1) < 1 ∧ f = po (.C c * P) * u.1
def PI : Prop := ForAllClosedCompleteFields fun _ _ C _ _ => IsPrincipalIdealRing (TateAlgebraOneVar C) ∧ (∀ m : Ideal (TateAlgebraOneVar C), m.IsMaximal ↔ ∃ c, ‖c‖ ≤ 1 ∧ m = .span {po (X - .C c)}) ∧
  ∀ c : C, ‖c‖ ≤ 1 → ∃ e : TateAlgebraOneVar C →+* C, (∀ q, e (po q) = q.eval c) ∧ (∀ f, ‖e f‖ ≤ gn f) ∧ RingHom.ker e = .span {po (X - .C c)}
def GaussNormAtResidues : Prop := ForAllClosedCompleteFields fun _ _ C _ _ => (∀ N : ℕ, ∃ c : Fin (N + 1) → C, (∀ i, ‖c i‖ ≤ 1) ∧ ∀ q : C[X], q.natDegree ≤ N → ‖fun i => q.eval (c i)‖ = gn (po q)) ∧
  ∀ q : C[X], ∃ s : Finset C, ∀ c, ‖c‖ ≤ 1 → (∀ a ∈ s, 1 ≤ ‖c - a‖) → ‖q.eval c‖ = gn (po q)
def ForAllGaussCompletions (T : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NontriviallyNormedField C] [IsUltrametricDist C] (K : Type) [NormedField K] [Algebra (TateFractionField C) K], Prop) : Prop :=
  ForAllClosedCompleteFields fun p _ C _ _ => ∀ (K : Type) [NormedField K] [Algebra (TateFractionField C) K], IsGaussCompletion C K → T p C K
def TateAlgebraClosedDense : Prop := ForAllGaussCompletions fun _ _ C _ _ K _ _ => IsClosed (range (ja C K)) ∧ range (ja C K) = closure (range (pk C K)) ∧ Dense {b | ∃ P Q : C[X], Q ≠ 0 ∧ b = pk C K P / pk C K Q} ∧ (∀ a : K, ∃ c : C, ‖a‖ = ‖c‖) ∧ Injective (pk C K) ∧ ∀ c, co C K c = pk C K (.C c)
def RegularPolarDecomposition : Prop := ForAllGaussCompletions fun _ _ C _ _ K _ _ => (∀ a : K, ∃ f, a - ja C K f ∈ ProperFractionClosure C K) ∧ (∀ f, ∀ b ∈ ProperFractionClosure C K, ‖ja C K f + b‖ = max (gn f) ‖b‖) ∧ ∀ b ∈ ProperFractionClosure C K, ∀ b' ∈ ProperFractionClosure C K, b - b' ∈ ProperFractionClosure C K ∧ b * b' ∈ ProperFractionClosure C K ∧ ∀ c, co C K c * b ∈ ProperFractionClosure C K
def DD : Prop := ForAllGaussCompletions fun _ _ C _ _ K _ _ => ∃ δ : K → K, IsBoundedDerivation (co C K) ⊤ δ ∧ (∀ q, δ (pk C K q) = pk C K q.derivative) ∧ ∀ f, δ (ja C K f) ∈ range (ja C K)
def OrthonormalEchelonBasis : Prop := ∀ (k : Type) [NormedField k] [IsUltrametricDist k] (m : ℕ) (W : Submodule k (Fin m → k)), ∃ (n : ℕ) (e : Fin n → Fin m → k) (j : Fin n → Fin m), Submodule.span k (range e) = W ∧ (∀ i l, e i (j l) = if i = l then 1 else 0) ∧ IsOrthonormalFamily k e ∧
  ∀ y, ∀ w ∈ W, ‖y - ∑ i, y (j i) • e i‖ ≤ ‖y - w‖
def ST : Prop := ForAllGaussCompletions fun _ _ C _ _ K _ _ => ∀ (L : Type) [NormedField L] [NormedAlgebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L], (∃ e : Module.Basis (Fin (Module.finrank K L)) K L, IsOrthonormalFamily K e) ∧ ∀ a : L, ∃ c : C, ‖a‖ = ‖c‖
def fi {G Z : Type} [Group G] [Field Z] (ρ : G →* RingAut Z) (s : Set Z) : Subgroup G := (fixingSubgroup (RingAut Z) s).comap ρ
def AA (T : ∀ (G Z : Type) [Group G] [TopologicalSpace G] [Field Z], (G →* RingAut Z) → Prop) : Prop := ∀ (G Z : Type) [Group G] [TopologicalSpace G] [Field Z] (ρ : G →* RingAut Z), IsGaloisAction₂ ρ → T G Z ρ
def ClosuresRedundant : Prop := ∀ (G Z : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field Z] (ρ : G →* RingAut Z) (U : Subgroup G), (∀ a, a ∈ SubgroupFixedField₄ ρ U ↔ ∀ σ ∈ U, ρ σ a = a) ∧ (∀ s σ, σ ∈ fi ρ s ↔ ∀ a ∈ s, ρ σ a = a) ∧ (∀ (v : Z → ℝ) σ, σ ∈ NormDecompositionGroup ρ v ↔ ∀ a, v (ρ σ a) = v a) ∧
  ∀ n (χ : G → ZMod n), (χ ∈ ContinuousCharactersMod n U ↔ (∀ a ∈ U, ∀ b ∈ U, χ (a * b) = χ a + χ b) ∧ (∀ᶠ a in 𝓝 1, χ a = 0) ∧ ∀ a ∉ U, χ a = 0) ∧ (χ ∈ ContinuousCharactersMod n U → (∀ σ, σ ∈ CharacterKernel₃ U χ ↔ σ ∈ U ∧ χ σ = 0) ∧ (IsOpen (U : Set G) → IsOpen (CharacterKernel₃ U χ : Set G) ∧ IsLocallyConstant χ))
def GaloisCorrespondence₂ : Prop := AA fun G Z _ _ _ ρ => (∀ s : Set Z, IsClosed (fi ρ s : Set G) ∧ (s.Finite → IsOpen (fi ρ s : Set G))) ∧ (∀ L : Subfield Z, SubgroupFixedField₄ ρ ⊤ ≤ L → SubgroupFixedField₄ ρ (fi ρ L) = L) ∧
  ∀ U : Subgroup G, IsClosed (U : Set G) → IsGaloisAction₂ (ρ.comp U.subtype) ∧ SubgroupFixedField₄ (ρ.comp U.subtype) ⊤ = SubgroupFixedField₄ ρ U ∧ IsGalois (SubgroupFixedField₄ ρ U) Z ∧ fi ρ (SubgroupFixedField₄ ρ U) = U ∧ (∀ φ : RingAut Z, (∀ a ∈ SubgroupFixedField₄ ρ U, φ a = a) → φ ∈ U.map ρ) ∧
    (∃ e : U ≃ₜ* (Z ≃ₐ[SubgroupFixedField₄ ρ U] Z), ∀ σ a, e σ a = ρ σ a) ∧ ∀ V ≤ U, IsClosed (V : Set G) → (SubgroupFixedField₄ ρ U).relfinrank (SubgroupFixedField₄ ρ V) = V.relIndex U ∧ (V.relIndex U ≠ 0 ↔ IsOpen (V.subgroupOf U : Set U)) ∧ (V.relIndex U ≠ 0 → ∃ a, SubgroupFixedField₄ ρ V = SubgroupFixedField₄ ρ U ⊔ .closure {a} ∧ V = U ⊓ fi ρ {a})
def GG : Prop := ∀ (F Z : Type) [Field F] [Field Z] [Algebra F Z] [IsGalois F Z], IsGaloisAction₂ (MulSemiringAction.toRingAut (Z ≃ₐ[F] Z) Z) ∧ SubgroupFixedField₄ (MulSemiringAction.toRingAut (Z ≃ₐ[F] Z) Z) ⊤ = (algebraMap F Z).fieldRange
def HilbertNinetyBothForms : Prop := AA fun G Z _ _ _ ρ => ∀ U : Subgroup G, IsClosed (U : Set G) → ∀ c : G → Z, (∀ᶠ σ in 𝓝 1, σ ∈ U → c σ = c 1) →
  ((∀ σ ∈ U, c σ ≠ 0 ∧ ∀ τ ∈ U, c (σ * τ) = c σ * ρ σ (c τ)) → ∃ y ≠ 0, ∀ σ ∈ U, ρ σ y = c σ * y) ∧ ((∀ σ ∈ U, ∀ τ ∈ U, c (σ * τ) = c σ + ρ σ (c τ)) → ∃ y, ∀ σ ∈ U, ρ σ y = c σ + y)
def AffinoidFoundations : Prop := GaussNormProperties ∧ WeierstrassPreparation ∧ PI ∧ GaussNormAtResidues ∧ TateAlgebraClosedDense ∧ RegularPolarDecomposition ∧ DD ∧ OrthonormalEchelonBasis ∧ ClosuresRedundant ∧ GaloisCorrespondence₂ ∧ GG ∧ HilbertNinetyBothForms
end ProPGrothendieck.AffinoidCountableDescent.B
