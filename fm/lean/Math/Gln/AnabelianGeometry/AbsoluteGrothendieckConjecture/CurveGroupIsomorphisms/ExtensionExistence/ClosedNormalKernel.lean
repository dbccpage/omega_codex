import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Assembly.IsomorphismLiftLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.ArithmeticGroup.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.ExtensionExistence₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveGroupType.ArithmeticGroup AbsoluteGrothendieck.CurveGroupIsomorphisms.GermsToIsomorphisms
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (Semi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ex_mod {K : Ker p} (hK : kernelRuleIsFunctorial K) (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M]
    [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    (S : Finset (Place (Qb p) M)) (I : Subgroup (GaM M)) (hI : IsClosed (I : Set (GaM M)))
    (hIK : ∀ γ : GaM M, γ ∈ I ↔ K M S γ) (hA : ∀ γ : GaM M, InAll S γ → γ ∈ I)
    (h3 : 3 ≤ 2 * FunctionFieldAdelesRiemannRoch.gen (Qb p) M + S.card) (Γ : Subgroup (padicAbsGaloisGroup p)) (a : Γ →* RingAut M)
    (hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p))) (hs : ∀ σ : Γ, Semi p (σ : padicAbsGaloisGroup p) (a σ : M ≃+* M))
    (hS : ∀ (σ : Γ), ∀ W ∈ S, ∃ V ∈ S, ∀ z : M, z ∈ V.1 ↔ a σ z ∈ W.1)
    (hO : ∀ z : M, IsOpen {σ : Γ | a σ z = z}) :
    ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E)
      (_ : T2Space E) (_ : TotallyDisconnectedSpace E) (π : E →* Γ) (ρ : GaM M →* π.ker)
      (Φ : E →* RingAut (Fx ρ)), Continuous π ∧ Function.Surjective π ∧
      Gal ({ M := M, b := Subtype.val, S := S, π := ρ, a := a.comp π, Φ := Φ } : Cv p π.ker E S)
        π.ker.subtype (Γ.subtype.comp π) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) ∧ ∀ γ : GaM M, ρ γ = 1 ↔ K M S γ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : CompactSpace Γ := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ hΓ).isCompact
  have hi : Function.Injective a := (injective_iff_map_eq_one a).2 fun σ h =>
    Subtype.ext (AlgEquiv.ext fun s => (algebraMap (Qb p) M).injective (by
      rw [← hs σ s, h]
      rfl))
  have hF : ∀ z : M, (∀ σ : Γ, a σ z = z) → z ∈ Set.range (algebraMap (ringAutFixedSubfield a) M) := fun z h => ⟨⟨z, h⟩, rfl⟩
  have : IsGalois (ringAutFixedSubfield a) M := ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
  have : Algebra.IsAlgebraic (ringAutFixedSubfield a) (AlgebraicClosure M) := Algebra.IsAlgebraic.trans (ringAutFixedSubfield a) M _
  have : IsAlgClosure (ringAutFixedSubfield a) (AlgebraicClosure M) := ⟨inferInstance, inferInstance⟩
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ (ringAutFixedSubfield a) (AlgebraicClosure M)
  have := CurveSurfaceGroup.isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  obtain ⟨r, r1, r2, r3⟩ := exists_continuous_surjective_restriction (M0 := ringAutFixedSubfield a) (Ω := AlgebraicClosure M) a hi hO hF fun σ m => m.2 σ
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, h1, h2, h3', h4, h5, h6, h7, h8, h9, -⟩ :=
    exists_profinite_extension_galoisQuotient a hi (fun m σ => m.2 σ) r r1 r2 r3 I hI fun T γ γ' h hγ =>
      (hIK γ').2 (hK M M (r T) (a (r T)) T.toRingEquiv S S (hs _) (r3 T) (hS _) γ γ' h ((hIK γ).1 hγ))
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, π, ρ, Φ,
    h1, h2, ⟨rfl, Subtype.val_injective, fun V => ⟨fun h => ⟨⟨V, h⟩, rfl⟩, ?_⟩, h3,
      ⟨continuous_subtype_val, Subtype.val_injective, continuous_subtype_val.comp h1, ?_, ?_⟩,
      ⟨h3', h4, fun γ h => (h5 γ).2 (hA γ h)⟩, fun e => hs (π e), h6, h7, h8, h9⟩,
    fun γ => (h5 γ).trans (hIK γ)⟩
  · rintro ⟨c, rfl⟩
    exact c.2
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 h2, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    exact hΓ
  · rw [Subgroup.range_subtype, MonoidHom.ker_comp_of_injective _ _ Γ.subtype_injective]

theorem ex_of (hM : CurveGroupType.Mod_Cut p) {K : Ker p} (hK : kernelRuleIsFunctorial K)
    (hI : ∀ (M : Type) [Field M] [Algebra (Qb p) M] (S : Finset (Place (Qb p) M)), ∃ I : Subgroup (GaM M),
      IsClosed (I : Set (GaM M)) ∧ (∀ γ : GaM M, γ ∈ I ↔ K M S γ) ∧ ∀ γ : GaM M, InAll S γ → γ ∈ I) :
    ExK p K := by
  intro M _ _ _ _ _ S h3
  obtain ⟨I, i1, i2, i3⟩ := hI M S
  obtain ⟨Γ, a, hΓ, m1, m2⟩ := hM.1 M S.card fun c => (S.equivFin.symm c : S)
  obtain ⟨E, _, _, _, _, _, _, π, ρ, Φ, h1, -, h3, h4⟩ := ex_mod hK M S I i1 i2 i3 h3 Γ a hΓ (fun σ => (m1 σ).1)
    (fun σ W hW => ⟨W, hW, fun z => by simpa using (m1 σ).2 (S.equivFin ⟨W, hW⟩) z⟩) m2
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h1).isCompact
  exact ⟨π.ker, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, _, _, _,
    AlgEquiv.refl, h3, h4, fun _ _ => Iff.rfl⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.ExtensionExistence₂
