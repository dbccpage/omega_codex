import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart14.Part01

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
section
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.IR (ContinuousTwistedCocycles)
open AbsoluteGrothendieck.L0 (Qb)
open scoped MvPowerSeries.WithPiTopology Classical
open ProPGrothendieck.MotivicMarkedExtensions.G
def MotivesForAllPartsOverLargerConstants : Prop := A0 fun p _ _ _ _ Ω P E _ _ _ _ _ _ _ _ X => LocalExtensionCondition X → ∀ (ι : Ω →+* Qb p) (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H), IsLocallyConstant ψ →
  (∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, G.ActionSendsTo X e x y ∧ ψ y = ψ x) → (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspGroups₄ X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) →
  (∀ (e : Γ) (l : H) (x y : ψ.ker), G.ActionSendsTo X e x.1 y.1 → (η e l).1 y = l.1 x) → H ≠ ⊥ → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (Qb p) Ω') (_ : IsAlgClosed Ω') (r : ℕ) (C : Fin r → IntermediateField (Qb p) Ω') (ε : _) (d : ℕ) (T : Fin d → H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p C),
    (Injective fun v : Fin d → H => ∑ i, T i (v i)) ∧ ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (Qb p)), Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) →
      (∀ γ y, ι (X.π (f γ) y) = π' γ (ι y)) → AbsoluteGenusZero.IsCurveMotiveRealization C (fun γ => π' γ) (η.comp f) (Subfield.closure (Set.range ψ)) ε (Set.range T)
end
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.Z
noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module
theorem mb_holds₂ : CurveAtEachPlace.Z.MotivesForAllPartsOverLargerConstants := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ _ lx ι O ψ Γ H η lc hΓ hH hη h0
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  obtain ⟨L, _, _, _, m, C, ε, d, T, inj, mo⟩ := cyclic_layer_parts_of_jointly_injective_maps X.j.continuous X.inj (Subgroup.ext fun e => X.ex e) (fun e y m => lm_cusp X e y m) lx O ψ Γ H η lc hΓ hH hη h0
  obtain ⟨F, _, _, _, J, jc, jv, ex⟩ := exists_constant_extension_trdeg_one (K := L) ι
  obtain ⟨D, hD⟩ : ∃ D : Fin m → IntermediateField (PadicAlgCl p) F, ∀ i, D i = IntermediateField.adjoin _ (J '' C i) := ⟨_, fun _ => rfl⟩
  have cv : ∀ i, Cv (C i) ∅ := by
    obtain ⟨_, _, _, h, -⟩ := mo
    exact fun i => (h i).1
  have dv : ∀ i, Cv (D i) ∅ := fun i => by rw [hD]; exact jv _ (cv i)
  choose r rc rs re rb using fun i => homsConstantFieldExtension_of completeCurveMapsFreeValues_holds p Ω L F ι J (C i) (D i) jc (cv i) (dv i) (hD i)
  choose Φ hΦ using fun i => exists_linearEquiv_span_of_bijOn (r i) (rs i) (rb i)
  refine ⟨F, _, _, ‹_›, m, D, _, d, _, ?_, fun Γ' _ _ _ f π' fc po pe => Set.range_comp _ T ▸
    mo_conj_image_constantExtension ι J r (LinearEquiv.piCongrRight Φ) hD dv rc rs re (fun l i x => hΦ i (l i) x) ex (.refl _ _) mo f π' (η.comp f) fc po pe fun _ _ => rfl⟩
  refine fun v w o => inj ((LinearEquiv.piCongrRight Φ).injective ?_)
  beta_reduce
  rw [map_sum, map_sum]
  exact o
end ProPGrothendieck.MotivicMarkedExtensions.G
