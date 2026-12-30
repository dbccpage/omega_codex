import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B C P E : Type} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E]
  {χ : B →* ℤ_[p]ˣ} (X : Mx χ g n P E) (i : C →* B)
def extensionFibreProduct : Subgroup (E × C) := (X.π.toMonoidHom.comp (.fst _ _)).eqLocus (i.comp (.snd _ _))
theorem profinite_extensionFibreProduct [Pf B] [Pf C] [Pf E] (h : Continuous i) : Pf (extensionFibreProduct X i) :=
  have : CompactSpace (extensionFibreProduct X i) := isCompact_iff_compactSpace.1 (isClosed_eq (X.π.continuous.comp continuous_fst) (h.comp continuous_snd)).isCompact
  {}
def extensionFibreProductFst : extensionFibreProduct X i →ₜ* E := ⟨(MonoidHom.fst _ _).comp (extensionFibreProduct X i).subtype, continuous_fst.comp continuous_subtype_val⟩
def pbM (χ' : C →* ℤ_[p]ˣ) (h : ∀ c, χ' c = χ (i c)) : Mx χ' g n P (extensionFibreProduct X i) where
  S := X.S
  j := ⟨(X.j.toMonoidHom.prod 1).codRestrict _ fun q => ((X.ex _).2 ⟨q, rfl⟩).trans (map_one i).symm, (X.j.continuous.prodMk continuous_const).subtype_mk _⟩
  π := ⟨(MonoidHom.snd _ _).comp (extensionFibreProduct X i).subtype, continuous_snd.comp continuous_subtype_val⟩
  inj _ _ o := X.inj (congrArg (extensionFibreProductFst X i) o)
  surj x := (X.surj (i x)).elim fun e o => ⟨⟨(e, x), o⟩, rfl⟩
  ex e := ⟨fun o => ((X.ex e.1.1).1 (e.2.trans ((congrArg i o).trans (map_one i)))).imp fun _ q => Subtype.ext (Prod.ext q o.symm), by rintro ⟨q, rfl⟩; rfl⟩
  mark e σ o := by
    have := X.mark e.1.1 σ fun q => congrArg (extensionFibreProductFst X i) (o q)
    rwa [show X.π e.1.1 = i e.1.2 from e.2, ← h] at this
end
theorem extensionBaseChange_holds : ExtensionBaseChange := by
  intro p _ r B B' P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ χ' ρ X U c e
  subst e
  have := profinite_extensionFibreProduct X ρ c
  let Y := pbM X ρ (χ.comp ρ) fun _ => rfl
  let m := extensionFibreProductFst X ρ
  have a : ∀ x, X.π (m x) = ρ (Y.π x) := fun x => x.2
  let N := pbM U.N m.toMonoidHom ((χ.comp ρ).comp (Y.π.toMonoidHom.comp (.id _))) fun x => congrArg χ (a x).symm
  let m' := extensionFibreProductFst U.N m.toMonoidHom
  let f : extensionFibreProduct U.N m.toMonoidHom →ₜ* extensionFibreProduct X ρ := ⟨((U.f.comp m').toMonoidHom.prod (Y.π.comp N.π).toMonoidHom).codRestrict _ fun x => (U.base x.1.1).trans ((congrArg X.π x.2).trans (a _)),
    ((U.f.comp m').continuous.prodMk (Y.π.comp N.π).continuous).subtype_mk _⟩
  refine ⟨_, _, _, _, this, _, _, profinite_extensionFibreProduct U.N m.toMonoidHom m.continuous, Y, ⟨N, f, U.φ, fun q => Subtype.ext (Prod.ext (U.fj q) rfl), fun _ => rfl, U.onto, U.ker, U.old, U.orientationCompat, fun x => ?_⟩,
    m.toMonoidHom, m'.toMonoidHom, rfl, rfl, rfl, Topology.IsEmbedding.subtypeVal, fun e b => ⟨fun o => ⟨⟨(e, b), o⟩, rfl, rfl⟩, ?_⟩, fun _ => rfl, fun _ => rfl, fun x => x.2⟩
  · obtain ⟨e, h1, h2, h3⟩ := U.pt (m x)
    rw [MonoidHom.id_apply, a] at h3
    exact ⟨⟨(e, x), h1⟩, rfl, Subtype.ext (Prod.ext h2 rfl), Subtype.ext (Prod.ext h3 (show x * 1 * x⁻¹ = 1 by simp))⟩
  · rintro ⟨x, rfl, rfl⟩
    exact a x
end ProPGrothendieck.AbsoluteGenusZero
