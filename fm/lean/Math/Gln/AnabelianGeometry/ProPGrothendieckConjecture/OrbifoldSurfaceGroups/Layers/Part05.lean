import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackAlongSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles

theorem orbifoldExtensionLemma1_holds : OrbifoldExtensionLemma1 := by
  intro p _ g n B F E B' P E' P' E'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M r A U hn hχ hr _ hx hD
  let ρ : B' →* B := M.π.toMonoidHom.comp r
  have hρ : Continuous ρ := M.π.continuous.comp hr
  let D : Subgroup (E × B') := (M.π.toMonoidHom.comp (.fst _ _)).eqLocus (ρ.comp (.snd _ _))
  have Dc : IsClosed (D : Set (E × B')) := isClosed_eq (M.π.continuous.comp continuous_fst) (hρ.comp continuous_snd)
  have : CompactSpace D := isCompact_iff_compactSpace.1 Dc.isCompact
  have : Pf D := {}
  have eD : ∀ e : D, M.π e.1.1 = ρ e.1.2 := fun e => e.2
  let j : F →ₜ* D := ⟨(M.j.toMonoidHom.prod 1).codRestrict D fun q => (Mx_proj_comp_j M q).trans (map_one ρ).symm,
    (M.j.continuous.prodMk continuous_const).subtype_mk _⟩
  let π : D →ₜ* B' := ⟨(MonoidHom.snd _ _).comp D.subtype, continuous_snd.comp continuous_subtype_val⟩
  let f : D →ₜ* E := ⟨(MonoidHom.fst _ _).comp D.subtype, continuous_fst.comp continuous_subtype_val⟩
  let r₁ : B' →* D := (r.prod (MonoidHom.id _)).codRestrict D fun _ => rfl
  let M₁ : Mx (χ.comp ρ) g n F D := ⟨M.S, j, π, fun a b h => M.inj (congrArg f h), fun x => ⟨r₁ x, rfl⟩,
    fun e => ⟨fun h => by
      obtain ⟨q, hq⟩ := (M.ex e.1.1).1 ((eD e).trans ((congrArg ρ h).trans (map_one ρ)))
      exact ⟨q, Subtype.ext (Prod.ext hq h.symm)⟩, by rintro ⟨q, rfl⟩; rfl⟩,
    fun e σ h => by
      have := M.mark e.1.1 σ fun q => congrArg f (h q)
      rwa [eD] at this⟩
  let A₁ : AddedCusp M₁ r₁ P E' := ⟨⟨A.N.S, A.N.j, A.N.π, A.N.inj, A.N.surj, A.N.ex, A.N.mark⟩,
    ⟨(A.f.toMonoidHom.prod A.N.π.toMonoidHom).codRestrict D A.base, (A.f.continuous.prodMk A.N.π.continuous).subtype_mk _⟩,
    A.φ, fun q => Subtype.ext (Prod.ext (A.fj q) (Mx_proj_comp_j A.N q)), fun _ => rfl, A.onto, A.ker, A.old, A.orientationCompat, fun x => by
      obtain ⟨e, h1, h2, h3⟩ := A.pt x
      exact ⟨e, h1, Subtype.ext (Prod.ext h2 h1), h3⟩⟩
  let G : Subgroup (E'' × B') := ((M.π.toMonoidHom.comp U.N.π.toMonoidHom).comp (.fst _ _)).eqLocus (ρ.comp (.snd _ _))
  have Gc : IsClosed (G : Set (E'' × B')) :=
    isClosed_eq ((M.π.continuous.comp U.N.π.continuous).comp continuous_fst) (hρ.comp continuous_snd)
  have : CompactSpace G := isCompact_iff_compactSpace.1 Gc.isCompact
  have : Pf G := {}
  have eG : ∀ e : G, M.π (U.N.π e.1.1) = ρ e.1.2 := fun e => e.2
  let j' : P' →ₜ* G := ⟨(U.N.j.toMonoidHom.prod 1).codRestrict G fun q =>
      ((congrArg M.π (Mx_proj_comp_j U.N q)).trans (map_one _)).trans (map_one ρ).symm,
    (U.N.j.continuous.prodMk continuous_const).subtype_mk _⟩
  let k : G →ₜ* E'' := ⟨(MonoidHom.fst _ _).comp G.subtype, continuous_fst.comp continuous_subtype_val⟩
  let s : G →ₜ* B' := ⟨(MonoidHom.snd _ _).comp G.subtype, continuous_snd.comp continuous_subtype_val⟩
  let π' : G →ₜ* D := ⟨((U.N.π.comp k).toMonoidHom.prod s.toMonoidHom).codRestrict D eG,
    ((U.N.π.comp k).continuous.prodMk s.continuous).subtype_mk _⟩
  let f' : G →ₜ* D := ⟨((U.f.comp k).toMonoidHom.prod s.toMonoidHom).codRestrict D fun e => (U.base _).trans (eG e),
    ((U.f.comp k).continuous.prodMk s.continuous).subtype_mk _⟩
  let U₁ : AddedCusp M₁ (MonoidHom.id D) P' G := ⟨⟨U.N.S, j', π', fun a b h => U.N.inj (congrArg k h), fun x => by
      obtain ⟨e, h⟩ := U.N.surj x.1.1
      exact ⟨⟨(e, x.1.2), (congrArg M.π h).trans (eD x)⟩, Subtype.ext (Prod.ext h rfl)⟩,
    fun e => ⟨fun h => by
      obtain ⟨q, hq⟩ := (U.N.ex e.1.1).1 (congrArg f h)
      exact ⟨q, Subtype.ext (Prod.ext hq (congrArg π h).symm)⟩, by
      rintro ⟨q, rfl⟩; exact Subtype.ext (Prod.ext (Mx_proj_comp_j U.N q) rfl)⟩,
    fun e σ h => by
      have := U.N.mark e.1.1 σ fun q => congrArg k (h q)
      change U.N.S.HasCuspExponent σ (χ (M.π (U.N.π e.1.1))) at this
      rwa [eG] at this⟩,
    f', U.φ, fun q => Subtype.ext (Prod.ext (U.fj q) rfl), fun _ => rfl, U.onto, U.ker, U.old, U.orientationCompat, fun x => by
      obtain ⟨e, h1, h2, h3⟩ := U.pt x.1.1
      refine ⟨⟨(e, x.1.2), (congrArg M.π h1).trans (eD x)⟩, Subtype.ext (Prod.ext h1 rfl), Subtype.ext (Prod.ext h2 rfl),
        Subtype.ext (Prod.ext ?_ (show x.1.2 * 1 * x.1.2⁻¹ = 1 by simp))⟩
      change _ = U.N.j (U.N.S.c _ (ofAdd (χ (M.π x.1.1) : ℤ_[p]))) at h3
      rw [eD] at h3
      exact h3⟩
  obtain ⟨x, hx⟩ := hx
  obtain ⟨α, h1, h2, h3, h4⟩ := cuspidalInertia_SG_holds p g n B' F D (χ.comp ρ) M₁ P E' r₁ A₁ P' G U₁ ⊤ hn (hχ.comp hρ) (fun _ => rfl)
    ⟨x, trivial, hx⟩ hD
  refine ⟨α, h1, h2, h3, fun e he => ?_⟩
  obtain ⟨e', a, b, c⟩ := h4 e he
  exact ⟨e'.1.1, congrArg f a, congrArg f b, fun q t h => congrArg k (c q t h)⟩
end ProPGrothendieck.OrbifoldSurfaceGroup
