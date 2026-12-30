import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.LocalisationAtPlaces

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
theorem wt_X1 : OrbifoldLayerLemma → OrbifoldExtensionLemma1 → OrbifoldSectionLemma → LocalCurveGivesCusp → CuspGraphLemma → CuspMatchingConclusion → X1 := by
  intro ly sv xr xl xg xd p _ n B D E W _ _ _ _ _ _ _ _ _ _ χ j π m a L f O i p2 hy oo tf no mi ho
  by_cases a0 : a i = 0
  · rw [← a0, Function.update_eq_self]
    exact ⟨D, E, _, _, ‹_›, _, _, ‹_›, j, .id E, m, f, hy, fun _ _ => rfl, fun _ _ => rfl⟩
  have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen oo).isCompact
  have : Pf O := {}
  obtain ⟨B₁, _, _, _, u, g, k, M, hn, mj, ar, dm, h1, h2, h3, h4⟩ := ly p n B D E W χ j π m a L f O hy i.pos oo tf no
  obtain ⟨r, sn⟩ := xr p n B D E W χ j π m a L f O i B₁ u g k M hy tf mi a0 ho mj
  obtain ⟨P, E₂, _, _, _, _, _, _, ⟨U⟩⟩ := movingCusp_exists_holds p g k B₁ O E W u M _ hn ar fun w =>
    let ⟨P, E', a, b, c, d, e, f, A, _⟩ := functionFieldExtensionLemma3_holds p g k B₁ O E u M _ hn ar.1 (ar.2.1 w) (dm w); ⟨P, E', a, b, c, d, e, f, ⟨A⟩⟩
  obtain ⟨E₁, _, _, _, A, ev⟩ : ∃ (E₁ : Type) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : Pf E₁) (A : AddedCusp M r P E₁), IsAddedCuspEquivariantIso A U r ⊤ (.refl P) := pairing_PK_holds p g k B₁ O E E P E₂ u M _ U B₁ r sn.1
  have b : ∀ e, M.π (A.f e) = A.N.π e := fun e => (A.base e).trans (sn.2.1 _)
  have lo : ∀ w, ∃ f₁ : (L w).E →ₜ* E₁, (∀ e, A.f (f₁ e) = f w e) ∧ IsCuspPowerQuotientWithCusps (L w) (Function.update a i 0) f₁ (CuspGroupElements A.N) ∧ ∀ x, A.f x = 1 → x ∈ Set.range f₁ := fun w => by
    obtain ⟨B', P', E', _, _, _, _, _, _, _, _, _, ι, A', ψ, c, ii, d, s, e, c1, c2, c3⟩ := xl p n B D E W χ j π m a L f O i B₁ u g k M r w hy oo tf mi a0 ho hn mj (h1 w) h3 h4 sn
    obtain ⟨_, ⟨y, rfl⟩, o⟩ := ar.2.1 w
    obtain ⟨α, hα⟩ := sv p g k B₁ O E B' P' E' P E₂ u M _ A' U hn ar.1 (sn.1.comp c) (fun x h => ii (((sn.2.1 _).symm.trans h).trans (map_one ι).symm))
      ⟨A'.N.π (ψ y), by rwa [← A'.base, e]⟩ d
    obtain ⟨κ, k1, k2, k3, k4⟩ := xg p g k B₁ O E P E₁ E₂ B' P' E' u M U r A ι A' α hn sn.2.1 ii ev hα
    refine ⟨κ.comp ψ, fun x => (k2 _).trans (e x), ⟨fun x => (map_eq_one_iff κ k1).trans (c1 x), ?_, fun b h => ?_⟩, fun x h => ?_⟩
    · rw [← k4]
      rintro _ ⟨x, h, rfl⟩
      obtain ⟨b, q, t, h', rfl⟩ := c2 x h
      exact ⟨b, q, t, h', rfl⟩
    · obtain ⟨t, h, h'⟩ := c3 b h
      exact ⟨t, h, k4.le ⟨_, h', rfl⟩⟩
    · obtain ⟨q, rfl⟩ := (A.N.ex x).1 (by rw [← b, h, map_one])
      obtain ⟨q, rfl⟩ := α.surjective q
      obtain ⟨x, h⟩ := s (A'.N.j q)
      exact ⟨x, (congrArg κ h).trans (k3 q)⟩
  choose f₁ f1 f2 using lo
  refine xd p n B D E W χ j π m a L f i E₁ A.f f₁ (CuspGroupElements A.N) (A.N.j.comp (A.N.S.c (.last k))) p2 hy mi (fun e => ?_) f1 f2 ?_ ⟨.last k, 1, ofAdd 1, by simp⟩ (fun h => ?_)
    ((A.fj _).trans ((congrArg M.j (phi_last_cusp_generator_eq_one A 1)).trans (map_one _))) fun e => ?_
  · obtain ⟨x, h⟩ := A.N.surj (M.π e)
    obtain ⟨q, h⟩ := (M.ex (e * (A.f x)⁻¹)).1 (by simp [b, h])
    obtain ⟨q, rfl⟩ := A.onto q
    exact ⟨A.N.j q * x, by simp [A.fj, h]⟩
  · rintro e _ ⟨c, q, t, rfl⟩
    obtain ⟨c', h⟩ := (A.N.mark e _ (j_kernelConj A.N e)).1 c
    obtain ⟨s, h⟩ := isConj_iff.1 h
    have := congrArg A.N.j (map_ofAdd_eq_ofAdd_mul_of_map_one (KernelConj A.N (A.N.j s⁻¹ * e)).toMonoidHom (continuous_kernelConj_apply A.N continuous_const continuous_id) (A.N.S.c c) (A.N.S.c c') _
      (show KernelConj A.N (A.N.j s⁻¹ * e) _ = _ by rw [map_mul, kernelConj_j_eq_conj, MulAut.mul_apply, ← h, map_inv]; exact (MulAut.conj s).symm_apply_apply _) t.toAdd)
    generalize ofAdd (_ * t.toAdd) = t' at this
    replace this := (j_kernelConj _ _ _).symm.trans this
    refine ⟨c', KernelConj A.N e q * s, t', ?_⟩
    simp only [map_mul A.N.j, map_inv A.N.j, ← this, j_kernelConj, ofAdd_toAdd]
    group
  · have := ((unitriangular_CU_holds p g _ P A.N.S (by omega)).2.2 _).1 ((A.N.inj (h.trans (map_one _).symm)).trans (map_one _).symm)
    simp at this
  · obtain ⟨x, x1, -, x3⟩ := A.pt (A.N.π e)
    obtain ⟨q, h⟩ := (A.N.ex (e * x⁻¹)).1 (by simp [x1])
    refine ⟨A.N.j q, _, by rw [A.fj, mj]; exact (hy.1.2.2.1 _).2 ⟨_, rfl⟩, A.base e ▸ h2 (A.f e), ?_⟩
    show _ * A.N.j (A.N.S.c _ _) * _ = _ * A.N.j (A.N.S.c _ _) * _
    rw [← x3, h]; group
end ProPGrothendieck.OrbifoldSurfaceGroup
