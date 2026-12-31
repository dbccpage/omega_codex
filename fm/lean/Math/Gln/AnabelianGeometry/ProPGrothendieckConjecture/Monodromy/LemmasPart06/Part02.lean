import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart06.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.P
open Filter Topology Module Matrix Function Multiplicative ProPGrothendieck.CharacterVariety ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.M
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries mem_Zc_iff_continuous_cocycle)
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology
theorem forall_openSubgroup_of_translate_character {p : ℕ} [Fact p.Prime] {Q G : Type} [Group Q] [TopologicalSpace Q] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {α : G →* MulAut Q} (ca : ∀ e, Continuous (α e)) {ψ ψ' : Q →* ℂ_[p]} {e} (r : ∀ y, ψ' y = ψ (α e y))
    (h : ∀ O : OpenSubgroup G, IsSimpleUnder α O ψ') (O : OpenSubgroup G) : IsSimpleUnder α O ψ := fun F b z s => by
  let f : (Q → ℂ_[p]) ≃ₗ[ℂ_[p]] _ := .funCongrLeft _ _ (α e).toEquiv
  have b' : (TwistedCoboundaries ψ).map f.toLinearMap = TwistedCoboundaries ψ' := by rw [TwistedCoboundaries, Submodule.map_span, Set.image_singleton, TwistedCoboundaries, funext r]; rfl
  have z' : (ContinuousTwistedCocycles ψ).map f.toLinearMap = ContinuousTwistedCocycles ψ' := Submodule.ext fun c => ⟨by rintro ⟨c, m, rfl⟩; exact mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (ca e), by simp [f, (mem_Zc_iff_continuous_cocycle.1 m).2, r]⟩,
    fun m => ⟨c ∘ α e⁻¹, mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (ca _), by simp [(mem_Zc_iff_continuous_cocycle.1 m).2, r]⟩, funext (by simp [f])⟩⟩
  have := h (O.comap (MulAut.conj e).toMonoidHom (IsTopologicalGroup.continuous_conj e)) (F.map f.toLinearMap) (b' ▸ Submodule.map_mono b) (z' ▸ Submodule.map_mono z) (by
    rintro a m t _ ⟨c, o, rfl⟩
    exact ⟨_, s _ m (funext fun y => by simpa [r] using congrFun t (α e⁻¹ y)) c o, funext (by simp [f])⟩)
  rwa [← b', ← z', (Submodule.map_injective_of_injective f.injective).eq_iff, (Submodule.map_injective_of_injective f.injective).eq_iff] at this
theorem nonsimplePoints_of (fc : D.FlatsOfSet) (fs : D.StableSetFlatsStable) (fk : D.ConeFrameCocycles) (fu : M.LayerFrames) : NonsimplePoints := by
  intro p _ Y E _ _ _ α ca cj kw G U h τ h2 dc
  classical
  obtain ⟨W, X, φ, rfl, -, -, -, k, si⟩ := (fu p Y E α ca cj kw).2 G U h τ dc h2
  obtain ⟨c0, -, -, q, ad, -⟩ := X.ok
  obtain ⟨D, dr⟩ := (jet_statement_holds p X.h).1
  have t : ∀ y, (X.τ y).toAdd = (τ (φ y)).toAdd := fun y => (k y).1
  obtain ⟨T, t1, -, t2⟩ := fc p X.h {ev | ¬ ∀ O : OpenSubgroup G.toSubgroup, IsSimpleUnder X.α O (ev.toMonoidHom.comp X.χ)}
  choose! n hn using fun w m => (t2 w m).1.2.1
  choose! a ha using fun (w : FlatType₂ p X.h) (o : ∃ y, (τ y).toAdd ∈ w.1 ∧ w.2 (th p (τ y).toAdd) ≠ 1) => o
  refine ⟨T.image a, T.sup n, (T.filter fun w => ∀ y, (τ y).toAdd ∈ w.1 → w.2 (th p (τ y).toAdd) = 1).image (·.1), Finset.forall_mem_image.2 fun w m => ?_, fun ψ c l g o => by_contra fun s => ?_⟩
  · obtain ⟨m, o⟩ := Finset.mem_filter.1 m
    obtain ⟨O, f⟩ := fs p _ _ W _ _ D ad dr {ev | ¬ ∀ O : OpenSubgroup G.toSubgroup, IsSimpleUnder X.α O (ev.toMonoidHom.comp X.χ)} w (fun e ev => mt (forall_openSubgroup_of_translate_character (fun e => c0.comp (.prodMk_right e)) (e := e) fun y => by simp [(q _).1, (q _).2, ((ad _).2.2 e).2])) (t2 w m).1 (t2 w m).2
    refine ⟨(t2 w m).1.1, mem_of_superset (G.isOpen.isOpenMap_subtype_val.image_mem_nhds O.mem_nhds_one) ?_, fun ⟨S, s, r⟩ => ?_⟩
    · rintro _ ⟨e, m, rfl⟩ y z u v
      obtain ⟨y, rfl⟩ := φ.surjective y
      rw [show z = φ (X.α e y) from Subtype.ext (u.trans ((k y).2 e).symm), ← t, (q y).2]
      exact (f e m).2 _ (t y ▸ v)
    obtain ⟨ev, z, ⟨⟨j, l⟩, b⟩, u⟩ := (t2 w m).1.2.2 (S.image fun y => (τ y).toAdd) (Finset.forall_mem_image.2 s)
    let ψ := (ev.toMonoidHom.comp X.χ).comp φ.symm.toMulEquiv.toMonoidHom
    have e : ∀ y, ψ y = ev (th p (τ y).toAdd) := φ.surjective.forall.2 fun y => (congrArg (ev <| X.χ ·) (φ.symm_apply_apply y)).trans (by rw [(q _).1, t])
    refine z ((MonoidHom.ext fun y => (e _).trans (congrArg ev ((q y).1.trans (congrArg _ (t y))).symm) : ψ.comp φ.toMulEquiv.toMonoidHom = ev.toMonoidHom.comp X.χ) ▸ (si ψ).1 (r ψ ?_ (fun y m => (e y).trans ((b _ m).trans (o y m))) fun y m => e y ▸ u _ (Finset.mem_image_of_mem _ m)))
    have : Finite {x : ℂ_[p] // x ^ p ^ j = 1} := (Set.Finite.subset (Polynomial.nthRootsFinset (p ^ j) (1 : ℂ_[p])).finite_toSet fun x (m : x ^ p ^ j = 1) => (Polynomial.mem_nthRootsFinset (pow_pos (NeZero.pos p) j) _).2 m).to_subtype
    exact show IsLocallyConstant ψ from funext e ▸ ((IsLocallyConstant.iff_continuous _).2 ((l.1.comp (continuous_th.comp (continuous_toAdd.comp dc.1))).subtype_mk (p := (· ^ p ^ j = 1)) fun y => l.2 _)).comp Subtype.val
  obtain ⟨ev, v, e⟩ := ((fk p _ W X).2.1 (ψ.comp φ.toMulEquiv.toMonoidHom)).1 (exists_level_of_finite_order_character X (c.comp_continuous φ.continuous) fun y m => l (toAdd.injective ((t y).symm.trans (congrArg _ m))))
  obtain ⟨w, m, b⟩ := t1 ev (e ▸ mt (si ψ).2 s :) v
  replace e : ∀ y, (τ y).toAdd ∈ w.1 → ψ y = w.2 (th p (τ y).toAdd) := φ.surjective.forall.2 fun y u => (DFunLike.congr_fun e y).trans ((congrArg ev ((q y).1.trans (t y ▸ rfl))).trans (b.2 _ u))
  obtain ⟨u, f⟩ := ha w (by_contra fun r => let ⟨y, u, f⟩ := o _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨m, by simpa using r⟩)); r ⟨y, u, e y u ▸ f⟩)
  obtain ⟨i, d⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) m)
  exact f (e _ u ▸ g.2 _ (Finset.mem_image_of_mem _ m) (by rw [e _ u, d, pow_add, pow_mul, (hn w m).2, one_pow]))
end ProPGrothendieck.MonodromyTensorLemmas.P
