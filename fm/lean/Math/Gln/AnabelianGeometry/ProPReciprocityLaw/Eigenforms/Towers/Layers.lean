import Gln.AnabelianGeometry.ReciprocityLaw.Composition
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Genus
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.Quotients
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.Towers.SurfaceGroup
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Quotient

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
open Function AnabelianReciprocityLaw AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Schemes.Join Tower.Forms.Layers

variable {p g : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] {X : Extension K}

theorem exists_model {D : FieldCurve K} (hD : D.cusps = ∅) (θ : AlgebraicClosure K →ₐ[K] D.Ω) :
    ∃ (Y : Extension K) (q : Gal(D.Ω/D.F) →ₜ* Y.E), Y.cuspGroups = ∅ ∧ Surjective q ∧
      q.toMonoidHom.ker = D.kernel ∧ (∀ s, Y.proj (q s) = Join.restrict θ s) ∧ Nonempty (Y.Model K) := by
  have closed : IsClosed (D.kernel : Set Gal(D.Ω/D.F)) := isClosed_closure
  have := Tower.Profinite.totallyDisconnectedSpace_quotient D.kernel closed
  have ker : (Join.restrict θ).ker = D.geometric := Subgroup.ext fun _ => restrict_eq_one_iff θ
  have le := D.kernel_le_geometric.trans ker.ge
  exact ⟨{
      E := Gal(D.Ω/D.F) ⧸ D.kernel
      proj := QuotientGroup.lift _ _ le
      continuous := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (Join.continuous_restrict θ)
      surjective := QuotientGroup.lift_surjective_of_surjective _ _ (restrict_surjective θ) _
      cuspGroups := ∅ },
    Tower.Profinite.quotientMap D.kernel, rfl, QuotientGroup.mk_surjective, QuotientGroup.ker_mk' _, fun _ => rfl, ⟨{
      C := D
      θ := θ
      θ_algebraMap := θ.commutes
      f := QuotientGroup.mk' D.kernel
      continuous := QuotientGroup.continuous_mk
      proj_apply := restrict_apply θ
      ker := (congrArg (· ⊓ _) (QuotientGroup.ker_mk' _)).trans (inf_eq_left.2 D.kernel_le_geometric)
      map := ((QuotientGroup.ker_lift _ _ le).trans (congrArg _ ker)).symm
      cuspGroups := by simp [hD] }⟩⟩

omit [NumberField K] in
theorem eq_zero_of_hasType {n : ℕ} (h : X.HasType g n) (unmarked : X.cuspGroups = ∅) : n = 0 := by
  obtain ⟨_, _, c, -, hc⟩ := h
  exact Nat.eq_zero_of_not_pos fun hn => (hc.symm.trans unmarked).subset ⟨⟨0, hn⟩, 1, rfl⟩

theorem isProSurfaceGroup_toLaw (Φ : Tower.GaloisAction K p g) : IsProSurfaceGroup p g Φ.toLaw.Δ :=
  have := Φ.toLaw.compactSpace_Δ
  isProSurfaceGroup_iff.2 Φ.nonempty_equiv

theorem exists_toLaw_eq (hΔ : IsProSurfaceGroup p g X.Δ) (unmarked : X.cuspGroups = ∅) :
    ∃ Φ : Tower.GaloisAction K p g, Φ.toLaw = X := by
  refine ⟨⟨.of X.E, ⟨X.proj, X.continuous⟩, X.surjective, (isProSurfaceGroup_iff (P := X.Δ)).1 hΔ⟩, ?_⟩
  obtain ⟨E, proj, continuous, surjective, cusps⟩ := X
  obtain rfl : cusps = ∅ := unmarked
  rfl

theorem exists_surjection_of_isCurve (riemann : TypeOfModel) (hg : 2 ≤ g) (hΔ : IsProSurfaceGroup p g X.Δ)
    (h : IsCurve p X) : ∃ Y : Extension K, Y.HasType g 0 ∧ Y.IsCurve ∧
      ∃ u : Y.E →ₜ* X.E, Surjective u ∧ ∀ y, X.proj (u y) = Y.proj y := by
  obtain ⟨M⟩ := Descent.nonempty_proModel h
  have θ : AlgebraicClosure K →ₐ[K] M.C.Ω := IsAlgClosed.lift
  obtain ⟨f, hf⟩ := exists_isProQuotient_of_proModel M θ
  obtain ⟨Y, q, unmarked, hq, ker, above, ⟨N⟩⟩ := exists_model M.cusps θ
  obtain ⟨u, hu⟩ : ∃ u : Y.E →ₜ* X.E, ∀ s, u (q s) = f s :=
    ⟨_, Tower.Profinite.descend_apply q hq f (ker.trans_le hf.kernel_le_ker)⟩
  have onto : Surjective u := hf.surjective.forall.2 fun s => ⟨_, hu s⟩
  have proj : ∀ y, X.proj (u y) = Y.proj y := hq.forall.2 fun s => by rw [hu, hf.proj_apply, above]
  refine ⟨Y, ?_, (curveIffCurveOver K Y).2 ((curveOverIffModel K K Y).2 ⟨N⟩), u, onto, proj⟩
  obtain ⟨d, hd, hdu⟩ := exists_kernel_surjection u onto proj
  obtain ⟨x, y, ne⟩ := hd.exists₂.1 (exists_mul_ne_mul hg hΔ)
  obtain ⟨g', n, -, type⟩ := riemann K K Y N ⟨x, y, fun e => ne (by rw [← map_mul, e, map_mul])⟩
  obtain rfl := eq_zero_of_hasType type unmarked
  obtain ⟨Φ, r, -, hr, residual⟩ := exists_quotient p type
  have maximal : ∀ y, u y = 1 → r y = 1 := hq.forall.2 fun s hs =>
    hf.apply_eq_one (X' := Φ.toLaw) (isProSurfaceGroup_toLaw Φ).1 (r.comp q) (fun t => (hr _).trans (above t))
      (fun t ht => (congrArg r (ker.ge ht)).trans (map_one r)) ((hu s).symm.trans hs)
  have := Tower.IsProP.of_isPGroup_quotient hΔ.1
  obtain ⟨e⟩ := nonempty_equiv_of_ker (p := p) type d hd fun x hx =>
    residual.le (maximal x ((hdu x).symm.trans (congrArg Subtype.val hx)))
  rwa [Descent.Genus.genus_unique hΔ (isProSurfaceGroup_iff.2 ⟨e.symm⟩)]

theorem hasWeilLayers_of_isCurve (riemann : TypeOfModel) (law : ReciprocityLaw) (hg : 2 ≤ g)
    (hΔ : IsProSurfaceGroup p g X.Δ) (unmarked : X.cuspGroups = ∅) (h : IsCurve p X) : HasWeilLayers p X := by
  obtain ⟨Y, type, curve, quotient⟩ := exists_surjection_of_isCurve riemann hg hΔ h
  obtain ⟨Φ, rfl⟩ := exists_toLaw_eq hΔ unmarked
  have r := law K Y ⟨⟨g, 0, by omega, type⟩, fun _ x hx => (notMem_cuspidal (cuspGroups_eq_empty type) x hx).elim⟩
  have weil : Y.HasWeilLayers := (r.equivalent _ (by simp) _ (by simp)).1 curve
  exact layer_of_quotient (Φ := Φ) type quotient (fun _ _ _ _ ρ => HasWeilNumbers ρ) (weil p)

omit [NumberField K] in
variable (p X) in
theorem hasWeilLayers_iff_hasAutomorphicLayers (G : GaloisSteps) : HasWeilLayers p X ↔ HasAutomorphicLayers p X :=
  forall₂_congr fun _ V => ⟨fun h => ⟨(G.complex p).some, G.formsOfAbelian _ _ _ V.ρ _ (G.isAbelian (.inl h))⟩,
    fun h => (G.abelianIffWeil _ _ _ (Galois.extend V.ρ)).1.1 (G.isAbelian (.inr h))⟩

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Towers
