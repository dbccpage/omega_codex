import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.PeriodMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.ProPSurfaceGroup

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.J
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Classical
open scoped Pointwise Matrix IntermediateField
section
variable {p : ℕ} [Fact p.Prime]
theorem charZero_omega (X : ClosedCurveField p) : CharZero X.Ω := charZero_of_injective_algebraMap (algebraMap ℚ_[p] X.Ω).injective
open Cardinal in
theorem nonempty_ringHom_padicAlgCl₂ (X : ClosedCurveField p) : Nonempty (X.Ω →+* PadicAlgCl p) := by
  have := charZero_omega X
  have h1 : ℵ₀ < #(Qb p) := aleph0_lt_continuum.trans_le
    ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective))
  have h2 : #(Qb p) ≤ #X.Ω := mk_le_of_injective (algebraMap (Qb p) X.Ω).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (Qb p) X.Ω
  have h3 := IsAlgClosed.cardinal_le_max_transcendence_basis' _ hs
  rw [hs.cardinalMk_eq_trdeg, X.dim] at h3
  have h4 : #X.Ω ≤ #(Qb p) := h3.trans (max_le (max_le le_rfl (one_le_aleph0.trans h1.le)) h1.le)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := X.Ω) (L := Qb p) (h1.trans_le h2) (Cardinal.eq.1 (le_antisymm h4 h2))
  exact ⟨e⟩
theorem continuous_surface_action {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  rw [this]
  have := Z.con.1
  fun_prop
theorem exists_mulAut_induced_of_surjective {Q G : Type} [Group Q] [Group G] (r : Q →* G) (hs : Function.Surjective r) (κ : MulAut Q) (h : ∀ q, r (κ q) = 1 ↔ r q = 1) :
    ∃ κ' : MulAut G, ∀ q, r (κ q) = κ' (r q) := by
  let f : G →* G := r.liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs) ⟨r.comp κ.toMonoidHom, fun q hq => (h q).2 hq⟩
  have hf : ∀ q, f (r q) = r (κ q) := fun q => r.liftOfRightInverse_comp_apply _ _ _ q
  refine ⟨MulEquiv.ofBijective f ⟨(injective_iff_map_eq_one f).2 fun a ha => ?_, fun a => ?_⟩, fun q => (hf q).symm⟩
  · obtain ⟨q, rfl⟩ := hs a
    rw [hf] at ha
    exact (h q).1 ha
  · obtain ⟨q, rfl⟩ := hs a
    exact ⟨r (κ.symm q), by rw [hf, MulEquiv.apply_symm_apply]⟩
theorem exists_mem_transcendental {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} (W : UnramifiedBaseExtension Z) : ∃ t ∈ W.S, Transcendental (Qb p) t := by
  by_contra hn
  push Not at hn
  refine W.fin.2.2 (eq_bot_iff.2 (IntermediateField.adjoin_le_iff.2 fun t ht => ?_))
  have h : IsIntegral (Qb p) t := (not_not.1 (hn t ht)).isIntegral
  exact IntermediateField.mem_bot.2 (minpoly.mem_range_of_degree_eq_one _ _ (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h)))
theorem adjoin_eq_adjoin_of_affine_or_inverse {X : ClosedCurveField p} {t u : X.Ω} (ht : Transcendental (Qb p) t) {a b : Qb p} (h : t = X.c a + X.c b * u ∨ t = X.c a + X.c b / u) : (Qb p)⟮t⟯ = (Qb p)⟮u⟯ := by
  have hc : ∀ (L : IntermediateField (Qb p) X.Ω) z, X.c z ∈ L := fun L z => L.algebraMap_mem z
  have ha : t - X.c a ≠ 0 := fun e => ht (sub_eq_zero.1 e ▸ isAlgebraic_algebraMap a)
  have m := IntermediateField.mem_adjoin_simple_self (Qb p) t
  have n := IntermediateField.mem_adjoin_simple_self (Qb p) u
  refine le_antisymm (IntermediateField.adjoin_simple_le_iff.2 ?_) (IntermediateField.adjoin_simple_le_iff.2 ?_)
  · rcases h with h | h
    · exact h ▸ add_mem (hc _ a) (mul_mem (hc _ b) n)
    · exact h ▸ add_mem (hc _ a) (div_mem (hc _ b) n)
  · rcases h with h | h
    · have e : t - X.c a = X.c b * u := by rw [h]; ring
      have hb : X.c b ≠ 0 := left_ne_zero_of_mul (e ▸ ha)
      have : u = (t - X.c a) / X.c b := by rw [e]; field_simp
      exact this ▸ div_mem (sub_mem m (hc _ a)) (hc _ b)
    · have e : t - X.c a = X.c b / u := by rw [h]; ring
      have hb := div_ne_zero_iff.1 (e ▸ ha)
      have : u = X.c b / (t - X.c a) := by rw [e]; have := hb.1; have := hb.2; field_simp
      exact this ▸ div_mem (hc _ b) (sub_mem m (hc _ a))
end
theorem weight_criterion_step_of_layer_chow_data : SenTheoryCharts.PlaceValuesAndConjugacy → SenTheoryCharts.ChartCoverExists → SurfaceActionWeightCriterion.BaseCoordinateStatement → SurfaceActionWeightCriterion.FibreAtEachPlace → LayerChowDataExists → ChartsAsValueSets → ChartFormLimit → FormEquivariance → FrattiniTowerStatements → SurfaceActionWeightCriterion.SurfaceActionCore := by
  intro ev cv pf br chx cvr pj eq tw p _ Y Z W K _ _ _ _ _ F D π hF hπ sπ eπ _ _ _ hw nf
  have : Algebra.IsAlgebraic ℚ SeriesGrowthTranscendence.Ab := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra SeriesGrowthTranscendence.Ab ℂ_[p] := (IsAlgClosed.lift : SeriesGrowthTranscendence.Ab →ₐ[ℚ] ℂ_[p]).toRingHom.toAlgebra
  have := charZero_omega W.X
  have sg : IsOddProPSurfaceGroup p (tp Y.a) (tp Y.b) := ⟨Y.odd, fun N hN _ => Y.pro ⟨N, hN⟩, surfaceSystem_top_of_isProPSurfaceGroup Y.sf⟩
  obtain ⟨lev, smt, fix, en⟩ := tw p Y
  obtain ⟨G, _, _, r, h, x, fs, dec⟩ := lev sg
  obtain ⟨t, tS, ht⟩ := exists_mem_transcendental W
  obtain ⟨B0, B0f, hB⟩ := pf p Y Z W t (IntermediateField.subset_adjoin _ _ tS) ht
  obtain ⟨B, rfl⟩ := B0f.exists_finset_coe
  obtain ⟨n, c, co⟩ := cv p W.X Y.odd t B ht B0f
  obtain ⟨ot, -, cov⟩ := cvr p W.X Y.odd t B n c co
  have kk : ∀ l e q, r l (Z.κ e q) = 1 ↔ r l q = 1 := fun l e => (fs.2 l).2.1 _ (continuous_surface_action Z e)
  choose κ' hκ using fun l e => exists_mulAut_induced_of_surjective (r l) (fs.2 l).1.1 (Z.κ e) (kk l e)
  have ex : ∀ V : W.X.ValuationRings, ∃ (ρ : ∀ l, G l →* Matrix (Fin (h l)) (Fin (h l)) (Qb p)) (Φ : ∀ l, MvPolynomial (Fin (h l) ⊕ Fin (h l)) (Qb p)),
      V ∈ W.P → ∃ S, Z.IsBoundedFibreOverLine (W.De V) W.X t S ∧ ∀ l, ∃ ω, IsLayerChowData (h := h l) S (r l) ω (ρ l) (Φ l) := by
    intro V
    by_cases hV : V ∈ W.P
    · obtain ⟨S, hS⟩ := (br p Y Z W V hV (hw V hV).1 (hw V hV).2 W.X t ht).1
      choose ω ρ Φ hz using fun l => (chx p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).1
      exact ⟨ρ, Φ, fun _ => ⟨S, hS, fun l => ⟨ω l, hz l⟩⟩⟩
    · exact ⟨fun _ => 1, fun _ => 0, fun k => absurd k hV⟩
  choose ρ Φ hz using ex
  have oP : ∀ V ∈ A.PlacesOffFiniteSet (io p) t (B.image (io p)), V ∈ W.P := fun V hV => (hB V (ot ▸ hV)).1
  have c1 : ∀ i, (Qb p)⟮t⟯ = (Qb p)⟮(c i).τ 0⟯ := fun i => by
    obtain ⟨a, b, e⟩ := co.2.1 i
    exact adjoin_eq_adjoin_of_affine_or_inverse ht e
  have c2 : ∀ i, ∀ V ∈ (c i).Y0, V ∈ W.P ∧ ∀ s ∈ W.X.PointwiseFixingSubgroup (insert t W.X.ConstantField₃), s • V = V → s ∈ W.X.PointwiseFixingSubgroup W.S :=
    fun i V hV => hB V (co.2.2.2.1 ▸ Set.mem_iUnion.2 ⟨i, hV⟩)
  have sm : ∀ e (V : W.X.ValuationRings), π e • V = W.π e • V := fun e V => by
    ext y
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ← map_inv]
    exact (eπ e⁻¹ y ▸ Iff.rfl : π e⁻¹ y ∈ V ↔ W.π e⁻¹ y ∈ V)
  have := hF.2.2.2.1
  have : Algebra.IsAlgebraic (Qb p)⟮t⟯ W.X.Ω := by
    have := ((ev p W.X Y.odd).2 t ht).1
    have le : ℚ_[p]⟮t⟯ ≤ ((Qb p)⟮t⟯).restrictScalars ℚ_[p] := IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self (Qb p) t)
    refine ⟨fun z => ?_⟩
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]⟮t⟯) z).ringHom_of_comp_eq (IntermediateField.inclusion le).toRingHom (RingHom.id _) (RingHom.injective _) rfl
  have ker : π.ker = Z.j.range := by
    rw [← W.rng.2.1]
    ext e
    simp only [MonoidHom.mem_ker, AlgEquiv.ext_iff, eπ, AlgEquiv.one_apply]
  refine en W.X.Ω F Z.E Z.j π Z.κ sg Y.sf (nonempty_ringHom_padicAlgCl₂ W.X) Z.con.1 Z.con.2.1 hπ sπ ker (fun e q => (Z.inn e q).1) (io p) t (fun e => (Z.pr e).toRingEquiv) G r κ' h
    (fun l => 4 * h l - 4) (fun _ => B.image (io p)) ρ Φ (UniformSpace.Completion.denseRange_coe (α := Qb p)) ht (fun e => ⟨?_, fun a => ?_⟩) fs.1 hκ
    (fun l => ⟨?_, fun V hV => ?_, fun m => ⟨?_, fun e V hV _ => ?_⟩⟩) (fun V hV => ?_) nf
  · have : W.π e ∈ W.X.PointwiseFixingSubgroup W.S := W.rng.1 ▸ ⟨e, rfl⟩
    rw [eπ]
    exact (mem_fixingSubgroup_iff _).1 this t tS
  · rw [eπ, W.rng.2.2]
    exact (AlgEquiv.restrictNormal_commutes (W.π e) (Qb p) a).symm
  · obtain ⟨_, -, k⟩ := (fs.2 l).1.2.2.1
    exact k.1
  · obtain ⟨S, -, k⟩ := hz V (oP V hV)
    obtain ⟨ω, k⟩ := k l
    exact (chx p Y.Q (G l) Y.g (h l) (r l) (x l) Y.pro (fs.2 l).1 S).2 ω _ _ k
  · rintro J rfl
    refine cov _ fun R i hR => pj p Y Z W (G l) (h l) (r l) (x l) t (c i) (fs.2 l).1 (kk l) hw (c1 i) (c2 i) W.X t (fun V => ρ V l) (fun V => Φ V l) _ R m (fun V hV => ?_) (ot ▸ hR)
    obtain ⟨S, a, k⟩ := hz V hV
    obtain ⟨ω, k⟩ := k l
    exact ⟨S, ω, a, k⟩
  · rw [sm]
    have hP := oP V hV
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 (co.2.2.2.1 ▸ ot ▸ hV : V ∈ ⋃ i, (c i).Y0)
    obtain ⟨S, a, k⟩ := hz V hP
    obtain ⟨ω, k⟩ := k l
    obtain ⟨S', a', k'⟩ := hz _ ((W.plc V).2 hP e)
    obtain ⟨ω', k'⟩ := k' l
    exact eq p Y Z W (G l) (h l) (r l) (x l) t (c i) (fs.2 l).1 (kk l) hw (c1 i) (c2 i) W.X t V hP e (κ' l e) S S' ω ω' _ _ _ _ m (hκ l e) a a' k k'
  · obtain ⟨S, -, k⟩ := hz V (oP V (Set.mem_iInter.1 hV 0))
    by_cases z : S.k = 0
    · exact Or.inl (smt sg G r h x S _ _ fs (fun l => ⟨dec l, k l⟩) z)
    · exact Or.inr (fix sg G r h x S _ _ fs (fun l => ⟨dec l, k l⟩) z)
end ProPGrothendieck.SurfaceActionLimitTower.J
