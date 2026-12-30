import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Triangularization.ModuleCharacters

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix NormedSpace ProPGrothendieck.SenTheoryCharts ProPGrothendieck.MarkedExtensions₂.B AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
theorem exists_addMonoidHom_map_charpoly_roots_log_eq [T2Space Γ] [TotallyDisconnectedSpace Γ] {H : Type} [Group H] [TopologicalSpace H] [MulSemiringAction H ℂ_[p]] {χ : H →* ℤ_[p]ˣ} {f : Γ →* H} [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hp : p ≠ 2) (o : TateSenOneVariable χ ℂ_[p]) (cf : Continuous f) (op : IsOpenMap f) (sm : ∀ s, ‖zC p (χ (f s)) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) {n : ℕ → ℕ} (ρ : ∀ i, Γ →* Matrix (Fin (n i)) (Fin (n i)) ℚ_[p]) (Θ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℂ_[p])
    (h : ∀ i, Continuous (ρ i) ∧ (∀ e ∈ commutator Γ, IsNilpotent (ρ i e - 1)) ∧ (∃ P : GL (Fin (n i)) ℂ_[p], ∀ᶠ s in 𝓝 1, SurfaceGroupOuterActions.C.SenExponentialRelation (Θ i) (zC p (χ (f s))) P (bc (ρ i s) * P.1.map (f s • ·))) ∧
      ∀ s, ∃ A, Tendsto (fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ • (bc (ρ i s) ^ p ^ k - 1)) atTop (𝓝 A)) :
    ∃ (s : Γ) (φ : ℂ_[p] →+ ℂ_[p]), φ (lm p (zC p (χ (f s)))) = 1 ∧ ∀ i, (lm p (bc (ρ i s))).charpoly.roots.map φ = (Θ i).charpoly.roots := by
  choose h1 h2 h3 h4 using h
  choose P hP using h3
  choose μ θ L a b c using fun i => exists_characters_weights_of_triangular_module hp o cf op (h1 i) (h2 i) (Θ := Θ i) (P := P i) (N := fun s => lm p (bc (ρ i s))) ((hP i).mono fun s e l m => by
    rw [e l m.1 ((exp_zC_eq_zC_iff ex_holds₂ hp m.1).2 m.2), ← algebraMap_smul ℂ_[p] (l : ℚ_[p])]; rfl) fun s => tendsto_nhds_limUnder (h4 i s)
  obtain ⟨ν, d⟩ : ∃ ν, sgT χ f ν 1 fun s => lm p (zC p (χ (f s))) := by
    refine ⟨(zC p).toMonoidHom.comp ((Units.coeHom _).comp (χ.comp f)), ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (o.cc.comp cf), fun s => ?_, by simp, 1, one_ne_zero, .of_forall fun s l m => ?_⟩
    · obtain ⟨B, e⟩ := exists_isLog_of_norm_sub_one_le (M := ℚ_[p]) (u := (χ (f s) : ℤ_[p])) ((norm_algebraMap' ℂ_[p] _).symm.trans_le (by rw [map_sub, map_one]; exact sm s))
      obtain ⟨A, e⟩ : ∃ A, laL p (zC p (χ (f s))) A := ⟨_, (((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto B).comp e).congr fun k => by
        rw [Function.comp_apply, smul_eq_mul, map_mul, map_sub, map_one, map_pow _ _ (p ^ k), Algebra.smul_def]; rfl⟩
      have : lm p (zC p (χ (f s))) = A := Tendsto.limUnder_eq (Tendsto.congr (fun k => by rw [← algebraMap_smul ℂ_[p] (_ : ℚ_[p]), map_inv₀, map_pow, map_natCast]) e)
      rwa [← this] at e
    · rw [smul_one, mul_one, one_mul, ← Algebra.algebraMap_eq_smul_one]
      exact ((exp_zC_eq_zC_iff ex_holds₂ hp m.1).2 m.2).symm
  obtain ⟨s, φ, e⟩ := exists_addMonoidHom_log_eq_character_weight hp o cf op (A := Option (Σ i, Fin (n i))) (μ := fun x => x.elim ν fun y => μ y.1 y.2) (θ := fun x => x.elim 1 fun y => θ y.1 y.2)
    (L := fun x => x.elim (fun s => lm p (zC p (χ (f s)))) fun y => L y.1 y.2) (by rintro (_ | y); exacts [d, a y.1 y.2])
  refine ⟨s, φ, e none, fun i => ?_⟩
  rw [b, c, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => e (some ⟨i, k⟩)
theorem exists_open_map_compatible_cyclotomicChar (r : Γ →* padicAbsGaloisGroup p) (c : Continuous r) (a : ∀ e, r e ∈ padicInertiaSubgroup p) (b : ∀ᶠ σ : padicInertiaSubgroup p in 𝓝 1, σ.1 ∈ r.range) :
    ∃ (H : Subgroup (padicInertiaSubgroup p)) (f : Γ →* H), IsOpen (H : Set (padicInertiaSubgroup p)) ∧ Continuous f ∧ IsOpenMap f ∧ ∀ s, (inertiaCyclotomicChar p).comp H.subtype (f s) = padicCyclotomicChar (r s) ∧ ∀ x : ℂ_[p], f s • x = r s • x := by
  have cr : Continuous (r.codRestrict _ a) := c.subtype_mk _
  have : CompactSpace (r.codRestrict _ a).range := isCompact_iff_compactSpace.1 (isCompact_range cr)
  have k : Continuous (r.codRestrict _ a).rangeRestrict := cr.subtype_mk _
  exact ⟨(r.codRestrict _ a).range, _, Subgroup.isOpen_of_mem_nhds _ (b.mono fun σ ⟨e, q⟩ => ⟨e, Subtype.ext q⟩), k, MonoidHom.isOpenMap_of_sigmaCompact _ (MonoidHom.rangeRestrict_surjective _) k, fun _ => ⟨rfl, fun _ => rfl⟩⟩
omit [Fact p.Prime] in
theorem auxiliary_statement_holds₅ : InertiaGeneralElement := by
  intro p _ Y Z 𝓦 Θ _ ⟨_, _, s1, s2⟩ I hI n ρ P h
  obtain ⟨i1, -, -, i2, i3⟩ := s1 I hI
  have : CompactSpace I := isCompact_iff_compactSpace.1 i1.isCompact
  obtain ⟨H, f, oH, cf, op, e⟩ := exists_open_map_compatible_cyclotomicChar (Z.pr.comp I.subtype) (Z.con.2.2.comp continuous_subtype_val) (fun e => (i2 e e.2).2) (i3.mono fun σ ⟨e, a, b⟩ => ⟨⟨e, a⟩, b⟩)
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen oH).isCompact
  have o := Od_inertiaCyclotomicChar_of_isOpen Y.odd H oH
  generalize (inertiaCyclotomicChar p).comp H.subtype = χ at e o
  have cz : Continuous fun s : I => zC p (χ (f s)) := ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (o.cc.comp cf)
  obtain ⟨J, hJ⟩ := exists_openNormalSubgroup_of_eventually_nhds_one (Q := fun s : I => s.1 ∈ P ∧ ‖zC p (χ (f s)) - 1‖ ≤ (p : ℝ)⁻¹ ^ 2) (((P.isOpen.preimage continuous_subtype_val).eventually_mem P.one_mem).and
    (((cz.sub continuous_const).norm.tendsto 1).eventually_le_const (by simpa using pow_pos (inv_prime_pos_and_le_half (p := p)).1 2)))
  have : CompactSpace J.toSubgroup := isCompact_iff_compactSpace.1 J.isClosed.isCompact
  obtain ⟨j, hj⟩ : ∃ j : J.toSubgroup →* Z.E, ∀ s, j s = s.1.1 := ⟨I.subtype.comp J.toSubgroup.subtype, fun _ => rfl⟩
  have cj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).congr fun s => (hj s).symm
  have jp : j.range ≤ P.toSubgroup := by rintro _ ⟨s, rfl⟩; exact hj s ▸ (hJ _ s.2).1
  obtain ⟨s, φ, a, b⟩ := exists_addMonoidHom_map_charpoly_roots_log_eq Y.odd o (f := f.comp J.toSubgroup.subtype) (cf.comp continuous_subtype_val) (op.comp J.isOpen.isOpenMap_subtype_val) (fun s => (hJ _ s.2).2) (fun i => (ρ i).comp j) (fun i => Θ _ (ρ i))
    fun i => ⟨(h i).1.1.comp cj, fun e m => (h i).2.2 _ (Subgroup.commutator_mono jp jp ((map_commutator_eq _ j).le ⟨e, m, rfl⟩)), by
      obtain ⟨Q, w⟩ := ((s2 _ _ (h i).1).1 (h i).2.1 I hI).1
      refine ⟨Q, ((cj.tendsto' 1 1 j.map_one).eventually w).mono fun s q => ?_⟩
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, (e _).1, ← hj]
      convert q (hj s ▸ s.1.2) using 4 with x
      exact ((e s.1).2 x).trans (congrArg (Z.pr · • x) (hj s).symm), fun s => (k_lm (h i).1.1 (h i).1.2.1 (i2 (j s) (hj s ▸ s.1.2)).1).elim fun _ q => ⟨_, q.2.2⟩⟩
  simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, (e _).1, ← hj] at a b
  exact ⟨j s, hj s ▸ s.1.2, φ, a, b⟩
end ProPGrothendieck.SO.F
