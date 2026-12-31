import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LocalNorm
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Uniformizers
noncomputable section
open Classical Matrix Polynomial Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem latticeDecomposition_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → MatrixToTensorAlgebra → CentralizerValuations := by
  intro h0 hB hN hR _ ka K _ _ _ k x γ j₀ hj₀ hγ hd
  by_cases hX : ∃ X : Ce ka K, X.IsValidConstantExtension
  swap
  · exact ⟨1, 0, 0, le_rfl, fun X _ _ h => absurd ⟨X, h⟩ hX⟩
  obtain ⟨X₀, hX₀⟩ := hX
  have := hX₀.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X₀.kb).injective
  have hk : 1 ≤ k := (by simpa using hγ.natDegree_pos : 0 < k)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨E, _, _, ρ, e, R, g₀, v₀, s, s', w, D, W⟩ := exists_ellipticElementLatticeData₂ hR hX₀.2.1 hk hγ hd.1
  obtain ⟨f, hf⟩ := D.f W hX₀.2.1
  have hs : 1 ≤ s := Nat.pos_of_ne_zero fun e0 => by
    subst e0
    obtain ⟨⟨t, ht, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX₀.2.1 x
    have := hf e W.e2 t ht
    rw [D.ue, hd.2 t ht] at this
    exact hj₀.ne' (by simpa using zpow_right_injective₀ (valuation_unif_pos₃ ht) ht.1.ne this)
  refine ⟨s, s', f, hs, fun X V j hX hV hj => ?_⟩
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  refine ⟨fun e1 => ?_, fun δ hP => ?_⟩
  · subst e1
    exact ln_of_vd_of_dvd_mul_deg D W H.H H.n1 hj₀ hd ⟨j * V.deg, by rw [hj]; ring⟩
  have hfin : {W | liesOverPlace₄ X x W}.Finite := Set.finite_of_ncard_ne_zero (by
    rw [((h0 ka K X ℚ 1 hX le_rfl).2.2.2.2.2.2 x).1]; exact (gcd_degree_pos H).ne')
  have hC := (((hN ka K X ℚ k hX hk δ).2 γ hγ).2 hP).1
  have hZ : ∀ y, io X (UnitsToGeneralLinear ρ y) ∈ TwistedCentralizer₂ X δ := fun y => (hC _).2 ⟨_, D.ue ▸ (Commute.all e y).map _, rfl⟩
  let _ : Module E (Fin k → X.L) := Module.compHom _
    (((Matrix.toLinAlgEquiv' : Matrix (Fin k) (Fin k) X.L ≃ₐ[X.L] _) : _ →+* Module.End X.L (Fin k → X.L)).comp ((MatrixBaseChangeHom X).comp ρ.toRingHom))
  have hσ : ∀ (y : E) (v : Fin k → X.L), y • v = MatrixBaseChangeHom X (ρ y) *ᵥ v := fun y v => Matrix.toLinAlgEquiv'_apply _ _
  let σ : Eˣ ≃* TwistedCentralizer₂ X δ := MulEquiv.ofBijective (((io X).comp (UnitsToGeneralLinear ρ)).codRestrict _ hZ) ⟨fun a b h =>
    Units.ext (ρ.toRingHom.injective (matrixBaseChangeHom_injective (X := X) (congrArg (fun z : TwistedCentralizer₂ X δ => z.1.val) h))), fun z => by
      obtain ⟨u, h1, h2⟩ := (hC _).1 z.2
      obtain ⟨y, hy⟩ := D.commutantMemRange _ h1.units_val
      exact ⟨.mk0 y fun e0 => u.ne_zero (by rw [← hy, e0, map_zero]), Subtype.ext ((congrArg (io X) (Units.ext hy)).trans h2)⟩⟩
  have hσ' : ∀ y, (σ y).1 = io X (UnitsToGeneralLinear ρ y) := fun _ => rfl
  obtain ⟨φ, hφ⟩ := exists_addEquiv_eq_semilinear_iterate δ (Nat.gcd X.n x.deg)
  obtain ⟨a, haφ, ha⟩ := exists_stable_columnLattice_with_multiplierRing hσ H D hφ hZ W hP
  obtain ⟨h, hh⟩ := W.sur (0, 1)
  have hz : ∀ c : G X k ⧸ Kb X x 0, ∃ z, ∀ y : Eˣ, (∀ v ∈ ColumnLattice V c.out, y.1 • v ∈ ColumnLattice V a) ↔ 0 ≤ w y + z := fun c => by
    obtain ⟨r, -, hr⟩ := exists_unit_smul_mem_columnLattice hσ H D c.out a
    obtain ⟨r', -, hr'⟩ := exists_unit_smul_mem_columnLattice hσ H D a c.out
    exact W.val (ColumnLattice V a).toAddSubgroup (ColumnLattice V c.out).toAddSubgroup ha r r' hr hr'
  choose z hz using hz
  have mono : ∀ (y : Eˣ) (c c' : G X k ⧸ Kb X x 0), IsLatticeLE (io X (UnitsToGeneralLinear ρ y) • c') c → z c ≤ w y + z c' := fun y c c' h1 =>
    W.le fun u hu => by
      rw [← add_assoc, ← W.mul, ← hz]
      intro v hv
      rw [Units.val_mul, mul_smul, smul_eq_unitsToGeneralLinear_mulVec hσ y]
      exact (hz c u).2 hu _ (mulVec_mem_columnLattice_of_latticeLE hV h1 v hv)
  have eqv : ∀ (y : Eˣ) (c : G X k ⧸ Kb X x 0), z (io X (UnitsToGeneralLinear ρ y) • c) = w y + z c := fun y c =>
    le_antisymm (mono y _ _ (isLatticeLE_refl _)) (by
      have := mono y⁻¹ c (io X (UnitsToGeneralLinear ρ y) • c) (by rw [map_inv, map_inv, inv_smul_smul]; exact isLatticeLE_refl _)
      rwa [W.inv, le_neg_add_iff_add_le] at this)
  have hq : ∀ y, ((W.q.comp σ.symm.toMonoidHom) (σ y)).toAdd = w y := fun y => congrArg w (σ.symm_apply_apply y)
  refine ⟨W.q.comp σ.symm.toMonoidHom, fun c => .ofAdd (z c), W.sur.comp σ.symm.surjective, le_antisymm (fun y hy => ?_)
    ((Subgroup.closure_le _).2 fun y ⟨g, hg⟩ => ?_), fun y c => ?_, fun Y hY => ⟨fun c hc c' hc' => ?_, ?_⟩⟩
  · obtain ⟨y, rfl⟩ := σ.surjective y
    refine Subgroup.subset_closure ⟨io X g₀, ?_⟩
    rw [hσ', ← map_inv, ← map_mul, ← map_mul]
    exact io_mem_kb_zero H.H (D.unit' W ((hq y).symm.trans hy))
  · obtain ⟨y, rfl⟩ := σ.surjective y
    have h1 := mem_kb_zero_iff_it.1 hg
    have h2 := mem_of_smul_columnLattice_stable hσ H D W (y := y) fun v hv => smul_eq_unitsToGeneralLinear_mulVec hσ y v ▸ mulVec_mem_columnLattice_iff_isIntegralAtPlace.2 (h1.1 V hV) v hv
    have h3 := mem_of_smul_columnLattice_stable hσ H D W (y := y⁻¹) (a := g) fun v hv => smul_eq_unitsToGeneralLinear_mulVec hσ y⁻¹ v ▸ mulVec_mem_columnLattice_iff_isIntegralAtPlace.2 (by
      have : IsIntegralMatrixAtPlace V _ := h1.2 V hV
      simpa [hσ', mul_assoc] using this) v hv
    rw [W.mem] at h2 h3
    exact (hq y).trans (le_antisymm (by rwa [W.inv, neg_nonneg] at h3) h2)
  · obtain ⟨y, rfl⟩ := σ.surjective y
    exact (eqv y c).trans (congrArg (· + z c) (hq y).symm)
  · obtain ⟨d, rfl, -⟩ := hY
    have : ∀ c ∈ cl X x γ d, ∀ c' ∈ cl X x γ d, (z c).2 ≤ (z c').2 := fun c hc c' hc' => by
      obtain ⟨N, hN⟩ := exists_pow_smul_latticeLE_of_mem_class hc' hc
      simpa [W.pow, W.e2] using (mono (e ^ N) c c' (by rwa [map_pow, map_pow, D.ue])).2
    exact le_antisymm (this c hc c' hc') (this c' hc' c hc)
  obtain ⟨c₀, h1, h2, h3⟩ := exists_lattice_latticeLE_iff_pow_smul_mem hσ H D W hP hZ ha hh hB hk hfin hφ haφ hY
  choose p hp hp' using exists_uniformizer_fixing_latticeClass hσ H D W hP hZ ha hh hs h2
  rw [← twistedStableClass_eq_latticeClass H hP hY h2 h1] at hp'
  have st : ∀ b, io X (UnitsToGeneralLinear ρ (LaurentMonomialHom p b)) • Y = Y := fun b =>
    prod_mem (S := (MulAction.stabilizer (G X k) Y).comap ((io X).comp (UnitsToGeneralLinear ρ))) fun i _ => zpow_mem (hp' i) _
  refine ⟨σ.toMonoidHom.comp (LaurentMonomialHom p), ⟨st, fun b u hu => ?_, c₀, h1, h2, fun c hc hc' b => ?_⟩, fun b => (hq _).trans (W.mon hp b)⟩
  · have := hf (LaurentMonomialHom p b) (by rw [W.mon hp]) t H.H.un
    rw [W.mon hp, ← map_zpow₀, ← valuation_map_eq_iff_of_comap_eq _ hV, map_zpow₀, map_zpow₀, ← det_baseChange₂] at this
    rw [le_antisymm ((H.H.up V hV).2 _ hu.1) (hu.2 _ (H.H.up V hV).1)]
    exact this
  · have h4 := h3 _ ((st b⁻¹).le (Set.smul_mem_smul_set hc)) (sp_smul_of_mem_zc H (hZ _) hc')
    simp only [← Units.val_pow_eq_pow_val, hz, eqv, W.mon hp, W.pow, hh] at h4
    rw [← isLatticeLE_smul_iff (g := io X (UnitsToGeneralLinear ρ (LaurentMonomialHom p b))), map_inv, map_inv, map_inv, smul_inv_smul] at h4
    refine latticeLE_smul_right_iff.symm.trans (h4.trans ⟨fun ⟨N, hN⟩ => by simpa using hN.1, fun h5 => ?_⟩)
    obtain ⟨N, hN⟩ := exists_forall_le_nsmul_of_one_le (-(z c).2)
    exact ⟨N, by simpa using h5, by simpa using neg_le_iff_add_nonneg.1 (hN N le_rfl 1 le_rfl)⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
