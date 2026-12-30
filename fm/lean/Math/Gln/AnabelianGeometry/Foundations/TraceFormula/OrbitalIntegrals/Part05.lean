import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeInclusion
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function

theorem os_eq_sum_of_stable_set {Z Y Om : Type} [Group Z] [MulAction Z Y] [Field Om] {U : Subgroup Z} [hU : U.Normal] {f : Y → Om}
    (hi : ∀ (c : Z) y, f (c • y) = f y) {S : Finset Y} (h1 : ∀ y, f y ≠ 0 → ∃ c : Z, c • y ∈ S)
    (h2 : ∀ y ∈ S, ∀ c ∈ U, c • y ∈ S) (h3 : ∀ y ∈ S, ∀ c : Z, c • y ∈ S → ∃ u ∈ U, u • y = c • y) :
    os U f = ∑ y ∈ S, f y := by
  rw [os, finsum_eq_sum_of_support_subset (s := S.image (Quotient.mk (orbitRel Z Y))),
    ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk (orbitRel Z Y)) (fun y hy => Finset.mem_image_of_mem _ hy)]
  · refine Finset.sum_congr rfl fun o ho => ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨c, hc⟩ : (Quotient.mk (orbitRel Z Y) y).out ∈ orbit Z y := Quotient.exact (s := orbitRel Z Y) (Quotient.out_eq _)
    have hc : c • y = _ := hc
    rw [← hc, hi, Finset.sum_congr rfl (g := fun _ => f y), Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (MulAction.injective c⁻¹)]
    · congr 3
      ext z
      simp only [Set.mem_image, Finset.coe_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        have : c⁻¹ • (a • c • y) = (c⁻¹ * a.1 * c) • y := by rw [mul_smul, mul_smul]; rfl
        show c⁻¹ • (a • c • y) ∈ S ∧ Quotient.mk _ (c⁻¹ • (a • c • y)) = _
        rw [this]
        exact ⟨h2 y hy _ (hU.conj_mem' _ a.2 c), Quotient.sound (mem_orbit _ _)⟩
      · rintro ⟨hz, e⟩
        obtain ⟨a, rfl⟩ : z ∈ orbit Z y := Quotient.exact e
        obtain ⟨u, hu, e'⟩ := h3 y hy a hz
        refine ⟨_, ⟨⟨_, hU.conj_mem _ hu c⟩, rfl⟩, ?_⟩
        simp [mul_smul, e']
    · intro z hz
      obtain ⟨a, rfl⟩ : z ∈ orbit Z y := Quotient.exact (Finset.mem_filter.1 hz).2
      exact hi a y
  · intro o ho
    obtain ⟨c, hc⟩ := h1 _ (left_ne_zero_of_mul ho)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hc, (Quotient.sound (mem_orbit _ c)).trans o.out_eq⟩)

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {δ g : G X k} {γ : GL (Fin k) K}

theorem one_le_of_irreducible_charpoly (h : Irreducible γ.val.charpoly) : 1 ≤ k := by
  have : 0 < k := by simpa using h.natDegree_pos
  exact this

theorem cy_smul₂ (H : IsPlaceCycleAbove X x t V) (hP : IsEllipticNormPair X γ δ) (hg : g ∈ TwistedCentralizer₂ X δ) {Y} (hY : IsTwistedStableCosetClass X x δ γ Y) : IsTwistedStableCosetClass X x δ γ (g • Y) := by
  obtain ⟨c, rfl, h1, h2⟩ := hY
  have hc := commute_io_of_mem_zc H hP hg
  refine ⟨g • c, smul_latticeClass_of_commute hc, latticeLE_smul_left_iff.1 ?_, ?_⟩
  · rw [← mul_smul, hc.eq, mul_smul]; exact isLatticeLE_smul_iff.2 (latticeLE_smul_left_iff.2 h1)
  · refine ⟨_, h2, QuotientGroup.eq.2 ?_⟩
    have := tg_mem_kb_zero H (inv_mul_out_mem_level_zero (g * c.out))
    show (g * _)⁻¹ * _ ∈ _
    rw [← mul_assoc g, mul_eq_mul_twist_of_mem_twistedCentralizer hg, smul_coset_eq_mul_out]
    simpa [mul_assoc] using this

theorem zc_mul_comm (hN : TwistedClassNorms) (hX : X.IsValidConstantExtension) (hP : IsEllipticNormPair X γ δ) (a b : TwistedCentralizer₂ X δ) : a * b = b * a := by
  have hk := one_le_of_irreducible_charpoly hP.1
  have h := (((hN ka K X ℚ k hX hk δ).2 γ hP.1).2 hP).1
  obtain ⟨e, he, e1⟩ := (h _).1 a.2
  obtain ⟨e', he', e2⟩ := (h _).1 b.2
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hP.1 ⟨0, hk⟩).exists_right_inv
  have : Commute e.val e'.val := by
    rw [eq_sum_smul_pow_of_commute_cyclic _ _ _ _ hQ he.units_val]
    exact Commute.sum_left _ _ _ fun j _ => (he'.units_val.pow_left _).smul_left _
  refine Subtype.ext ?_
  show a.1 * b.1 = b.1 * a.1
  rw [← e1, ← e2, ← map_mul, ← map_mul, (Commute.units_of_val this).eq]

theorem orbitalIntegral_lattice_comparison_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitalSumFiniteness → OrbitSumFreeComplement → LegBiinvariance → OnePlaceLegFormula → LF → CentralizerValuations → LA := by
  intro h0 _ hN hOF hOS hLB hLV hLF hLD ka K _ _ _ Om _ _ k x γ j₀ hj₀ hγ hd
  obtain ⟨s, s', f, hs, hD⟩ := hLD ka K k x γ j₀ hj₀ hγ hd
  refine ⟨if s = 1 then ∑ i, f i else 0, fun X V j hX hV hj => ?_⟩
  obtain ⟨hLn, hD⟩ := hD X V j hX hV hj
  refine ⟨fun h => hLn (by_contra fun e => h (if_neg e)), fun δ hP => ?_⟩
  obtain ⟨q, v, hq, hker, hv, hY⟩ := hD δ hP
  have hk := one_le_of_irreducible_charpoly hγ
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  obtain ⟨φ, hφ⟩ := exists_addEquiv_eq_semilinear_iterate δ (Nat.gcd X.n x.deg)
  have h1 := (hLV ka K X Om k hX hk x γ δ V j j₀ hj₀ hP hd hV hj (Units.mk0 _ (ne_zero_of_isUnif₁₂ (H.H.up V hV))) φ (H.H.up V hV) hφ).1
  have hF := (hOF ka K X Om k hX hk γ δ hP).1 x 0 _ le_rfl (hLB ka K X Om k hX hk x V j j₀ hV hj).1
  rw [← hker] at hF
  obtain ⟨hT, hos⟩ := @hOS (TwistedCentralizer₂ X δ) (G X k ⧸ Kb X x 0) _ Om
    { (inferInstance : Group (TwistedCentralizer₂ X δ)) with mul_comm := zc_mul_comm hN hX hP } inferInstance _ _ q v _ hq hF hv
  have mT : ∀ c, c ∈ hT.toFinset ↔ v c = 1 ∧ InLegSupport X x δ V c := fun c => by rw [Set.Finite.mem_toFinset, ← h1]; rfl
  have sc : ∀ (y : TwistedCentralizer₂ X δ) c, y • cl X x γ c = cl X x γ (y • c) := fun y c => smul_latticeClass_of_commute (commute_io_of_mem_zc H hP y.2)
  have hu : (uc X x γ δ : Om) = ∑ Y ∈ hT.toFinset.image (cl X x γ), if IsTwistedStableCosetClass X x δ γ Y then 1 else 0 := by
    rw [uc, ← hker]
    refine os_eq_sum_of_stable_set (Z := TwistedCentralizer₂ X δ) (U := q.ker) (f := fun Y => if IsTwistedStableCosetClass X x δ γ Y then (1 : Om) else 0) (fun y Y => if_congr ⟨fun h => ?_, cy_smul₂ H hP y.2⟩ rfl rfl)
      (fun Y h => ?_) (fun Y h y hy => ?_) fun Y h y hy => ?_
    · have : IsTwistedStableCosetClass X x δ γ (y.1⁻¹ • y.1 • Y) := cy_smul₂ H hP y⁻¹.2 h
      rwa [inv_smul_smul] at this
    · have h : IsTwistedStableCosetClass X x δ γ Y := by_contra fun e => h (if_neg e)
      obtain ⟨-, π, ⟨-, -, c, h2, h3, -⟩, -⟩ := hY Y h
      obtain ⟨y, hy⟩ := hq (v c)⁻¹
      refine ⟨y, Finset.mem_image.2 ⟨y • c, (mT _).2 ⟨by rw [hv, hy, inv_mul_cancel], sp_smul_of_mem_zc H y.2 h3⟩, ?_⟩⟩
      rw [twistedStableClass_eq_latticeClass H hP h h3 h2]; exact (sc _ _).symm
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      rw [mT] at hc
      exact Finset.mem_image.2 ⟨y • c, (mT _).2 ⟨by rw [hv, hy, hc.1, one_mul], sp_smul_of_mem_zc H y.2 hc.2⟩, (sc _ _).symm⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨d, hd, e⟩ := Finset.mem_image.1 hy
      rw [mT] at hc hd
      have h2 := (hY _ (isLatticeLE_and_cy_of_sp H hP hd.2).2).1 (y • c) ((e.trans (sc _ _)).ge (self_mem_latticeClass _)) d (self_mem_latticeClass _)
      rw [hv, hc.1, hd.1, mul_one] at h2
      obtain ⟨-, π, ⟨h3, -⟩, h4⟩ := hY _ (isLatticeLE_and_cy_of_sp H hP hc.2).2
      refine ⟨y * π (.ofAdd (-(q y).toAdd.1)), ?_, by rw [mul_smul]; exact congrArg _ (h3 _)⟩
      refine Multiplicative.toAdd.injective ?_
      rw [map_mul, toAdd_mul, h4]
      exact Prod.ext (by simp) (by simpa using h2)
  rw [hu, LocalOrbitalSum, ← hker]
  refine hos.trans ?_
  rw [Finset.mul_sum]
  refine (finsum_mem_eq_sum_of_inter_support_eq _ (s := {c | v c = 1}) (t := hT.toFinset) ?_).trans ?_
  · ext c; simp
  rw [← Finset.sum_fiberwise_of_maps_to (g := cl X x γ) fun c hc => Finset.mem_image_of_mem _ hc]
  refine Finset.sum_congr rfl fun Y h => ?_
  obtain ⟨d, hd', rfl⟩ := Finset.mem_image.1 h
  rw [mT] at hd'
  have hC := (isLatticeLE_and_cy_of_sp H hP hd'.2).2
  obtain ⟨h2, π, h3, -⟩ := hY _ hC
  have h4 : ∀ c ∈ cl X x γ d, (v c).toAdd.1 = 0 → v c = 1 := fun c hc e =>
    Multiplicative.toAdd.injective (Prod.ext e (by rw [h2 c hc d (self_mem_latticeClass _), hd'.1]))
  have := hLF ka K X Om k hX hk x γ δ V j j₀ hj₀ hP hd hV hj s f _ _ π hs hC h3
    (hT.subset fun c hc => ⟨h4 c hc.1 hc.2.2, (h1 c).2 hc.2.1⟩)
  rw [if_pos hC, mul_one, Nat.cast_ite, Nat.cast_zero, ← this]
  refine (finsum_mem_eq_sum_of_inter_support_eq _ (s := {c | c ∈ cl X x γ d ∧ (v c).toAdd.1 = 0}) ?_).symm
  ext c
  refine and_congr_left fun hc => ?_
  have hc := (h1 c).1 hc
  rw [Finset.mem_coe, Finset.mem_filter, mT]
  exact ⟨fun h => ⟨⟨h4 c h.1 h.2, hc⟩, (twistedStableClass_eq_latticeClass H hP hC hc h.1).symm⟩, fun h => ⟨h.2 ▸ self_mem_latticeClass c, by rw [h.1.1]; rfl⟩⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
