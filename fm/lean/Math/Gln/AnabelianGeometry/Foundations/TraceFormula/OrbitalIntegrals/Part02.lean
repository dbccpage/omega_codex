import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.RationalPointsOfLattice
noncomputable section
open Classical Matrix Polynomial Pointwise MulAction
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}

theorem pr_one_self_of_irreducible_charpoly (h : Irreducible γ.val.charpoly) : IsEllipticNormPair (one ka K) γ γ := ⟨h, rfl, mul_one γ⟩

theorem twistedNorm_one (n : ℕ) : nm (tg X) n (1 : G X k) = 1 := by simp [nm]

theorem isBiinvariantCompactSupport_unit_function : IsBiinvariantCompactSupport X x 0 (un X x : G X k → Om) :=
  ⟨fun _ _ h => ⟨if_congr (mul_mem_cancel_left h) rfl rfl, if_congr (mul_mem_cancel_right h) rfl rfl⟩,
    {1}, fun u h => ⟨1, by simp, by simpa using (ite_ne_right_iff.1 h).1⟩⟩

theorem conj_io_mem_kb_zero_of_twisted_conj (H : IsPlaceCycleAbove X x t V) (hP : IsEllipticNormPair X γ δ) (h : c⁻¹ * δ * tg X c ∈ Kb X x 0) : c⁻¹ * io X γ * c ∈ Kb X x 0 := by
  have : ∀ n, nm (tg X) n (c⁻¹ * δ * tg X c) ∈ Kb X x 0 ∧ (tg X)^[n] (c⁻¹ * δ * tg X c) ∈ Kb X x 0 := fun n => by
    induction n with
    | zero => exact ⟨one_mem _, h⟩
    | succ n ih => rw [twistedNorm_succ, iterate_succ_apply']; exact ⟨mul_mem ih.1 ih.2, tg_mem_kb_zero H ih.2⟩
  rw [← hP.2.2, ← norm_twistedConj_of_localExtension H.H]; exact (this _).1

theorem mem_kx_of_isIntegralAtPlace_of_valuation_det {V : P ka K} (h : IsIntegralMatrixAtPlace V γ) (h' : V.1.valuation γ.val.det = 1) : γ ∈ Kx k V := by
  refine mem_kx_iff_isIntegralAtPlace.2 ⟨h, fun a b => ?_⟩
  have e : γ.val.adjugate a b = _ := (congrFun (congrFun (V.1.subtype.map_adjugate (Matrix.of fun a b => ⟨_, h a b⟩)) a) b).symm
  rw [coe_units_inv, inv_def, Matrix.smul_apply, smul_eq_mul, e, Ring.inverse_eq_inv']
  refine mul_mem ?_ (Subtype.prop _)
  rw [← V.1.valuation_le_one_iff, map_inv₀, h', inv_one]

theorem valuation_det_conj_eq_one_iff (hV : liesOverPlace₄ X x V) : V.1.valuation (c⁻¹ * io X γ * c).val.det = 1 ↔ x.1.valuation γ.val.det = 1 := by
  simpa only [map_one, det_conj_gl, det_baseChange₂] using valuation_map_eq_iff_of_comap_eq _ hV γ.val.det 1

theorem latticeClass_eq_singleton {c : G X k ⧸ Kb X x 0} (h : c.out⁻¹ * io X γ * c.out ∈ Kb X x 0) : cl X x γ c = {c} := by
  have e : io X γ • c = c := by
    rw [smul_coset_eq_mul_out, eq_comm, ← c.out_eq', c.out_eq', ← QuotientGroup.out_eq' c, QuotientGroup.out_eq']
    exact c.out_eq'.symm.trans (QuotientGroup.eq.2 (mul_assoc c.out⁻¹ _ _ ▸ h))
  refine Set.eq_singleton_iff_unique_mem.2 ⟨self_mem_latticeClass c, fun d hd => ?_⟩
  obtain ⟨N, h1, h2⟩ := mem_latticeClass_iff_exists_pow.1 hd
  have e : io X γ ^ N • c = c := pow_mem (mem_stabilizer_iff.2 e) N
  rw [e] at h2
  rw [← e, isLatticeLE_smul_iff] at h1
  rw [← c.out_eq', ← d.out_eq']
  exact QuotientGroup.eq.2 (mem_kb_zero_iff_it.2 ⟨h2, by simpa [IsLatticeLE] using h1⟩)

theorem ox_un_eq_ite_uc (h0 : E0) (hX : X.IsValidConstantExtension) (hP : IsEllipticNormPair X γ δ) : (LocalOrbitalSum X x 0 δ (un X x) : Om) = if HasIntegralCharpolyDetValuation x γ 0 then uc X x γ δ else 0 := by
  obtain ⟨⟨s, hs, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
  obtain ⟨V, hV⟩ := (localExtensionProperties_of_isUnif h0 hX hs).ex
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  split_ifs with hd
  swap
  · refine finsum_eq_zero_of_forall_eq_zero fun o => mul_eq_zero_of_left (if_neg fun h => hd ?_) _
    have := mem_level_zero_iff_forall_over.1 (conj_io_mem_kb_zero_of_twisted_conj H hP h) V hV
    exact ⟨charpoly_coeff_mem_of_isIntegralAtPlace_conj hV (mem_kx_iff_isIntegralAtPlace.1 this).1, fun _ _ => ((valuation_det_conj_eq_one_iff hV).1 (valuation_det_eq_one_of_mem_kx this)).trans (zpow_zero _).symm⟩
  have a : ∀ c : G X k ⧸ Kb X x 0, IsIntegralAbove₂ X x (c.out⁻¹ * io X γ * c.out) → cl X x γ c = {c} := fun c h =>
    latticeClass_eq_singleton (mem_level_zero_iff_forall_over.2 fun W hW => mem_kx_of_isIntegralAtPlace_of_valuation_det (h W hW) ((valuation_det_conj_eq_one_iff hW).2 ((hd.2 s hs).trans (zpow_zero _))))
  have b : ∀ c : G X k ⧸ Kb X x 0, ((δ * tg X c.out : G X k) : G X k ⧸ Kb X x 0) ∈ ({c} : Set _) ↔ c.out⁻¹ * δ * tg X c.out ∈ Kb X x 0 := fun c => by
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', eq_comm]; rfl
  refine (os_closure_eq_of_equivariant_matching (hU := uc_normal δ) (lo_zc_smul h0 hX isBiinvariantCompactSupport_unit_function) (fun Y c => Y = {c}) (.id _) bijective_id (fun _ => Iff.rfl)
    ?_ ?_ (fun Y h => ?_) (fun c _ => ⟨_, rfl⟩) ?_).symm
  · rintro _ _ _ _ rfl rfl; exact Set.singleton_eq_singleton_iff
  · rintro _ _ _ rfl; exact Set.smul_set_singleton
  · obtain ⟨c, h1, h2, -⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨c, h1.trans (a c h2)⟩
  · rintro _ c rfl
    refine if_congr ⟨fun ⟨d, h1, h2, h3⟩ => ?_, fun h => ?_⟩ rfl rfl
    · obtain rfl := Set.singleton_injective (h1.trans (a d h2))
      exact (b c).1 h3
    · have := conj_io_mem_kb_zero_of_twisted_conj H hP h
      exact ⟨c, (latticeClass_eq_singleton this).symm, (mem_kb_zero_iff_it.1 this).1, (b c).2 h⟩

theorem orbitalIntegral_first_lemma_of_premises : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → OrbitalSumFiniteness → LocalUnitCountComparison → L1 := by
  intro h0 _ _ _ _ hU ka K _ _ _ X Om _ _ k hX hk x
  have h1 := (h0 ka K X ℚ 1 hX le_rfl).1
  refine ⟨isBiinvariantCompactSupport_unit_function, isBiinvariantCompactSupport_unit_function, fun γ hγ => ⟨fun δ hP => ?_, fun h => ?_⟩⟩
  · rw [ox_un_eq_ite_uc h0 hX hP, ox_un_eq_ite_uc h0 h1 (pr_one_self_of_irreducible_charpoly hγ)]
    exact if_ctx_congr Iff.rfl (hU ka K X Om k hX hk x γ δ 0 hP) fun _ => rfl
  · obtain ⟨⟨s, hs, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
    by_contra e
    refine h (finsum_eq_zero_of_forall_eq_zero fun o => mul_eq_zero_of_left (if_neg fun h => e ⟨1, io X o.out.out, .one_right _, ?_⟩) _)
    simpa [TwistedNorm₃, twistedNorm_one, twist_trivial_extension, mul_assoc] using inv_mem (io_mem_kb_zero (localExtensionProperties_of_isUnif h0 hX hs) (mem_level_zero_iff_forall_over.1 h x rfl))
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
