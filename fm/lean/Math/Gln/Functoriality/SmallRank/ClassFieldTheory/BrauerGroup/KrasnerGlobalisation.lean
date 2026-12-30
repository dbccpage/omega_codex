import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.SplitImaginaryQuadratic
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicExtensionChoice
import Gln.Functoriality.SmallRank.ClassFieldTheory.BrauerGroup.CyclicAlgebra
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Topology
section
open scoped NumberField Pointwise Classical IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F Polynomial IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
theorem small_eps {d : ℕ} (hd : 0 < d) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∃ ε > 0, ((d + 1) * ε) ^ (d : ℝ)⁻¹ * M < δ := by
  set c := δ / M
  have hc : 0 < c := div_pos hδ hM
  refine ⟨c ^ d / (2 * (d + 1)), by positivity, ?_⟩
  have e : ((d : ℝ) + 1) * (c ^ d / (2 * (d + 1))) = c ^ d / 2 := by field_simp
  rw [e]
  have h1 : (c ^ d / 2) ^ (d : ℝ)⁻¹ < (c ^ d) ^ (d : ℝ)⁻¹ :=
    Real.rpow_lt_rpow (by positivity) (by linarith [pow_pos hc d]) (by positivity)
  rw [Real.pow_rpow_inv_natCast hc.le hd.ne'] at h1
  calc (c ^ d / 2) ^ (d : ℝ)⁻¹ * M < c * M := by gcongr
    _ = δ := div_mul_cancel₀ δ hM.ne'
theorem pt_of_root (x : Pt) (g₀ : x.k[X]) (hg₀ : g₀.Monic) (hd : g₀.natDegree ≠ 0) :
    ∃ (y : Pt) (f : x.K →+* y.K), x.IsLocalExtension y ∧ x.IsExt y f ∧ (letI := f.toAlgebra;
      Module.finrank x.K y.K ≤ g₀.natDegree ∧ ∃ β' : y.K, aeval β' (g₀.map (algebraMap x.k x.K)) = 0) := by
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_aeval_eq_zero Qb g₀
    (by rw [degree_eq_natDegree hg₀.ne_zero]; exact_mod_cast hd)
  obtain ⟨k', hk'⟩ : ∃ k' : Fld, k' = IntermediateField.adjoin ℚ ((x.k : Set Qb) ∪ {β₀}) := ⟨_, rfl⟩
  have fdk : FiniteDimensional ℚ k' := by
    rw [hk', IntermediateField.adjoin_union, IntermediateField.adjoin_self]
    have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {β₀}) :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral β₀)
    exact IntermediateField.finiteDimensional_sup _ _
  have hle : x.k ≤ k' := by rw [hk']; exact (IntermediateField.subset_adjoin _ _).trans' Set.subset_union_left
  have hβk : β₀ ∈ k' := by rw [hk']; exact IntermediateField.subset_adjoin _ _ (Set.mem_union_right _ rfl)
  have hdeg : (Gal k').relIndex (Gal x.k) ≤ g₀.natDegree ∧ (Gal k').relIndex (Gal x.k) ≠ 0 := by
    rw [← DefiniteUnitaryGroup.LocalNormsAndGaloisExtensions.deg_ext hle]
    have hk2 : IntermediateField.extendScalars hle = IntermediateField.adjoin x.k ((x.k : Set Qb) ∪ {β₀}) := by
      subst hk'; exact IntermediateField.extendScalars_adjoin _
    have hint := Algebra.IsIntegral.isIntegral (R := x.k) β₀
    have : FiniteDimensional x.k (IntermediateField.adjoin x.k {β₀}) := IntermediateField.adjoin.finiteDimensional hint
    have hle2 : IntermediateField.extendScalars hle ≤ IntermediateField.adjoin x.k {β₀} := by
      rw [hk2, IntermediateField.adjoin_le_iff]
      rintro z (hz | rfl)
      · exact IntermediateField.algebraMap_mem _ (⟨z, hz⟩ : x.k)
      · exact IntermediateField.mem_adjoin_simple_self _ _
    have : FiniteDimensional x.k (IntermediateField.extendScalars hle) :=
      Module.Finite.of_injective (IntermediateField.inclusion hle2).toLinearMap
        (IntermediateField.inclusion hle2).toRingHom.injective
    refine ⟨(IntermediateField.finrank_le_of_le_right hle2).trans ?_, Module.finrank_pos.ne'⟩
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_dvd (minpoly.dvd _ _ hβ₀) hg₀.ne_zero
  obtain ⟨y, hy⟩ : ∃ y : Pt, y = ptP k' fdk x.P x.max := ⟨_, rfl⟩
  have hyk : y.k = k' := by rw [hy]; rfl
  have hxy : x.IsLocalExtension y := by rw [hy]; exact ⟨hle, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext x y hxy
  letI := f.toAlgebra
  refine ⟨y, f, hxy, hf, ?_, algebraMap y.k y.K ⟨β₀, hyk ▸ hβk⟩, ?_⟩
  · rw [locDeg hxy hf, ab_D hxy, Subgroup.inf_relIndex_left, hyk]
    exact (Subgroup.relIndex_le_of_le_right inf_le_right hdeg.2).trans hdeg.1
  · have e : ∀ c : x.k, f (algebraMap x.k x.K c) = algebraMap y.k y.K ⟨c, hyk ▸ hle c.2⟩ :=
      fun c => hf.2 c _ rfl
    have e2 : (algebraMap x.K y.K).comp (algebraMap x.k x.K) =
        (algebraMap y.k y.K).comp (IntermediateField.inclusion (hyk ▸ hle)).toRingHom := RingHom.ext e
    rw [aeval_def, eval₂_map, e2, eval₂_eq_sum_range]
    simp only [RingHom.comp_apply, ← map_pow, ← map_mul, ← map_sum]
    convert map_zero (algebraMap y.k y.K)
    refine Subtype.ext ?_
    simpa [aeval_def, eval₂_eq_sum_range] using hβ₀
theorem krasner_pt (x : Pt) {P : x.K[X]} (hm : P.Monic) (hP : Irreducible P) {n : ℕ} (hdeg : P.natDegree = n)
    (hn : 0 < n) : ∃ (y : Pt) (f : x.K →+* y.K), x.IsLocalExtension y ∧ x.IsExt y f ∧
      (letI := f.toAlgebra; Module.finrank x.K y.K = n ∧ ∃ α : y.K, aeval α P = 0) := by
  let K := x.K
  let Ω := AlgebraicClosure K
  letI : NontriviallyNormedField Ω := spectralNorm.nontriviallyNormedField K Ω
  letI : NormedAlgebra K Ω := spectralNorm.normedAlgebra K Ω
  haveI : IsKrasner K Ω := IsKrasner.of_completeSpace K Ω
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero Ω P
    (by rw [degree_eq_natDegree hm.ne_zero, hdeg]; exact_mod_cast hn.ne')
  have hmin : minpoly K α = P := (minpoly.eq_of_irreducible_of_monic hP hα hm).symm
  let R := (P.aroots Ω).toFinset.erase α
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ α' ∈ R, δ ≤ ‖α - α'‖ := by
    by_cases hR : R.Nonempty
    · refine ⟨R.inf' hR fun α' => ‖α - α'‖, (Finset.lt_inf'_iff hR).2 fun α' h => norm_pos_iff.2
        (sub_ne_zero.2 (Finset.ne_of_mem_erase h).symm), fun α' h => Finset.inf'_le _ h⟩
    · exact ⟨1, one_pos, fun α' h => (hR ⟨α', h⟩).elim⟩
  obtain ⟨ε, hε0, hε⟩ := small_eps (d := P.natDegree) (hdeg ▸ hn) hδ0 (lt_max_of_lt_right one_pos : (0:ℝ) < max ‖α‖ 1)
  obtain ⟨g₀, hg₀m, hg₀d, hg₀c⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := x.k) (L := K) (HeightOneSpectrum.denseRange_algebraMap x.k x.v) hm hε0
  set g := g₀.map (algebraMap x.k K)
  have hgm : g.Monic := hg₀m.map _
  have hgd : g.natDegree = P.natDegree := by rw [natDegree_map, hg₀d]
  obtain ⟨β, hβ, hαβ⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hε0 hα hm hgm hgd hg₀c
    (IsAlgClosed.splits _)
  have hβg : aeval β g = 0 := (mem_aroots.1 hβ).2
  have hint : IsIntegral K β := Algebra.IsIntegral.isIntegral β
  have hαK : α ∈ K⟮β⟯ := IsKrasner.krasner (by rw [hmin]; exact hP.separable) (IsAlgClosed.splits _) hint
    fun α' hc hne => by
      have h1 : aeval α' P = 0 := by rw [← hmin, hc]; exact minpoly.aeval K α'
      have h2 : α' ∈ R := Finset.mem_erase.2 ⟨Ne.symm hne, Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hm.ne_zero, h1⟩)⟩
      exact (hαβ.trans hε).trans_le (hδ α' h2)
  have hβmin : minpoly K β = g := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hgm (minpoly.dvd _ _ hβg) ?_).symm
    have := IntermediateField.adjoin.finiteDimensional hint
    rw [hgd, ← hmin, ← IntermediateField.minpoly_eq ⟨α, hαK⟩, ← IntermediateField.adjoin.finrank hint]
    exact minpoly.natDegree_le _
  obtain ⟨y, f, hxy, hf, hd, β', hβ'⟩ := pt_of_root x g₀ hg₀m (by rw [← hg₀d, hdeg]; exact hn.ne')
  letI := f.toAlgebra
  have hfin : FiniteDimensional x.K y.K := fin_ext hxy.1 hf
  let j : K⟮β⟯ →ₐ[K] y.K := (IntermediateField.adjoin.powerBasis hint).lift β'
    (by rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, hβmin]; exact hβ')
  have h1 : aeval (j ⟨α, hαK⟩) P = 0 := by
    rw [aeval_algHom_apply]
    convert map_zero j
    exact Subtype.ext (by
      rw [ZeroMemClass.coe_zero, show ((aeval (⟨α, hαK⟩ : K⟮β⟯) P : K⟮β⟯) : Ω) = (K⟮β⟯).val (aeval ⟨α, hαK⟩ P) from rfl,
        ← aeval_algHom_apply]; exact hα)
  refine ⟨y, f, hxy, hf, le_antisymm (hd.trans (by rw [← hg₀d, hdeg])) ?_, _, h1⟩
  rw [← hdeg, minpoly.eq_of_irreducible_of_monic hP h1 hm]
  exact minpoly.natDegree_le _
end SimpleTraceFormula.BrauerLocalSplitting
end
section
open scoped NumberField Pointwise Classical TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F Polynomial IsDedekindDomain
namespace SimpleTraceFormula.BrauerLocalSplitting
variable {x : Pt} {n : ℕ} {D : Type} [DivisionRing D] [Algebra x.K D] [FiniteDimensional x.K D]
  [Algebra.IsCentral x.K D]
instance (x : Pt) : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.k x.K).injective
theorem unr_pt (hn : 1 < n) (hd : Module.finrank x.K D = n ^ 2) :
    ∃ z : D, z ^ (x.q ^ n - 1) = 1 ∧ (∀ j, z ^ j = 1 → (x.q ^ n - 1) ∣ j) ∧ (minpoly x.K z).natDegree = n := by
  have := DefiniteUnitaryGroup.properSpace_adicCompletion₂ x.v
  obtain ⟨r⟩ := DefiniteUnitaryGroup.nonempty_residueData_adicCompletion x.v
  have := DefiniteUnitaryGroup.res_fin x.v
  have : Fintype (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.k)) := Fintype.ofFinite _
  obtain ⟨π, hπ⟩ := ex_pi x.v
  obtain ⟨z, h1, h2, h3⟩ := exists_primitiveRoot_natDegree_minpoly_eq (k := x.K) r hn hd (π : x.K) π.ne_zero fun c hc =>
    DefiniteUnitaryGroup.nzpow (by rw [completion_valued_eq_exp_neg_ord₂, hπ]) c hc
  have hc : Fintype.card (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.k)) = x.q := by
    rw [← Nat.card_eq_fintype_card, card_res, Pt.q, ClassFieldsTheory.R.residueCard_eq_absNorm₄ x.ov]
  rw [hc] at h1 h2
  exact ⟨z, h1, h2, h3⟩
theorem hasMatrixRepresentation_cyclotomicPoint {m : ℕ} [NeZero m] (z : D) (hz : z ^ m = 1) (hn0 : 0 < n) (hd : Module.finrank x.K D = n ^ 2)
    (hzn : (minpoly x.K z).natDegree = n) {f : x.K →+* (cyclotomicPoint x m).K} (hf : x.IsExt (cyclotomicPoint x m) f) :
    letI := f.toAlgebra; HasMatrixRepresentation D n (algebraMap x.K (cyclotomicPoint x m).K) := by
  letI := f.toAlgebra
  have hmem : ClassFieldsTheory.R.ze m ∈ (cyclotomicPoint x m).k :=
    (le_sup_right : cyc m ≤ x.k ⊔ cyc m) (IntermediateField.subset_adjoin ℚ _ (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity m).pow_eq_one)
  have hζ : IsPrimitiveRoot (algebraMap (cyclotomicPoint x m).k (cyclotomicPoint x m).K ⟨ClassFieldsTheory.R.ze m, hmem⟩) m :=
    (IsPrimitiveRoot.of_map_of_injective (f := (cyclotomicPoint x m).k.val) (ClassFieldsTheory.R.isPrimitiveRoot_chosenRootOfUnity m) Subtype.val_injective).map_of_injective
      (algebraMap (cyclotomicPoint x m).k (cyclotomicPoint x m).K).injective
  have hint : IsIntegral x.K z := Algebra.IsIntegral.isIntegral z
  set mp := minpoly x.K z
  have hdvd : mp ∣ X ^ m - C 1 := minpoly.dvd _ _ (by simp [hz])
  have hs : (mp.map (algebraMap x.K (cyclotomicPoint x m).K)).Splits :=
    (X_pow_sub_one_splits hζ).of_dvd (X_pow_sub_C_ne_zero (NeZero.pos m) 1)
      (by simpa using Polynomial.map_dvd (algebraMap x.K (cyclotomicPoint x m).K) hdvd)
  obtain ⟨ζ, hζr⟩ := hs.exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree (minpoly.ne_zero hint), hzn]; exact_mod_cast hn0.ne')
  obtain ⟨q₀, hq₀⟩ := DefiniteUnitaryGroup.exists_isReducedCharpoly (A := x.K) (E := x.K) (B := D) hn0 hd ((1 : x.K) ⊗ₜ[x.K] z)
  have hq₀z : aeval z q₀ = 0 := by
    have := DefiniteUnitaryGroup.aeval_reducedCharpoly_eq_zero hn0 hd _ q₀ hq₀
    have e := congrArg (Algebra.TensorProduct.lid x.K D) this
    rw [← aeval_algHom_apply, map_zero] at e
    simpa using e
  have hqd : q₀.natDegree = n := by
    have := congrArg natDegree hq₀.2
    rw [natDegree_pow, LinearMap.charpoly_natDegree, Module.finrank_baseChange, hd, sq] at this
    exact (Nat.eq_of_mul_eq_mul_left hn0 this.symm).symm
  have hqe : q₀ = mp := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hq₀.1 (minpoly.dvd _ _ hq₀z)
    (by rw [hqd, hzn])
  refine eigen hd _ _ (DefiniteUnitaryGroup.isReducedCharpoly_map (Algebra.ofId x.K (cyclotomicPoint x m).K) hq₀) ?_ ζ ?_
  · rw [hqe]; exact (minpoly.irreducible hint).separable.map
  · rw [hqe]; exact hζr
end SimpleTraceFormula.BrauerLocalSplitting
end
