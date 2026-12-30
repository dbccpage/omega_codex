import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Embeddings
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.FiniteIwasawaMinors
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section
variable {K ι : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [BorelSpace K] (μ : Measure K) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] [Fintype ι]
  {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  [∀ i, SecondCountableTopology (G i)] [∀ i, T2Space (G i)]
theorem mp_pi (p : K →* ∀ i, G i) (hc : Continuous p) (hs : Function.Surjective p) :
    MeasurePreserving p μ (Measure.pi fun i => normalizedHaar (G i) Set.univ) :=
  MonoidHom.measurePreserving hc hs (by simp)
theorem integral_prod_hom (p : K →* ∀ i, G i) (hc : Continuous p) (hs : Function.Surjective p)
    (f : ∀ i, G i → ℂ) (hf : ∀ i, Continuous (f i)) :
    ∫ k, ∏ i, f i (p k i) ∂μ = ∏ i, ∫ g, f i g ∂normalizedHaar (G i) Set.univ := by
  rw [← integral_fintype_prod_eq_prod, ← (mp_pi μ p hc hs).map_eq, integral_map hc.aemeasurable]
  exact (continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)).aestronglyMeasurable
theorem lintegral_prod_hom (p : K →* ∀ i, G i) (hc : Continuous p) (hs : Function.Surjective p)
    (f : ∀ i, G i → ℂ) (hf : ∀ i, Continuous (f i)) :
    ∫⁻ k, ∏ i, ‖f i (p k i)‖ₑ ∂μ = ∏ i, ∫⁻ g, ‖f i g‖ₑ ∂normalizedHaar (G i) Set.univ := by
  have h1 : ∀ i, Integrable (f i) (normalizedHaar (G i) Set.univ) := fun i =>
    (hf i).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 : Continuous fun x : ∀ i, G i => ∏ i, f i (x i) :=
    continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
  have e := (mp_pi μ p hc hs).lintegral_comp h2.enorm.measurable
  simp only [← ofReal_integral_norm_eq_lintegral_enorm (h1 _)]
  rw [← ofReal_integral_norm_eq_lintegral_enorm
    (h2.integrable_of_hasCompactSupport (.of_compactSpace _))] at e
  simp only [norm_prod] at e
  rw [integral_fintype_prod_eq_prod (fun i x => ‖f i x‖),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => norm_nonneg _] at e
  rw [← e]
  simp [enorm, nnnorm_prod]
end
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def KfTo (T : Finset (Pf F S0)) : Kf S0 n →* ∀ v : T, Kv n v.1.1 where
  toFun k v := ⟨spMap (finiteAdeleEval v.1) k.1, mem_Kf.1 k.2 v.1⟩
  map_one' := funext fun _ => Subtype.ext (symplecticMapHom _).map_one
  map_mul' _ _ := funext fun _ => Subtype.ext (spMap_mul _ _ _)
theorem KfTo_cont (T : Finset (Pf F S0)) : Continuous (KfTo (n := n) T) :=
  continuous_pi fun v => ((spMap_cont (continuous_finiteAdeleEval v.1)).comp continuous_subtype_val).subtype_mk _
theorem KfTo_surj (T : Finset (Pf F S0)) : Function.Surjective (KfTo (n := n) T) := fun x => by
  classical
  have h : ∀ v : Pf F S0, (if h : v ∈ T then (x ⟨v, h⟩).1 else 1) ∈ Kv n v.1 := fun v => by
    split_ifs with h; exacts [(x ⟨v, h⟩).2, one_mem _]
  obtain ⟨g, hg⟩ := exists_finiteAdelicSp_map_eq _ (.of_forall h)
  exact ⟨⟨g, mem_Kf.2 fun v => hg v ▸ h v⟩, funext fun v => Subtype.ext ((hg v).trans (dif_pos v.2))⟩
theorem integral_Kf (μ : Measure (Kf (F := F) S0 n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (T : Finset (Pf F S0)) (f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ)
    (hf : ∀ v ∈ T, Continuous fun k : Kv n v.1 => f v k) :
    ∫ k, ∏ v ∈ T, f v (spMap (finiteAdeleEval v) k.1) ∂μ = ∏ v ∈ T, ∫ k : Kv n v.1, f v k ∂normalizedHaar _ Set.univ := by
  simp only [← Finset.prod_coe_sort T]
  exact integral_prod_hom μ (KfTo T) (KfTo_cont T) (KfTo_surj T) (fun v k => f v k) fun v => hf v v.2
theorem lintegral_Kf (μ : Measure (Kf (F := F) S0 n)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (T : Finset (Pf F S0)) (f : ∀ v : Pf F S0, Sp n (Fv F v.1) → ℂ)
    (hf : ∀ v ∈ T, Continuous fun k : Kv n v.1 => f v k) :
    ∫⁻ k, ∏ v ∈ T, ‖f v (spMap (finiteAdeleEval v) k.1)‖ₑ ∂μ =
      ∏ v ∈ T, ∫⁻ k : Kv n v.1, ‖f v k‖ₑ ∂normalizedHaar _ Set.univ := by
  simp only [← Finset.prod_coe_sort T]
  exact lintegral_prod_hom μ (KfTo T) (KfTo_cont T) (KfTo_surj T) (fun v k => f v k) fun v => hf v v.2
def adelicRadicalSpProdEquiv (S0 : Finset (Pl F)) (wt : Fin n ⊕ Fin n → ℤ) : adelicUnipotentRadicalSp S0 wt ≃ₜ*
    ((InfinitePlace F → unipotentRadicalSp wt ℝ) × ((v : S0) → unipotentRadicalSp wt (Fv F v.1))) × unipotentRadicalSp wt (Af F S0) where
  toFun g := ((fun w => ⟨g.1.1.1 w, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 g.2).1 w⟩, fun v => ⟨g.1.1.2 v, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 g.2).2.1 v⟩),
    ⟨g.1.2, (mem_adelicRadicalSp_iff_unipotentRadicalSp.1 g.2).2.2⟩)
  invFun x := ⟨((fun w => x.1.1 w, fun v => x.1.2 v), x.2),
    mem_adelicRadicalSp_iff_unipotentRadicalSp.2 ⟨fun w => (x.1.1 w).2, fun v => (x.1.2 v).2, x.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem adelicRadicalSpProdEquiv_symm_val (wt : Fin n ⊕ Fin n → ℤ) (x) : ((adelicRadicalSpProdEquiv (F := F) S0 wt).symm x).1 =
    ((fun w => (x.1.1 w).1, fun v => (x.1.2 v).1), x.2.1) := rfl
theorem haar_adelicRadicalSp (wt : Fin n ⊕ Fin n → ℤ) (ν : Measure (adelicUnipotentRadicalSp (F := F) S0 wt)) [ν.IsHaarMeasure]
    (ν1 : InfinitePlace F → Measure (unipotentRadicalSp wt ℝ)) (ν2 : (v : S0) → Measure (unipotentRadicalSp wt (Fv F v.1)))
    (ν3 : Measure (unipotentRadicalSp wt (Af F S0))) [∀ w, (ν1 w).IsHaarMeasure] [∀ v, (ν2 v).IsHaarMeasure]
    [ν3.IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧
      ν = c • (((Measure.pi ν1).prod (Measure.pi ν2)).prod ν3).map (adelicRadicalSpProdEquiv S0 wt).symm :=
  have : (Measure.pi ν1).IsHaarMeasure := inferInstance
  have : (Measure.pi ν2).IsHaarMeasure := inferInstance
  have := prod.instIsHaarMeasure (Measure.pi ν1) (Measure.pi ν2)
  have := prod.instIsHaarMeasure ((Measure.pi ν1).prod (Measure.pi ν2)) ν3
  have := (adelicRadicalSpProdEquiv S0 wt).symm.isHaarMeasure_map (((Measure.pi ν1).prod (Measure.pi ν2)).prod ν3)
  haar_eq_smul _ _
theorem haar_localProductGroup_eq_smul_prod (μ : Measure (SAdicSymplecticGroup F S0 n)) [μ.IsHaarMeasure] (μ1 : InfinitePlace F → Measure (Sp n ℝ))
    (μ2 : (v : S0) → Measure (Sp n (Fv F v.1))) [∀ w, (μ1 w).IsHaarMeasure]
    [∀ v, (μ2 v).IsHaarMeasure] : ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • (Measure.pi μ1).prod (Measure.pi μ2) :=
  have : (Measure.pi μ1).IsHaarMeasure := inferInstance
  have : (Measure.pi μ2).IsHaarMeasure := inferInstance
  have := prod.instIsHaarMeasure (Measure.pi μ1) (Measure.pi μ2)
  haar_eq_smul _ _
omit [IsTotallyReal F]
def completionAbsoluteValue (v : Pl F) : AbsoluteValue (Fv F v) ℝ :=
  ⟨⟨norm, norm_mul⟩, norm_nonneg, fun _ => norm_eq_zero, norm_add_le⟩
theorem completionAbsoluteValue_apply {v : Pl F} (x : Fv F v) : completionAbsoluteValue v x = ‖x‖ := rfl
theorem isNonarchimedean_completionAbsoluteValue (v : Pl F) : IsNonarchimedean (completionAbsoluteValue v) := fun a b => by
  simp only [completionAbsoluteValue_apply]; exact IsUltrametricDist.norm_add_le_max a b
theorem iwasawa_decomposition_symplectic_local {v : Pl F} (g : Sp n (Fv F v)) :
    ∃ x ∈ unipotentRadicalSp (wtB n) (Fv F v), ∃ μ, ∃ k ∈ Kv n v, g = x * mS (tμ n v μ) * k := by
  obtain ⟨x, t, k, hx, ht, hk, hk1, e⟩ := exists_iwasawa_decomposition_sp (isNonarchimedean_completionAbsoluteValue v) two_ne_zero g.2
  have hk2 : (⟨k, hk⟩ : Sp n (Fv F v)) ∈ Kv n v := mem_integralSp_iff.2 fun i j => (completionAbsoluteValue_apply _).symm.trans_le (hk1 i j)
  obtain ⟨y, hy, rfl⟩ := inMaximalUnipotent_iff_exists_mem_borelRadical.1 hx
  have hd : t.val = diagonal fun i => t.val i i := by
    ext i j; by_cases h : i = j
    · simp [h]
    · rw [ht i j h, diagonal_apply_ne _ h]
  have h0 : ∀ i, t.val i i ≠ 0 := fun i hi => t.det_ne_zero (by
    rw [hd, det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  obtain ⟨μ, k', hk', e'⟩ := exists_diagonal_eq_uniformizerPow_mul_integral fun i => Units.mk0 _ (h0 i)
  have e2 : t = tμ n v μ * k' := (Units.ext hd).trans e'
  refine ⟨y, hy, μ, mS k' * ⟨k, hk⟩, mul_mem (siegelLevi_mem_Kv_iff.2 hk') hk2, ?_⟩
  rw [← mul_assoc, mul_assoc y, ← siegelLevi_mul, ← e2]
  refine Subtype.ext (e.trans ?_)
  rw [mM_eq_siegelLevi_val, Submonoid.coe_mul, Submonoid.coe_mul]
theorem iwasawa_Siegel {v : Pl F} (g : Sp n (Fv F v)) : ∃ a b, ∃ k ∈ Kv n v, g = mS a * nS b * k := by
  obtain ⟨x, hx, μ, k, hk, rfl⟩ := iwasawa_decomposition_symplectic_local g
  obtain ⟨u, b, -, rfl⟩ := mem_borelRadical_iff_levi_mul_unipotent.1 hx
  exact ⟨u * tμ n v μ, _, k, hk, by rw [mul_assoc (mS u), siegelUnipotent_mul_siegelLevi, ← mul_assoc, ← siegelLevi_mul]⟩
theorem qv_eq_residueChar_pow (v : Pl F) : ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ qv v = (p ^ a : ℕ) ∧
    (p : 𝓞 F) ∈ v.asIdeal := by
  have : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  obtain ⟨p, hc, a, hp, e⟩ := FiniteField.card' (𝓞 F ⧸ v.asIdeal)
  refine ⟨p, a, hp, a.2, by rw [residueCard_eq_card_quotient₂, Nat.card_eq_fintype_card, e], ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
instance infPl : Infinite (Pl F) := by
  by_contra h
  have := not_infinite_iff_finite.1 h
  exact DirichletSeriesPositivity.primes_not_summable F Summable.of_finite
theorem exists_two_places {P : Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∃ v v', P v ∧ P v' ∧
    ∃ p p' a b : ℕ, p.Prime ∧ p'.Prime ∧ p ≠ p' ∧ 0 < a ∧ 0 < b ∧ qv v = (p ^ a : ℕ) ∧
      qv v' = (p' ^ b : ℕ) := by
  obtain ⟨v, hv⟩ := h.exists
  obtain ⟨p, a, hp, ha, e, -⟩ := qv_eq_residueChar_pow v
  have h1 : ∀ᶠ v' : Pl F in cofinite, (p : 𝓞 F) ∉ v'.asIdeal := by
    have := Ideal.finite_factors (I := Ideal.span {(p : 𝓞 F)}) (by simpa using hp.ne_zero)
    simpa [Filter.eventually_cofinite, Ideal.dvd_span_singleton] using this
  obtain ⟨v', hv', h2⟩ := (h.and h1).exists
  obtain ⟨p', b, hp', hb, e', h3⟩ := qv_eq_residueChar_pow v'
  exact ⟨v, v', hv, hv', p, p', a, b, hp, hp', fun e => h2 (e ▸ h3), ha, hb, e, e'⟩
theorem exists_two_places_distinct_residue_char {S0 : Finset (Pl F)} {P : {v : Pl F // v ∉ S0} → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∃ v v', P v ∧ P v' ∧ ∃ p p' a b : ℕ, p.Prime ∧ p'.Prime ∧ p ≠ p' ∧ 0 < a ∧ 0 < b ∧
      qv v.1 = (p ^ a : ℕ) ∧ qv v'.1 = (p' ^ b : ℕ) := by
  have : ∀ᶠ v : Pl F in cofinite, ∃ hv : v ∉ S0, P ⟨v, hv⟩ := by
    refine (S0.finite_toSet.union ((Filter.eventually_cofinite.1 h).image Subtype.val)).subset fun v hv => ?_
    by_cases h0 : v ∈ S0
    · exact .inl h0
    · exact .inr ⟨⟨v, h0⟩, fun a => hv ⟨h0, a⟩, rfl⟩
  obtain ⟨v, v', ⟨a, b⟩, ⟨a', b'⟩, c⟩ := exists_two_places this
  exact ⟨⟨v, a⟩, ⟨v', a'⟩, b, b', c⟩
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
section
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] (μ : Measure H) [μ.IsHaarMeasure]
theorem mod_eq_one_iff (g : H) : modularCharacter g = 1 ↔ μ.map (· * g) = μ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [map_right_mul_eq_modularCharacterFun_smul, show modularCharacterFun g = 1 from h, one_smul]
  · change modularCharacterFun g = 1
    rw [modularCharacterFun_eq_haarScalarFactor μ]; simp only [h, haarScalarFactor_self]
theorem mod_compactOpen {K : Subgroup H} (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H))
    {k : H} (hk : k ∈ K) : modularCharacter k = 1 :=
  (mod_eq_one_iff haar k).2 (haar_right_of_mem _ hc ho hk)
theorem mod_central {z : H} (hz : ∀ g, g * z = z * g) : modularCharacter z = 1 :=
  (mod_eq_one_iff haar z).2 (by simp only [hz]; exact map_mul_left_eq_self _ z)
theorem right_of_mod (h : ∀ g : H, modularCharacter g = 1) : μ.IsMulRightInvariant :=
  ⟨fun g => (mod_eq_one_iff μ g).1 (h g)⟩
theorem right_of_union (h : ∀ g : H, ∃ K : Subgroup H, IsCompact (K : Set H) ∧ IsOpen (K : Set H) ∧
    g ∈ K) : μ.IsMulRightInvariant :=
  ⟨fun g => let ⟨_, a, b, c⟩ := h g; haar_right_of_mem μ a b c⟩
theorem right_of_conj {K U : Subgroup H} (hc : IsCompact (K : Set H)) (ho : IsOpen (K : Set H))
    (hU : IsClosed (U : Set H)) (h : ∀ u ∈ U, ∃ t, t * u * t⁻¹ ∈ K) (ν : Measure U)
    [ν.IsHaarMeasure] : ν.IsMulRightInvariant := by
  have := locallyCompactSpace_closed_subgroup hU
  refine right_of_union ν fun u => ?_
  obtain ⟨t, ht⟩ := h u.1 u.2
  let e := (Homeomorph.mulLeft t).trans (Homeomorph.mulRight t⁻¹)
  exact ⟨(K.comap (MulAut.conj t).toMonoidHom).subgroupOf U,
    (e.isClosedEmbedding.comp hU.isClosedEmbedding_subtypeVal).isCompact_preimage hc,
    ho.preimage (e.continuous.comp continuous_subtype_val), ht⟩
end
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem char_triv_GL (χ : GL (Fin n) (Fv F v) →* ℝ≥0) (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), χ k = 1)
    (hz : χ (tμ n v fun _ => 1) = 1) (g) : χ g = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show g = 1 from Units.ext (Subsingleton.elim _ _), map_one]
  obtain ⟨k, hk⟩ := exists_norm_zpow g.det_ne_zero
  have e1 := char_K χ.toHomUnits (fun k hk => Units.ext (hK k hk))
    (g := g ^ n * (tμ n v fun _ => 1) ^ k) (by
    have e2 : ∀ g : GL (Fin n) (Fv F v), g.val.det = (GeneralLinearGroup.det g).val := fun _ => rfl
    rw [e2, map_mul, map_pow, map_zpow, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val, ← e2, ← e2, norm_mul, norm_pow, norm_zpow, hk, norm_det_tμ,
      ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← zpow_add₀ (residueCard_ne_zero₄ v)]
    simp [mul_comm])
  have e3 : χ.toHomUnits (tμ n v fun _ => 1) = 1 := Units.ext hz
  rw [map_mul, map_zpow, e3, _root_.one_zpow, mul_one, map_pow] at e1
  have e4 : χ g ^ n = 1 := congrArg Units.val e1
  exact (pow_eq_one_iff_of_nonneg zero_le hn.ne').1 e4
theorem tμ_const_comm (c : ℤ) (g : GL (Fin n) (Fv F v)) :
    g * tμ n v (fun _ => c) = tμ n v (fun _ => c) * g := by
  ext i j; simp [tμ, diagonalGL_val, mul_comm]
instance haar_right_GL (μ : Measure (GL (Fin n) (Fv F v))) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  right_of_mod μ (char_triv_GL _ (fun _ => mod_compactOpen integralGLSubgroup_compact integralGLSubgroup_open)
    (mod_central (tμ_const_comm 1)))
instance haar_inv_GL (μ : Measure (GL (Fin n) (Fv F v))) [μ.IsHaarMeasure] : μ.IsInvInvariant :=
  haar_inv_of_right μ
theorem haar_right_uni {U : Subgroup (GL (Fin n) (Fv F v))} (hU : IsClosed (U : Set (GL (Fin n) (Fv F v))))
    (h : ∀ u ∈ U, UniT u) (ν : Measure U) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  right_of_conj integralGLSubgroup_compact integralGLSubgroup_open hU (fun u hu => let ⟨_, a⟩ := exists_conj_K (h u hu); ⟨_, a⟩) ν
theorem exists_conj_siegelUnipotent_mem_integral (b : Sym n (Fv F v)) :
    ∃ c : ℤ, mS (tμ n v fun _ => c) * nS b * (mS (tμ n v fun _ => c))⁻¹ ∈ Kv n v := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (matrixEntrySupNorm b.1) (one_lt_residueCard₇ v)
  refine ⟨m, ?_⟩
  rw [siegelLevi_conj_siegelUnipotent, siegelUnipotent_mem_Kv_iff]
  intro i j
  have q := residueCard_pos₃ v
  have h1 : ‖b.1 i j‖ ≤ qv v ^ (m : ℤ) := by
    rw [zpow_natCast]
    exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => b.1 i j) i)).trans hm.le
  rw [symCongruence_val, tμ, diagonalGL_val, diagonal_transpose, mul_diagonal, diagonal_mul, norm_mul, norm_mul,
    norm_unif_zpow, mul_right_comm, ← zpow_add₀ q.ne', ← neg_add, _root_.zpow_neg,
    inv_mul_le_iff₀ (zpow_pos q _), mul_one]
  exact h1.trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by omega))
instance haar_isMulRightInvariant_Sp (μ : Measure (Sp n (Fv F v))) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  refine right_of_mod μ fun g => ?_
  let χ : Sp n (Fv F v) →* ℝ≥0 := modularCharacter
  have hK : ∀ k ∈ Kv n v, χ k = 1 := fun _ => mod_compactOpen isCompact_integralSp isOpen_Kv
  have hc : ∀ t x, χ (t * x * t⁻¹) = χ x := fun t x => by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hm : ∀ a, χ (mS a) = 1 := char_triv_GL (χ.comp siegelLeviHom₂) (fun k hk => hK _ (siegelLevi_mem_Kv_iff.2 hk)) (by
    change χ (mS _) = 1
    have e : invTranspose (tμ n v fun _ => 1) = (tμ n v fun _ => 1)⁻¹ := by
      refine Units.ext ?_
      change ((tμ n v fun _ => 1)⁻¹).valᵀ = _
      rw [← tμ_neg, tμ, diagonalGL_val, diagonal_transpose]
    have h1 := congrArg χ (weylElement_mul_siegelLevi (tμ n v fun _ => 1))
    rw [map_mul, map_mul, hK _ weylElement_mem_integralSp, one_mul, mul_one, e] at h1
    refine (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 ?_
    rw [sq]; nth_rw 2 [h1]
    rw [← map_mul, ← siegelLevi_mul, mul_inv_cancel]; exact (χ.comp siegelLeviHom₂).map_one)
  obtain ⟨a, b, k, hk, rfl⟩ := iwasawa_Siegel g
  obtain ⟨c, h⟩ := exists_conj_siegelUnipotent_mem_integral b
  change χ _ = 1
  rw [map_mul, map_mul, hm, hK k hk, ← hc, hK _ h, one_mul, one_mul]
instance haar_isInvInvariant_Sp (μ : Measure (Sp n (Fv F v))) [μ.IsHaarMeasure] : μ.IsInvInvariant :=
  haar_inv_of_right μ
end SymplecticTransfer
end
end
section
end
