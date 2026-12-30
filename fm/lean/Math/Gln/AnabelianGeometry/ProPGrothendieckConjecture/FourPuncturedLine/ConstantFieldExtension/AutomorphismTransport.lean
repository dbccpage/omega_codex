import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConjugationByMap
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Topology
theorem nf_lt {F F' : Type} [Field F] [Field F'] (J : F →+* F') (V : ValuationSubring F') (z : F) : (V.comap J).valuation z < 1 ↔ V.valuation (J z) < 1 := by
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]
section
variable {k F F' : Type} [Field k] [Field F] [Algebra k F] [Field F'] [Algebra k F'] (φ : F ≃ₐ[k] F') {u : F} {u' : F'} (x : k)
theorem nf_mem (e : φ u = u') {z : F} (m : z ∈ k⟮u⟯) : φ z ∈ k⟮u'⟯ :=
  (adjoin_simple_le_iff (K := k⟮u'⟯.comap φ.toAlgHom)).2 (show φ u ∈ k⟮u'⟯ from e ▸ mem_adjoin_simple_self k _) m
theorem map_cusp_function_eq (e : φ u = u') (i : Fin 4) : φ (cu u (algebraMap k F x) i) = cu u' (algebraMap k F' x) i := by
  fin_cases i <;> simp [cu, e]
theorem nf_set (V : ValuationSubring F) : V.comap (algebraMap k⟮u⟯ F) ∈ {W : ValuationSubring k⟮u⟯ | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k F x) i ∧ W.valuation z < 1} ↔
    ∃ i, V.valuation (cu u (algebraMap k F x) i) < 1 := by
  refine exists_congr fun i => ⟨fun ⟨z, a, b⟩ => a ▸ (nf_lt _ V z).1 b, fun b => ?_⟩
  have m := mem_adjoin_simple_self k u
  have : cu u (algebraMap k F x) i ∈ k⟮u⟯ := by
    fin_cases i
    exacts [m, sub_mem m (one_mem _), inv_mem m, sub_mem m (IntermediateField.algebraMap_mem _ _)]
  exact ⟨⟨_, this⟩, rfl, (nf_lt _ V _).2 b⟩
def nfC (e : φ u = u') : (F' ≃ₐ[k⟮u'⟯] F') →* (F ≃ₐ[k⟮u⟯] F) where
  toFun γ := AlgEquiv.ofRingEquiv (f := φ.toRingEquiv.trans (γ.toRingEquiv.trans φ.symm.toRingEquiv)) fun z =>
    φ.symm_apply_eq.2 (γ.commutes ⟨_, nf_mem φ e z.2⟩)
  map_one' := AlgEquiv.ext φ.symm_apply_apply
  map_mul' a _ := AlgEquiv.ext fun _ => congrArg (fun y => φ.symm (a y)) (φ.apply_symm_apply _).symm
variable {φ}
theorem nf_ap (e : φ u = u') (γ z) : φ (nfC φ e γ z) = γ (φ z) := φ.apply_symm_apply _
theorem nf_inv (e : φ u = u') (γ) : nfC φ e (nfC φ.symm (φ.symm_apply_eq.2 e.symm) γ) = γ :=
  AlgEquiv.ext fun z => (nf_ap (φ.symm_apply_eq.2 e.symm) γ (φ z)).trans (by rw [φ.symm_apply_apply])
theorem nf_cont (e : φ u = u') [Algebra.IsAlgebraic k⟮u'⟯ F'] : Continuous (nfC φ e) :=
  AbsoluteGenusZero.continuous_to_galoisGroup_of_eventually_eq _ fun t z => (AbsoluteGenusZero.eventually_algEquiv_apply_eq₂ t (φ z)).mono fun _ a => congrArg φ.symm a
theorem nf_ge (e : φ u = u') {γ} (m : γ ∈ Ge k⟮u'⟯) : nfC φ e γ ∈ Ge k⟮u⟯ := fun z =>
  φ.symm_apply_eq.2 (m ⟨φ z, IsAlgebraic.algHom φ.toAlgHom z.2⟩)
theorem place_comap_algEquiv₃ {V : ValuationSubring F'} (a : IsPlaceTrivialOnConstants k V) : IsPlaceTrivialOnConstants k (V.comap φ.toRingEquiv.toRingHom) :=
  ⟨fun b => a.1 (eq_top_iff.2 fun z _ => φ.apply_symm_apply z ▸ (b.ge (ValuationSubring.mem_top (φ.symm z)) :)), fun _ b => a.2 _ (IsAlgebraic.algHom φ.toAlgHom b)⟩
theorem nf_in (e : φ u = u') {V : ValuationSubring F'} {γ : F' ≃ₐ[k⟮u'⟯] F'} (a : ∀ z ∈ V, V.valuation (γ z - z) < 1) :
    ∀ z ∈ V.comap φ.toRingEquiv.toRingHom, (V.comap φ.toRingEquiv.toRingHom).valuation (nfC φ e γ z - z) < 1 := fun z m =>
  (nf_lt _ V _).2 (by have := a _ m; rwa [show γ (φ.toRingEquiv.toRingHom z) = φ.toRingEquiv.toRingHom (nfC φ e γ z) from (nf_ap e γ z).symm, ← map_sub] at this)
theorem nf_nu (e : φ u = u') [Algebra.IsAlgebraic k⟮u'⟯ F'] (p : ℕ) (s : Ge k⟮u'⟯) (m : s ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : k⟮u'⟯, z.1 = cu u' (algebraMap k F' x) i ∧ W.valuation z < 1} p) :
    (⟨_, nf_ge e s.2⟩ : Ge k⟮u⟯) ∈ MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : k⟮u⟯, z.1 = cu u (algebraMap k F x) i ∧ W.valuation z < 1} p := by
  let r : Ge k⟮u'⟯ →* Ge k⟮u⟯ := ((nfC φ e).comp (Ge k⟮u'⟯).subtype).codRestrict _ fun s => nf_ge e s.2
  have hs : Function.Surjective r := fun t => ⟨⟨_, nf_ge (φ.symm_apply_eq.2 e.symm) t.2⟩, Subtype.ext (nf_inv e _)⟩
  have hc : Continuous r := ((nf_cont e).comp continuous_subtype_val).subtype_mk _
  rw [MaxProPUnramifiedKernel, Subgroup.mem_sInf] at m ⊢
  rintro U ⟨h1, h2, ⟨n, h3⟩, h4⟩
  refine m (U.comap r) ⟨h1.comap r, h2.preimage hc, ⟨n, by rw [Subgroup.index_comap_of_surjective _ hs, h3]⟩, fun V a b t c => h4 _ (place_comap_algEquiv₃ (φ := φ) a) (fun d => b ?_) _ (nf_in e c)⟩
  exact (nf_set x V).2 (((nf_set x _).1 d).imp fun i f => map_cusp_function_eq φ x e i ▸ (nf_lt _ V _).1 f)
variable {p : ℕ} [Fact p.Prime] {K P E : Type} [Field K] [CharZero K] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] {M : Mx (cy p ℚ K) 0 4 P E} {ε : ℕ → K}
theorem nf_tr (e : φ u = u') [Algebra.IsAlgebraic k⟮u⟯ F] [Algebra.IsAlgebraic k⟮u'⟯ F'] {ι h} (l : IsFourPuncturedLineMap M ε k x u ι h) :
    IsFourPuncturedLineMap M ε k x u' (φ.toRingEquiv.toRingHom.comp ι) (h.comp (nfC φ e)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := l
  have e' : φ.symm u' = u := φ.symm_apply_eq.2 e.symm
  refine ⟨h1.comp (nf_cont e), fun γ z => (congrArg φ (h2 _ z)).trans (nf_ap e γ _), ?_, Subgroup.ext fun s => ?_, fun i => ?_⟩
  · rw [← Subgroup.map_map, ← h3]
    exact congrArg _ (le_antisymm (Subgroup.map_le_iff_le_comap.2 fun _ => nf_ge e) fun s m => ⟨_, nf_ge e' m, nf_inv e s⟩)
  · refine ⟨fun m => ?_, fun m => (h4.ge (nf_nu x e p s m) :)⟩
    have := nf_nu x e' p ⟨_, nf_ge e s.2⟩ (h4.le m)
    rwa [show (⟨_, nf_ge e' (nf_ge e s.2)⟩ : Ge k⟮u'⟯) = s from Subtype.ext (nf_inv e' s.1)] at this
  · obtain ⟨W, γ, q, w1, w2, w3, w4, w5⟩ := h5 i
    refine ⟨_, nfC φ.symm e' γ, q, place_comap_algEquiv₃ (φ := φ.symm) w1, (nf_lt _ W _).2 (by rwa [← map_cusp_function_eq φ.symm x e' i] at w2), nf_in e' w3, (congrArg h (nf_inv e γ)).trans w4, fun n y a => φ.symm.injective ?_⟩
    rw [nf_ap e', w5 n _ (by rw [← map_pow, a, map_cusp_function_eq φ.symm x e']), map_mul]
    exact congrArg (· * _) (φ.symm_apply_apply _).symm
theorem nf_iso [IsAlgClosed F] [IsAlgClosed F'] (t : Transcendental k u) (t' : Transcendental k u') [Algebra.IsAlgebraic k⟮u⟯ F] [Algebra.IsAlgebraic k⟮u'⟯ F'] :
    ∃ φ : F ≃ₐ[k] F', φ u = u' := by
  have : IsAlgClosure k⟮u⟯ F := ⟨‹_›, ‹_›⟩
  have : IsAlgClosure k⟮u'⟯ F' := ⟨‹_›, ‹_›⟩
  let f := (RatFunc.algEquivOfTranscendental u t).symm.trans (RatFunc.algEquivOfTranscendental u' t')
  have a := IsAlgClosure.equivOfEquiv_algebraMap F F' f.toRingEquiv
  refine ⟨AlgEquiv.ofRingEquiv (f := IsAlgClosure.equivOfEquiv F F' f.toRingEquiv) fun c => (a (algebraMap k _ c)).trans (congrArg Subtype.val (f.commutes c)), (a (AdjoinSimple.gen k u)).trans ?_⟩
  simp [f]
theorem nf_g [IsAlgClosure ℚ K] (ι ι' : K →+* F) : ∃ g : K ≃ₐ[ℚ] K, ∀ z, ι (g z) = ι' z := by
  have : CharZero F := (RingHom.charZero_iff ι.injective).1 inferInstance
  let _ := ι.toAlgebra
  have : IsScalarTower ℚ K F := .of_algebraMap_eq fun c => (map_ratCast ι c).symm
  exact ⟨AlgHom.restrictNormal' ι'.toRatAlgHom K, fun z => AlgHom.restrictNormal_commutes ι'.toRatAlgHom K z⟩
theorem nf_lim (a : ℤ_[p]) : Tendsto (fun n => (((PadicInt.toZModPow n a).val : ℕ) : ℤ_[p])) atTop (𝓝 a) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt p1).inv_tendsto_atTop)
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  rw [Pi.inv_apply, ← zpow_natCast, ← zpow_neg, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
  simp
theorem isFourPuncturedLineMap_change_embedding [IsAlgClosure ℚ K] [IsAlgClosed F] [Algebra.IsAlgebraic k⟮u⟯ F] [Pf P] [Pf E] (kp : PreservesCusps M) (ep : IsCompatiblePrimitiveRootSystem₅ p ε) {ι h} (l : IsFourPuncturedLineMap M ε k x u ι h) (ι' : K →+* F) :
    ∃ h', IsFourPuncturedLineMap M ε k x u ι' h' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := l
  obtain ⟨g, hg⟩ := nf_g ι ι'
  obtain ⟨e, rfl⟩ := M.surj g
  have : CharZero F := (RingHom.charZero_iff ι.injective).1 inferInstance
  have : CharZero k := (RingHom.charZero_iff (algebraMap k F).injective).2 inferInstance
  have := isGalois_of_isAlgClosed_of_charZero k⟮u⟯
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have nj : ∀ e q, ∃ s, M.j s = e * M.j q * e⁻¹ := fun e q => (M.ex _).1 (by rw [map_mul, map_mul, (M.ex _).2 ⟨q, rfl⟩, map_inv, mul_one, mul_inv_cancel])
  refine ⟨(MulAut.conj e⁻¹).toMonoidHom.comp h, (continuous_const.mul h1).mul continuous_const, fun γ z => ?_, ?_,
    by rw [MonoidHom.ker_comp_of_injective _ _ (MulEquiv.injective _), h4], fun i => ?_⟩
  · rw [← hg, ← hg, ← h2]
    simp
  · rw [← Subgroup.map_map, h3]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact nj _ q
    · rintro _ ⟨q, rfl⟩
      exact ⟨_, nj e q, by simp [mul_assoc]⟩
  obtain ⟨W, γ, q, w1, w2, w3, w4, w5⟩ := h5 i
  obtain ⟨r, hr⟩ := kp e i
  obtain ⟨s, hs⟩ := nj e⁻¹ (q * r⁻¹)
  let m := fun n => (PadicInt.toZModPow n (cy p ℚ K (M.π e) : ℤ_[p])).val
  obtain ⟨δ, -, hδ⟩ := isCompact_univ.ultrafilter_le_nhds ((Ultrafilter.of atTop).map fun n => γ ^ m n) (by simp)
  have lc : ∀ z, ∀ᶠ n in (Ultrafilter.of atTop : Ultrafilter ℕ), (γ ^ m n) z = δ z := fun z => hδ (AbsoluteGenusZero.eventually_algEquiv_apply_eq₂ δ z)
  refine ⟨W, δ, s, w1, w2, fun z o => ?_, ?_, fun n y o => ?_⟩
  · obtain ⟨n, a⟩ := (lc z).exists
    rw [← a]
    induction m n with
    | zero => simp
    | succ b c =>
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((γ ^ b) z)]
      exact Valuation.map_add_lt _ (w3 _ (sub_add_cancel ((γ ^ b) z) z ▸ add_mem ((W.valuation_le_one_iff _).1 c.le) o)) c
  · have c : Continuous fun a : ℤ_[p] => M.j (q * M.S.c i (ofAdd a) * q⁻¹) := M.j.continuous.comp ((continuous_const.mul ((M.S.c i).continuous.comp continuous_ofAdd)).mul continuous_const)
    have d : h δ = M.j (q * M.S.c i (ofAdd (cy p ℚ K (M.π e) : ℤ_[p])) * q⁻¹) :=
      tendsto_nhds_unique (l := (Ultrafilter.of atTop : Ultrafilter ℕ)) (f := fun n => h (γ ^ m n)) ((h1.tendsto δ).comp (f := fun n => γ ^ m n) hδ) ((((c.tendsto _).comp (nf_lim _)).mono_left (Ultrafilter.of_le _)).congr fun n => by
        show M.j (q * M.S.c i (ofAdd (m n : ℤ_[p])) * q⁻¹) = _
        rw [map_pow, w4, ← map_pow, conj_pow, ← map_pow, ← ofAdd_nsmul, nsmul_one])
    show e⁻¹ * h δ * e⁻¹⁻¹ = _
    simp only [map_mul, map_inv] at hr hs d ⊢
    rw [d, hs, show M.j (M.S.c i (ofAdd 1)) = e⁻¹ * (e * M.j (M.S.c i (ofAdd 1)) * e⁻¹) * e by group, hr]
    group
  · obtain ⟨n', a, b⟩ := ((lc y).and (Ultrafilter.of_le _ (eventually_ge_atTop n))).exists
    have f : γ (ι (ε n)) = ι (ε n) := by rw [← h2, (M.ex _).2 ⟨_, w4.symm⟩]; rfl
    have c : M.π e (ε n) = ε n ^ m n' := cyclotomicCharacter.spec p (n := n') (M.π e).toRingEquiv _ (((ep n).1.pow_eq_one_iff_dvd _).2 (pow_dvd_pow _ b))
    rw [← a, ← hg, c, map_pow]
    induction m n' with
    | zero => simp
    | succ b c => rw [pow_succ', AlgEquiv.mul_apply, c, map_mul, map_pow, f, w5 n y o, pow_succ, mul_assoc]
end
theorem nf_of (p : ℕ) [Fact p.Prime] : IndependenceOfFieldAndEmbedding p := by
  intro K P E _ _ _ _ _ _ _ _ _ M ε _ kp ep k F _ _ _ _ x u ι ⟨_, _, F', _, _, _, u', ι', h, t', _, l⟩ t _
  obtain ⟨φ, e⟩ := nf_iso t' t
  exact isFourPuncturedLineMap_change_embedding x kp ep (nf_tr x e l) ι
end ProPGrothendieck.FourPuncturedLine.Z
