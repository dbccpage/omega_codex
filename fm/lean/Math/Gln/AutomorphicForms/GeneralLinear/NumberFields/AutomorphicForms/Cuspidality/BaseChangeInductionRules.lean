import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Cuspidality.CuspidalSumPairings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.FrobeniusCycles
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.AsaiPoles
open NumberField Filter
open RamanujanSelberg (Pl RealIsobaricSum Sat)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Cuspidal.Mem
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted GeneralLinearForms.Descent GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (HasResidueDegreeOne)
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E] {γ γ' : Sys K} {δ δ' : Sys E}

variable (E) in
def fib (v : Pl K) : Finset (Pl E) := (s_GodementJacquet_St_fib K E v).choose
theorem mem_fib {v : Pl K} {w : Pl E} : w ∈ fib E v ↔ w.under (𝓞 K) = v := (s_GodementJacquet_St_fib K E v).choose_spec.1 w
theorem deg_pos (w : Pl E) : 0 < w.asIdeal.inertiaDeg (𝓞 K) := ((numberFieldPlaces_aux_holds K E).2.2 w).1
theorem card_fib (v : Pl K) : (fib E v).card ≤ Module.finrank K E := by
  obtain ⟨-, s, p, -⟩ := (s_GodementJacquet_St_fib K E v).choose_spec
  rw [← s, Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun w hw => Nat.mul_pos (p w hw) (deg_pos w)
theorem ev_up {P : Pl K → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w : Pl E in cofinite, P (w.under (𝓞 K)) :=
  (Tendsto.cofinite_of_finite_preimage_singleton fun v => (fib E v).finite_toSet.subset fun _ hw => mem_fib.2 hw).eventually h
theorem ev_down {P : Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ v : Pl K in cofinite, ∀ w : Pl E, w.under (𝓞 K) = v → P w :=
  ((eventually_cofinite.1 h).image fun w => w.under (𝓞 K)).eventually_cofinite_notMem.mono fun _ hv w hw => not_not.1 fun n => hv ⟨w, n, hw⟩

section
variable {N : Type} [Field N] [NumberField N] [Algebra K N] [Algebra E N] [IsScalarTower K E N]
theorem under_under (Q : Pl N) : (Q.under (𝓞 E)).under (𝓞 K) = Q.under (𝓞 K) := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under _)
theorem deg_mul (Q : Pl N) : Q.asIdeal.inertiaDeg (𝓞 K) = (Q.under (𝓞 E)).asIdeal.inertiaDeg (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 E) :=
  Ideal.inertiaDeg_tower (q := Q.asIdeal.under (𝓞 E)) (r := Q.asIdeal)
theorem res_res (γ : Sys K) : res N (res E γ) = res N γ := funext fun Q => by
  simp only [res, under_under, deg_mul (K := K) (E := E) Q, Multiset.map_map, Function.comp, pow_mul]
end

theorem res_congr (h : γ =ᶠ[cofinite] γ') : res E γ =ᶠ[cofinite] res E γ' := (ev_up h).mono fun w hw => by simp only [res, hw]
theorem res_add (γ γ' : Sys K) : res E (γ + γ') = res E γ + res E γ' := funext fun w => by simp [res]
theorem res_zero : res E (0 : Sys K) = 0 := funext fun w => by simp [res]
theorem baseChange_rankOneSystem (e : Pl K → ℂ) : res E (ch e) = ch (characterBaseChange E e) := funext fun w => by simp [res, ch, characterBaseChange]
theorem res_one : res E (ch 1 : Sys K) = ch 1 := funext fun w => by simp [res, ch]
theorem res_tw (γ : Sys K) (e : Pl K → ℂ) : res E (tw γ e) = tw (res E γ) (characterBaseChange E e) := funext fun w => by simp [res, tw, characterBaseChange, mul_pow]
theorem res_tw_norms {e : Pl K → ℂ} (h : OnNorms K E e) (γ : Sys K) : res E (tw γ e) =ᶠ[cofinite] res E γ := by
  rw [res_tw]; exact (tw_congr .rfl (rankOneSystem_congr.1 (baseChange_rankOneSystem (E := E) e ▸ h.2))).trans (by rw [tw_one])
theorem ai_eq_sum_bind_nthRoots (δ : Sys E) (v : Pl K) : automorphicInduction K E δ v = ∑ w ∈ fib E v, (δ w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K))) := by
  rw [automorphicInduction, WhittakerExponentBound.ind, show {w : Pl E | w.under (𝓞 K) = v} = ↑(fib E v) from Set.ext fun w => mem_fib.symm, finsum_mem_coe_finset]
theorem automorphicInduction_congr (h : δ =ᶠ[cofinite] δ') : automorphicInduction K E δ =ᶠ[cofinite] automorphicInduction K E δ' := (ev_down h).mono fun v hv => by
  rw [ai_eq_sum_bind_nthRoots, ai_eq_sum_bind_nthRoots]; exact Finset.sum_congr rfl fun w hw => by rw [hv w (mem_fib.1 hw)]
theorem compatible_with_add (δ δ' : Sys E) : automorphicInduction K E (δ + δ') = automorphicInduction K E δ + automorphicInduction K E δ' := funext fun v => by
  simp only [ai_eq_sum_bind_nthRoots, Pi.add_apply, Multiset.add_bind, Finset.sum_add_distrib]

variable (K) in
def pf (φ : Pl E → ℂ) (v : Pl K) : ℂ := ∑ w ∈ fib E v, if HasResidueDegreeOne K w then φ w else 0
theorem trace_automorphicInduction (δ : Sys E) : LanglandsGroupStatements.tr (automorphicInduction K E δ) = pf K (LanglandsGroupStatements.tr δ) := by
  funext v
  rw [LanglandsGroupStatements.tr, ai_eq_sum_bind_nthRoots, Multiset.sum_sum, pf]
  refine Finset.sum_congr rfl fun w _ => ?_
  have r : ∀ z : ℂ, (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 K)) z).sum = if HasResidueDegreeOne K w then z else 0 := fun z => by
    have := eisenstein_sums_aux_two _ 1 z (deg_pos (K := K) w) one_pos
    simp only [pow_one, Multiset.map_id', Nat.dvd_one] at this
    rw [this]
    by_cases hv : HasResidueDegreeOne K w
    · have e : w.asIdeal.inertiaDeg (𝓞 K) = 1 := hv
      simp [hv, e]
    · rw [ite_eq_right hv]; exact ite_eq_right hv
  rw [Multiset.sum_bind]
  simp only [r]
  split_ifs <;> simp [LanglandsGroupStatements.tr]
theorem bounded_pushforward {φ : Pl E → ℂ} (h : Bd φ) : Bd (pf K φ) := by
  obtain ⟨C, hC⟩ := bounded_ite_zero h (HasResidueDegreeOne K)
  refine ⟨Module.finrank K E * |C|, fun v => (norm_sum_le_of_le _ fun w _ => (hC w).trans (le_abs_self C)).trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (card_fib v)) (abs_nonneg C)
theorem mean_pushforward_iff {φ : Pl E → ℂ} (h : Bd φ) (c : ℂ) : HasDirichletMean₂ (pf K φ) c ↔ HasDirichletMean₂ φ c := by
  rw [← hasDirichletMean_degreeOnePlaceSum_iff (T := fib E) (fun _ _ => mem_fib) (degs E) h, ← hasDirichletMean_degreeOnePlaceSum_iff (T := fib K) (fun _ _ => mem_fib) (degs K) (bounded_pushforward h)]
  refine iff_of_eq (congrArg (HasDirichletMean₂ · c) (funext fun u => ?_))
  rw [degreeOnePlaceSum, degreeOnePlaceSum, ← Finset.sum_fiberwise_of_maps_to (s := fib E u) (t := fib K u) (g := fun w => w.under (𝓞 K)) fun w hw => by rw [mem_fib] at hw ⊢; rw [under_under, hw]]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [show (fib E u).filter (fun w => w.under (𝓞 K) = v) = fib E v from Finset.ext fun w => by
    rw [Finset.mem_filter, mem_fib, mem_fib, and_iff_right_iff_imp]; rintro rfl; rw [← under_under (E := K), mem_fib.1 hv], pf, ← Finset.sum_const_zero (s := fib E v), ← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [HasResidueDegreeOne, deg_mul (K := ℚ) (E := K) w, mem_fib.1 hw, mul_eq_one, ite_and, Finset.sum_const_zero]
theorem tr_res (γ : Sys K) {w : Pl E} (h : HasResidueDegreeOne K w) : LanglandsGroupStatements.tr (res E γ) w = LanglandsGroupStatements.tr γ (w.under (𝓞 K)) := by
  simp [LanglandsGroupStatements.tr, res, show w.asIdeal.inertiaDeg (𝓞 K) = 1 from h]
theorem trace_automorphicInduction_baseChange (γ : Sys K) : LanglandsGroupStatements.tr (automorphicInduction K E (res E γ)) = LanglandsGroupStatements.tr γ * LanglandsGroupStatements.tr (automorphicInduction K E (ch 1)) := funext fun v => by
  simp only [trace_automorphicInduction, pf, Pi.mul_apply, Finset.mul_sum, trace_rankOneSystem]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with h
  · simp [tr_res γ h, mem_fib.1 hw]
  · simp
theorem pair_automorphicInduction_iff (h : IsWeaklyAutomorphic δ) (h' : IsWeaklyAutomorphic (res E γ)) (m : ℕ) : Pair (automorphicInduction K E δ) γ m ↔ Pair δ (res E γ) m := by
  rw [Pair, Pair, HasMeanInnerProduct, HasMeanInnerProduct, ← mean_pushforward_iff (K := K) ((bd h).mul (bd h'))]
  refine iff_of_eq (congrArg (HasDirichletMean₂ · _) (funext fun v => ?_))
  simp only [trace_automorphicInduction, pf, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w hw => ?_
  split_ifs with h
  · simp [tr_res γ h, mem_fib.1 hw]
  · simp
theorem pairing_ai_eq_pairing_res (h : IsWeaklyAutomorphic δ) (h' : IsWeaklyAutomorphic (res E γ)) : pr (automorphicInduction K E δ) γ = pr δ (res E γ) := pairing_eq_of_pair ((pair_automorphicInduction_iff h h' _).2 (pair_pairing h h'))
theorem pairing_baseChange₂ (h : IsWeaklyAutomorphic (res E γ)) (h' : IsWeaklyAutomorphic (res E γ')) : pr (res E γ) (res E γ') = pr (automorphicInduction K E (ch 1)) (hom γ' γ) := by
  refine (pairing_eq_of_pair ?_).symm
  have := (pair_automorphicInduction_iff h h' _).2 (pair_pairing h h')
  rw [Pair, HasMeanInnerProduct, trace_automorphicInduction_baseChange] at this
  rw [Pair, HasMeanInnerProduct]
  convert this using 2 with v
  simp only [tr_hom, map_mul, Complex.conj_conj, Pi.mul_apply]; ring
theorem automorphicInduction_one_eq_one_add (h : IsWeaklyAutomorphic (automorphicInduction K E (ch 1))) : ∃ ε : Sys K, IsWeaklyAutomorphic ε ∧ automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + ε ∧ ¬ Member (ch 1) ε := by
  have o := wa_of_cuspidal (isCuspidalSystem_one (K := K))
  have p : pr (ch 1) (automorphicInduction K E (ch 1)) = 1 := by rw [pairing_comm₄, pairing_ai_eq_pairing_res (wa_of_cuspidal isCuspidalSystem_one) (by rw [res_one]; exact wa_of_cuspidal isCuspidalSystem_one), res_one, pairing_self_of_cuspidal isCuspidalSystem_one]
  obtain ⟨-, ε, a, b⟩ := (member_iff isCuspidalSystem_one h).2 (by omega)
  rw [pairing_congr₂ o h .rfl b, pairing_add_right₅ o o a, pairing_self_of_cuspidal isCuspidalSystem_one] at p
  exact ⟨ε, a, b, by rw [member_iff isCuspidalSystem_one a]; omega⟩
theorem pairing_res_res_eq_add (A : CuspidalMembershipRules K) {ε : Sys K} (a : IsWeaklyAutomorphic ε) (b : automorphicInduction K E (ch 1) =ᶠ[cofinite] ch 1 + ε) (g : IsWeaklyAutomorphic γ) (g' : IsWeaklyAutomorphic γ') (h : IsWeaklyAutomorphic (res E γ)) (h' : IsWeaklyAutomorphic (res E γ')) :
    pr (res E γ) (res E γ') = pr γ γ' + pr ε (hom γ' γ) := by
  have o := wa_of_cuspidal (isCuspidalSystem_one (K := K))
  rw [pairing_baseChange₂ h h', ← pairing_congr₂ (o.add a) (cuspidalSum_hom A g' g) b.symm .rfl, pairing_add_left₆ o a (cuspidalSum_hom A g' g), pairing_one_hom g g']

section
variable [IsGalois K E]
theorem moved_eq (σ : Gal(E/K)) (δ : Sys E) : moved σ δ = fun w => δ (Hk.gal σ⁻¹ w) := funext fun w => by rw [moved, Pol.below_eq]
theorem moved_one (δ : Sys E) : moved (1 : Gal(E/K)) δ = δ := by simp only [moved_eq, inv_one, (separating_hecke_characters_galois_statement K E).one]
theorem moved_mul (σ τ : Gal(E/K)) (δ : Sys E) : moved (σ * τ) δ = moved σ (moved τ δ) := by simp only [moved_eq, mul_inv_rev, (separating_hecke_characters_galois_statement K E).mul]
theorem ev_gal (σ : Gal(E/K)) {P : Pl E → Prop} (h : ∀ᶠ w in cofinite, P w) : ∀ᶠ w in cofinite, P (Hk.gal σ w) :=
  (Function.LeftInverse.injective (g := Hk.gal σ⁻¹) fun v => by rw [← (separating_hecke_characters_galois_statement K E).mul, inv_mul_cancel, (separating_hecke_characters_galois_statement K E).one]).tendsto_cofinite.eventually h
theorem moved_congr (σ : Gal(E/K)) (h : δ =ᶠ[cofinite] δ') : moved σ δ =ᶠ[cofinite] moved σ δ' := by
  rw [moved_eq, moved_eq]; exact ev_gal σ⁻¹ h
theorem cuspidal_moved (σ : Gal(E/K)) (h : IsCuspidalSystem δ) : IsCuspidalSystem (moved σ δ) := by
  obtain ⟨S, c, -⟩ := isCuspidalSystem_iff_exists_cus.1 h
  have f := eventually_cofinite.1 (ev_gal σ⁻¹ (ev_notMem S))
  obtain ⟨g, hg⟩ := every_place_aux_one K E σ⁻¹ S f.toFinset δ (fun w hw => not_not.1 (mt f.mem_toFinset.2 hw)) c
  exact moved_eq σ δ ▸ ⟨g, (ev_notMem _).mono hg⟩
theorem cuspidalSum_moved (σ : Gal(E/K)) (h : IsWeaklyAutomorphic δ) : IsWeaklyAutomorphic (moved σ δ) := by
  obtain ⟨r, c, a, b⟩ := fam h
  refine (IsWeaklyAutomorphic.sum Finset.univ _ fun i _ => wa_of_cuspidal (cuspidal_moved σ (a i))).congr (EventuallyEq.trans (.of_eq (funext fun w => ?_)) (moved_congr σ b.symm))
  simp [moved]
theorem moved_res (σ : Gal(E/K)) (γ : Sys K) : moved σ (res E γ) = res E γ := funext fun w => by
  obtain ⟨a, b, -⟩ := (separating_hecke_characters_galois_statement K E).under σ⁻¹ w
  simp only [moved_eq, res, a, show (Hk.gal σ⁻¹ w).asIdeal.inertiaDeg (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 K) from b]
theorem baseChange_automorphicInduction (δ : Sys E) : res E (automorphicInduction K E δ) =ᶠ[cofinite] ∑ σ : Gal(E/K), moved σ δ := by
  refine (s_ExactTransfers_St_mk K E E ⟨AlgHom.id K E⟩).mono fun w hw => (hw δ).trans (Eq.symm ?_)
  rw [Finset.sum_apply]
  refine Fintype.sum_bijective (fun σ : Gal(E/K) => (σ : E →ₐ[K] E)) (algEquivEquivAlgHom K E).bijective _ _ fun σ => ?_
  obtain ⟨_, h⟩ := Proofs₂.ExactTransfers_addG.exists_galois_placeUnder_eq s_PlacesAndEmbeddings_placesAlongEmbeddingTower s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective separating_hecke_characters_galois_statement numberFieldPlaces_aux_holds (σ : E →ₐ[K] E)
  change _ = (δ (below (σ : E →+* E) w)).map (· ^ RecurrencesAndSeparation.gF _ w)
  simp [(h w).2, moved]
end

variable {N : Type} [Field N] [NumberField N] [Algebra K N] [IsGalois K N]
theorem card_emb (x₀ : E →ₐ[K] N) : Fintype.card (E →ₐ[K] N) = Module.finrank K E := AlgHom.card_of_splits K E N fun y => by
  rw [← minpoly.algHom_eq x₀ x₀.injective]; exact Normal.splits inferInstance _
theorem cyc (x₀ : E →ₐ[K] N) (Q : Pl N) (un : ∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → w.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (∀ w : Pl E, w.under (𝓞 K) = Q.under (𝓞 K) → Nat.card {x : E →ₐ[K] N // below x.toRingHom Q = w} = w.asIdeal.inertiaDeg (𝓞 K)) ∧
    ∀ x : E →ₐ[K] N, (below x.toRingHom Q).under (𝓞 K) = Q.under (𝓞 K) ∧ ∀ (σ : Gal(N/K)) (j : ℕ), IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ →
      below (σ.toAlgHom.comp x).toRingHom Q = below x.toRingHom Q ∧ (σ.toAlgHom.comp x = x ↔ (below x.toRingHom Q).asIdeal.inertiaDeg (𝓞 K) ∣ j) := by
  let : MulAction Gal(N/K) (E →ₐ[K] N) := { smul σ x := σ.toAlgHom.comp x, one_smul _ := rfl, mul_smul _ _ _ := rfl }
  have F := s_fr K N
  have p0 := FrobeniusCycles₂.placeNorm_pos₄ (Q.under (𝓞 K))
  obtain ⟨Φ, hΦ⟩ := F.ex Q
  obtain ⟨T, hT, s, -⟩ := s_GodementJacquet_St_fib K E (Q.under (𝓞 K))
  obtain ⟨c, fx⟩ := FrobeniusCycles₂.count (X := E →ₐ[K] N) (Dg := fun j σ => IsFr Q (placeAbsNorm₂ (Q.under (𝓞 K)) ^ j) σ) (Φ := Φ) (w := fun x => below x.toRingHom Q)
    (f := fun w => w.asIdeal.inertiaDeg (𝓞 K)) (T := T) (fun i j σ τ h h' => by rw [pow_add]; exact F.mul Q _ _ σ τ (pow_pos p0 i) h h') (fun i => F.pow Q _ Φ i p0 hΦ)
    (fun w => (hT w).trans ⟨(s_PlacesAndEmbeddings_placesFromEmbeddingsSurjective K E N Q).2 x₀ w, fun ⟨x, e⟩ => e ▸ FrobeniusCycles₂.under Q x⟩)
    (by rw [card_emb x₀, ← s]; exact Finset.sum_congr rfl fun w hw => by rw [un w ((hT w).1 hw), one_mul])
    (fun j σ x h => FrobeniusCycles₂.keep (pow_pos p0 j) h x) fun j σ x h e => FrobeniusCycles₂.dvd h e
  exact ⟨fun w hw => c w ((hT w).2 hw), fun x => ⟨FrobeniusCycles₂.under Q x, fun σ j h => ⟨FrobeniusCycles₂.keep (pow_pos p0 j) h x, FrobeniusCycles₂.dvd h, fx j σ x h⟩⟩⟩
theorem fixed (x₀ : E →ₐ[K] N) : ∀ᶠ v : Pl K in cofinite, ∀ (Q : Pl N) (σ : Gal(N/K)), Q.under (𝓞 K) = v → IsFr Q (placeAbsNorm₂ v) σ →
    (∀ x : E →ₐ[K] N, σ.toAlgHom.comp x = x ↔ HasResidueDegreeOne K (below x.toRingHom Q)) ∧
    ∀ φ : Pl E → ℂ, pf K φ v = ∑ x : E →ₐ[K] N with σ.toAlgHom.comp x = x, φ (below x.toRingHom Q) := by
  refine (ev_down (Proofs₂.SelbergMembership_all.unr (k := K) (K := E) places_over_level_properties)).mono ?_
  rintro _ un Q σ rfl h
  obtain ⟨c, d⟩ := cyc x₀ Q un
  have i : ∀ x : E →ₐ[K] N, σ.toAlgHom.comp x = x ↔ HasResidueDegreeOne K (below x.toRingHom Q) := fun x => ((d x).2 σ 1 (by rwa [pow_one])).2.trans Nat.dvd_one
  refine ⟨i, fun φ => ?_⟩
  simp only [i]
  rw [Finset.sum_filter, pf, ← Finset.sum_fiberwise_of_maps_to' (t := fib E (Q.under (𝓞 K))) (g := fun x : E →ₐ[K] N => below x.toRingHom Q) (fun y _ => mem_fib.2 (d y).1)
    fun w => if HasResidueDegreeOne K w then φ w else 0]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, c w (mem_fib.1 hw)]
  split_ifs with p
  · rw [show w.asIdeal.inertiaDeg (𝓞 K) = 1 from p, one_smul]
  · simp
theorem count : Count := fun K E N _ _ _ _ _ _ _ _ _ ⟨x₀⟩ => (fixed x₀).mono fun v h Q σ a b => by
  simp [trace_automorphicInduction, (h Q σ a b).2, trace_rankOneSystem, Fintype.card_subtype]
end GeneralLinearForms.Cuspidal.Mem
