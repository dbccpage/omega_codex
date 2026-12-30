import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CyclicBaseChange.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Theorem

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Cyclic
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top GeneralLinearForms.NoTransfers
open GeneralLinearForms.Descent (auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
namespace Std
variable {k : Type} [Field k] [NumberField k] {β : Sys k}

theorem mul {D B L D' B' L'} (h : IsStandard D B L) (h' : IsStandard D' B' L') : IsStandard (D + D') (B + B') (L * L') where
  roots v := ⟨by simpa using add_le_add (h.roots v).1 (h'.roots v).1, fun z hz => (Multiset.mem_add.1 hz).elim ((h.roots v).2 z) ((h'.roots v).2 z)⟩
  unit := (h.unit.and h'.unit).mono fun v e z hz => (Multiset.mem_add.1 hz).elim (e.1 z) (e.2 z)
  euler := ⟨h.euler.1.mul h'.euler.1, fun s hs => by simpa only [Pi.add_apply, Pi.mul_apply, Link.G.eul_add, mul_inv] using (h.euler.2 s hs).mul (h'.euler.2 s hs)⟩
  growth := by
    obtain ⟨b, g⟩ := h.growth
    obtain ⟨b', g'⟩ := h'.growth
    refine ⟨min b b', fun a => ?_⟩
    obtain ⟨C, N, g⟩ := g a
    obtain ⟨C', N', g'⟩ := g' a
    refine ⟨C * C', N + N', fun s ⟨x, y⟩ => ?_⟩
    have := g s ⟨x, y.trans (min_le_left ..)⟩
    exact (norm_mul_le ..).trans ((mul_le_mul this (g' s ⟨x, y.trans (min_le_right ..)⟩) (norm_nonneg _) ((norm_nonneg _).trans this)).trans_eq (by ring))
  shift := by
    obtain ⟨P, a, b, c⟩ := h.shift
    obtain ⟨P', a', b', c'⟩ := h'.shift
    refine ⟨P * P', mul_ne_zero a a', by rw [Polynomial.natDegree_mul a a', b, b', mul_add], fun s => ?_⟩
    simp only [Pi.mul_apply, map_mul, Polynomial.eval_mul]
    exact (mul_mul_mul_comm ..).trans ((congrArg₂ (· * ·) (c s) (c' s)).trans (by ring))

theorem mem {p z} (h : z ∈ inductionToRat β p) : ∃ v, v.under (𝓞 ℚ) = p ∧ ∃ f ≠ 0, q v = q p ^ f ∧ z ^ f ∈ β v := by
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := k) p
  simp only [ind, hT, finsum_mem_coe_finset, Multiset.mem_sum, Multiset.mem_bind, Polynomial.mem_nthRoots ((numberFieldPlaces_aux_holds ℚ k).2.2 _).1] at h
  obtain ⟨v, hv, _, a, rfl⟩ := h
  obtain rfl : v.under (𝓞 ℚ) = p := hT.ge hv
  exact ⟨v, rfl, _, ((numberFieldPlaces_aux_holds ℚ k).2.2 v).1.ne', ((numberFieldPlaces_aux_holds ℚ k).2.2 v).2, a⟩

theorem card {m} (h : ∀ v, (β v).card ≤ m) (p) : (inductionToRat β p).card ≤ m * finrank ℚ k := by
  have := ((s_InducedParameters_St_prj ℚ k p (β + fun v => .replicate (m - (β v).card) 0)).2.2.2.2 m fun v _ => by simp [h v]).2.1
  rw [← inductionToRat, Uniq.ind_add (degs k), Pi.add_apply, Multiset.card_add, mul_comm] at this
  omega

theorem left (h : ∀ v, 0 ∉ β v) (S : Finset (Pl k)) : ∃ b : ℝ, ∀ s : ℂ, s.re ≤ b → 1 ≤ ‖∏ v ∈ S, eulerFactorPolynomial (β v) (qs v s)‖ := by
  have q1 (v : Pl k) : 1 < q v := one_lt_two.trans_le ((numberFieldPlaces_residueCard_holds k).1 v)
  have : ∀ᶠ x : ℝ in atBot, ∀ v ∈ S, ∀ z ∈ (β v).toFinset, 2 ≤ ‖z‖ * q v ^ (-x) := S.eventually_all.2 fun v _ => (Finset.eventually_all _).2 fun z hz =>
    (((tendsto_rpow_atTop_of_base_gt_one _ (q1 v)).comp tendsto_neg_atBot_atTop).const_mul_atTop
      (norm_pos_iff.2 fun e => h v (Multiset.mem_toFinset.1 (e ▸ hz)))).eventually_ge_atTop 2
  refine (eventually_atBot.1 this).imp fun b H s hs => ?_
  rw [norm_prod]
  refine Finset.prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v hv => ?_
  rw [eulerFactorPolynomial, Growth.A.norm_multiset_map_prod₂]
  refine Multiset.prod_induction _ _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
  have a := H _ hs v hv z (Multiset.mem_toFinset.2 hz)
  have := norm_sub_norm_le (z * qs v s) 1
  rw [norm_sub_rev, norm_mul, norm_one, show ‖qs v s‖ = q v ^ (-s.re) from norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans (q1 v)) _] at this
  linarith
end Std
open GeneralLinearForms.Cyclic.Std

theorem s_std : StandardFunctionRules := by
  refine ⟨⟨by simp, by simp, ⟨by fun_prop, fun s _ => by simp [eulerFactorPolynomial]⟩, ⟨0, fun _ => ⟨1, 0, by simp⟩⟩, 1, by simp⟩, fun _ _ _ _ _ _ => mul, fun k _ _ S₂ α m hm r => ?_⟩
  have := s_Ra_adelesLocallyCompact k
  have q0 {F : Type} [Field F] [NumberField F] (v : Pl F) : 0 < q v := two_pos.trans_le ((numberFieldPlaces_residueCard_holds F).1 v)
  obtain ⟨co, sh, -⟩ := Growth.main k
  obtain ⟨S₀, gr⟩ := s_growth k
  obtain ⟨S₁, un⟩ := Steinberg.Places.additiveCharacter_unramified_off_finite (k := k)
  obtain ⟨u, -⟩ := (degs k).inf.exists
  obtain ⟨S, s, s0, s1, s2⟩ : ∃ S : Finset (Pl k), u ∈ S ∧ S₀ ⊆ S ∧ S₁ ⊆ S ∧ S₂ ⊆ S :=
    ⟨insert u (S₀ ∪ S₁ ∪ S₂), by simp, fun v h => by simp [h], fun v h => by simp [h], fun v h => by simp [h]⟩
  obtain ⟨c, gr⟩ := gr S s0
  replace r := r.mono s2
  have ⟨f, n, p⟩ := r
  have eg : Eigen f := (ev_notMem S).mono fun v hv => ⟨_, p v hv⟩
  choose β rt _ using Arcs.LocalZetaIntegralTheory.roots eg
  obtain ⟨a, l, cd⟩ := co.ex f S eg
  obtain ⟨C, C0, H⟩ := sh m hm
  obtain ⟨h, L, st, eq⟩ := H S ⟨u, s⟩ (un S s1) f α β a l n p rt cd
  rw [show lr α = β from ((s_lr k (unr k)).congr _ _ ((ev_notMem S).mono fun v hv => (FunctorialLifts₂.sat_eq (p v hv)).symm)).trans (B.hasRoots (s_lr k (unr k)) f β eg rt).2]
  have h' := fun v => And.intro (h v).1 (h v).2.1
  have pL := Growth.A.part_std h' st
  refine ⟨L, fun v => ⟨card (fun v => (h v).1) v, fun z hz => ?_⟩, ((degs k).down _ (ev_notMem S)).mono fun v hv z hz => ?_,
    ⟨st.1, fun s hs => Link.G.up (fun _ => by simp) (pL.2 s hs)⟩, (left (fun v => (rt v).1) S).imp fun b hb a => ?_,
    .C (C⁻¹ * (∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card)) ^ 2) * ((∑ σ, l σ).map fun z => (.X + .C (z - 1)) * (.X + .C (z - 2))).prod, and_assoc.1 ⟨?_, fun s => ?_⟩⟩
  · obtain ⟨w, -, j, j0, e, hz⟩ := mem hz
    refine ⟨fun z0 => (rt w).1 (by simpa [z0, j0] using hz), lt_of_pow_lt_pow_left₀ j (q0 v).le ?_⟩
    rw [← e, pow_right_comm, ← norm_pow]
    exact (h w).2.1 _ hz
  · obtain ⟨w, e, j, j0, -, hz⟩ := mem hz
    obtain ⟨x, y⟩ := (h w).2.2 (hv w e)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) j0).1 ((norm_pow ..).symm.trans (y _ (x ▸ hz))).le
  · obtain ⟨g, hg⟩ := (allFieldsUnramifiedCharacterRules_holds k).one
    obtain ⟨b', pr⟩ := gr.pair m 1 (ch fun _ => 1) hm ⟨g, (hg u (by simp)).1.symm, fun v _ => hg v (by simp)⟩
    obtain ⟨A, pr⟩ := pr (|a| + |b|)
    obtain ⟨Λ, e, pr⟩ := pr α r
    obtain ⟨A', N, po⟩ := gr.poly m hm α r
    simp only [ch, one_tensor] at e
    obtain rfl := e.uniq (Growth.A.cut h' pL fun v hv => ((h v).2.2 hv).1)
    obtain ⟨j, hj⟩ := exists_nat_ge (|a| + |b| + b')
    refine ⟨|A| * A' ^ j, N * j, fun s ⟨x, y⟩ => ?_⟩
    have z : |s.re| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
    have := pr _ s.im z
    have o := gr.one α s.im
    rw [re_add_im, norm_mul] at this
    refine (le_mul_of_one_le_left (norm_nonneg _) (hb s y)).trans (this.trans ?_)
    rw [mul_assoc, pow_mul, ← mul_pow]
    refine mul_le_mul (le_abs_self _) ((Real.rpow_le_rpow_of_exponent_le o (by push_cast; linarith)).trans ((Real.rpow_natCast _ j).trans_le ?_)) (by positivity) (abs_nonneg _)
    exact pow_le_pow_left₀ (by positivity) (po _) _
  · have m1 (z : ℂ) := (Polynomial.monic_X_add_C (z - 1)).mul (Polynomial.monic_X_add_C (z - 2))
    have c0 : C⁻¹ * (∏ v ∈ S, (q v : ℂ) ^ ((a v : ℤ) - (β v).card)) ^ 2 ≠ 0 :=
      mul_ne_zero (inv_ne_zero C0) (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => zpow_ne_zero _ (ofReal_ne_zero.2 (q0 v).ne')))
    refine ⟨mul_ne_zero (Polynomial.C_ne_zero.2 c0) (Polynomial.monic_multiset_prod_of_monic _ _ fun z _ => m1 z).ne_zero, ?_⟩
    rw [Polynomial.natDegree_C_mul c0, Polynomial.natDegree_multiset_prod_of_monic _ fun P hP => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hP; exact m1 z]
    simp only [Multiset.map_map, Function.comp_def, (Polynomial.monic_X_add_C _).natDegree_mul (Polynomial.monic_X_add_C _), Polynomial.natDegree_X_add_C,
      Multiset.map_const', Multiset.sum_replicate, Growth.A.card_sum_eq_card_embeddings_mul co cd, Embeddings.card, n, smul_eq_mul]
    ring
  · simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_add, Polynomial.eval_X,
      mul_assoc C⁻¹, add_sub_assoc', ← sub_add_eq_add_sub, ← eq s, mul_assoc C, inv_mul_cancel_left₀ C0]

end GeneralLinearForms.Cyclic
