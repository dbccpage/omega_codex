import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.PureTensorIntegrals
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.WeilRepresentationPresentation
open SymplecticTransfer AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F]
theorem norm_toV_le_one_iff (v : Pl F) (q : F) : ‖toV v q‖ ≤ 1 ↔ v.valuation F q ≤ 1 := by
  rw [← mem_int_iff, HeightOneSpectrum.mem_adicCompletionIntegers,
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; rfl
theorem int_of {q : F} (h : ∀ v : Pl F, ‖toV v q‖ ≤ 1) : ∃ a : 𝓞 F, (a : F) = q :=
  HeightOneSpectrum.mem_integers_of_valuation_le_one F q fun v => (norm_toV_le_one_iff v q).1 (h v)
theorem poles (q : F) : {v : Pl F | ¬ ‖toV v q‖ ≤ 1}.Finite := by
  have := (algebraMap F (FiniteAdeleRing (𝓞 F) F) q).2
  refine (Filter.eventually_cofinite.1 this).subset fun v hv h => hv ((mem_int_iff _).1 h)
def eT : AddChar F Circle where
  toFun q := Circle.exp (2 * Real.pi * ((Algebra.trace ℚ F q : ℚ) : ℝ))
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by rw [← Circle.exp_add]; congr 1; simp [mul_add]
theorem eT_eq_one {q : F} : eT q = 1 ↔ ∃ m : ℤ, Algebra.trace ℚ F q = m := by
  change Circle.exp _ = 1 ↔ _
  rw [Circle.exp_eq_one]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have : ((Algebra.trace ℚ F q : ℚ) : ℝ) = m := by
    apply mul_left_cancel₀ (a := 2 * Real.pi) (by positivity); rw [h]; ring
  exact_mod_cast this
theorem eT_int (a : 𝓞 F) : eT (a : F) = 1 := by
  obtain ⟨m, hm⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1
    (Algebra.isIntegral_trace (L := ℚ) a.isIntegral_coe)
  exact eT_eq_one.2 ⟨m, hm.symm⟩
theorem exists_den : ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ q : F, (∀ a : 𝓞 F, eT (q * a) = 1) → ∃ b : 𝓞 F, (b : F) = N * q := by
  classical
  let B := (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (integralBasis F)
  obtain ⟨N, hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) (S := F) B
  refine ⟨N, nonZeroDivisors.coe_ne_zero N, fun q h => ?_⟩
  choose c hc using hN
  choose m hm using fun i => eT_eq_one.1 (h (RingOfIntegers.basis F i))
  refine ⟨∑ i, m i • c i, ?_⟩
  conv_rhs => rw [← B.sum_repr q]
  rw [Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have : B.repr q i = m i := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, integralBasis_apply]; exact hm i
  rw [this]
  have h2 : ((c i : 𝓞 F) : F) = (N : 𝓞 F) * B i := (hc i).trans (Algebra.smul_def _ _)
  simp [h2, Algebra.smul_def]; ring
variable [IsTotallyReal F]
theorem trace_re (q : F) : ((Algebra.trace ℚ F q : ℚ) : ℝ) = ∑ w : InfinitePlace F, re w q := by
  have h := trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := q)
  apply Complex.ofReal_injective
  push_cast
  refine h.trans (Fintype.sum_bijective (fun σ => InfinitePlace.mk σ.toRingHom) ⟨fun a b e => ?_, fun w => ?_⟩ _ _ fun σ => ?_)
  · have r : ∀ φ : F →+* ℂ, (InfinitePlace.mk φ).embedding = φ := fun φ =>
      InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))
    have := congrArg InfinitePlace.embedding e
    simp only [r] at this
    exact AlgHom.coe_ringHom_injective this
  · exact ⟨w.embedding.toRatAlgHom, InfinitePlace.mk_embedding w⟩
  · rw [re, InfinitePlace.embedding_of_isReal_apply,
      InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _))]; rfl
def IsPrincipalPartApprox (v : Pl F) (x : Fv F v) (q : F) : Prop := ‖toV v q - x‖ ≤ 1 ∧ ∀ w, w ≠ v → ‖toV w q‖ ≤ 1
theorem exists_ap (v : Pl F) (x : Fv F v) : ∃ q, IsPrincipalPartApprox v x q := by
  classical
  obtain ⟨q, h1, -, h3⟩ := strong_approx (S0 := {v})
    (fun w => Pi.single (M := fun v => Fv F v) v x w.1) 0 ∅ one_pos
  have a := h1 ⟨v, Finset.mem_singleton_self v⟩
  simp only [Pi.single_eq_same] at a
  refine ⟨q, a, fun w hw => ?_⟩
  have b := h3 ⟨w, by simpa using hw⟩
  rwa [map_zero, sub_zero] at b
theorem ap_eq {v : Pl F} {x : Fv F v} {q q' : F} (h : IsPrincipalPartApprox v x q) (h' : IsPrincipalPartApprox v x q') : eT (-q) = eT (-q') := by
  obtain ⟨a, ha⟩ := int_of (q := q - q') fun w => by
    by_cases e : w = v
    · subst e; simpa using norm_sub_le_of_le_local h.1 h'.1
    · simpa using norm_sub_le_of_le_local (h.2 w e) (h'.2 w e)
  have : -q' = -q + a := by rw [ha]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
def psi (v : Pl F) : AddChar (Fv F v) Circle where
  toFun x := eT (-(exists_ap v x).choose)
  map_zero_eq_one' := by
    rw [ap_eq (exists_ap v 0).choose_spec (q' := 0) ⟨by simp, by simp⟩]; simp
  map_add_eq_mul' x y := by
    have hx := (exists_ap v x).choose_spec
    have hy := (exists_ap v y).choose_spec
    rw [ap_eq (exists_ap v (x + y)).choose_spec (q' := (exists_ap v x).choose + (exists_ap v y).choose)
      ⟨by convert norm_add_le_of_le_local hx.1 hy.1 using 2; rw [map_add]; ring,
        fun w hw => by rw [map_add]; exact norm_add_le_of_le_local (hx.2 w hw) (hy.2 w hw)⟩, neg_add, AddChar.map_add_eq_mul]
theorem psi_eq {v : Pl F} {x : Fv F v} {q : F} (h : IsPrincipalPartApprox v x q) : psi v x = eT (-q) :=
  by
  have := ap_eq (exists_ap v x).choose_spec h
  unfold psi
  rw [AddChar.coe_mk]; exact this
theorem psi_triv (v : Pl F) (x : Fv F v) (h : ‖x‖ ≤ 1) : psi v x = 1 := by
  rw [psi_eq (q := 0) ⟨by simpa using h, by simp⟩]; simp
theorem psi_cont (v : Pl F) : Continuous (psi v) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
  have : y = x + (y - x) := by ring
  rw [this, AddChar.map_add_eq_mul, psi_triv v (y - x) (by simpa [dist_eq_norm] using hy), mul_one]
theorem psi_prod (T : Finset (Pl F)) (q : F) (h : ∀ v ∉ T, ‖toV v q‖ ≤ 1) :
    ∏ v ∈ T, psi v (toV v q) = eT (-q) := by
  classical
  choose r hr using fun v => exists_ap v (toV v q)
  obtain ⟨a, ha⟩ := int_of (q := ∑ v ∈ T, r v - q) fun w => by
    by_cases e : w ∈ T
    · rw [← Finset.add_sum_erase _ _ e, map_sub, map_add, add_sub_right_comm, map_sum]
      exact norm_add_le_of_le_local (hr w).1 (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (Finset.ne_of_mem_erase hv).symm)
    · rw [map_sub, map_sum]
      exact norm_sub_le_of_le_local (norm_sum_le_of_le_local _ _ zero_le_one fun v hv => (hr v).2 w (by rintro rfl; exact e hv)) (h w e)
  have : -q = ∑ v ∈ T, -r v + a := by rw [ha, Finset.sum_neg_distrib]; ring
  rw [this, AddChar.map_add_eq_mul, eT_int, mul_one]
  refine (Finset.prod_congr rfl fun v _ => psi_eq (hr v)).trans ?_
  clear this ha h
  induction T using Finset.induction_on with
  | empty => simp
  | insert v T hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, AddChar.map_add_eq_mul, ih]
theorem psi_bd : ∃ N : 𝓞 F, N ≠ 0 ∧ ∀ (v : Pl F) (x : Fv F v), 1 < ‖x‖ → (∀ y, ‖y‖ ≤ ‖x‖ → psi v y = 1) →
    ‖toV v (N : F)‖ * ‖x‖ ≤ 1 := by
  obtain ⟨N, h0, hN⟩ := exists_den (F := F)
  refine ⟨N, h0, fun v x hx h => ?_⟩
  obtain ⟨q, hq⟩ := exists_ap v x
  have e : ‖toV v q‖ = ‖x‖ := by
    have : toV v q = x + (toV v q - x) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hq.1.trans_lt hx).ne', max_eq_left (hq.1.trans hx.le)]
  obtain ⟨b, hb⟩ := hN q fun a => by
    rw [← neg_neg (q * a), ← psi_eq (v := v) (x := toV v (-(q * a))) ⟨by simp, fun w hw => by
      simpa using mul_le_one₀ (hq.2 w hw) (norm_nonneg _) (norm_toCompletion_integer_le_one a)⟩]
    refine h _ ?_
    rw [map_neg, norm_neg, map_mul, norm_mul, e]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_toCompletion_integer_le_one a)
  rw [← e, ← norm_mul, ← map_mul, ← hb]; exact norm_toCompletion_integer_le_one b
theorem psi_ne (v : Pl F) : psi v ≠ 1 := fun h => by
  obtain ⟨N, h0, hN⟩ := psi_bd (F := F)
  have p : 0 < ‖toV v (N : F)‖ := norm_pos_iff.2 (by simpa using h0)
  obtain ⟨x, hx⟩ := NormedField.exists_lt_norm (Fv F v) (max 1 ‖toV v (N : F)‖⁻¹)
  have := hN v x (lt_of_le_of_lt (le_max_left _ _) hx) (by simp [h])
  have h2 := (inv_lt_iff_one_lt_mul₀' p).1 (lt_of_le_of_lt (le_max_right _ _) hx)
  linarith
theorem psi_unram : ∀ᶠ v in cofinite, Unram v (psi (F := F) v) := by
  obtain ⟨N, h0, hN⟩ := psi_bd (F := F)
  filter_upwards [(poles (N : F)⁻¹).compl_mem_cofinite] with v hv
  refine ⟨psi_triv v, ?_⟩
  by_contra! e
  have p : 0 < ‖toV v (N : F)‖ := norm_pos_iff.2 (by simpa using h0)
  have hx : ‖(unif v ^ (-1 : ℤ)).val‖ = qv v := by rw [norm_unif_zpow]; simp
  have := hN v _ (hx ▸ one_lt_residueCard₇ v) (hx ▸ e)
  rw [hx] at this
  have h1 : ‖toV v (N : F)‖⁻¹ ≤ 1 := by simpa using hv
  have := (inv_le_one₀ p).1 h1
  nlinarith [one_lt_residueCard₇ v]
theorem eT_coe (q : F) : Complex.exp (2 * Real.pi * Complex.I * (∑ w : InfinitePlace F, 1 * re w q : ℝ)) = eT q := by
  change _ = ((Circle.exp _ : Circle) : ℂ)
  rw [Circle.coe_exp, trace_re]; congr 1; simp; ring
theorem coe_prod {ι : Type} (s : Finset ι) (f : ι → Circle) : ((∏ i ∈ s, f i : Circle) : ℂ) = ∏ i ∈ s, (f i : ℂ) :=
  map_prod Circle.coeHom f s
theorem nonempty_global_additive_character (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) :
    Nonempty (GlobalAddCharacter F S0) := by
  classical
  refine ⟨{ α := fun _ => 1, ψS := fun v => psi v.1, cont := fun v => psi_cont _, triv := fun q hq => ?_,
            loc := fun v => psi v.1, loc_cont := fun v => psi_cont _, loc_triv := fun v => psi_triv _,
            prod := fun q => ?_, ne := fun v => psi_ne _, neR := fun _ => one_ne_zero,
            neS := fun v => psi_ne _,
            unram := Subtype.val_injective.tendsto_cofinite.eventually psi_unram }⟩
  · rw [eT_coe, ← coe_prod, Finset.prod_coe_sort S0 (fun v => psi v (toV v q)),
      psi_prod S0 q fun v hv => GlobalWeilRepresentation.mem_sIntegers_iff₂.1 hq ⟨v, hv⟩, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]; simp
  · let T := (poles q).toFinset \ S0
    have h := psi_prod (S0 ∪ T) q fun v hv => by
      by_contra e
      by_cases s : v ∈ S0
      · exact hv (Finset.mem_union_left _ s)
      · exact hv (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 e, s⟩))
    rw [Finset.prod_union Finset.disjoint_sdiff] at h
    rw [finprod_eq_prod_of_mulSupport_subset (s := T.subtype _) _ fun v hv => by
      by_contra e
      have : ‖toV v.1 q‖ ≤ 1 := by
        by_contra e'
        exact e (Finset.mem_subtype.2 (Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 e', v.2⟩))
      simp [psi_triv _ _ this] at hv]
    rw [Psi.f, eT_coe, ← h, ← coe_prod, ← coe_prod, Finset.prod_coe_sort S0 (fun v => psi v (toV v (-q))),
      Finset.prod_subtype_of_mem (fun v => psi v (toV v q)) (fun v hv => (Finset.mem_sdiff.1 hv).2), ← Circle.coe_mul,
      mul_right_comm, ← Finset.prod_mul_distrib]
    simp [← AddChar.map_add_eq_mul]
end LocalHarmonicAnalysis.WeilRepresentationPresentation
