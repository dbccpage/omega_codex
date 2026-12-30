import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp IsIsomorphicRep Fixes HeckeM)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
namespace TraceProjectionExpansion
open LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Side UpperFieldFiniteness
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_eigenvector_small_support_at_infinity (sf : Soft K n) (smt : SmoothedCuspFormsBounded₂) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {τ : Cusp K (Fin n)}
    (t : Triv c τ) {W₀ : Set (ArchimedeanGL₄ K n)} (hW₀ : W₀ ∈ 𝓝 (1 : ArchimedeanGL₄ K n)) : ∃ (a : ArchimedeanGL₄ K n → ℂ) (lam : ℂ), SmI a ∧ lam ≠ 0 ∧
      Function.support (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) ⊆ W₀ ∧ ∃ v ∈ s.Z τ, v ≠ 0 ∧
      Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) v = lam • v := by
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  have B := b K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (B.2.2.1 _).2 ⟨τ, t, rfl⟩
  obtain ⟨x₀, xZ, x0⟩ := (Submodule.ne_bot_iff _).1 hZ.2.1
  let πF := s.π.comp (j2 e) (j2_cont e)
  let πI := s.π.comp (j1 e) (j1_cont e)
  obtain ⟨U₀, hU₀, ap⟩ := JacquetLanglandsIdentity.appr πF x0 (r • m₀)
  obtain ⟨J, o, k, sJ⟩ := sf.tdF U₀ hU₀
  have lf := SmoothConvolutionOperator.doubleCoset_locConstCompact (K := J) o k
  have ch := chr_dcf_one J
  have iF := lf.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lf.2
  have f1 : doubleCosetIndicator₄ J 1 (1 : GF K n) ≠ 0 := by rw [ch.pos 1 J.one_mem]; simp
  have hQ0 : Op πF (r • m₀) (doubleCosetIndicator₄ J 1) x₀ ≠ 0 := ap _ lf.1.continuous lf.2 (fun x => by
      by_cases h : x ∈ J
      · rw [ch.pos x h]; simp
      · rw [ch.neg x h]; simp) f1 (fun x hx => sJ (not_not.1 fun h => hx (ch.neg x h)))
  set Q := Op πF (r • m₀) (doubleCosetIndicator₄ J 1) with hQ
  have c0 := cst_pos (m := r • m₀) lf.1.continuous lf.2 f1
  have sq := ch.op_sq πF iF
  have cpg : ∀ g, Commute (s.p τ) (s.π.L g) := UpperFieldFiniteness.p_comm s sf b hn hc t
  have c5 : Commute (s.p τ) Q := comm_op πF _ (fun g => cpg _) iF
  have px : s.p τ (Q x₀) = Q x₀ := by
    have := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T x₀) c5.eq
    refine this.trans ?_
    show Q (s.p τ x₀) = _
    rw [p_id s xZ]
  have Qx : Q (Q x₀) = (cst (r • m₀) (doubleCosetIndicator₄ J 1) : ℂ) • Q x₀ := congrArg (fun T : s.π.E →L[ℂ] s.π.E => T x₀) sq
  obtain ⟨U₁, hU₁, ap'⟩ := JacquetLanglandsIdentity.appr πI hQ0 (mI K n)
  obtain ⟨V₁, hV₁, V1⟩ := exists_nhds_one_split (inter_mem hU₁ hW₀)
  obtain ⟨W, hW, WU⟩ := exists_nhds_one_split (inter_mem hV₁ (inv_mem_nhds_one _ hV₁))
  obtain ⟨a, sa, ha, pa, a1⟩ := sf.bump W hW
  have pa : JacquetLanglandsIdentity.Pos a := pa
  have ca := (sf.smoothInverse a sa).1
  obtain ⟨cH, sH⟩ := continuous_hasCompactSupport_convolution (mI K n) ca sa.1 ca sa.1
  have pH := pa.cv (m := mI K n) pa
  have H1 := pa.convolution_one_ne_zero (m := mI K n) pa ca sa.1 ca (by simp [a1]) (by simp [a1])
  have su := JacquetLanglandsIdentity.support_convolution_subset_of_mul_mem (m := mI K n) ha ha WU
  have iH := cH.integrable_of_hasCompactSupport (μ := mI K n) sH
  have hS := ap' _ cH sH pH H1 fun x hx => by simpa using (V1 x (su hx).1 1 (mem_of_mem_nhds hV₁)).1
  have sB : Function.support (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) ⊆ W₀ :=
    JacquetLanglandsIdentity.support_convolution_subset_of_mul_mem (fun x hx => ?_) (fun x hx => (su hx).1) fun x hx y hy => (V1 x hx y hy).2
  swap
  · simpa using (su (show cv (mI K n) a a x⁻¹ ≠ 0 by simpa [adj] using hx)).2
  set S := Op πI (mI K n) (cv (mI K n) a a) with hSdef
  have iA := adj_int iH
  have st : star S = Op πI (mI K n) (adj (cv (mI K n) a a)) := (Op_adj πI iH).symm
  have eB : star S * S = Op πI (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) := by
    rw [st, integratedOperator_convolution πI iA iH]
  have hT := T4.ex sf (mI K n) sa
  have cT := hT.cc sf
  have iT := cT.1.integrable_of_hasCompactSupport (μ := mI K n) cT.2
  have cpt : IsCompactOperator (star S * S * Q) := by
    rw [eB]
    have := integratedOperator_tensorTestFunction e hm s.π iT iF
    have k2 := cpt_op sf smt hn hc s hT lf
    exact (congrArg (fun T : s.π.E →L[ℂ] s.π.E => IsCompactOperator T) this).mp k2
  obtain ⟨l, l0, v, v0, pv, ev⟩ := eig_abs c0 (ch.star_op πF iF) sq (p_star s τ) (p_sq s τ)
    (comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iF g) iH) (st ▸ comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iF g) iA)
    (comm_op πI _ (fun g => cpg _) iH) (st ▸ comm_op πI _ (fun g => cpg _) iA) c5 cpt px Qx hS
  refine ⟨a, l, sa, l0, sB, v, pv ▸ p_mem' s τ v, v0, ?_⟩
  rw [eB] at ev
  exact ev
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem pos_of (sf : Soft K n) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {τ : Cusp K (Fin n)} (t : Triv c τ)
    {a : ArchimedeanGL₄ K n → ℂ} (sa : SmI a) {lam : ℂ} (l0 : lam ≠ 0) {v₀ : s.π.E} (vZ : v₀ ∈ s.Z τ) (v0 : v₀ ≠ 0)
    (ev : Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) v₀ = lam • v₀) :
    ∀ (m : ℕ) (T N : Finset (Pl K)) (v : T) (t : SimpleSupercuspidalType v.1 n)
    (U J : ∀ u : Pl K, Subgroup (GLv (Fin n) u)), Disjoint T N → (∀ u, IsCompactOpenSubgroup₄ (U u) ∧ IsCompactOpenSubgroup₄ (J u)) →
    ∀ (τ' : Cusp K (Fin n)) (x : ℂ), Triv c τ' → HasTr (s.p τ' * s.R (ProductTestFunction₃ (wF T N)
      (cvF (mI K n) m fun _ => cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a))
      (fF U v t 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1)) * s.p τ') x →
    0 ≤ x.re ∧ x.im = 0 ∧ (τ' = τ → (∃ l, t.In (τ.loc v.1) l) → (∀ u ∈ T, u ≠ v.1 → Fixes (τ.loc u) (U u)) →
      (∀ u ∈ N, Fixes (τ.loc u) (J u)) → (∀ u ∉ T ∪ N, (τ.loc u).Sph) → x ≠ 0) := by
  intro m T N v tt U J dj hCO τ' x t' tr
  obtain ⟨m₀, _⟩ : ∃ m₀ : Measure (GF K n), IsTwoSidedHaarMeasure m₀ := ⟨Measure.haar, sf.uhF _ inferInstance⟩
  let e := eA (K := K) (n := n)
  obtain ⟨r, r0, hm⟩ := ex_prod e s.μ (mI K n) m₀
  have : NeZero r := ⟨r0⟩
  let πF := s.π.comp (j2 e) (j2_cont e)
  let πI := s.π.comp (j1 e) (j1_cont e)
  let Uu : ∀ u : Pl K, Subgroup (GLv (Fin n) u) :=
    Function.update (fun u => if u ∈ N then J u else U u) v.1 tt.J
  let χu : ∀ u : Pl K, GLv (Fin n) u → ℂ := Function.update (fun _ _ => 1) v.1 tt.χ
  have nT : ∀ u, u ∈ N → u ∉ T := fun u h h' => Finset.disjoint_left.1 dj h' h
  have Uv : Uu v.1 = tt.J := Function.update_self ..
  have χv : χu v.1 = tt.χ := Function.update_self ..
  have Un : ∀ u, u ≠ v.1 → Uu u = if u ∈ N then J u else U u := fun u h => Function.update_of_ne h ..
  have χn : ∀ u, u ≠ v.1 → χu u = fun _ => 1 := fun u h => Function.update_of_ne h ..
  let f := fF U v tt 0 fun u : N => doubleCosetIndicator₄ (J u.1) 1
  let w := wF T N
  have hw : Function.Injective w := by
    rintro (u | u) (u' | u') h
    · exact congrArg _ (Subtype.ext h)
    · have h : u.1 = u'.1 := h
      exact (nT _ u'.2 (h ▸ u.2)).elim
    · have h : u.1 = u'.1 := h
      exact (nT _ u.2 (h.symm ▸ u'.2)).elim
    · exact congrArg _ (Subtype.ext h)
  have ch : ∀ i, Chr (f i) (χu (w i)) (Uu (w i)) ∧ IsLocallyConstantCompactSupport₂ (f i) := by
    rintro (u | u)
    · show Chr (fT U v tt 0 u) (χu u.1) (Uu u.1) ∧ IsLocallyConstantCompactSupport₂ (fT U v tt 0 u)
      by_cases h : u = v
      · subst h
        rw [Uv, χv, fT, Function.update_self]
        exact ⟨chr_ssc_f_zero tt, tt.ty.locConstCompact_typeFunction_zero⟩
      · have h' : u.1 ≠ v.1 := fun e => h (Subtype.ext e)
        rw [Un _ h', χn _ h', if_neg (fun q => nT _ q u.2), fT, Function.update_of_ne h]
        exact ⟨chr_dcf_one _, SmoothConvolutionOperator.doubleCoset_locConstCompact (hCO _).1.1 (hCO _).1.2⟩
    · show Chr (doubleCosetIndicator₄ (J u.1) 1) (χu u.1) (Uu u.1) ∧ IsLocallyConstantCompactSupport₂ (doubleCosetIndicator₄ (J u.1) 1)
      have h' : u.1 ≠ v.1 := fun e => nT _ u.2 (e ▸ v.2)
      rw [Un _ h', χn _ h', if_pos u.2]
      exact ⟨chr_dcf_one _, SmoothConvolutionOperator.doubleCoset_locConstCompact (hCO _).2.1 (hCO _).2.2⟩
  have lΦ := lcc_Ff sf hw fun i => (ch i).2
  have cΦ := character_finiteProductTestFunction (χ := χu) (U := Uu) fun i => (ch i).1
  have iΦ := lΦ.1.continuous.integrable_of_hasCompactSupport (μ := r • m₀) lΦ.2
  have c0 := cst_pos (m := r • m₀) lΦ.1.continuous lΦ.2 (f := FiniteProductTestFunction w f) (by
    rw [cΦ.pos 1 (OpenCompactProductSubgroup w Uu).one_mem]
    have : (∏ i, χu (w i) (cp (w i) (1 : GF K n))) = 1 := Finset.prod_eq_one fun i _ => by
      rw [map_one]; exact (ch i).1.one
    show conj (∏ i, χu (w i) (cp (w i) (1 : GF K n))) ≠ 0
    rw [this]; simp)
  have sq := cΦ.op_sq πF iΦ
  set Q := Op πF (r • m₀) (FiniteProductTestFunction w f) with hQ
  obtain ⟨cH, sH⟩ := continuous_hasCompactSupport_convolution (mI K n) (sf.smoothInverse a sa).1 sa.1 (sf.smoothInverse a sa).1 sa.1
  have iH := cH.integrable_of_hasCompactSupport (μ := mI K n) sH
  set S := Op πI (mI K n) (cv (mI K n) a a) with hSdef
  have iA' := adj_int iH
  have st : star S = Op πI (mI K n) (adj (cv (mI K n) a a)) := (Op_adj πI iH).symm
  have eB : star S * S = Op πI (mI K n) (cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) := by
    rw [st, integratedOperator_convolution πI iA' iH]
  have hT := T4.ex sf (mI K n) sa
  have cT := hT.cc sf
  have iT := cT.1.integrable_of_hasCompactSupport (μ := mI K n) cT.2
  obtain ⟨iA, eA'⟩ := integratedOperator_iterConvolution_eq_pow πI iT m
  have cpg : ∀ g, Commute (s.p τ') (s.π.L g) := UpperFieldFiniteness.p_comm s sf b hn hc t'
  have e3 : s.R (ProductTestFunction₃ w (cvF (mI K n) m fun _ => cv (mI K n) (adj (cv (mI K n) a a)) (cv (mI K n) a a)) f) =
      (star S * S) ^ (m + 1) * Q := by
    have := integratedOperator_tensorTestFunction e hm s.π iA iΦ
    rw [eA', ← eB] at this
    exact this
  have tr' := (congrArg (fun R => HasTr (s.p τ' * R * s.p τ') x) e3).mp tr
  obtain ⟨q1, q2, q3⟩ := pos_abs c0 (cΦ.star_op πF iΦ) sq (p_star s τ')
    (comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iΦ g) iH) (st ▸ comm_op πI Q (fun g => JacquetLanglandsIdentity.comm12 e s.π iΦ g) iA')
    (comm_op πI _ (fun g => cpg _) iH) (st ▸ comm_op πI _ (fun g => cpg _) iA') (m + 1) tr'
  refine ⟨q1, q2, fun e1 hl hu hN hs => ?_⟩
  subst e1
  obtain ⟨y, yZ, y0, e1, e2⟩ := core1 sf b hn hc s iT t ⟨v₀, vZ, v0, ev⟩ (T ∪ N) Uu χu (fun u hu' => by
      by_cases h : u = v.1
      · subst h
        obtain ⟨l, y, y0, h1, -⟩ := hl
        rw [Uv, χv]
        exact ⟨y, y0, h1⟩
      · rw [Un _ h, χn _ h]
        by_cases hn' : u ∈ N
        · rw [if_pos hn']
          obtain ⟨y, y0, h1⟩ := hN u hn'
          exact ⟨y, y0, fun a ha => by simpa using h1 a ha⟩
        · rw [if_neg hn']
          obtain ⟨y, y0, h1⟩ := hu u ((Finset.mem_union.1 hu').resolve_right hn') h
          exact ⟨y, y0, fun a ha => by simpa using h1 a ha⟩) hs
  refine q3 y lam y0 l0 (p_id s yZ) (cΦ.val πF iΦ fun g hg => ?_) ?_
  · have := e2 g (fun u hu' => by
        rcases Finset.mem_union.1 hu' with h | h
        · exact hg.1 (.inl ⟨u, h⟩)
        · exact hg.1 (.inr ⟨u, h⟩)) (fun x hx => hg.2 x (by
        rintro ⟨i | i, rfl⟩
        · exact hx (Finset.mem_union_left _ i.2)
        · exact hx (Finset.mem_union_right _ i.2)))
    refine this.trans (congrArg (· • y) ?_)
    rw [Fintype.prod_sum_type, Finset.prod_union dj]
    exact congrArg₂ (· * ·) (Finset.prod_coe_sort T fun u => χu u (cp u g)).symm
      (Finset.prod_coe_sort N fun u => χu u (cp u g)).symm
  · rw [eB]; exact e1
end TraceProjectionExpansion
theorem pos (ad : SmoothTestFunctionsAdmissible) : PositivitySmallSupport := by
  intro K _ _ n c s hn hc τ t W hW
  have sf := soft K n
  have sm := smoothedCuspFormsBounded_of_adelicGroupProperties soft
  have b := cuspidalSpectrumComparison_of_adelicGroupProperties soft sm
  obtain ⟨W₀, hW₀, cl, sub⟩ := exists_mem_nhds_isClosed_subset hW
  obtain ⟨a, lam, sa, l0, sB, v₀, vZ, v0, ev⟩ := TraceProjectionExpansion.exists_eigenvector_small_support_at_infinity sf sm b hn hc s t hW₀
  refine ⟨_, (ad K n c s hn hc).1 _ (TensorTestFunction.T4.ex sf (mI K n) sa), (closure_minimal sB cl).trans sub, ?_⟩
  intro T N v tt U J dj hCO τ' x t' tr
  exact TraceProjectionExpansion.pos_of sf b hn hc s t sa l0 vZ v0 ev 0 T N v tt U J dj hCO τ' x t' tr
end UnitaryWhittaker.R
