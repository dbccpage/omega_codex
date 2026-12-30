import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TestFunctionLattice

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0 IsPositiveScalarInvariant cv)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)}

theorem exists_mean {j} (hj : IsLatticeEmbedding j) (hn : 0 < n) (N : IwahoriNormaliserMapRules n S) {M α} (K : KernelsHeckeCharacters.Ker M α) (W Q : Subgroup (G k n)) (hQ : IsCompact (Q : Set (G k n)))
    (le : Q ≤ W) (hz : ∀ t, realScalarOfLogDet k n t ∈ W) (hα : Function.support α ⊆ W) {w : Q → ℂ} (cw : Continuous w) (mw : ∀ a b, w (a * b) = w a * w b) :
    ∃ H : G k n → ℂ, Continuous H ∧ HasCompactSupport H ∧ (∀ y, H y ≠ 0 → y ∈ W) ∧ (∀ (κ : Q) y, H y = w κ * H (y * κ)) ∧
      (∀ z y, Near Set.univ 0 M z → H (z * y) = H y) ∧ (∀ x, IsPositiveScalarInvariant (ker j H x)) ∧
      ∀ F : G k n → ℂ, Continuous F → IsPositiveScalarInvariant F → (∀ (κ : Q) y, F (y * κ) = w κ * F y) → ∀ g, ∫ y, H y * F (g * y) ∂Measure.haar = cv α F g := by
  have := N.locallyCompactBorelGroups.1
  have := (everyPlace_unim_holds k n).1
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ
  have : SecondCountableTopology Q := TopologicalSpace.Subtype.secondCountableTopology (Q : Set (G k n))
  have : BorelSpace Q := Subtype.borelSpace (Q : Set (G k n))
  obtain ⟨-, -, cz, mz⟩ := N.zz
  replace mz : ∀ t y, y * realScalarOfLogDet k n t = realScalarOfLogDet k n t * y := fun t y => (mz _ y).eq.symm
  obtain ⟨h, e⟩ : ∃ h : G k n → ℂ, ∀ y, h y = ∫ κ : Q in .univ, (α (y * κ) : ℂ) * w κ ∂Measure.haarMeasure ⊤ := ⟨_, fun _ => rfl⟩
  obtain ⟨H, E⟩ : ∃ H : G k n → ℂ, ∀ y, H y = ∫ t in Set.Icc (0 : ℝ) 1, h (y * realScalarOfLogDet k n t) * 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨c, s, u, r⟩ := mean (m := Measure.haar) (h := fun y => (α y : ℂ)) _ isCompact_univ Measure.haarMeasure_self continuous_subtype_val cw
    (Complex.continuous_ofReal.comp K.cont) (K.cpt.comp_left Complex.ofReal_zero) e
  obtain ⟨c', s', u', r'⟩ := mean (m := Measure.haar) _ isCompact_Icc (by simp) cz continuous_const c s E
  have t : ∀ (κ : Q) y, h y = w κ * h (y * κ) := fun κ y => by
    rw [e, e, Measure.restrict_univ, ← integral_mul_left_eq_self _ κ, ← integral_const_mul]
    simp only [mw, Subgroup.coe_mul, mul_assoc, mul_left_comm (w κ)]
  refine ⟨H, c', s', fun y hy => ?_, fun κ y => ?_, fun z y hz => ?_, hj.zi hn N c s s' E, fun F cF zF tF g => ?_⟩
  · obtain ⟨t, ht⟩ := u' y hy
    obtain ⟨κ, hκ⟩ := u _ ht
    exact (mul_mem_cancel_right (hz t)).1 ((mul_mem_cancel_right (le κ.2)).1 (hα (Complex.ofReal_ne_zero.1 hκ)))
  · rw [E, E, ← integral_const_mul]
    simp only [mul_one, mz, ← mul_assoc, ← t]
  · simp only [E, e, mul_assoc z, K.lev z _ hz]
  · have cg : Continuous fun y => F (g * y) := cF.comp (continuous_const_mul g)
    rw [r' _ cg fun t y => by rw [← mul_assoc, mz, one_mul]; exact zF _ _, r _ cg fun κ y => by rw [← mul_assoc, tF]]; rfl

variable (k)
theorem s_test : IwahoriCosetRulesAllPlaces k → St_nu k → St_test k := by
  intro hiw hnu n hn S j u δ ϖ φ hj hu hδ hϖ cφ nφ zφ eφ fφ
  have n0 : 0 < n := by omega
  have I := fun v => hiw v n n0
  have N := hnu n n0 S
  have A := adelicAnalysis_aux_three_holds k n
  have ne : ∀ v ∈ S, v ≠ u := fun v hv e => hu (e ▸ hv)
  have := N.locallyCompactBorelGroups.1
  obtain ⟨J, χ, _, Y⟩ := converseParameterLists_ty_holds k n u δ ϖ hn hδ hϖ
  have χ1 : χ 1 = 1 := by simpa [Y.neg.2] using (Y.mul _ Y.neg.1).2.2 _ Y.neg.1
  obtain ⟨B, Bs, Bu, Bo⟩ : ∃ B : ∀ v, Subgroup (AdicGeneralLinear v n), (∀ v ∈ S, B v = piI v n 0) ∧ B u = J ∧ ∀ v ∉ insert u S, B v = KO v n :=
    ⟨Function.update (fun v => if v ∈ S then ⟨⟨⟨piI v n 0, fun a b => (I v).mul 0 0 _ a _ b⟩, (I v).zero.ge (I v).one⟩, fun a => (I v).inv 0 _ a⟩ else KO v n) u J,
      fun v hv => by rw [Function.update_of_ne (ne v hv), ite_eq_left hv]; rfl, Function.update_self .., fun v hv => by
        rw [Finset.mem_insert, not_or] at hv; rw [Function.update_of_ne hv.1, ite_eq_right hv.2]⟩
  have Bt : ∀ v ∈ insert u S, IsCompact (B v : Set (AdicGeneralLinear v n)) ∧ IsOpen (B v : Set (AdicGeneralLinear v n)) := Finset.forall_mem_insert .. |>.2
    ⟨Bu ▸ ⟨Y.top.1, J.isOpen_of_mem_nhds (mem_of_superset (Y.top.2.mem_nhds Y.neg) fun _ h => h.1)⟩, fun v hv => Bs v hv ▸ (I v).top 0⟩
  obtain ⟨W, hW⟩ : ∃ W : Subgroup (G k n), ∀ y, y ∈ W ↔ ∀ v, gv v y ∈ B v := ⟨⨅ v, (B v).comap (gv v), fun y => Subgroup.mem_iInf⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Subgroup (G k n), ∀ y, y ∈ Q ↔ glInfiniteComponent y = 1 ∧ IsTrivialOff (insert u S : Finset _) y ∧ ∀ v ∈ insert u S, gv v y ∈ B v :=
    ⟨glInfiniteComponent.ker ⊓ ((⨅ v ∉ insert u S, (gv v).ker) ⊓ ⨅ v ∈ insert u S, (B v).comap (gv v)), fun y => by
      simp only [Subgroup.mem_inf, Subgroup.mem_iInf]; rfl⟩
  have le : Q ≤ W := fun y hy => (hW y).2 fun v => if h : v ∈ insert u S then ((hQ y).1 hy).2.2 v h else ((hQ y).1 hy).2.1 v h ▸ one_mem _
  have wJ : ∀ y ∈ W, gv u y ∈ J := fun y hy => Bu ▸ (hW y).1 hy u
  have cQ : IsCompact (Q : Set (G k n)) := by
    obtain ⟨K, hK, h⟩ := compact_at (fun v => (B v : Set (AdicGeneralLinear v n))) (insert u S) fun v hv => (Bt v hv).1
    refine hK.of_isClosed_subset ?_ fun y hy => h y ((hQ y).1 hy).1 ((hQ y).1 hy).2.1 ((hQ y).1 hy).2.2
    rw [show (Q : Set (G k n)) = {y | glInfiniteComponent y = 1} ∩ ((⋂ v ∉ insert u S, {y | gv v y = 1}) ∩ ⋂ v ∈ insert u S, gv v ⁻¹' B v) from
      Set.ext fun y => (hQ y).trans (by simp only [Set.mem_inter_iff, Set.mem_iInter]; rfl)]
    exact (isClosed_eq A.cont.1 continuous_const).inter ((isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (A.cont.2.2 v) continuous_const).inter
      (isClosed_biInter fun v hv => (Bt v hv).1.isClosed.preimage (A.cont.2.2 v)))
  have nW : (W : Set (G k n)) ∈ 𝓝 1 := by
    filter_upwards [A.opn 1 1 one_pos, (eventually_all_finset _).2 fun v hv =>
      ((Bt v hv).2.preimage (A.cont.2.2 v)).mem_nhds (x := 1) (by simp)] with y h1 h2
    exact (hW y).2 fun v => if h : v ∈ insert u S then h2 v h else Bo v h ▸ (h1.2.2 v).1
  have hz : ∀ t, realScalarOfLogDet k n t ∈ W := fun t => (hW _).2 fun v => by
    rw [show gv v (realScalarOfLogDet k n t) = 1 by ext a b; simp [gv, realScalarOfLogDet, blockScalarDiagonal, diagonal_apply, one_apply, apply_ite (pv v), ((adelic_analysis_logarithm_statement k).zr _).2.2 v]]
    exact one_mem _
  have jQ : ∀ x ∈ J, finitePlaceEmbedding u x ∈ Q := fun x hx => (hQ _).2 ⟨(A.jF u x).1, fun v hv => (A.jF u x).2.2 v fun e => hv (by simp [e]),
    (Finset.forall_mem_insert ..).2 ⟨by rwa [(A.jF u x).2.1, Bu], fun v hv => by rw [(A.jF u x).2.2 v (ne v hv)]; exact one_mem _⟩⟩
  have tφ : ∀ (κ : Q) y, φ (y * κ) = χ (gv u κ.1) * φ y := fun κ y => by
    obtain ⟨h1, h2, h3⟩ := (hQ _).1 κ.2
    rw [type_at (fun v => B v) (Function.update (fun _ _ => 1) u χ) φ _ ((Finset.forall_mem_insert ..).2 ⟨fun x hx g => ?_, fun v hv x hx g => ?_⟩) _ h1 h2 h3,
      Finset.prod_insert hu, Function.update_self, Finset.prod_eq_one fun v hv => by rw [Function.update_of_ne (ne v hv)], mul_one]
    · obtain ⟨c, hc⟩ := (Y.mem x).1 (Bu ▸ hx)
      rw [Function.update_self, Y.val c x hc, eφ c x g hc]
    · rw [Function.update_of_ne (ne v hv), one_mul]
      exact fφ v hv x ((I v).zero ▸ Bs v hv ▸ hx) g
  obtain ⟨g₀, hg⟩ : ∃ g, φ g ≠ 0 := Function.ne_iff.1 nφ
  obtain ⟨U, hU, nz⟩ := s_KernelsHeckeCharacters_St_nz k n φ g₀ cφ hg
  obtain ⟨M, α, -, K, sα⟩ := s_KernelsHeckeCharacters_St_ker k n _ (inter_mem hU nW)
  obtain ⟨H, c, s, sW, rt, lv, zi, R⟩ := exists_mean hj n0 N K W Q cQ le hz (fun _ h => (sα h).2) (w := fun κ => χ (gv u κ.1))
    (((cφ.comp ((continuous_const_mul g₀).comp continuous_subtype_val)).div_const (φ g₀)).congr fun κ => by simp [tφ, hg])
    fun a b => by rw [Subgroup.coe_mul, map_mul]; exact (Y.mul _ (wJ _ (le a.2))).2.2 _ (wJ _ (le b.2))
  have snd : ∀ x, (∀ v ∈ S, gv v x ∈ B v) → (nu n S x).2 = 1 := fun x h => funext fun v => (N.ord x v 0).2 (show gv v.1 x ∈ piI v.1 n 0 from Bs v v.2 ▸ h v v.2).1
  have hl : lift (nu n S) (G1 n S) (fun y => if y.2 = 1 then H y.1 else 0) = H := funext fun x => by
    by_cases h : ∀ v ∈ S, gv v x ∈ B v
    · have q : (off S x)⁻¹ * x ∈ Q := (hQ _).2 ⟨by simp [(N.off x).1], fun v hv => by simp at hv; simp [(N.off x).2.1, hv.2], fun v _ => by
        by_cases e : v ∈ S <;> simp [(N.off x).2.1, e, h v]⟩
      rw [lift, ite_eq_left ((N.mem x).2 fun v hv => ⟨0, Bs v hv ▸ h v hv⟩), ite_eq_left (snd x h)]
      exact (rt ⟨_, q⟩ (off S x)).trans (by simp [(N.off x).2.1, hu, χ1])
    · rw [lift, of_not_not fun h0 => h fun v _ => (hW x).1 (sW x h0) v]
      refine ite_eq_right_iff.2 fun h1 => ite_eq_right fun h2 => h fun v hv => ?_
      obtain ⟨i, hi⟩ := (N.mem x).1 h1 v hv
      obtain rfl : 0 = i := by rw [← (N.ord x ⟨v, hv⟩ i).2 hi.1, h2]; rfl
      exact (Bs v hv).ge hi
  obtain ⟨D, ex, eD⟩ := hj.dom n0 N
  obtain ⟨C, god⟩ := s_KernelsHeckeCharacters_godementBound k n M α n0 K
  have d := hj.disc N
  have := (reduction_theory_quotient_measure k n n).1
  have : Countable (GL (Fin n) k) := Function.Surjective.countable (f := (Subtype.val : {γ : GL (Fin n) k // IsUnipotentFromRow n γ} → _))
    fun γ => ⟨⟨γ, fun a _ h => absurd a.2 h.not_gt⟩, rfl⟩
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have z0 : realScalarOfLogDet k n 0 = 1 := by simpa using N.zz.2.1 0 0
  have cl : IsClosed ((off (n := n) S).range : Set (G k n)) := by
    rw [show ((off (n := n) S).range : Set (G k n)) = ⋂ v ∈ S, {g | gv v g = 1} from Set.ext fun g => (N.off g).2.2.trans (by simp)]
    exact isClosed_biInter fun v _ => isClosed_eq (A.cont.2.2 v) continuous_const
  refine ⟨fun y => if y.2 = 1 then H y.1 else 0, D, ?_, ?_, ?_, fun y h => of_not_not fun e => h (ite_eq_right e), ?_, fun a x hx y => ?_, ⟨M, fun κ hκ y => ?_⟩, ?_⟩
  · rw [hl]
    refine side_of_bound ⟨inferInstance, (everyPlace_unim_holds k n).1⟩ ex d (isFiniteMeasure_restrict.1 (eD ▸ (slice_measure_integration k n n0).1)) c s
      (ENNReal.ofReal_ne_top (r := C)) fun x => ?_
    have ck := d.ker_cont c s x
    have tk : ∀ (κ : Q) y, ker j H x (y * κ) = χ (gv u κ.1) * ker j H x y := fun κ y => by
      rw [ker, ker, ← tsum_mul_left]
      refine tsum_congr fun γ => ?_
      rw [rt κ (_ * y), map_mul, ← mul_assoc (χ _), Complex.mul_conj', (Y.mul _ (wJ _ (le κ.2))).1, ← mul_assoc]; simp
    rw [R _ ck (zi x) tk, ← eD]
    refine god _ ck (converseParameterLists_cu_holds k n u δ ϖ _ hδ hϖ ck (fun γ g _ => ?_) fun a y g hy => ?_) (zi x) x
    · simpa [hj γ, z0] using ker_right (j := j) (h := H) (γ, 1) x g
    · simpa [(A.jF u y).2.1, Y.val a y hy] using tk ⟨_, jQ y ((Y.mem y).2 ⟨a, hy⟩)⟩ g
  · refine (((c.comp continuous_subtype_val).comp continuous_fst).mul ((continuous_of_discreteTopology
      (f := fun o : Multiplicative (S → ℤ) => if o = 1 then (1 : ℂ) else 0)).comp continuous_snd)).congr fun y => by simp
  · exact .intro ((cl.isClosedEmbedding_subtypeVal.isCompact_preimage s).prod (isCompact_singleton (x := 1))) fun y hy =>
      ite_eq_right_iff.2 fun e => image_eq_zero_of_notMem_tsupport fun h => hy ⟨h, e⟩
  · simp only [hl, R φ cφ zφ tφ]
    by_contra! h
    exact nz M α K (fun _ h => (sα h).1) (by rw [funext h]; simp [cv])
  · have q := jQ x ((Y.mem x).2 ⟨a, hx⟩)
    have o : off S (finitePlaceEmbedding u x) = finitePlaceEmbedding u x := A.ext _ _ (N.off _).1 fun v => ((N.off _).2.1 v).trans
      (ite_eq_right_iff.2 fun hv => ((A.jF u x).2.2 v (ne v hv)).symm)
    have : H ((finitePlaceEmbedding u x)⁻¹ * y.1) = χ x * H y.1 := by
      generalize (y.1 : G k n) = y
      by_cases hy : y ∈ W
      · have q' : y⁻¹ * finitePlaceEmbedding u x * y ∈ Q := (hQ _).2 ⟨by simp [((hQ _).1 q).1], fun v hv => by simp [((hQ _).1 q).2.1 v hv],
          fun v _ => (hW _).1 (mul_mem (mul_mem (inv_mem hy) (le q)) hy) v⟩
        have b := wJ y hy
        have xJ := (Y.mem x).2 ⟨a, hx⟩
        have e : χ ((gv u y)⁻¹ * x * gv u y) = χ x := by
          rw [(Y.mul _ (mul_mem (inv_mem b) xJ)).2.2 _ b, mul_comm, ← (Y.mul _ b).2.2 _ (mul_mem (inv_mem b) xJ), mul_inv_cancel_left]
        rw [rt ⟨_, q'⟩]; simp only [map_mul, map_inv, (A.jF u x).2.1, e]; simp [mul_assoc]
      · rw [of_not_not fun h => hy (sW y h), of_not_not fun h => hy ((mul_mem_cancel_left (inv_mem (le q))).1 (sW _ h)), mul_zero]
    simp only [Prod.snd_mul, Prod.snd_inv, snd _ fun v _ => (hW _).1 (le q) v, inv_one, one_mul, mul_ite, mul_zero, ← Y.val a x hx, ← this]
    exact if_congr .rfl (congrArg (fun z => H (z⁻¹ * y.1)) o) rfl
  · have w : κ ∈ W := (sα (show α κ ≠ 0 by simpa [← K.lev κ 1 hκ] using K.pos.1.ne')).2
    have o : Near Set.univ 0 M (off S κ) := ⟨(N.off κ).1 ▸ hκ.1, fun v h => (h trivial).elim, fun v => by
      rw [(N.off κ).2.1]; split_ifs; exacts [by simp, hκ.2.2 v]⟩
    simp only [Prod.snd_mul, Prod.snd_inv, snd _ fun v _ => (hW _).1 w v, inv_one, one_mul]
    exact if_congr .rfl ((lv _ _ o).symm.trans (congrArg H (mul_inv_cancel_left _ _))) rfl
  · filter_upwards [(insert u S).eventually_cofinite_notMem] with v hv y hy
    have := (hW _).1 (sW (off S y) fun e => hy (ite_eq_right_iff.2 fun _ => e)) v
    rwa [Bo v hv, (N.off y).2.1, ite_eq_right fun h => hv (Finset.mem_insert_of_mem h)] at this

end GeneralLinearForms.JacquetLanglandsSteinberg
