import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.UnipotentQuotient
import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.SubgroupHaarMeasures
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG tG)
open AutomorphicRepresentationsGL.Loc (cp cp_jF_snd localComponent_finiteEmbedding_of_ne₂ continuous_localComponent₂ eventually_localComponent_mem_integral₂)
open SymplecticTransfer (rt rightTranslate_apply₂ FSmooth IsNormalizedSphericalGL IntegralGLSubgroup IsRightInvariantSpace UniT supA)
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ}
abbrev RS (S : Finset (Pl K)) := ArchimedeanCompletionProduct K × ∀ v : S, Fv K v.1
def ρS (S : Finset (Pl K)) : AdeleRingProduct K →+* RS S :=
  (RingHom.fst _ _).prod (RingHom.pi fun v : S => LocalHarmonicAnalysis.FlathNumberField.eV v.1)
theorem ρS_cont : Continuous (ρS S) := continuous_fst.prodMk (continuous_pi fun v => LocalHarmonicAnalysis.FlathNumberField.eV_cont v.1)
theorem eqR_iff {x x' : AdeleRingProduct K} : EqR S x x' ↔ ρS S x = ρS S x' :=
  ⟨fun h => Prod.ext h.1 (funext fun v => h.2 v.1 v.2),
    fun h => ⟨(congrArg Prod.fst h :), fun v hv => congrFun (congrArg Prod.snd h) ⟨v, hv⟩⟩⟩
theorem ev_sum (T : Finset (Pl K)) (y : ∀ v, Fv K v) (w : Pl K) :
    AutomorphicRepresentationsGL.ev w (∑ v ∈ T, AutomorphicRepresentationsGL.upd v 0 (y v)) = open Classical in if w ∈ T then y w else 0 := by
  rw [map_sum]
  split_ifs with h
  · rw [Finset.sum_eq_single w (fun v _ e => by rw [AutomorphicRepresentationsGL.ev_update_ne e.symm, map_zero]) (fun e => absurd h e),
      AutomorphicRepresentationsGL.ev_update_self]
  · exact Finset.sum_eq_zero fun v hv => by rw [AutomorphicRepresentationsGL.ev_update_ne (by rintro rfl; exact h hv), map_zero]
def σS (S : Finset (Pl K)) (y : RS S) : AdeleRingProduct K := (y.1, ∑ v : S, AutomorphicRepresentationsGL.upd v.1 0 (y.2 v))
theorem σS_cont : Continuous (σS S) := continuous_fst.prodMk (continuous_finsetSum _ fun v _ =>
  (AutomorphicRepresentationsGL.continuous_update_finiteAdele v.1 (zero_mem _)).comp ((continuous_apply v).comp continuous_snd))
theorem ρσ (y : RS S) : ρS S (σS S y) = y := Prod.ext rfl (funext fun w => by
  show AutomorphicRepresentationsGL.ev w.1 (∑ v : S, _) = _
  rw [map_sum, Finset.sum_eq_single w (fun v _ e => by
    rw [AutomorphicRepresentationsGL.ev_update_ne (fun h => e (Subtype.ext h.symm)), map_zero]) (by simp), AutomorphicRepresentationsGL.ev_update_self])
theorem small {L : Type} [NormedField L] {x : L} (h0 : x ≠ 0) (h : ‖x‖ ≠ 1) :
    Tendsto (fun k : ℕ => x ^ k / (x ^ k * x ^ k + 1)) atTop (𝓝 0) := by
  have a : ∀ x : L, ‖x‖ < 1 → Tendsto (fun k : ℕ => x ^ k / (x ^ k * x ^ k + 1)) atTop (𝓝 0) := fun x h => by
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
    have := t.div ((t.mul t).add_const 1) (by simp)
    rw [zero_div] at this; exact this
  rcases h.lt_or_gt with h | h
  · exact a x h
  · refine (a x⁻¹ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)).congr fun k => ?_
    have : x ^ k ≠ 0 := pow_ne_zero _ h0
    rw [inv_pow, show (x ^ k)⁻¹ * (x ^ k)⁻¹ + 1 = (x ^ k * x ^ k + 1) / (x ^ k * x ^ k) by field_simp; ring,
      div_div_eq_mul_div]
    congr 1; field_simp
theorem exists_small (S : Finset (Pl K)) : ∃ a : ℕ → K, (∀ k, a k ≠ 0) ∧
    Tendsto (fun k => ρS S (φK K (a k))) atTop (𝓝 0) := by
  let N : ℕ := 2 * ∏ v ∈ S, Ideal.absNorm v.asIdeal
  have N2 : 2 ≤ N := Nat.le_mul_of_pos_right _ (Finset.prod_pos fun v _ =>
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot))
  have N0 : N ≠ 0 := by omega
  have N1 : (N : ℝ) ≠ 1 := by exact_mod_cast (by omega : N ≠ 1)
  have g : ∀ {L : Type} [NormedField L] (f : K →+* L), ‖(N : L)‖ ≠ 1 →
      Tendsto (fun k : ℕ => f ((N : K) ^ k / (N ^ k * N ^ k + 1))) atTop (𝓝 0) := fun f h => by
    have : f N ≠ 0 := (map_ne_zero f).2 (Nat.cast_ne_zero.2 N0)
    rw [map_natCast] at this
    simpa using small this h
  refine ⟨fun k => (N : K) ^ k / (N ^ k * N ^ k + 1), fun k => div_ne_zero (by simp [N0]) (by
    exact_mod_cast Nat.succ_ne_zero (N ^ k * N ^ k)), ((tendsto_pi_nhds.2 fun w => g (AutomorphicRepresentationsGL.reE w) (by simpa using N1)).prodMk_nhds
    (tendsto_pi_nhds.2 fun w => g (AutomorphicRepresentationsGL.coE w) (by simpa using N1))).prodMk_nhds (tendsto_pi_nhds.2 fun v =>
      g (toV v.1) ?_)⟩
  have : ((N : 𝓞 K)) ∈ v.1.asIdeal := by
    obtain ⟨c, hc⟩ : Ideal.absNorm v.1.asIdeal ∣ N := Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ v.2) _
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  simpa using ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v.1) _).2 this).ne
theorem dense_R : DenseRange fun q => ρS S (φK K q) := Metric.denseRange_iff.2 fun y δ hδ => by
  obtain ⟨a, a0, ha⟩ := exists_small S
  obtain ⟨C, hC, h⟩ := LocalHarmonicAnalysis.FlathNumberField.cocompact_field_in_adeles (K := K)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn (ρS_cont (S := S)).continuousOn
  obtain ⟨k, hk⟩ := ((ha.norm.mul_const B).eventually (gt_mem_nhds (by simpa using hδ))).exists
  obtain ⟨q, hq⟩ := h (φK K (a k)⁻¹ * σS S y)
  refine ⟨-(a k * q), ?_⟩
  have : y - ρS S (φK K (-(a k * q))) = ρS S (φK K (a k)) * ρS S (φK K (a k)⁻¹ * σS S y + φK K q) := by
    rw [← map_mul, mul_add, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (a0 k), map_one, one_mul, map_add, ρσ]
    simp
  rw [dist_eq_norm, this]
  exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hB _ hq) (norm_nonneg _))).trans_lt hk
def DependsOnSemilocalPart (S : Finset (Pl K)) (f : (Fin n → AdeleRingProduct K) → ℂ) : Prop := ∀ x x', (∀ i, ρS S (x i) = ρS S (x' i)) → f x = f x'
theorem uniq (hn : 1 ≤ n) {f g : (Fin n → AdeleRingProduct K) → ℂ} (cf : Continuous f) (cg : Continuous g) (hf : DependsOnSemilocalPart S f)
    (hg : DependsOnSemilocalPart S g) (h : ∀ r : Fin n → K, r ≠ 0 → f (fun i => φK K (r i)) = g fun i => φK K (r i)) : f = g := by
  have cs : Continuous fun (y : Fin n → RS S) i => σS S (y i) :=
    continuous_pi fun i => σS_cont.comp (continuous_apply i)
  have e : ∀ r : Fin n → K, r ≠ 0 → f (fun i => σS S (ρS S (φK K (r i)))) = g fun i => σS S (ρS S (φK K (r i))) :=
    fun r hr => by rw [hf _ _ fun i => ρσ _, hg _ _ fun i => ρσ _, h r hr]
  have e' : ∀ r : Fin n → K, f (fun i => σS S (ρS S (φK K (r i)))) = g fun i => σS S (ρS S (φK K (r i))) :=
    fun r => by
    by_cases hr : r = 0
    · obtain ⟨a, a0, ha⟩ := exists_small S
      have t : Tendsto (fun k (i : Fin n) => ρS S (φK K (a k))) atTop (𝓝 fun i => ρS S (φK K (r i))) :=
        tendsto_pi_nhds.2 fun i => by simpa [hr] using ha
      exact tendsto_nhds_unique (((cf.comp cs).tendsto _).comp t) ((((cg.comp cs).tendsto _).comp t).congr
        fun k => (e (fun _ => a k) fun z => a0 k (congrFun z ⟨0, hn⟩)).symm)
    · exact e r hr
  have := (DenseRange.piMap fun _ : Fin n => dense_R (S := S)).equalizer (cf.comp cs) (cg.comp cs) (funext e')
  funext x
  rw [hf x _ fun i => (ρσ _).symm, hg x _ fun i => (ρσ _).symm]
  exact congrFun this fun i => ρS S (x i)
theorem hasSum_upd_ev (y : AutomorphicRepresentationsGL.FiniteAdeles₄ K) : HasSum (fun v => AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) y := by
  obtain ⟨T, hT⟩ := AutomorphicRepresentationsGL.exists_mem_integralOutside y
  have : Tendsto (fun s : Finset (Pl K) => y - ∑ v ∈ s, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) atTop (𝓝 0) := by
    refine AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt ?_ fun z _ hz => AutomorphicRepresentationsGL.ext_ev fun w => ?_
    · filter_upwards [eventually_ge_atTop T] with s hs w
      rw [map_sub, ev_sum]
      split_ifs with h
      · simp
      · simpa using hT w fun e => h (hs e)
    · have c := (hz.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont w).continuousAt)
      have t : Tendsto (AutomorphicRepresentationsGL.ev w ∘ fun s : Finset (Pl K) => y - ∑ v ∈ s, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v y)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' ((eventually_ge_atTop {w}).mono fun s hs => by
          simp only [Function.comp, map_sub, ev_sum, if_pos (hs (Finset.mem_singleton_self w)), sub_self])
      rw [map_zero]
      exact eq_of_nhds_neBot (c.clusterPt.mono t)
  have := (tendsto_const_nhds (x := y)).sub this
  simp only [sub_sub_cancel, sub_zero] at this
  exact this
variable {P : LocalFunctionSpaces S n} {χ : AddChar (AdeleRingProduct K) ℂ} {w : GLAdeles K n → ℂ}
theorem whittaker_law_of_mem_finiteProduct (hP : LocFam P) (h : SemilocalWhittakerData P χ w) {ξ} (hξ : ξ ∈ Pif P) {u : GLFiniteAdeles K n} (hu : UniT u) (a) :
    ξ (u * a) = χ (0, supA u.val - ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (supA u.val))) * ξ a := by
  let c : SymplecticTransfer.Pf K S → ℂ := fun v => χ (0, AutomorphicRepresentationsGL.upd v.1 0 (AutomorphicRepresentationsGL.ev v.1 (supA u.val)))
  have e : ∀ v : SymplecticTransfer.Pf K S, ∀ W ∈ P v, ∀ a, W (cp v.1 u * a) = c v * W a := fun v W hW a => by
    rw [h.P_N v W hW _ (hu.map _)]
    exact congrArg (fun x => χ (0, AutomorphicRepresentationsGL.upd v.1 0 x) * W a) (SymplecticTransfer.superdiagonalSum_map₂ (AutomorphicRepresentationsGL.ev v.1) u.val)
  have f : (Function.mulSupport c).Finite := show ∀ᶠ v in cofinite, c v = 1 by
    filter_upwards [hP.sph, eventually_component_mem_integralGL u] with v ⟨W, h1, h2⟩ h3
    have := e v W h1.1 1
    rw [mul_one, h2, mul_one, sph_K ⟨h2, h1.2.2.1⟩ h3] at this
    exact this.symm
  have s : HasSum (fun v : SymplecticTransfer.Pf K S => AutomorphicRepresentationsGL.upd v.1 0 (AutomorphicRepresentationsGL.ev v.1 (supA u.val)))
      (supA u.val - ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (supA u.val))) :=
    (S.hasSum_compl_iff (f := fun v => AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (supA u.val)))).2
      (by rw [sub_add_cancel]; exact hasSum_upd_ev (supA u.val))
  have p : HasProd c (χ (0, supA u.val - ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (supA u.val)))) := by
    refine (((h.ps.cont.comp (Continuous.prodMk_right 0)).tendsto _).comp s).congr fun t => ?_
    classical
    induction t using Finset.induction_on with
    | empty => simp [Prod.mk_zero_zero]
    | insert v t hv ih =>
      simp only [Function.comp] at ih ⊢
      rw [Finset.sum_insert hv, Finset.prod_insert hv, ← ih, ← AddChar.map_add_eq_mul]; simp
  rw [← p.tprod_eq, tprod_eq_finprod f]
  refine Pif_ind (p := fun ξ => ξ (u * a) = _ * ξ a) (fun W hW => ?_) (by simp)
    (fun _ _ _ _ a b => by simp only [Pi.add_apply, a, b, mul_add])
    (fun c _ _ a => by simp only [Pi.smul_apply, a, smul_eq_mul]; ring) hξ
  simp only [productOutside_def]
  rw [← finprod_mul_distrib f (finite_mulSupport_local_factors hW.2 a)]
  exact finprod_congr fun v => by rw [map_mul, e v _ (hW.1 v)]
theorem SemilocalWhittakerData.congr (h : SemilocalWhittakerData P χ w) {a b : GLAdeles K n} (h1 : a.1 = b.1) (h2 : ∀ v ∈ S, cp v a.2 = cp v b.2) :
    w a = w b := by
  rw [← h.w_R (a.2⁻¹ * b.2) (LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.2 fun v hv => by rw [map_mul, map_inv, h2 v hv, inv_mul_cancel]) a]
  congr 1; exact Prod.ext (by simp [h1]) (by simp)
theorem adelicMatrix_map_snd (u : GLAdeles K n) : (jG u).val.map (RingHom.snd _ _) = u.2.val := rfl
theorem unitriangular_snd {u : GLAdeles K n} (h : UniT (jG u)) : UniT u.2 := fun i j e => by
  rw [← adelicMatrix_map_snd]; exact h.map (RingHom.snd _ _) i j e
theorem superdiagonalSum_snd (u : GLAdeles K n) : (supA (jG u).val).2 = supA u.2.val := by
  rw [← adelicMatrix_map_snd]; exact (SymplecticTransfer.superdiagonalSum_map₂ (RingHom.snd (ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) _).symm
theorem adelicMatrix_map_fst (u : GLAdeles K n) (c) :
    (jG ((u.1, c) : GLAdeles K n)).val.map (RingHom.fst _ _) = (jG u).val.map (RingHom.fst _ _) := rfl
theorem whittaker_unipotent_mul₃ (h : SemilocalWhittakerData P χ w) {u : GLAdeles K n} (hu : UniT (jG u)) (a) :
    w (u * a) = χ ((supA (jG u).val).1, ∑ v ∈ S, AutomorphicRepresentationsGL.upd v 0 (AutomorphicRepresentationsGL.ev v (supA u.2.val))) * w a := by
  obtain ⟨c, e1, e2, e3⟩ := LocalHarmonicAnalysis.NumberFieldFlath.ex_S S u
  replace e2 : ∀ v ∈ S, cp v c.2 = cp v u.2 := e2
  replace e3 : ∀ v ∉ S, cp v c.2 = 1 := e3
  have hc : UniT c.2 := fun i j e => AutomorphicRepresentationsGL.ext_ev fun v => by
    have : UniT (cp v c.2) := by
      by_cases hv : v ∈ S
      · rw [e2 v hv]; exact (unitriangular_snd hu).map _
      · rw [e3 v hv]; exact SymplecticTransfer.UniT.one
    exact (this i j e).trans (congrFun (congrFun (Matrix.map_one _ (map_zero (AutomorphicRepresentationsGL.ev v)) (map_one _)).symm i) j)
  have hb : UniT (jG ((u.1, c.2) : GLAdeles K n)) := fun i j e => Prod.ext
    ((congrFun (congrFun (adelicMatrix_map_fst u c.2) i) j).trans (congrArg Prod.fst (hu i j e)))
    ((hc i j e).trans (congrFun (congrFun (Matrix.map_one _ (map_zero (RingHom.snd (ArchimedeanCompletionProduct K) _)) (map_one _)).symm i) j))
  rw [h.congr (a := u * a) (b := (u.1, c.2) * a) rfl fun v hv => by
    rw [Prod.snd_mul, Prod.snd_mul, map_mul, map_mul, e2 v hv], h.w_N (u.1, c.2) (LocalHarmonicAnalysis.NumberFieldFlath.mem_supportedAtSubgroup.2 e3) hb]
  refine congrArg (fun x => χ x * w a) (Prod.ext ?_ ?_)
  · exact (SymplecticTransfer.superdiagonalSum_map₂ (RingHom.fst (ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) _).symm.trans
      ((congrArg supA (adelicMatrix_map_fst u c.2)).trans (SymplecticTransfer.superdiagonalSum_map₂ (RingHom.fst (ArchimedeanCompletionProduct K) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) _))
  rw [superdiagonalSum_snd]
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  rw [ev_sum, ← SymplecticTransfer.superdiagonalSum_map₂]
  show supA (cp v c.2).val = _
  split_ifs with hv
  · rw [e2 v hv]; exact SymplecticTransfer.superdiagonalSum_map₂ _ _
  · rw [e3 v hv]; exact SymplecticTransfer.superdiagonalSum_one
theorem whittaker_mul_local_unipotent_mul (hP : LocFam P) (h : SemilocalWhittakerData P χ w) {ξ} (hξ : ξ ∈ Pif P) {u : GLAdeles K n} (hu : UniT (jG u)) (a b) :
    w (u * a) * ξ (u.2 * b) = χ (supA (jG u).val) * (w a * ξ b) := by
  rw [whittaker_unipotent_mul₃ h hu, whittaker_law_of_mem_finiteProduct hP h hξ (unitriangular_snd hu), mul_mul_mul_comm, ← AddChar.map_add_eq_mul,
    Prod.mk_add_mk, add_zero, add_sub_cancel, ← superdiagonalSum_snd]
end UnitaryConverseTheorem
