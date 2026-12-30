import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ContinuousCharacter
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.HeckeCharacter
import Gln.GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ConverseHypotheses
import Gln.GaussianModel.FormsAsCovers.Correspondence.RankinSelberg
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.Main
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth

namespace FormsAsCovers.Close.Converse

open NumberField Filter MeasureTheory AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Family AutomorphicGLn.Family.Volume
open Complex (I exp)
open GaussianFoundations.Statement (Hecke)
open scoped ContDiff Pointwise

variable {k : Type} [Field k] [NumberField k] [IsImaginaryQuadratic k] {F : Forms k}

theorem torus_det (g : G k 1) : torus (fun _ => g.det) = g := Units.ext <| Matrix.ext fun i j => by
  simp [torus_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]

theorem exists_hecke_eq (v : Place k) : ∃ a ∈ orderSet 1 v 1, hecke v 1 = right a := by
  have p := Hermite.isPrimeIdele_unif v
  obtain ⟨a, m⟩ : ∃ a, a ∈ orderSet 1 v 1 := by
    refine ⟨torus fun _ => unif v, ?_, by simp [Divides, torus_apply, p.val, -WithZero.exp_zero], by simpa [torus_apply] using p.val⟩
    rintro (_ | w) n
    · simp [Agree, torus_apply, p.fst]
    · simpa [Agree, torus_apply] using! p.snd w (by simpa using n)
  have one : (· • congruence 1 {v} 0) '' orderSet 1 v 1 = {a • congruence 1 {v} 0} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨a, m, rfl⟩, Set.forall_mem_image.2 fun b n => Hermite.coset_eq.2 ?_⟩
    rw [← torus_det b⁻¹, ← torus_det a, ← map_mul, mul_comm, map_mul, torus_det, torus_det]
    refine Hermite.div_mem_cong m n fun i j => le_of_eq ?_
    simpa [Subsingleton.elim i 0, Subsingleton.elim j 0, -Units.val_mul] using Hermite.val_det_div m.2 n.2
  obtain ⟨κ, c, e⟩ := Classical.epsilon_spec (p := (· ∈ a • congruence 1 {v} 0)) ⟨_, 1, (Cong k 1 {v} 0).one_mem, rfl⟩
  replace c := Hermite.mem_cong.1 c
  exact ⟨a * κ, ⟨(SubgroupAtPlaces k 1 _).mul_mem m.1 c.1, m.2.mul c.2⟩, funext₂ fun φ g => (finsum_mem_congr one fun _ _ => rfl).trans
    (finsum_mem_singleton.trans (congrArg (φ <| g * ·) e.symm))⟩

theorem exists_compact {K : Set ℝ} (h : IsCompact K) : ∃ C, IsCompact C ∧ ∀ g, logDet g ∈ K → ∃ γ ∈ global k 1, γ * g ∈ C := by
  obtain ⟨C, c, cover⟩ := exists_compact_ideles k
  refine ⟨_, (c.image (f := fun x => torus fun _ => x) (by fun_prop)).mul (h.image ((continuous_scalar (k := k) (n := 1)).comp (continuous_id.div_const 2))),
    fun g m => ?_⟩
  obtain ⟨a, x, -, mem⟩ := cover g.det
  refine ⟨torus fun _ => a, mem_global_iff.2 (by simpa [torus_apply]), _, ⟨_, mem, rfl⟩, _, ⟨_, m, rfl⟩, ?_⟩
  conv_rhs => rw [← torus_det g]
  simp only [Function.comp, scalar, ← map_mul, realUnit_neg]
  exact congrArg torus (funext fun _ => inv_mul_cancel_right ..)

theorem isSmooth_char (Λ : G k 1 →ₜ* Circle) {b : ℝ → ℂ} (smooth : ContDiff ℝ ∞ b) (level : HasLevel 0 fun g => Λ g * b (logDet g)) :
    IsSmooth fun g => Λ g * b (logDet g) := by
  refine Calculus.isSmooth_of_class (fun φ => ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ φ = fun g => Λ g * b (logDet g)) ?_ ⟨b, smooth, rfl⟩ ⟨0, level⟩
  rintro _ ⟨b, s, rfl⟩
  refine ⟨(continuous_subtype_val.comp Λ.2).mul (s.continuous.comp continuous_logDet), fun X => ?_⟩
  obtain ⟨l, e⟩ := GaussianFoundations.HeckeCharacters₂.exists_linear (E := ℝ) ⟨fun t => Λ (flow X t), by simp, by simp [flow_add]⟩ (Λ.2.comp (continuous_flow X))
  obtain ⟨m, f⟩ : ∃ m : ℝ →L[ℝ] ℝ, ∀ t, logDet (flow X t : G k 1) = m t :=
    ⟨(AddMonoidHom.mk' (fun t => logDet (flow X t : G k 1)) (by simp [flow_add, logDet_mul])).toRealLinearMap (continuous_logDet.comp (continuous_flow X)),
      fun _ => rfl⟩
  obtain ⟨d, s'⟩ := contDiff_infty_iff_deriv.1 s
  refine ⟨_, ⟨fun y => l 1 * I * b y + m 1 * deriv b y, (contDiff_const.mul s).add (contDiff_const.mul s'), rfl⟩, fun g => ?_⟩
  simp only [AddChar.coe_mk] at e
  simp only [map_mul, logDet_mul, e, f, Circle.coe_mul, Circle.coe_exp]
  exact (((l.hasDerivAt.ofReal_comp.mul_const I).cexp.const_mul (Λ g : ℂ)).fun_mul
    ((d _).hasDerivAt.scomp (0 : ℝ) (m.hasDerivAt.const_add (logDet g)))).congr_deriv (by simp; ring)

variable (k) in
theorem exists_line : ∃ ν : Measure ℝ, ν.IsAddRightInvariant ∧ IsFiniteMeasureOnCompacts ν ∧ ν.IsOpenPosMeasure ∧ ∀ (Λ : G k 1 →ₜ* Circle) (b : ℝ → ℂ),
    Continuous b → eLpNorm (fun g => Λ g * b (logDet g)) 2 (quot (global k 1) .univ) = eLpNorm b 2 ν := by
  have q := (unimodular_of_le_global (le_refl (global k 1))).isQuot (unimodular_univ k 1).1 (Set.subset_univ _)
  have meas := (continuous_logDet (k := k) (n := 1)).measurable
  have inv : LeftInv (global k 1 : Set (G k 1)) logDet := fun γ m g => by rw [logDet_mul, logDet, absDet_of_mem_global m]; simp
  have onto (r : ℝ) : ∃ a : G k 1, logDet a = r := ⟨_, (logDet_scalar (r / 2)).trans (by simp; ring)⟩
  refine ⟨(quot (global k 1 : Set (G k 1)) .univ).map logDet, ⟨fun r => ?_⟩, ⟨fun K h => ?_⟩, ⟨fun U o ⟨r, m⟩ => ?_⟩, fun Λ b c => ?_⟩
  · obtain ⟨a, rfl⟩ := onto r
    refine .trans ?_ ((q.sameOn_mul_right (a := a) (unimodular_univ k 1) trivial).map_eq meas inv)
    rw [Measure.map_map (by fun_prop) meas, Measure.map_map meas (by fun_prop)]
    simp only [Function.comp_def, logDet_mul]
  · obtain ⟨C, c, cover⟩ := exists_compact (k := k) h
    exact (Measure.map_apply meas h.measurableSet).trans_lt (q.measure_lt_top c fun g m _ => cover g m)
  · obtain ⟨a, rfl⟩ := onto r
    exact (Measure.map_apply meas o.measurableSet).trans_ne (q.measure_pos (o.preimage continuous_logDet) (fun γ m g => congrArg (· ∈ U) (inv γ m g))
      ⟨a, m, trivial⟩).ne'
  · rw [eLpNorm_map_measure c.aestronglyMeasurable meas.aemeasurable]
    have c := c.comp (continuous_logDet (k := k) (n := 1))
    exact eLpNorm_congr_norm_ae ((continuous_subtype_val.comp Λ.2).mul c).aestronglyMeasurable c.aestronglyMeasurable (by simp)

theorem exists_spectral {V} (h : Plancherel F V 1) {ψ : Hecke k} (top : ψ.𝔪 = ⊤) :
    ∃ τ ∈ Adelic.spectrum F V 1 0, ∃ t : ℝ, ∀ v, heckeValue 1 v 1 (params F τ v) = ψ.χ v.asIdeal * exp (t * Real.log (ResidueFieldSize v) * I) := by
  obtain ⟨Z, -, h⟩ := h
  obtain ⟨Λ, global, units, value⟩ := exists_adelic top
  obtain ⟨ν, _, _, _, line⟩ := exists_line k
  obtain ⟨b, smooth, c, ne⟩ : ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 ≠ 0 :=
    have b : ContDiffBump (0 : ℝ) := default
    ⟨Complex.ofRealCLM ∘ b, Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left rfl,
      by simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]⟩
  have cont := smooth.continuous
  have level : HasLevel 0 fun g => Λ g * b (logDet g) := fun a m g => by
    have : absDet a = 1 := absDet_of_mem_maximalCompact ⟨by simp [infPart_of_mem_Cong m], fun v => (m.2 v).1⟩
    simp [units a m, logDet, absDet_mul, this]
  obtain ⟨X, _, μ, τ, h⟩ := h _ 0 (isSmooth_char Λ smooth level) level (fun γ m g => by simp [global γ m, logDet, absDet_mul, absDet_of_mem_global m])
    ((exists_compact c).imp fun C h => ⟨h.1, fun g n => h.2 g (subset_tsupport _ (right_ne_zero_of_mul n))⟩)
  have nz (v : Place k) : ψ.χ v.asIdeal ≠ 0 := have ⟨a, m, _⟩ := exists_hecke_eq v; value v a m ▸ Circle.coe_ne_zero _
  let ℓ (v : Place k) := Real.log (ResidueFieldSize v)
  let u (v : Place k) (x : X) := (ψ.χ v.asIdeal)⁻¹ * heckeValue 1 v 1 (params F (τ x) v)
  have acts (m : Multiset (Place k)) : ∃ T t, Acts F 1 Z 0 T t ∧ (m.map u).prod = (fun x => t (τ x)) ∧
      T (fun g => Λ g * b (logDet g)) = fun g => Λ g * b (logDet g - (m.map ℓ).sum) := by
    induction m using Multiset.induction with
    | empty => exact ⟨_, _, .const 1, rfl, by simp⟩
    | cons v m ih =>
      obtain ⟨T, t, acts, e, f⟩ := ih
      obtain ⟨a, mem, eq⟩ := exists_hecke_eq v
      refine ⟨_, _, ((Acts.const (ψ.χ v.asIdeal)⁻¹).comp (.hecke v 1 rfl)).comp acts, by rw [Multiset.map_cons, Multiset.prod_cons, e]; rfl, funext fun g => ?_⟩
      have : logDet a = -ℓ v := by simp [logDet, HeckeAction.absDet_of_mem_orderSet mem, ℓ]
      simp [f, eq, right, value v a mem, logDet_mul, this, ← sub_eq_add_neg, sub_sub]
      field_simp [nz v]
  choose T t acts prod shift using acts
  have size (m : Multiset (Place k)) : eLpNorm (m.map u).prod 2 μ = eLpNorm b 2 ν := by
    rw [prod, ← (h _ _ (acts m)).2, shift, line Λ (fun y => b (y - _)) (by fun_prop)]
    exact eLpNorm_comp_measurePreserving cont.aestronglyMeasurable (measurePreserving_sub_right ν _)
  have : NeZero μ := ⟨by
    rintro rfl
    exact ne (congrFun (ν.eq_of_ae_eq ((eLpNorm_eq_zero_iff two_ne_zero).1 ((size 0).symm.trans (by simp))) cont continuous_const) 0)⟩
  obtain ⟨C, near⟩ := exists_shift_le ν (smooth.of_le (by simp)) c
  obtain ⟨x, t, e⟩ := (ae_exists_eq_exp (C := C) (ℓ := ℓ) (u := u) (fun v => (h _ _ (.hecke v 1 rfl)).1.const_mul _) (cont.memLp_of_hasCompactSupport c).eLpNorm_ne_top
    (i₀ := Classical.arbitrary _) (Real.log_pos (Nat.one_lt_cast.2 (GaussianFoundations.Ideles.one_lt_pnorm _))).ne' size fun m n => by
      refine le_trans (le_of_eq ?_) (near _ _)
      rw [← line Λ _ (by fun_prop)]
      convert (h _ _ ((acts m).add ((Acts.const (-1)).comp (acts n)))).2.symm using 2 <;> ext <;> simp [prod, shift] <;> ring).exists
  exact ⟨_, (τ x).2, t, fun v => (inv_mul_eq_iff_eq_mul₀ (nz v)).1 (e v)⟩

theorem exists_rank_one (K : F.SatisfiesClassicalTheorems) {ψ : Hecke k} (top : ψ.𝔪 = ⊤) : ∃ (σ : _) (t : ℝ), ∀ v, F.α σ v = {ψ.χ v.asIdeal * exp (t * Real.log (ResidueFieldSize v) * I)} := by
  obtain ⟨⟨P⟩, V, A⟩ := K
  obtain ⟨τ, ⟨rank, vectors⟩, t, e⟩ := exists_spectral (A.plancherel 1 le_rfl) top
  obtain ⟨⟨σ, r⟩, rfl⟩ := Multiset.card_eq_one.1 <| le_antisymm
    (by simpa [rank] using Multiset.sum_map_le_sum_map (s := τ) (fun _ => 1) (F.rank ·.1) fun π _ => P.rank_pos _) (τ.card_pos.2 (by rintro rfl; simp at rank))
  replace rank : F.rank σ = 1 := by simpa using rank
  obtain ⟨φ, mem, ne, level⟩ : ∃ φ ∈ V 1 σ, φ ≠ 0 ∧ HasLevel 0 φ := rank ▸ (vectors _ (Multiset.mem_singleton_self _)).2
  refine ⟨σ, t, fun v => ?_⟩
  obtain ⟨z, α⟩ := Multiset.card_eq_one.1 ((P.card_α σ v).trans rank)
  have unit : ‖z‖ = 1 := by
    obtain ⟨a, -, eq⟩ := exists_hecke_eq v
    have step g : φ (g * a) = z * φ g := by
      simpa [eq, right, heckeValue, α] using congrFun ((A.meaning 1 σ).hecke v 1 φ mem fun a m => level a (Cong_mono (Set.subset_univ _) (by simp) m)) g
    obtain ⟨B, bound⟩ := ((A.meaning 1 σ).cuspidal φ mem).bounded []
    obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
    refine (mul_eq_right₀ ((norm_pos_iff.2 ne).trans_le (le_ciSup (f := (‖φ ·‖)) ⟨B, Set.forall_mem_range.2 bound⟩ g)).ne').1 ?_
    simpa [step, Real.mul_iSup_of_nonneg] using (Equiv.mulRight a).iSup_comp (g := (‖φ ·‖))
  replace e : z * ((ResidueFieldSize v : ℝ) ^ (-r) : ℝ) = ψ.χ v.asIdeal * exp (t * Real.log (ResidueFieldSize v) * I) := .trans (by simp [heckeValue, params, α]) (e v)
  have := congr(‖$e‖)
  rw [norm_mul, norm_mul, unit, ψ.norm_eq _ v.ne_bot (by simp [top, Ideal.isCoprime_iff_sup_eq]), ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg (by positivity), one_mul] at this
  rw [α, ← e, this]; simp

theorem exists_separates (K : F.SatisfiesClassicalTheorems) : ∃ (τ : F.Form) (ψ : Hecke k) (t : ℝ), Separates τ ∧ ∀ v, F.α τ v = {ψ.χ v.asIdeal * exp (t * Real.log (ResidueFieldSize v) * I)} := by
  obtain ⟨ψ, top, apart⟩ := exists_apart k
  obtain ⟨σ, s, e⟩ := exists_rank_one K top
  obtain ⟨P⟩ := K.1
  obtain ⟨τ, t, normal, f⟩ := exists_normalised P σ
  have α v : F.α τ v = {ψ.χ v.asIdeal * exp ((s - t : ℝ) * Real.log (ResidueFieldSize v) * I)} := by
    obtain ⟨z, α, e⟩ := Multiset.map_eq_singleton.1 ((f v).symm.trans (e v))
    rw [α, Complex.ofReal_sub, sub_mul, sub_mul, Complex.exp_sub, mul_div_assoc', ← e, Automorphic.Primes.osc_eq_exp_log_pnorm_mul_I]
    exact congrArg _ (eq_div_of_mul_eq (Complex.exp_ne_zero _) (by rw [show ResidueFieldSize v = GaussianFoundations.Ideles.pnorm v from rfl]; push_cast; ring_nf))
  refine ⟨τ, ψ, _, ⟨by simp [← P.card_α τ (Classical.arbitrary _), α], normal, .of_forall fun v j e => apart (norm_bar₂ v) j.ne_zero ?_⟩, α⟩
  simpa [Forms.seq, powerSums, α, norm_bar₂, mul_pow] using e.symm

end FormsAsCovers.Close.Converse
