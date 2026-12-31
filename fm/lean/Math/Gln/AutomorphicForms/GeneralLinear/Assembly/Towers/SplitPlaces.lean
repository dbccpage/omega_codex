import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers

open NumberField Filter RamanujanSelberg Matrix Topology
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground

section
variable {K : Type} [Field K] [NumberField K]

theorem spl_bd_add {φ ψ : Pl K → ℂ} : Bd φ → Bd ψ → Bd (φ + ψ) := fun ⟨C, h⟩ ⟨D, h'⟩ =>
  ⟨C + D, fun v => (norm_add_le _ _).trans (add_le_add (h v) (h' v))⟩

theorem spl_bd_sub {φ ψ : Pl K → ℂ} : Bd φ → Bd ψ → Bd (φ - ψ) := fun ⟨C, h⟩ ⟨D, h'⟩ =>
  ⟨C + D, fun v => (norm_sub_le _ _).trans (add_le_add (h v) (h' v))⟩

theorem spl_norm_trace_le {d : ℕ} (U : unitaryGroup (Fin d) ℂ) : ‖U.val.trace‖ ≤ d :=
  (norm_sum_le _ _).trans (by simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => entry_norm_bound_of_unitary U.2 i i)

theorem spl_window_finite {u : ℝ → ℝ} (hu : HasCompactSupport u) (x : ℝ) : {v : DegOne K | u (Real.log (q v.1) - x) ≠ 0}.Finite := by
  obtain ⟨B, hB⟩ := hu.isCompact.bddAbove
  have inj : Function.Injective fun v : DegOne K => v.1.asIdeal := fun v w h => Subtype.ext (IsDedekindDomain.HeightOneSpectrum.ext h)
  refine ((Ideal.finite_setOf_absNorm_le (S := 𝓞 K) ⌈Real.exp (B + x)⌉₊).preimage inj.injOn).subset fun v hv => ?_
  have h1 : Real.log (q v.1) - x ≤ B := hB (subset_tsupport u hv)
  have h2 : q v.1 ≤ ⌈Real.exp (B + x)⌉₊ := (Real.le_exp_log _).trans ((Real.exp_le_exp.2 (by linarith)).trans (Nat.le_ceil _))
  exact Nat.cast_le.1 h2

variable {R : Sys K → Prop} (L : Level K R)

noncomputable def Level.reTr {d : ℕ} (τ : Param L.H d) (v : Pl K) : ℝ :=
  if h : (Ideal.absNorm v.asIdeal).Prime then (τ (L.Fr ⟨v, h⟩)).val.trace.re else 0

theorem Level.reTr_bd {d : ℕ} (τ : Param L.H d) : Bd fun v => (L.reTr τ v : ℂ) := by
  refine ⟨d, fun v => ?_⟩
  rw [Complex.norm_real, Level.reTr]
  split_ifs
  · exact (Complex.abs_re_le_norm _).trans (spl_norm_trace_le _)
  · simp

theorem Level.hasDirichletMean_re_trace_zero (abel : AbelLocalAveragesToDirichletMean) {d : ℕ} (τ : Param L.H d) (s : Schur τ) (n : (fun g => (τ g).val.trace) ≠ 1) (c : ∀ z, (∀ g, z * g = g * z) → τ z = 1) :
    HasDirichletMean₂ (fun v => (L.reTr τ v : ℂ)) 0 := by
  refine abel K _ (L.reTr_bd τ) fun u cu su => ?_
  refine (L.cheb d τ s (fun t => c _ (L.real_comm t)) n (fun y => (u y : ℂ)) (Complex.continuous_ofReal.comp cu) (su.comp_left Complex.ofReal_zero)).congr fun x => ?_
  rw [Complex.re_tsum]
  · refine tsum_congr fun v => ?_
    rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul, Level.reTr, dif_pos v.2]
  · refine summable_of_ne_finset_zero (s := (spl_window_finite (K := K) su x).toFinset) fun v hv => ?_
    have : u (Real.log (q v.1) - x) = 0 := by simpa using hv
    simp [this]

include L in
theorem Level.tm (uni : St_uni) (α : Sys K) (h : R α) : Tm α := by
  obtain ⟨d, ρ, hρ⟩ := L.absolute α h
  refine ⟨d, (L.ex.and hρ).mono fun v ⟨⟨u, hu⟩, h⟩ => h u hu ▸ ⟨?_, uni d _⟩⟩
  rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem Level.ip (mn : PlaceMeanRules K) (dg : DegreeOnePlaceRules K) (ad : AdP) (abel : AbelLocalAveragesToDirichletMean) {d : ℕ} (σ : Param L.H d) (s : Schur σ) (φ : Pl K → ℂ) (b : Bd φ)
    (h : ∀ᶠ v in cofinite, ∀ u, L.IsFrob v u → (σ u).val.trace = φ v) : HasMeanInnerProduct φ φ 1 := by
  obtain ⟨r, e, τ, t1, t2⟩ := ad L.H d σ s
  have b1 : Bd fun _ : Pl K => (1 : ℂ) := ⟨1, by simp⟩
  have b2 : Bd (∑ i, fun v => (L.reTr (τ i) v : ℂ)) := Finset.sum_induction _ Bd (fun _ _ => spl_bd_add) ⟨0, by simp⟩ fun i _ => L.reTr_bd _
  have b3 : Bd fun v => φ v * conj (φ v) := by
    obtain ⟨C, hC⟩ := b
    exact ⟨C * C, fun v => by simpa using mul_self_le_mul_self (norm_nonneg _) (hC v)⟩
  have m2 := mn.sum _ Finset.univ (fun i v => (L.reTr (τ i) v : ℂ)) (fun _ => 0) fun i _ => ⟨L.reTr_bd _, L.hasDirichletMean_re_trace_zero abel _ (t2 i).1 (t2 i).2.1 (t2 i).2.2⟩
  have fr : ∀ᶠ v : Pl K in cofinite, ∀ hv : (Ideal.absNorm v.asIdeal).Prime, L.IsFrob v (L.Fr ⟨v, hv⟩) := by
    refine ((eventually_cofinite.1 L.frob).image Subtype.val).subset fun v hv => ?_
    obtain ⟨p, hp⟩ := not_forall.1 hv
    exact ⟨⟨v, p⟩, hp, rfl⟩
  have b4 := spl_bd_sub b3 (spl_bd_add b1 b2)
  have m3 := dg.small _ b4 ((fr.and h).mono fun v ⟨h1, h2⟩ hv => by
    have p := (dg.deg v).2.2 hv
    have t := t1 (L.Fr ⟨v, p⟩)
    rw [h2 _ (h1 p), Complex.mul_conj] at t
    have t' := congrArg (fun z : ℂ => (z.re : ℂ)) t
    simp only [Complex.ofReal_re, Complex.add_re, Complex.one_re, Complex.re_sum, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_sum] at t'
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Complex.mul_conj, Level.reTr, dif_pos p, t', sub_self])
  have := mn.add _ _ _ _ b4 (spl_bd_add b1 b2) m3 (mn.add _ _ _ _ b1 b2 mn.one m2)
  rw [sub_add_cancel] at this
  simpa [HasMeanInnerProduct] using this
end

theorem s_split : St_split := by
  intro uni mn dg dec ad abel K _ _ R L α h
  refine ⟨L.tm uni α h, ?_⟩
  obtain ⟨d, ρ, hρ⟩ := L.absolute α h
  obtain ⟨r, e, σ, s1, s2⟩ := dec L.H d ρ
  choose β b1 b2 using fun i => L.param _ (σ i)
  refine ⟨r, β, fun i => ⟨b1 i, L.ip (mn K) (dg K) ad abel (σ i) (s2 i).1 _ ((mn K).tm _ (L.tm uni _ (b1 i))) (b2 i)⟩, ?_⟩
  refine (L.ex.and (hρ.and (eventually_all.2 b2))).mono fun v ⟨⟨u, hu⟩, h1, h2⟩ => ?_
  rw [Finset.sum_apply, tr, ← h1 u hu, ← trace_eq_sum_roots_charpoly, s1]
  exact Finset.sum_congr rfl fun i _ => h2 i u hu

end GeneralLinearForms.LanglandsGroupStatements
