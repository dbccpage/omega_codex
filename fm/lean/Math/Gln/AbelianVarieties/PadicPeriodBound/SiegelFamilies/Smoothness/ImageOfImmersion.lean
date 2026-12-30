import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.ProductOverSheetsKey
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Smoothness.SystemOfParameters

open Filter Topology MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.E
variable {σ W : Type} [Fintype σ] [NormedAddCommGroup W] [NormedSpace ℂ W] {r : ℕ}

def Idl (N : Set (σ → ℂ)) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ x ∈ N, eval x F = 0}
  add_mem' a b x hx := by rw [map_add, a x hx, b x hx, add_zero]
  zero_mem' x _ := map_zero _
  smul_mem' c f a x hx := by rw [smul_eq_mul, map_mul, a x hx, mul_zero]

abbrev ev (F : MvPolynomial σ ℂ) : (σ → ℂ) → ℂ := fun x => eval x F

theorem analyticAt_mvPolynomial_eval₃ (F : MvPolynomial σ ℂ) (x : σ → ℂ) : AnalyticAt ℂ (ev F) x := analyticAt_polynomialFunction (pol_eval F) x

theorem eval_eq_zero_of_mem_closure {N : Set (σ → ℂ)} {F : MvPolynomial σ ℂ} (hF : F ∈ Idl N) {x : σ → ℂ} (hx : x ∈ closure N) : eval x F = 0 :=
  closure_minimal (t := {x | ev F x = 0}) hF (isClosed_eq (pol_cont (pol_eval F)) continuous_const) hx

variable {D : Set W} {Φ : W → σ → ℂ}

theorem isPrime_vanishingIdeal_image (ho : IsOpen D) (hc : IsPreconnected D) (hn : D.Nonempty) (ha : AnalyticOnNhd ℂ Φ D) : (Idl (Φ '' D)).IsPrime := by
  refine ⟨fun h => ?_, fun {f g} h => ?_⟩
  · obtain ⟨w, hw⟩ := hn
    have : (1 : MvPolynomial σ ℂ) ∈ Idl (Φ '' D) := h ▸ Submodule.mem_top
    simpa using this _ ⟨w, hw, rfl⟩
  · refine or_iff_not_imp_left.2 fun hf => ?_
    have : ∃ w ∈ D, eval (Φ w) f ≠ 0 := by
      by_contra hn
      refine hf ?_
      rintro _ ⟨w, hw, rfl⟩
      by_contra e
      exact hn ⟨w, hw, e⟩
    obtain ⟨w, hw, e⟩ := this
    rintro _ ⟨u, hu, rfl⟩
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun u => ev g (Φ u))
      (fun u hu => (analyticAt_mvPolynomial_eval₃ g _).comp (ha u hu)) hc hw ?_ hu
    filter_upwards [((analyticAt_mvPolynomial_eval₃ f _).comp (ha w hw)).continuousAt.eventually_ne e, ho.mem_nhds hw] with z a b
    have := h _ ⟨z, b, rfl⟩
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left a

theorem fderiv_eval_image_tangent_eq_zero (ho : IsOpen D) (ha : AnalyticOnNhd ℂ Φ D) {F : MvPolynomial σ ℂ} (hF : F ∈ Idl (Φ '' D)) {w : W} (hw : w ∈ D) (u : W) :
    fderiv ℂ (ev F) (Φ w) (fderiv ℂ Φ w u) = 0 := by
  have h1 := fderiv_comp w (analyticAt_mvPolynomial_eval₃ F _).differentiableAt (ha w hw).differentiableAt
  have h2 : ev F ∘ Φ =ᶠ[𝓝 w] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hw] with z hz
    exact hF _ ⟨z, hz, rfl⟩
  rw [h2.fderiv_eq, fderiv_fun_const] at h1
  exact (DFunLike.congr_fun h1 u).symm

theorem ev_line (F : MvPolynomial σ ℂ) (x v : σ → ℂ) : HasDerivAt (fun s : ℂ => eval (x + s • v) F) (fderiv ℂ (ev F) x v) 0 :=
  (analyticAt_mvPolynomial_eval₃ F x).differentiableAt.hasFDerivAt.hasLineDerivAt v

structure Sit (D : Set W) (Φ : W → σ → ℂ) (T : (σ → ℂ) →L[ℂ] Fin (r + 1) → ℂ) : Prop where
  op : IsOpen D
  cn : IsPreconnected D
  an : AnalyticOnNhd ℂ Φ D
  rk : Module.finrank ℂ W = r + 1
  im : ∀ w ∈ D, Φ w ≠ 0 → ∀ v, fderiv ℂ Φ w v = 0 → v = 0
  dep : ∀ u : Fin (r + 2) → σ, ∃ Q : MvPolynomial (Fin (r + 2)) ℂ, Q ≠ 0 ∧ rename u Q ∈ Idl (Φ '' D)
  boundary₂ : ∃ h, h ∉ Idl (Φ '' D) ∧ ∀ x ∈ closure (Φ '' D) \ Φ '' D, eval x h = 0
  bd : ∃ c, 0 ≤ c ∧ ∀ x ∈ Φ '' D, ‖x‖ ≤ c * ‖T x‖
  pt : ∃ w ∈ D, ∀ v, T (fderiv ℂ Φ w v) = 0 → v = 0

variable {T : (σ → ℂ) →L[ℂ] Fin (r + 1) → ℂ} [FiniteDimensional ℂ W]

theorem Sit.sec (h : Sit D Φ T) {w : W} (hw : w ∈ D) (e : ∀ v, T (fderiv ℂ Φ w v) = 0 → v = 0) : Sec (Φ '' D) T (Φ w) :=
  sec_of (h.an w hw) e (by simp [h.rk]) (mem_of_superset (h.op.mem_nhds hw) fun u hu => ⟨u, hu, rfl⟩)

theorem Sit.ind (h : Sit D Φ T) {f : (Fin (r + 1) → ℂ) → ℂ} (hf : f ∈ Pol _) (e : ∀ x ∈ Φ '' D, f (T x) = 0) (η) : f η = 0 := by
  obtain ⟨w, hw, h1⟩ := h.pt
  obtain ⟨s, -, -, h2⟩ := h.sec hw h1
  exact pol_zero hf (h2.mono fun z hz => hz.2 ▸ e _ hz.1) η

theorem Sit.unr (h : Sit D Φ T) {x : σ → ℂ} (hx : x ∈ Φ '' D) (h0 : x ≠ 0) (F : σ → MvPolynomial σ ℂ) (hF : ∀ i, F i ∈ Idl (Φ '' D))
    (e : ∀ v, T v = 0 → (∀ i, fderiv ℂ (ev (F i)) x v = 0) → v = 0) :
    Sec (Φ '' D) T x ∧ ∃ U ∈ 𝓝 x, Set.InjOn T (Φ '' D ∩ U) := by
  constructor
  · obtain ⟨w, hw, rfl⟩ := hx
    exact h.sec hw fun v hv => h.im w hw h0 v (e _ hv fun i => fderiv_eval_image_tangent_eq_zero h.op h.an (hF i) hw v)
  · have h1 : HasFDerivAt (fun z => (T z, fun i => ev (F i) z)) (T.prod (ContinuousLinearMap.pi fun i => fderiv ℂ (ev (F i)) x)) x :=
      T.hasFDerivAt.prodMk (hasFDerivAt_pi.2 fun i => (analyticAt_mvPolynomial_eval₃ _ x).differentiableAt.hasFDerivAt)
    obtain ⟨U, hU, hi⟩ := locInj (f := fun z => (T z, fun i => ev (F i) z)) (x := x)
      ((T.analyticAt x).prod (AnalyticAt.pi fun i => analyticAt_mvPolynomial_eval₃ _ x)) fun v hv => by
        rw [h1.fderiv] at hv
        exact e v (congrArg Prod.fst hv) fun i => congrFun (congrArg Prod.snd hv) i
    exact ⟨U, hU, fun y hy z hz a => hi hy.2 hz.2 (Prod.ext a (funext fun i => (hF i y hy.1).trans (hF i z hz.1).symm))⟩

theorem Sit.gd (h : Sit D Φ T) : ∃ d c δ, Gd (Φ '' D) T d c δ := by
  classical
  obtain ⟨c, c0, hc⟩ := h.bd
  obtain ⟨g, hg, hb⟩ := h.boundary₂
  haveI := isPrime_vanishingIdeal_image h.op h.cn (h.pt.imp fun _ a => a.1) h.an
  choose t ht using fun j => lin_eval ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (r + 1) => ℂ) j).comp T)
  have e1 : ∀ z, (eval z).comp (aeval (R := ℂ) t).toRingHom = eval (T z) := fun z =>
    ringHom_ext (fun a => by simp) fun j => by simp [ht]
  have e2 : ∀ z Q, eval z (aeval (R := ℂ) t Q) = eval (T z) Q := fun z Q => DFunLike.congr_fun (e1 z) Q
  have e3 : ∀ z (A : Polynomial (MvPolynomial (Fin (r + 1)) ℂ)) i,
      eval z (A.eval₂ (aeval (R := ℂ) t).toRingHom (X i)) = (A.map (eval (T z))).eval (z i) := fun z A i => by
    rw [Polynomial.hom_eval₂, e1, eval_X, Polynomial.eval_map]
  have hi : ∀ Q : MvPolynomial (Fin (r + 1)) ℂ, aeval t Q ∈ Idl (Φ '' D) → Q = 0 := fun Q hQ =>
    MvPolynomial.funext fun η => (h.ind (pol_eval Q) (fun x hx => (e2 x Q).symm.trans (hQ x hx)) η).trans (map_zero _).symm
  have dv : ∀ f, f ∉ Idl (Φ '' D) → ∃ d : MvPolynomial (Fin (r + 1)) ℂ, d ≠ 0 ∧
      ∀ x ∈ closure (Φ '' D), eval (T x) d ≠ 0 → eval x f ≠ 0 := fun f hf => by
    obtain ⟨d, d0, g, hd⟩ := alg_dvd h.dep t hf
    refine ⟨d, d0, fun x hx a b => a ?_⟩
    have := eval_eq_zero_of_mem_closure hd hx
    rwa [map_add, map_mul, b, mul_zero, zero_add, e2] at this
  choose A hA hA' using fun i => alg_sep h.dep hi (X i)
  choose d d0 hd using fun i => dv _ (hA' i)
  obtain ⟨b, b0, hb'⟩ := dv g hg
  have sp : ∀ η, eval η (X 0 * b * ∏ i, d i) ≠ 0 → η 0 ≠ 0 ∧ eval η b ≠ 0 ∧ ∀ i, eval η (d i) ≠ 0 := fun η a => by
    simpa [Finset.prod_eq_zero_iff, and_assoc] using a
  have der : ∀ x ∈ Φ '' D, ∀ i, eval (T x) (d i) ≠ 0 → ((A i).map (eval (T x))).derivative.eval (x i) ≠ 0 := fun x hx i a => by
    rw [Polynomial.derivative_map, ← e3]
    exact hd i x (subset_closure hx) a
  refine ⟨ev (X 0 * b * ∏ i, d i), c, ∏ i, (A i).natDegree, pol_eval _, ?_, c0, hc, fun x hx a => ?_, fun η a => ?_⟩
  · by_contra hn
    refine mul_ne_zero (mul_ne_zero (X_ne_zero 0) b0) (Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => d0 i)
      (MvPolynomial.funext fun η => ?_)
    by_contra a
    exact hn ⟨η, by simpa only [map_zero] using a⟩
  · obtain ⟨a1, a2, a3⟩ := sp _ a
    have hN : x ∈ Φ '' D := by
      by_contra hn
      exact hb' x hx a2 (hb x ⟨hx, hn⟩)
    refine ⟨hN, h.unr hN (fun e => a1 (by simp [e])) _ hA fun v hv e => funext fun i => ?_⟩
    have h1 := ev_line ((A i).eval₂ (aeval (R := ℂ) t).toRingHom (X i)) x v
    rw [e i] at h1
    simp only [e3, map_add, map_smul, hv, smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : HasDerivAt (fun s : ℂ => x i + s * v i) (v i) 0 := (hasDerivAt_mul_const _).const_add _
    have h3 := HasDerivAt.comp_of_eq (0 : ℂ) (((A i).map (eval (T x))).hasDerivAt (x i)) h2 (by simp)
    exact (mul_eq_zero.1 (h3.unique h1)).resolve_left (der x hN i (a3 i))
  · refine ⟨(Fintype.piFinset fun i => ((A i).map (eval η)).roots.toFinset).filter fun z => z ∈ Φ '' D ∧ T z = η, ?_, ?_⟩
    · ext z
      rw [Finset.mem_coe, Finset.mem_filter]
      refine and_iff_right_of_imp ?_
      rintro ⟨hz, rfl⟩
      refine Fintype.mem_piFinset.2 fun i => Multiset.mem_toFinset.2 ((Polynomial.mem_roots fun e => ?_).2 ?_)
      · exact der z hz i ((sp _ a).2.2 i) (by simp [e])
      · exact (e3 z _ i).symm.trans (hA i z hz)
    · refine (Finset.card_filter_le _ _).trans ?_
      rw [Fintype.card_piFinset]
      refine Finset.prod_le_prod fun i _ => ?_
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le)

end MumfordTateTateForms.LG.LevelRing.E
