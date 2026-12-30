import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.BerkovichSpectrum
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Divisor.StandardFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.Evaluation
noncomputable section
open PadicHodge Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
open C.Rec hiding deg
open Blk Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime] {X B : Type} {D : Disc p (Fin 1) X} [NormedCommRing B] [Algebra ℂ_[p] B] {ρ ε : ℝ} {x y : X} {J : Ivl}

variable (D) in
def tt : AddChar (PInvertedNaturals p) (Hol D) where
  toFun := Hol.coord D 0
  map_zero_eq_one' := Hol.ext fun x => (Hol.ev_mk (Disc.T_mem _ _) x).trans (by simp)
  map_add_eq_mul' a b := Hol.ext fun x => by
    simp only [map_mul, Hol.coord, Hol.ev_mk (Disc.T_mem _ _)]; exact AddChar.map_add_eq_mul ..

@[simp] theorem ev_tt (a) : Hol.ev D x (tt D a) = D.T x 0 a := Hol.ev_mk (Disc.T_mem _ _) x

def cf (a : PInvertedNaturals p) : Hol D →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := D.coeff (Hol.ev D · f) fun _ => a
  map_add' f g := congrFun (Disc.coeff_add (Hol.mem D f) (Hol.mem D g)) _
  map_smul' c f := congrFun (Disc.coeff_smul c (Hol.mem D f)) _

theorem seriesCoeff_monomial (a b : PInvertedNaturals p) : cf a (tt D b) = if a = b then 1 else 0 := by
  show D.coeff _ _ = _
  simpa [Leg.mon_eq, funext_iff] using D.coeff_mon (fun _ => b) fun _ => a

theorem hasSum_ev (f : Hol D) (x) : HasSum (fun a => cf a f * D.T x 0 a) (Hol.ev D x f) := by
  have := (Equiv.funUnique (Fin 1) _).symm.hasSum_iff.2 ((Disc.isSeries_coeff (Hol.mem D f)).sum x)
  simp only [Leg.mon_eq] at this
  exact this

theorem tendsto_norm_seriesCoeff_mul_rpow (f : Hol D) (h0 : 0 < ρ) (h1 : ρ < 1) : Tendsto (fun a : PInvertedNaturals p => ‖cf a f‖ * ρ ^ (a.1 : ℝ)) cofinite (𝓝 0) := by
  have := ((Disc.isSeries_coeff (Hol.mem D f)).conv ρ h0 h1).comp (Equiv.funUnique (Fin 1) _).symm.injective.tendsto_cofinite
  simp only [C.Rec.deg, Fin.sum_univ_one] at this
  exact this

theorem norm_eval_le_iff_seriesCoeff (f : Hol D) (h0 : 0 < ρ) (h1 : ρ < 1) : (∀ x, D.rad x ≤ ρ → ‖Hol.ev D x f‖ ≤ ε) ↔ ∀ a, ‖cf a f‖ * ρ ^ (a.1 : ℝ) ≤ ε := by
  rw [Disc.norm_le_iff_on (Hol.mem D f) h0 h1, (Equiv.funUnique (Fin 1) _).symm.surjective.forall]
  simp only [C.Rec.deg, Fin.sum_univ_one]
  rfl

theorem exists_of_poly {g} (h : g ∈ D.poly ⊤) : ∃ G, (∀ x, Hol.ev D x G = g x) ∧ G ∈ Submodule.span ℂ_[p] (Set.range (tt D)) := by
  refine Ser.poly_ind (P := fun g => ∃ G, (∀ x, Hol.ev D x G = g x) ∧ G ∈ Submodule.span ℂ_[p] (Set.range (tt D))) (fun r _ a => ?_) ?_ h
  · exact ⟨r • tt D (a 0), by simp [Leg.mon_eq], Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)⟩
  · rintro _ _ ⟨a, a1, a2⟩ ⟨b, b1, b2⟩; exact ⟨a + b, by simp [a1, b1], add_mem a2 b2⟩

def IsDiscContinuous (φ : Hol D → B) : Prop := ∃ ρ < 1, ∃ C : ℝ, ∀ f, ∀ ε > 0, (∀ x, D.rad x ≤ ρ → ‖Hol.ev D x f‖ ≤ ε) → ‖φ f‖ ≤ C * ε

theorem IsDiscContinuous.ext (φ ψ : Hol D →ₗ[ℂ_[p]] B) (h : IsDiscContinuous φ) (k : IsDiscContinuous ψ) (e : ∀ a, φ (tt D a) = ψ (tt D a)) (f) : φ f = ψ f := by
  obtain ⟨r, r1, C, h⟩ := h
  obtain ⟨s, s1, C', k⟩ := k
  have : Tendsto (fun ε : ℝ => C * ε + C' * ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ((continuous_const_mul C).add (continuous_const_mul C')) _ _ (by simp))
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto (b := ‖φ f - ψ f‖) this (eventually_nhdsWithin_of_forall fun ε (e0 : 0 < ε) => ?_)))
  obtain ⟨g, g1, g2⟩ := Disc.mem_holIn.1 (Hol.mem D f) _ (max_lt r1 s1) ε e0
  obtain ⟨G, G1, G2⟩ := exists_of_poly g1
  have G2 : φ G = ψ G := LinearMap.eqOn_span (Set.forall_mem_range.2 e) G2
  have a := h (f - G) ε e0 fun x hx => by rw [map_sub, G1]; exact g2 x (le_max_of_le_left hx)
  have b := k (f - G) ε e0 fun x hx => by rw [map_sub, G1]; exact g2 x (le_max_of_le_right hx)
  have := norm_sub_le_of_le a b
  rwa [φ.map_sub, ψ.map_sub, G2, sub_sub_sub_cancel_right] at this

theorem exists_eval [IsUltrametricDist B] [CompleteSpace B] [IsBoundedSMul ℂ_[p] B] (t : AddChar (PInvertedNaturals p) B) (h0 : 0 < ρ) (h1 : ρ < 1)
    (h : ∀ a, ‖t a‖ ≤ ρ ^ (a.1 : ℝ)) : ∃ φ : Hol D →ₐ[ℂ_[p]] B, IsDiscContinuous φ ∧ (∀ a, φ (tt D a) = t a) ∧ ∀ f, HasSum (fun a => cf a f • t a) (φ f) := by
  have b (f : Hol D) (a) : ‖cf a f • t a‖ ≤ ‖cf a f‖ * ρ ^ (a.1 : ℝ) := (norm_smul_le _ _).trans (by gcongr; exact h a)
  choose φ s using fun f : Hol D => NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (b f) (tendsto_norm_seriesCoeff_mul_rpow f h0 h1))
  let L : Hol D →ₗ[ℂ_[p]] B := ⟨⟨φ, fun f g => (s _).unique (by simpa [add_smul] using (s f).add (s g))⟩,
    fun c f => (s _).unique (by simpa [mul_smul] using (s f).const_smul c)⟩
  have v (a) : L (tt D a) = t a := (s _).tsum_eq.symm.trans (by simp [seriesCoeff_monomial])
  have n (f ε) (e0 : ε > 0) (k : ∀ x, D.rad x ≤ ρ → ‖Hol.ev D x f‖ ≤ ε) : ‖φ f‖ ≤ ε :=
    (s f).tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le fun a => (b f a).trans ((norm_eval_le_iff_seriesCoeff f h0 h1).1 k a)
  have m (g) : (∀ a, L (g * tt D a) = L g * L (tt D a)) → ∀ f, L (g * f) = L g * L f := by
    obtain ⟨C, C0, hC⟩ := Ser.approx_bound (Disc.mem_holIn.1 (Hol.mem D g)) h1
    exact IsDiscContinuous.ext (L ∘ₗ .mulLeft _ g) (.mulLeft _ (L g) ∘ₗ L)
      ⟨ρ, h1, C, fun f ε e0 k => n (g * f) _ (mul_pos C0 e0) fun x hx => by rw [map_mul]; exact norm_mul_le_of_le (hC x hx) (k x hx)⟩
      ⟨ρ, h1, _, fun f ε e0 k => norm_mul_le_of_le le_rfl (n f ε e0 k)⟩
  refine ⟨.ofLinearMap L (by simpa using v 0) fun g => m g fun a => ?_, ⟨ρ, h1, 1, by simp only [one_mul]; exact n⟩, v, s⟩
  rw [mul_comm, m _ fun b => by simp only [v, ← AddChar.map_add_eq_mul], mul_comm]

variable (D x) in
def xi : AddChar (PInvertedNaturals p) (Cfl p) := (algebraMap (Fl p) (Cfl p)).toMonoidHom.compAddChar (Leg.tilt D x)

theorem xi_apply (a) : xi D x a = algebraMap _ _ (Leg.tilt D x a) := rfl
theorem norm_xi (a) : ‖xi D x a‖ = ‖D.T x 0 1‖ ^ (a.1 : ℝ) := by
  rw [xi_apply, norm_algebraMap_tilt, ← norm_addChar, ← Leg.untilt_tilt]; rfl

variable (D x) in
theorem exists_iota : ∃ φ : Hol D →ₐ[ℂ_[p]] Blk.Per p ℂ_[p], (∀ a, φ (tt D a) = Per.tch _ (xi D x a)) ∧ ∀ J, IsDiscContinuous (fun f => Per.res J (φ f)) ∧
    ∀ f, HasSum (fun a => cf a f • Ann.tch ℂ_[p] J (xi D x a)) (Per.res J (φ f)) := by
  obtain ⟨r, r0, r1, l⟩ := Ser.exists_rho (D.lt x 0)
  have (J : Ivl) := exists_eval (D := D) ((Ann.tch ℂ_[p] J).compAddChar (xi D x)) (ρ := r ^ (p : ℝ) ^ J.fst) (by positivity)
    (Real.rpow_lt_one r0.le r1 (rad_pos _)) fun a => (Ann.norm_teichmuller_le_gw (xi D x a)).trans <| by
      have := Ser.exponent_nonneg₂ a
      rw [gw_eq_of_norm_le_one, ← Real.rpow_mul r0.le, mul_comm, Real.rpow_mul r0.le] <;> rw [norm_xi]
      · gcongr
      · exact Real.rpow_le_one (norm_nonneg _) (D.lt x 0).le this
  choose φ c v s using this
  choose ψ e using fun f => Per.exists_of_compatible (φ · f) fun J J' k =>
    ((s J f).map (Ann.res k) (Ann.continuous_res k)).unique (by simpa [Function.comp_def] using s J' f)
  have i := Per.res_injective (p := p) (R := ℂ_[p]) (.pure 0)
  refine ⟨⟨⟨⟨⟨ψ, i ?_⟩, fun _ _ => i ?_⟩, i ?_, fun _ _ => i ?_⟩, fun _ => i ?_⟩, fun a => i ?_, fun J => ?_⟩
  iterate 6 simp [e, v]
  simpa [e] using And.intro (c J) (s J)

variable (D x) in
def iota : Hol D →ₐ[ℂ_[p]] Blk.Per p ℂ_[p] := (exists_iota D x).choose

@[simp] theorem iota_tt (a) : iota D x (tt D a) = Per.tch _ (xi D x a) := (exists_iota D x).choose_spec.1 a
variable (D x J) in
theorem isDiscContinuous_res_iota : IsDiscContinuous fun f => Per.res J (iota D x f) := ((exists_iota D x).choose_spec.2 J).1
variable (x J) in
theorem hasSum_iota (f) : HasSum (fun a => cf a f • Ann.tch ℂ_[p] J (xi D x a)) (Per.res J (iota D x f)) := ((exists_iota D x).choose_spec.2 J).2 f

@[simp] theorem scalarMap_self (c : ℂ_[p]) : cp p ℂ_[p] c = c :=
  UniformSpace.Completion.induction_on c (isClosed_eq (isHom_scalarMap p _).cont continuous_id) fun a => cp_coe_eq_algebraMap a

@[simp] theorem fontaineMap_iota (f) : fontaineMap (iota D x f) = Hol.ev D x f := by
  obtain ⟨r, r1, C, h⟩ := isDiscContinuous_res_iota D x (.pure 0)
  refine IsDiscContinuous.ext (fontaineMap.toLinearMap ∘ₗ (iota D x).toLinearMap) (Hol.ev D x).toLinearMap ⟨r, r1, C, fun f ε e k => (norm_fontaineMap_le _).trans (h f ε e k)⟩
    ⟨_, D.rad_lt x, 1, fun f ε _ k => by simpa using k x le_rfl⟩ (fun a => ?_) f
  simp [xi_apply, ← Div.inf_tm', fontaineMap_inf_eq_theta]

theorem pt_ext (h : ∀ a, D.T x 0 a = D.T y 0 a) : x = y := D.inj (funext fun i => Subsingleton.elim 0 i ▸ DFunLike.ext _ _ h)
theorem iota_inj (h : ∀ f, iota D x f = iota D y f) : x = y := pt_ext (D := D) fun a => by rw [← ev_tt, ← fontaineMap_iota, h, fontaineMap_iota, ev_tt]

variable (D) in
theorem exists_move (w : Weil p) (x) : ∃ y, ∀ a, Leg.tilt D y a = σF (gal w) (Div.fz (deg w) (Leg.tilt D x a)) := by
  let t := ((σF (gal w)).comp (Div.fz (deg w))).toMonoidHom.compAddChar (Leg.tilt D x)
  obtain ⟨y, h⟩ := D.surj (fun _ => ⟨fun a => (t a).untilt, by simp, by simp [AddChar.map_add_eq_mul]⟩) fun _ =>
    ((Div.tiltNorm_galois _ _).trans (Div.tiltNorm_frobenius_zpow _ _)).trans_lt (Real.rpow_lt_one (norm_nonneg _) Leg.norm_tilt_lt_one (rad_pos _))
  exact ⟨y, fun a => congr($(Leg.eq_tilt (t := t) (D := D) (v := y) fun b => by rw [h]; rfl) a).symm⟩

variable (D) in
def move (w : Weil p) (x : X) : X := (exists_move D w x).choose

theorem tilt_move (w a) : Leg.tilt D (move D w x) a = σF (gal w) (Div.fz (deg w) (Leg.tilt D x a)) := (exists_move D w x).choose_spec a
theorem xi_move (w a) : xi D (move D w x) a = w • xi D x a := by rw [xi_apply, xi_apply, tilt_move, weil_smul_algebraMap_tilt]; rfl
theorem T_move {w : Weil p} {n : ℕ} (h : deg w = n) (a) : D.T (move D w x) 0 a = σC (gal w) (D.T x 0 a) ^ p ^ n := by
  have (n : ℕ) (z : Fl p) : Div.fz n z = z ^ p ^ n := by
    rw [Div.fz, zpow_natCast, ← iterateFrobeniusEquiv_eq_pow]; rfl
  rw [← Leg.untilt_tilt, tilt_move, Div.untilt_gal, h, this]; simp

theorem smul_iota (w : Weil p) (f) : w • iota D x f = iota D (move D w x) f := by
  have k : ∀ s ∈ (.pure 0 : Ivl), s + deg w ∈ (.pure (deg w) : Ivl) := fun s h => by simp [NonemptyInterval.mem_pure.1 h]
  refine Per.res_injective _ (HasSum.unique ?_ (hasSum_iota _ (.pure 0) f))
  simpa [Function.comp_def, xi_move] using (hasSum_iota x _ f).map (Ann.mor w k) (Ann.continuous_mor w k)

@[simp] theorem move_one : move D 1 x = x := iota_inj (D := D) fun f => by rw [← smul_iota, one_smul]
theorem move_mul (v w) : move D (v * w) x = move D v (move D w x) := iota_inj (D := D) fun f => by simp only [← smul_iota, mul_smul]

theorem ultrametric_norm_le_of_eq_add {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {a b c : V} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) (e : c = a + b) : ‖c‖ ≤ ε :=
  e ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h k)

variable (K : Type) [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

variable (p) in
theorem near_digit : ∃ c < 1, ‖(p : ℂ_[p])‖ ≤ c ∧ ∀ r ∈ CompletedUnramifiedIntegers p K, ∃ t ∈ per p (Qp p), ‖r - t‖ ≤ c := by
  obtain ⟨ϖ, w0, w1, -, h⟩ := LF.exists_unif_Wf p K
  refine ⟨_, max_lt w1 Ser.norm_p_lt, le_max_right _ _, fun r hr => ?_⟩
  obtain ⟨a, ha⟩ := (UniformSpace.Completion.denseRange_coe (α := Qp p)).exists_dist_lt (α := ℂ_[p]) r one_pos
  rw [dist_eq_norm] at ha
  obtain ⟨t, t1, t2⟩ := exists_teich (a := a) (by simpa [PadicComplex.norm_extends] using Ser.sub_le' hr.2 ha.le)
  have l : ‖r - t‖ < 1 := by
    simpa [UniformSpace.Completion.coe_sub] using Ser.add_lt' ha ((PadicComplex.norm_extends p _).trans_lt t2)
  refine ⟨t, t1, le_max_of_le_left ?_⟩
  by_cases z : r - t = 0
  · simp [z]
  obtain ⟨j, e⟩ := h (r - t) (sub_mem hr.1 (Subring.le_topologicalClosure _ (Subring.subset_closure (.inr (t1.imp fun n h =>
    ⟨h.1, (map_pow (algebraMap (Qp p) ℂ_[p]) _ _).symm.trans (congrArg _ h.2)⟩))))) z
  rw [e] at l ⊢
  simpa using zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.2 w0) w1.le (show 1 ≤ j from (zpow_lt_one_iff_right_of_lt_one₀ (norm_pos_iff.2 w0) w1).1 l)

variable (D x J) in
theorem norm_iota_sub_teichmuller_le : ∃ c < 1, ‖(p : ℂ_[p])‖ ≤ c ∧ ∀ f, (Hol.ev D · f) ∈ D.holIn (CompletedUnramifiedIntegers p K) → ∀ z : Fl p, ‖z.untilt - Hol.ev D x f‖ ≤ ‖(p : ℂ_[p])‖ →
    ‖Per.res J (iota D x f) - Ann.tch _ J (algebraMap _ _ z)‖ ≤ c := by
  obtain ⟨c, c1, pc, h⟩ := near_digit p K
  have c0 := Ser.norm_p_pos.trans_le pc
  refine ⟨_, max_lt c1 (Real.rpow_lt_one c0.le c1 (rad_pos (p := p) J.fst)), le_max_of_le_left pc, fun f hf z hz => ?_⟩
  obtain ⟨r, r1, C, hC⟩ := isDiscContinuous_res_iota D x J
  obtain ⟨ε, ⟨e1, e2⟩, e0⟩ := ((((Continuous.tendsto' (continuous_const_mul C) 0 0 (mul_zero _)).eventually_le_const c0).and
    (eventually_le_nhds c0)).and_frequently (frequently_gt_nhds 0)).exists
  obtain ⟨g, g1, g2⟩ := Disc.mem_holIn.1 hf _ (max_lt r1 (D.rad_lt x)) ε e0
  have n (k : ℂ_[p]) (A) : ‖algebraMap _ _ k * Per.res J (Per.inf ℂ_[p] A)‖ ≤ ‖k‖ ∧ ‖k * θ p A‖ ≤ ‖k‖ :=
    ⟨(norm_mul_le_of_le (Ann.norm_algebraMap_le _) (Per.res_inf (R := ℂ_[p]) A ▸ Ann.norm_inf_le A)).trans (mul_one _).le,
      (norm_mul_le_of_le le_rfl (nOC _)).trans (mul_one _).le⟩
  obtain ⟨G, A, G1, G2, G3⟩ := Ser.poly_ind (P := fun g => ∃ G A, (∀ x, Hol.ev D x G = g x) ∧
      ‖Per.res J (iota D x G) - Per.res J (Per.inf _ A)‖ ≤ c ∧ ‖g x - θ p A‖ ≤ c) (fun k hk a => by
      obtain ⟨t, t1, t2⟩ := h k hk
      obtain ⟨d, d1, d2⟩ := exists_untilt_per t1
      have : Per.inf ℂ_[p] (tm d) = algebraMap ℂ_[p] _ t := Div.inf_fin (teichmuller_mem_wittFin d1) (Algebra.subset_adjoin t1) (by simpa using d2)
      have m := n (k - t) (tm (Leg.tilt D x (a 0)))
      refine ⟨k • tt D (a 0), tm d * tm (Leg.tilt D x (a 0)), by simp [Leg.mon_eq], ?_, ?_⟩
      · rw [map_mul, this]; simpa [Div.inf_tm', sub_mul, Algebra.smul_def, xi_apply] using m.1.trans t2
      · simpa [Leg.mon_eq, d2, sub_mul] using m.2.trans t2)
    (fun _ _ ⟨a, A, a1, a2, a3⟩ ⟨b, B, b1, b2, b3⟩ => ⟨a + b, A + B, by simp [a1, b1], ultrametric_norm_le_of_eq_add a2 b2 (by simp; ring), ultrametric_norm_le_of_eq_add a3 b3 (by simp; ring)⟩) g1
  obtain ⟨d, E, rfl⟩ : ∃ (d : Fl p) (E : Ainf p), A = tm z - tm d + p * E := by
    obtain ⟨E, e⟩ := (Tilt.p_dvd_iff (a := A - (tm z - tm (z - A.coeff 0)))).2 (by
      rw [← WittVector.constantCoeff_apply, map_sub, map_sub]; simp [tm])
    exact ⟨_, E, eq_add_of_sub_eq' e⟩
  have d1 : nF d ≤ c := ultrametric_norm_le_of_eq_add (ultrametric_norm_le_of_eq_add (hz.trans pc) ((g2 x (le_max_right _ _)).trans e2) rfl) (ultrametric_norm_le_of_eq_add G3 ((n p E).2.trans pc) rfl) (by simp; ring)
  have f1 := (hC (f - G) ε e0 fun x hx => by simpa [G1] using g2 x (le_max_of_le_left hx)).trans e1
  refine ultrametric_norm_le_of_eq_add (le_max_of_le_left (ultrametric_norm_le_of_eq_add f1 (ultrametric_norm_le_of_eq_add G2 ((n p E).1.trans pc) rfl) rfl)) (b := -Ann.tch _ J (algebraMap _ _ d)) (le_max_of_le_right ?_)
    (by simp [Div.inf_tm']; ring)
  rw [norm_neg]; rw [← norm_algebraMap_tilt] at d1
  exact (Ann.norm_teichmuller_le_gw _).trans (by rw [gw_eq_of_norm_le_one (d1.trans c1.le)]; gcongr)

omit [Algebra ℂ_[p] B] in
theorem roots_eq [IsUltrametricDist B] (u v : AddChar (PInvertedNaturals p) B) (e1 : ε < 1) (pe : ‖(p : B)‖ ≤ ε) (v1 : ∀ a, ‖v a‖ ≤ 1) (h : ∀ a, ‖u a - v a‖ ≤ ε) (a) :
    u a = v a := by
  have e0 := (norm_nonneg _).trans pe
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one e0 e1) fun n => ?_))
  induction n generalizing a with
  | zero => simpa using (h a).trans e1.le
  | succ n ih =>
    obtain ⟨b, rfl⟩ : ∃ b, a = p • b := ⟨ppow p (-1) * a, Subtype.ext (by simp [ppow, Ser.coe_nat, hp.out.ne_zero])⟩
    let S : Subsemiring B := ⟨⟨⟨{x | ‖x‖ ≤ 1}, fun a b => by simpa using norm_mul_le_of_le a b⟩, by simpa using v1 0⟩, fun a b => ultrametric_norm_le_of_eq_add a b rfl, by simp⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (⟨_, (h b).trans e1.le⟩ : S) ⟨_, v1 b⟩
    have hr : (u b - v b + v b) ^ p = (u b - v b) ^ p + v b ^ p + p * (u b - v b) * v b * r := congrArg Subtype.val hr
    have l := hp.out.one_lt
    rw [sub_add_cancel, ← mul_pow_sub_one hp.out.ne_zero (u b - v b)] at hr
    rw [show u (p • b) - v (p • b) = (u b - v b) * ((u b - v b) ^ (p - 1) + p * v b * r) by
      simp only [AddChar.map_nsmul_eq_pow, hr]; ring, pow_succ]
    exact norm_mul_le_of_le (ih b) (ultrametric_norm_le_of_eq_add (((norm_pow_le' _ (by omega)).trans (pow_le_of_le_one (norm_nonneg _) ((h b).trans e1.le) (by omega))).trans (h b))
      (by simpa using norm_mul_le_of_le (norm_mul_le_of_le pe (v1 b)) r.2) rfl)

variable {K}
theorem iota_pull {φ : X → X} (h : D.IsMor D (CompletedUnramifiedIntegers p K) φ) (P : Hol D →ₐ[ℂ_[p]] Hol D) (e : ∀ x f, Hol.ev D x (P f) = Hol.ev D (φ x) f) (f) :
    iota D x (P f) = iota D (φ x) f := by
  let J : Ivl := .pure 0
  obtain ⟨r, r1, C, hC⟩ := isDiscContinuous_res_iota D x J
  obtain ⟨s, s1, hs⟩ := h.rad_le r1
  obtain ⟨c, c1, pc, k⟩ := norm_iota_sub_teichmuller_le D x J K
  let A := ((Per.res J).comp (iota D x)).comp P
  let A' := (Per.res J).comp (iota D (φ x))
  refine Per.res_injective J (IsDiscContinuous.ext A.toLinearMap A'.toLinearMap ⟨s, s1, C, fun f ε e0 k => hC (P f) ε e0 fun x hx => e x f ▸ k _ (hs x hx)⟩
    (isDiscContinuous_res_iota D _ J) (roots_eq (A.toMonoidHom.compAddChar (tt D)) (A'.toMonoidHom.compAddChar (tt D)) c1 ?_ (fun a => ?_) fun a => ?_) f)
  · rwa [← map_natCast (algebraMap ℂ_[p] _), Ann.norm_algebraMap]
  · show ‖Per.res J (iota D _ (tt D a))‖ ≤ 1
    rw [iota_tt, xi_apply, ← Div.inf_tm', Per.res_inf]; exact Ann.norm_inf_le _
  · simpa [A, A', xi_apply] using k (P (tt D a)) (by simpa [e] using h 0 a) (Leg.tilt D (φ x) a) (by simp [e])

end ArtinSoluble.L.BerkovichSpaces.PuncturedDisc₂
