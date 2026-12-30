import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
section
open Filter Topology
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
variable {K : TotallyRealSubfield}
theorem eul_nsmul {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z) (r : ℕ) :
    HasPartialEulerProduct (fun v k => r * c v k) S s (z ^ r) := by
  obtain ⟨y, a, rfl⟩ := h
  refine ⟨r * y, ?_, (Complex.exp_nat_mul _ _).symm⟩
  refine Eq.mp (congrArg (HasSum · _) (funext fun x => ?_)) (a.mul_left (r : ℂ))
  simp only [term]; ring
theorem eul_neg {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} {S s z} (h : HasPartialEulerProduct c S s z) : HasPartialEulerProduct (fun v k => -c v k) S s z⁻¹ := by
  obtain ⟨y, a, rfl⟩ := h
  refine ⟨-y, ?_, (Complex.exp_neg _).symm⟩
  refine Eq.mp (congrArg (HasSum · _) (funext fun x => ?_)) a.neg
  simp only [term]; ring
def Away (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) : Prop := ∀ᶠ S : Finset (Pl K) in atTop, ∃ E : ℂ → ℂ,
  DifferentiableOn ℂ E {s | 1 < s.re} ∧ (∀ s : ℂ, 1 < s.re → HasPartialEulerProduct c S s (E s)) ∧
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℝ in 𝓝[>] 1, δ ≤ ‖E s‖
theorem tend_re : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
  tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 1 1 rfl).mono_left nhdsWithin_le_nhds,
    eventually_nhdsWithin_of_forall fun s (h : 1 < s) e => h.ne' (Complex.ofReal_eq_one.1 e)⟩
theorem norm_term (c : TotallyRealFieldFinitePlace K → ℕ → ℂ) (S) (s : ℂ) (x) :
    ‖term c S s x‖ = ‖c x.1.1 (x.2 + 1)‖ * (qv x.1.1 : ℝ) ^ (-((x.2 + 1) * s.re)) / (x.2 + 1) := by
  have := two_le_qv₂ x.1.1
  rw [term, norm_div, norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
  congr 1
  · simp
  · exact_mod_cast Complex.norm_natCast (x.2 + 1)
variable [Fact CharCusp] {X : GaloisHodgeTateData} (A : AutFacts (world X)) (L : LocalFacts (world X))
include A L
theorem tr_one (v k) : tr ((world X).par ((world X).one K)) v k = 1 := by
  rw [tr, A.par_one]
  simp [sat, DirichletSeriesPositivity.trPow, (L.unr_one K v).2]
theorem away_pos {c : TotallyRealFieldFinitePlace K → ℕ → ℂ} (C : ℝ)
    (h : ∀ᶠ v in cofinite, ∀ k, ∃ x : ℝ, 0 ≤ x ∧ x ≤ C ∧ c v k = x) : Away c := by
  filter_upwards [ev_out h, A.gj ((world X).one K)] with S h ⟨Z, _, hZ, _⟩
  have sm : ∀ a : ℝ, 1 < a → Summable fun x => C * ‖term (tr ((world X).par ((world X).one K))) S a x‖ :=
    fun a ha => (hZ a ha).choose_spec.1.summable.norm.mul_left C
  have bd : ∀ (a : ℝ) x (s : ℂ), a ≤ s.re →
      ‖term c S s x‖ ≤ C * ‖term (tr ((world X).par ((world X).one K))) S a x‖ := fun a x s hs => by
    obtain ⟨y, y0, y1, e⟩ := h _ x.1.2 (x.2 + 1)
    have := two_le_qv₂ x.1.1
    rw [norm_term, norm_term, tr_one A L, e, norm_one, one_mul, Complex.norm_of_nonneg y0, ← mul_div_assoc,
      Complex.ofReal_re]
    gcongr
    · exact y0.trans y1
    · exact_mod_cast (by omega : 1 ≤ qv x.1.1)
  refine ⟨fun s => Complex.exp (∑' x, term c S s x), fun s hs => ?_, fun s hs =>
    ⟨_, (Summable.of_norm_bounded (sm _ hs) fun x => bd _ x s le_rfl).hasSum, rfl⟩, 1, one_pos,
    eventually_nhdsWithin_of_forall fun s (hs : 1 < s) => ?_⟩
  · obtain ⟨a, a1, a2⟩ := exists_between (show 1 < s.re from hs)
    have o : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
    refine ((Complex.differentiableOn_tsum_of_summable_norm (sm a a1) (fun x s _ => ?_) o
      fun x s hs => bd a x s (le_of_lt hs)).differentiableAt (o.mem_nhds a2)).cexp.differentiableWithinAt
    exact ((((differentiableAt_id.const_mul _).neg.const_cpow (.inl (residueCard_cast_ne_zero₇ _))).const_mul _).div_const
      _).differentiableWithinAt
  · rw [Complex.norm_exp, Real.one_le_exp_iff, Complex.re_tsum
      (Summable.of_norm_bounded (sm _ hs) fun x => bd _ x s le_rfl)]
    refine tsum_nonneg fun x => ?_
    obtain ⟨y, y0, y1, e⟩ := h _ x.1.2 (x.2 + 1)
    have : term c S s x = ((y * (qv x.1.1 : ℝ) ^ (-((x.2 + 1) * s)) / (x.2 + 1) : ℝ) : ℂ) := by
      rw [term, e]; push_cast
      rw [Complex.ofReal_cpow (by positivity)]; push_cast; rfl
    rw [this, Complex.ofReal_re]; positivity
theorem trace_rankinSelberg_eventually {ρ ρ' : (world X).Cusp K} (sd : (world X).dual ρ' = ρ') : ∀ᶠ v in cofinite,
    tr (tensorFamily₂ ((world X).par ρ) (dualFamily₂ ((world X).par ρ'))) v =
      fun k => tr ((world X).par ρ) v k * tr ((world X).par ρ') v k := by
  filter_upwards [A.par_unr ρ, A.par_unr ρ'] with v u u'
  rw [← A.par_dual, sd]
  exact funext fun k => (L.laws K _).trPow_satake_tensorParameter (by rw [L.q_eq]; exact_mod_cast residueCard_cast_ne_zero₇ v) u u' k
theorem dual_one : (world X).dual ((world X).one K) = (world X).one K := by
  have := A.smo {((world X).dual ((world X).one K), 0)} {((world X).one K, 0)} (.of_forall fun v => by
    simp [isobaricParameter, A.par_dual, dualFamily₂, A.par_one, dualP, (L.laws K _).dual_one])
  simpa using this
theorem away_inv {η : (world X).Cusp K} (ne : η ≠ (world X).one K) :
    Away fun v k => -tr ((world X).par η) v k := by
  filter_upwards [ev_out (trace_rankinSelberg_eventually A L (ρ := η) (dual_one A L)), A.rs η ((world X).one K)] with S h
    ⟨Z, h1, h2, _, _, h3⟩
  obtain ⟨c, c0, h3⟩ := h3 ne
  refine ⟨fun s => (Z s)⁻¹, h2.inv fun s hs => (h1 s hs).ne, fun s hs => eul_neg ((h1 s hs).congr fun v hv => ?_),
    ‖c⁻¹‖ / 2, half_pos (norm_pos_iff.2 (inv_ne_zero c0)), ((h3.inv₀ c0).comp tend_re).norm.eventually (le_mem_nhds ?_)⟩
  · rw [h v hv]; simp [tr_one A L]
  · have : 0 < ‖c⁻¹‖ := norm_pos_iff.2 (inv_ne_zero c0)
    linarith
theorem pole (S2 : Sym2) (τ : UC K.K) (h2 : 2 ≤ τ.1.1) (sd : τ.dual = τ) {r : ℕ} {c : TotallyRealFieldFinitePlace K → ℕ → ℂ}
    (hc : ∀ᶠ v in cofinite, ∀ k, r * trSym τ v k = DirichletSeriesPositivity.trPow (sat (τ.par (.inl v))) k ^ 2 + c v k)
    (hE : Away c) : Sp.SymPole τ := by
  filter_upwards [ev_out hc, ev_out (trace_rankinSelberg_eventually A L (ρ := τ) (ρ' := τ) sd), A.rs τ τ, hE, S2 K τ h2] with S hc h
    ⟨Z, h1, h2, _, h3, _⟩ ⟨E, e1, e2, δ, δ0, e3⟩ ⟨Y, x₀, y1, y2, y3, _⟩
  refine ⟨Y, x₀, y1, y3, not_le.1 fun o => ?_⟩
  obtain ⟨b, hb⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg (y1 1 trivial) o
  obtain ⟨a, a0, h3⟩ := h3 rfl
  have op : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have id : Set.EqOn (fun s => Y s ^ r) (fun s => Z s * E s) {s | 1 < s.re} := by
    refine ((y2.pow r).analyticOnNhd op).eqOn_of_preconnected_of_eventuallyEq ((h2.mul e1).analyticOnNhd op)
      (convex_halfSpace_re_gt 1).isPreconnected (z₀ := (max x₀ 1 + 1 : ℝ)) (by simp) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max x₀ 1 < ((max x₀ 1 + 1 : ℝ) : ℂ).re by simp)] with s hs
    have hs := max_lt_iff.1 hs
    refine (eul_nsmul (y3 s hs.1) r).uniq (((h1 s hs.2).add (e2 s hs.2)).congr fun v hv => funext fun k => ?_)
    rw [hc v hv, Pi.add_apply, Pi.add_apply, h v hv, pow_two]; rfl
  have t1 : Tendsto (fun s : ℂ => (s - 1) * Y s ^ r) (𝓝[≠] 1) (𝓝 0) := by
    simpa using (((continuous_id.sub continuous_const).tendsto' (1 : ℂ) 0 (sub_self 1)).mono_left
      nhdsWithin_le_nhds).mul (hb.pow r)
  have := le_of_tendsto_of_tendsto (((h3.comp tend_re).norm).mul_const δ) (t1.comp tend_re).norm (by
    filter_upwards [e3, self_mem_nhdsWithin] with s e hs
    have := id (show 1 < (s : ℂ).re from hs)
    simp only [Function.comp] at this ⊢
    rw [this, ← mul_assoc, norm_mul _ (E s)]
    gcongr)
  have : 0 < ‖a‖ * δ := by positivity
  simp_all only [norm_zero]; linarith
theorem pole_one (τ : UC K.K) (h : ∀ᶠ v in cofinite, ∃ z : ℂ, z ^ 2 = 1 ∧ sat (τ.par (.inl v)) = {z}) :
    Sp.SymPole τ := by
  filter_upwards [ev_out h, A.gj ((world X).one K)] with S h ⟨Z, z1, z2, _, z3⟩
  refine ⟨Z, 1, z1, fun s hs => (z2 s hs).congr fun v hv => funext fun k => ?_, z3 rfl⟩
  obtain ⟨z, a, b⟩ := h v hv
  simp [tr_one A L, trSym, b, DirichletSeriesPositivity.trPow, pow_right_comm z k, pow_mul, a]
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
def st (π : Cusp k (Fin n)) (P : Ideal Zb) : Multiset ℂ :=
  if h : P.IsMaximal then sat (π.par (ptk k P h)) else 0
theorem st_eq (π : Cusp k (Fin n)) {P} (h : P.IsMaximal) : st π P = sat (π.par (ptk k P h)) := dif_pos h
theorem tr_pt (π : Cusp k (Fin n)) (Q : ∀ x : Pt, Par x → Prop) (v)
    (h : Q _ (π.par (ptk k _ (ptV k v).max))) : Q _ (π.par (ptV k v)) := by
  have key : ∀ P hP v' ho' ho, v' = v → Q _ (π.par ⟨k, inferInstance, v', P, hP, ho'⟩) →
      Q _ (π.par ⟨k, inferInstance, v, P, hP, ho⟩) := by
    rintro P hP _ ho' ho rfl h; exact h
  exact key _ _ _ _ _ (HeightOneSpectrum.ext (ptV k v).ov) h
theorem st_pt (π : Cusp k (Fin n)) (v) : sat (π.par (ptV k v)) = st π (ptV k v).P :=
  tr_pt π (fun _ φ => sat φ = st π (ptV k v).P) v (st_eq π _).symm
theorem unit_of_cc {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)} {ω} (h : π.IsCC ω)
    (h2 : ∀ x, ω.χ x ^ 2 = 1) : π.Unitary := by
  obtain ⟨s, hs⟩ := π.2.1
  obtain ⟨φ, hφ, g, h0⟩ := π.exists_ne
  refine ⟨s, ?_, hs⟩
  have e := mul_right_cancel₀ h0 ((hs φ hφ 1 g).symm.trans (h φ hφ _ g))
  have := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (h2 (aI 1))
  simp only [Units.val_pow_eq_pow_val, ← e, norm_pow, Complex.norm_exp, Units.val_one, norm_one,
    ← Real.exp_nat_mul, Real.exp_eq_one_iff] at this
  simpa using this
theorem cc_sq {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin n)} {ω} (h : π.IsCC ω)
    (sd : π.dual = π) (x) : ω.χ x ^ 2 = 1 := by
  have := congrArg (fun c => c.χ x) (π.cc_unique h (sd ▸ cc_dual h))
  rw [pow_two]; exact mul_eq_one_iff_eq_inv.2 (this.trans (zpow_neg_one _))
theorem cont_of {χ : Gal k →* ℂˣ} {N : Fld} (hN : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1)
    [FiniteDimensional ℚ N] : Continuous χ :=
  continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (hN g hg).symm))
variable (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems)
include B G'
theorem ae_u (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => ∀ hP, Unr (π.par (ptk k P hP)) :=
  (GaloisRepresentationBasics.ae_unr B G' ⟨k, inferInstance, π⟩).mono fun _ _ h hP => (h hP).2
theorem ae_card (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => (st π P).card = n ∧ 0 ∉ st π P :=
  (ae_u B G' π).mono fun P hP h => by
    rw [st_eq π hP]
    exact ⟨(GaloisRepresentationBasics.sat_card (h hP)).trans (GaloisRepresentationBasics.parOps B G' n (ptk k P hP) π).2.2.2.2.1, fun c => GaloisRepresentationBasics.sat_ne (h hP) 0 c rfl⟩
theorem st_dual (π : Cusp k (Fin n)) : ForAlmostAllPrimes₂ fun P => st π.dual P = (st π P).map (·⁻¹) :=
  (ae_u B G' π).mono fun P hP h => by
    rw [st_eq _ hP, st_eq _ hP, (GaloisRepresentationBasics.parOps B G' n (ptk k P hP) π).1, (GaloisRepresentationBasics.unr_dual (h hP)).2]
theorem sd_of {π : Cusp k (Fin n)} (h : ForAlmostAllPrimes₂ fun P => (st π P).map (·⁻¹) = st π P) : π.dual = π :=
  GaloisRepresentationBasics.satSMO B G' n k inferInstance _ _ ((h.and (st_dual B G' π)).mono fun P hP h => by
    rw [GaloisRepresentationBasics.sat_eq B G' _ hP, GaloisRepresentationBasics.sat_eq B G' _ hP]
    exact congrArg _ ((st_eq _ hP).symm.trans ((h.2.trans h.1).trans (st_eq _ hP))))
theorem sat_st (π : Cusp k (Fin 1)) {P} (hP : P.IsMaximal) : FC.sat ⟨k, inferInstance, π⟩ P = st π P := by
  rw [GaloisRepresentationBasics.sat_eq B G' _ hP, st_eq _ hP]; simp; rfl
theorem st_cc {π : Cusp k (Fin n)} {ω} (h : π.IsCC ω) : ForAlmostAllPrimes₂ fun P => ∀ hP,
    (st π P).prod = ω.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) ⟨_, (weil.phi _).1⟩)) :=
  (ae_u B G' π).mono fun P _ u hP => by
    obtain ⟨a, -, -, -, -, b, -⟩ := B.locF k n π (ptk k P hP).v
    rw [st_eq _ hP, ← (((B.abs _).2 ω).2 _).2]
    exact prod_sat weil G'.loc.ht (ptk k P hP) a.1 (b ω h) (u hP)
theorem st_char (ω : Hecke k) : ForAlmostAllPrimes₂ fun P => ∀ hP,
    st ω.cusp P = {(ω.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) ⟨_, (weil.phi _).1⟩)) : ℂ)} :=
  ((st_cc B G' (π := ω.cusp) (Cusp.IsChar.isCentralCharacter_of_isChar rfl)).and (ae_card B G' ω.cusp)).mono fun P _ u hP => by
    obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 u.2.1
    rw [← u.1 hP, hz, Multiset.prod_singleton]
include W
theorem st_tw (π : Cusp k (Fin n)) (ω : Hecke k) : ForAlmostAllPrimes₂ fun P => ∀ hP, st (π.tw ω) P =
    (st π P).map (· * (ω.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) ⟨_, (weil.phi _).1⟩)) : ℂ)) :=
  (((ae_u B G' π).and (ae_u B G' ω.cusp)).and (st_char B G' ω)).mono fun P _ u hP => by
    have e := u.2 hP
    have u2 := u.1.2 hP
    rw [st_eq _ hP] at e
    rw [st_eq _ hP, st_eq _ hP, (GaloisRepresentationBasics.parOps B G' n (ptk k P hP) π).2.1,
      ← char_par W B G' (GaloisRepresentationBasics.parOps B G'), (W.laws _).satakeClass_tensorParameter (GaloisRepresentationBasics.q_pos _).ne' (u.1.1 hP) u2, e]
    simp [Multiset.bind_singleton]
omit B G' in
theorem artinCharacter_local_reciprocity {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) {P} (hP)
    (w : (ptk k P hP).W) : η.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) w)) = χ ⟨w, ((weil.le _).2 w.2).2⟩ := by
  rw [a]
  exact (W.hecke.spec k _ χ c).2.2.2 _ P hP (ptk k P hP).ov w _ _ rfl
    ⟨rfl, ev_update_self _ _ _, fun w hw => ev_update_ne hw _ _⟩
theorem Z_par_eq_of_isArt {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) {P} (hP) (t)
    (w : (ptk k P hP).W) : Z _ (η.cusp.par (ptk k P hP)) t w = χ ⟨w, ((weil.le _).2 w.2).2⟩ := by
  obtain ⟨c1, c2⟩ := ((B.abs _).2 η).2 (ptk k P hP).v
  rw [char_par W B G' (GaloisRepresentationBasics.parOps B G'), Z_parQ W _ c1]
  exact congrArg Units.val ((c2 _).trans (artinCharacter_local_reciprocity W c a hP w))
omit W B G' in
theorem CycExt.pw {s σ η} (C : CycExt k k' d s σ η) : ∀ g ∈ Gal k, g ^ d ∈ Gal k' := fun g hg => by
  obtain ⟨ξ, h, -⟩ := C.hom
  refine (h (⟨g, hg⟩ ^ d)).1 ?_
  rw [map_pow, ← ofAdd_toAdd (ξ _), ← ofAdd_nsmul]; simp
omit W B G' in
theorem CycExt.tr {s σ η} (C : CycExt k k' d s σ η) {a} (ha : a ∈ Gal k) : GaloisRepresentationBasics.Tr a k' k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have key : ∀ a ∈ Gal k, ∀ g ∈ Gal k', a * g * a⁻¹ ∈ Gal k' := fun a ha g hg =>
    (h ⟨_, mul_mem (mul_mem ha (gal_anti C.le hg)) (inv_mem ha)⟩).1 (by
      rw [show (⟨a * g * a⁻¹, _⟩ : Gal k) = ⟨a, ha⟩ * ⟨g, gal_anti C.le hg⟩ * ⟨a, ha⟩⁻¹ from Subtype.ext rfl, map_mul, map_mul, (h ⟨g, gal_anti C.le hg⟩).2 hg, map_inv, mul_one, mul_inv_cancel])
  exact fun g => ⟨key a ha g, fun c => by simpa [mul_assoc] using key _ (inv_mem ha) _ c⟩
omit W B G' in
theorem residueDegree_dichotomy (hd : d.Prime) (le : k ≤ k') (hp : ∀ g ∈ Gal k, g ^ d ∈ Gal k') : ForAlmostAllPrimes₂ fun P =>
    (relativeResidueDegree₂ k k' P = 1 ∧ Phi k P ∈ Gal k') ∨ (relativeResidueDegree₂ k k' P = d ∧ Phi k P ∉ Gal k') := by
  refine (ae_Ine_le_gal (N := k') inferInstance).mono fun P hP h => ?_
  let X := ptk k P hP
  let Y := ptk k' P hP
  obtain ⟨m1, d1, q1, -⟩ := weil.phi X
  obtain ⟨e1, f, -, e2, e3, -⟩ := weil.sub X Y ⟨le, rfl⟩
  have hf : relativeResidueDegree₂ k k' P = f := by
    rw [relativeResidueDegree₂, show GaloisComparison.qq k' P = GaloisComparison.qq k P ^ f from e2, Nat.log_pow (show 1 < GaloisComparison.qq k P from q1)]
  have dv : ∀ j : ℕ, Phi X.k X.P ^ j ∈ Gal k' → f ∣ j := fun j hj => by
    have := e3 (Phi X.k X.P ^ j) (e1.ge ⟨pow_mem m1 j, hj⟩)
    rw [deg_pow weil X m1, d1, mul_neg_one] at this
    exact Int.natCast_dvd_natCast.1 (dvd_neg.1 ⟨_, this⟩)
  rw [hf]
  rcases (Nat.dvd_prime hd).1 (dv d (hp _ ((weil.le X).2 m1).2)) with rfl | rfl
  · refine .inl ⟨rfl, ?_⟩
    obtain ⟨m2, d2, -⟩ := weil.phi Y
    have m3 := e1.le m2
    have i : Phi X.k X.P * (Phi Y.k Y.P)⁻¹ ∈ LocalInertiaGroup X.k X.P := (weil.ker X _ (mul_mem m1 (inv_mem m3.1))).1.1 (by
      rw [weil.mul X _ m1 _ (inv_mem m3.1), weil_deg_inv₂ weil X m3.1, e3 _ m2, d1, d2]; simp)
    exact (inv_mul_cancel_right (Phi k P) (Phi Y.k Y.P)) ▸ mul_mem (h i.1) m3.2
  · exact .inr ⟨rfl, fun c => hd.one_lt.ne' (Nat.dvd_one.1 (dv 1 (by rw [pow_one]; exact c)))⟩
theorem automorphicInduction_satake (hd : d.Prime) {s σ η} (C : CycExt k k' d s σ η) {π' : Cusp k' (Fin m)} {π : Cusp k (Fin n)}
    (A : IsStrongAutomorphicInduction C.le d s σ π' π) (tw : π.tw η = π) : ForAlmostAllPrimes₂ fun P =>
    (Phi k P ∈ Gal k' ∧ st π P = ∑ j ∈ Finset.range d, st π' ((s ^ j)⁻¹ • P)) ∨
    (Phi k P ∉ Gal k' ∧ Rot d (st π P) ∧
      (st π P).map (· ^ d) = ∑ j ∈ Finset.range d, st π' ((s ^ j)⁻¹ • P)) := by
  obtain ⟨χ, kχ, aχ⟩ := C.eta
  refine ((((residueDegree_dichotomy hd C.le (CycExt.pw C)).and (ae_u B G' π)).and (st_tw W B G' π η)).and
    (ForAlmostAllPrimes₂.all (Finset.range d) fun j => (ae_u B G' π').smul (s ^ j)⁻¹)).mono fun P hP ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ?_
  have hQ : ∀ j : ℕ, ((s ^ j)⁻¹ • P).IsMaximal := fun j => max_smul _ hP
  have e : (st π P).map (· ^ relativeResidueDegree₂ k k' P) = ∑ j ∈ Finset.range d, st π' ((s ^ j)⁻¹ • P) := by
    have e := congrArg sat (A.1 P hP hQ)
    rw [st_eq _ hP]
    refine ((GaloisRepresentationBasics.unr_res (x := ptk k P hP) (y := ptk k' P hP) ⟨C.le, rfl⟩ (h2 hP)).2.symm.trans e).trans
      ((map_sum (Multiset.mapAddMonoidHom _) _ _).trans (Finset.sum_congr rfl fun j hj => ?_))
    rw [st_eq _ (hQ j)]
    exact (GaloisRepresentationBasics.unr_tr (x := ptk k' _ (hQ j)) (y := ptk k' P hP) (smul_inv_smul _ _).symm
      (CycExt.tr C (pow_mem C.mem j)) (h4 j hj (hQ j))).2
  rcases h1 with h | h
  · exact .inl ⟨h.2, by simpa [h.1] using e⟩
  refine .inr ⟨h.2, ?_, h.1 ▸ e⟩
  have h3 := h3 hP
  rw [tw, artinCharacter_local_reciprocity W (cont_of fun g => (kχ g).2) aχ] at h3
  refine rot_of hd ?_ (fun e => h.2 ((kχ _).1 (Units.ext e))) h3.symm
  rw [← Units.val_pow_eq_pow_val, ← map_pow, (kχ _).2 (CycExt.pw C _ (Subtype.prop _)), Units.val_one]
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem irr {x y : Pt} (le : x.IsLocalExtension y) {t : G} (ht : t ∈ x.W) (e : y.P = t • y.P) (h : GaloisRepresentationBasics.Tr t y.k y.k) {d : ℕ}
    (hd : d.Prime) (a : BoundedIrreducibleWeilCharacter y.k y.P) (h1 : (GaloisRepresentationBasics.trA e h)^[d] a = a) (h2 : GaloisRepresentationBasics.trA e h a ≠ a) {φ : Par x} {r : ℝ}
    (L : (locOf x).Laws) (H : resP x y 1 φ = ∑ j ∈ Finset.range d, {(((GaloisRepresentationBasics.trA e h)^[j] a, 0), r)}) :
    ∃ b z, φ = {((b, 0), z)} := by
  have o : Ov x y 1 := ⟨le.1, one_mem _, by simp [le.2]⟩
  have key : ∀ b ∈ φ, b.1.2 = 0 ∧ ((a, 0), r) ∈ resP x y 1 {b} := fun b hb => by
    have s : resP y y t (resP x y 1 {b}) = resP x y 1 {b} := GaloisRepresentationBasics.Z_ext fun u g hg => by
      rw [GaloisRepresentationBasics.Z_tr e h _ _ hg]
      refine (Z_res weil o _ _ _).trans (Eq.trans ?_ (Z_res weil o _ _ _).symm)
      rw [restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem ((GaloisRepresentationBasics.trW e h).1 hg)]
      simpa using Z_cls weil {b} u ((weil.le x).2 ht) g
    have ne : resP x y 1 {b} ≠ 0 := fun c => by
      have := dim_restrictParameter weil o {b}
      rw [show restrictParameter₂ x y 1 {b} = 0 from c] at this
      exact (L.dim_pos b.1).ne (by simpa [parameterDim] using this)
    obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero ne
    have c1 : c ∈ resP x y 1 φ := by
      obtain ⟨ψ, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp only [resP, Multiset.cons_bind, Multiset.singleton_bind, Multiset.mem_add] at hc ⊢
      exact .inl hc
    rw [H, Multiset.mem_sum] at c1
    obtain ⟨j, hj, c1⟩ := c1
    obtain rfl := Multiset.mem_singleton.1 c1
    have it : ∀ i, (((GaloisRepresentationBasics.trA e h)^[i + j] a, 0), r) ∈ resP x y 1 {b} := fun i => by
      induction i with
      | zero => simpa using hc
      | succ i ih =>
        rw [← s, GaloisRepresentationBasics.restrictParam_eq_transport e h, Nat.succ_add, Function.iterate_succ_apply']
        exact Multiset.mem_map_of_mem _ ih
    have := it (d - j)
    rw [Nat.sub_add_cancel (Finset.mem_range.1 hj).le, h1] at this
    refine ⟨?_, this⟩
    simp only [resP, restrictIndecomposable, Multiset.singleton_bind, Multiset.mem_map] at hc
    obtain ⟨_, ⟨_, -, rfl⟩, c⟩ := hc
    exact congrArg (·.1.2) c
  have := Fact.mk hd
  have p := Function.minimalPeriod_eq_prime (f := GaloisRepresentationBasics.trA e h) (x := a) h1 h2
  have c1 : (resP x y 1 φ).count ((a, 0), r) = 1 := by
    rw [H, Multiset.count_sum', Finset.sum_eq_single 0 (fun j hj j0 => ?_) (by simp [hd.pos])]
    · simp
    rw [Multiset.count_singleton, if_neg fun c => ?_]
    have := Function.IsPeriodicPt.minimalPeriod_le (Nat.pos_of_ne_zero j0)
      (show (GaloisRepresentationBasics.trA e h)^[j] a = a from (congrArg (·.1.1) c).symm)
    exact absurd (Finset.mem_range.1 hj) (by omega)
  have c2 : φ.card ≤ 1 := by
    rw [← c1, resP, Multiset.count_bind, ← Multiset.card_map (fun _ => 1), ← mul_one (Multiset.card _)]
    rw [mul_one, Multiset.card_map, ← one_mul φ.card, mul_comm, ← smul_eq_mul, ← Multiset.sum_replicate,
      ← Multiset.map_const']
    refine Multiset.sum_map_le_sum_map _ _ fun b hb => Multiset.one_le_count_iff_mem.2 ?_
    simpa only [resP, Multiset.singleton_bind] using (key b hb).2
  have c3 : φ.card ≠ 0 := fun c => by
    rw [Multiset.card_eq_zero.1 c] at c1; simp [resP] at c1
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (by omega : φ.card = 1)
  exact ⟨b.1.1, b.2, by rw [← (key b (by simp)).1]; rfl⟩
theorem one_dim {x : Pt} (L : (locOf x).Laws) {φ : Par x} (h : parameterDim φ = 1) : ∃ b z, φ = {((b, 0), z)} := by
  have := L.card_le_parameterDim φ
  have c : φ.card ≠ 0 := fun c => by rw [Multiset.card_eq_zero.1 c] at h; simp at h
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (by omega : φ.card = 1)
  have : b.1.2 + 1 ≤ (locOf x).dim b.1 := L.len_le b.1
  have h : (locOf x).dim b.1 = 1 := by simpa [parameterDim] using h
  exact ⟨b.1.1, b.2, by rw [← show b.1.2 = 0 by omega]; rfl⟩
theorem irr_tw {x : Pt} (L : (locOf x).Laws) {φ ψ : Par x} (h : parameterDim ψ = 1) {a z}
    (e : tenP φ ψ = {((a, 0), z)}) : ∃ b z, φ = {((b, 0), z)} := by
  obtain ⟨c, u, rfl⟩ := one_dim L h
  have ne : ∀ b : IrrF x, (locOf x).ten b (c, 0) ≠ 0 := fun b e => by
    have := L.dimTensor b (c, 0)
    rw [e] at this
    exact (Nat.mul_pos (L.dim_pos b) (L.dim_pos (c, 0))).ne this
  have c1 := congrArg Multiset.card e
  simp only [tenP, Multiset.singleton_bind, Multiset.card_bind, Function.comp_def, Multiset.card_map,
    Multiset.card_singleton] at c1
  have c2 := Multiset.card_nsmul_le_sum (s := φ.map fun b => ((locOf x).ten b.1 (c, 0)).card) (a := 1) (by
    intro n hn
    obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hn
    exact Multiset.card_pos.2 (ne _))
  rw [c1, Multiset.card_map, smul_eq_mul] at c2
  have c3 : φ.card ≠ 0 := fun c => by rw [Multiset.card_eq_zero.1 c] at c1; simp at c1
  obtain ⟨b, rfl⟩ := Multiset.card_eq_one.1 (by omega : φ.card = 1)
  obtain ⟨-, -, -, -, m, -⟩ : ∃ a' ∈ ({b} : Par x), ∃ b' ∈ ({((c, 0), u)} : Par x),
    (a, 0) ∈ (locOf x).ten b.1 (c, 0) ∧ True := by
    obtain ⟨_, h1, _, h2, h3, -⟩ := mem_tensorParameter.1 (e ▸ Multiset.mem_singleton_self _)
    obtain rfl := Multiset.mem_singleton.1 h1
    obtain rfl := Multiset.mem_singleton.1 h2
    exact ⟨_, h1, _, h2, h3, trivial⟩
  simp only [locOf, Multiset.mem_bind, Multiset.mem_map, Multiset.mem_range] at m
  obtain ⟨_, -, i, hi, m⟩ := m
  have := congrArg Prod.snd m
  exact ⟨b.1.1, b.2, by rw [← show b.1.2 = 0 by simp only at this; omega]; rfl⟩
def Q (d : ℕ) (T : Multiset ℂ) : Prop := (∀ a ∈ T, a ^ 2 = 1) ∨ (Rot d T ∧ ∀ a ∈ T, (a ^ d) ^ 2 = 1)
theorem inv_sq {a : ℂ} (h : a ^ 2 = 1) : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by rw [← h, pow_two])
theorem Q.inv {d T} (hd : 0 < d) (h : Q d T) : T.map (·⁻¹) = T := by
  rcases h with h | ⟨r, h⟩
  · exact (Multiset.map_congr rfl fun a ha => inv_sq (h a ha)).trans T.map_id'
  have h0 : 0 ∉ T := fun c => by simpa [hd.ne'] using h 0 c
  refine rot_uniq hd (fun ζ hζ => ?_) r (by simpa using h0) h0 ?_
  · conv_rhs => rw [← r ζ⁻¹ (by simp [hζ])]
    simp [mul_comm]
  · rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => (inv_pow a d).trans (inv_sq (h a ha))
theorem Q.tw {d T} (h : Q d T) {z : ℂ} (hz : z ^ 2 = 1) : Q d (T.map (· * z)) := by
  refine h.imp (fun h => ?_) fun ⟨r, h⟩ => ⟨fun ζ hζ => ?_, ?_⟩
  · exact Multiset.forall_mem_map_iff.2 fun a ha => by rw [mul_pow, h a ha, hz, mul_one]
  · conv_rhs => rw [← r ζ hζ]
    simp [mul_right_comm]
  · exact Multiset.forall_mem_map_iff.2 fun a ha => by
      rw [mul_pow, mul_pow, h a ha, pow_right_comm z d, hz, one_pow, mul_one]
theorem Q.tr {d T} (hd : d.Prime) (h2 : d ≠ 2) (h : Q d T) (k : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ T.card ∧ DirichletSeriesPositivity.trPow T (2 * k) = x := by
  have one : (∀ a ∈ T, a ^ (2 * k) = 1) → ∃ x : ℝ, 0 ≤ x ∧ x ≤ T.card ∧ DirichletSeriesPositivity.trPow T (2 * k) = x := fun h =>
    ⟨T.card, by positivity, le_rfl, by rw [DirichletSeriesPositivity.trPow, Multiset.map_congr rfl h]; simp⟩
  rcases h with h | ⟨r, h⟩
  · exact one fun a ha => by rw [pow_mul, h a ha, one_pow]
  by_cases c : d ∣ k
  · obtain ⟨j, rfl⟩ := c
    exact one fun a ha => by rw [← mul_assoc, mul_comm 2, pow_mul, pow_mul, h a ha, one_pow]
  refine ⟨0, le_rfl, by positivity, ?_⟩
  have p := Complex.isPrimitiveRoot_exp d hd.ne_zero
  have e := congrArg (DirichletSeriesPositivity.trPow · (2 * k)) (r _ p.pow_eq_one)
  simp only [DirichletSeriesPositivity.trPow, Multiset.map_map, Function.comp_def, mul_pow, Multiset.sum_map_mul_right] at e
  by_contra c'
  have := (p.pow_eq_one_iff_dvd _).1 ((mul_eq_left₀ c').1 e)
  exact ((Nat.Prime.dvd_mul hd).1 this).elim (fun c => h2 ((Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).1 c)) c
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable [Fact CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
theorem tw_tw (π : Cusp k (Fin n)) {η : Hecke k} (h2 : ∀ x, η.χ x ^ 2 = 1) : (π.tw η).tw η = π :=
  Subtype.ext (by
    rw [Cusp.tw_val, Cusp.tw_val, ← Submodule.map_comp]
    refine (congrArg (fun f => Submodule.map f _) (LinearMap.ext fun f => funext fun g => ?_)).trans
      (Submodule.map_id _)
    simp [mulFn, ← mul_assoc, ← pow_two, ← Units.val_pow_eq_pow_val, h2])
variable (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems)
include B G'
theorem st_quad {ω : Hecke k} (h : ∀ x, ω.χ x ^ 2 = 1) : ForAlmostAllPrimes₂ fun P => ∀ a ∈ st ω.cusp P, a ^ 2 = 1 :=
  (st_char B G' ω).mono fun P hP e a ha => by
    rw [e hP, Multiset.mem_singleton] at ha
    rw [ha, ← Units.val_pow_eq_pow_val, h, Units.val_one]
include W
theorem exists_automorphicInduction_supercuspidal (hd : d.Prime) {t σ η} (C : CycExt k k' d t σ η) {P} (hP : P.IsMaximal) (ht : t ∈ WW k P)
    {θ : Gal k' →* ℂˣ} {ϑ : Hecke k'} (c : Continuous θ) (a : IsArt θ ϑ) {g g' : Gal k'} (hg : (g : G) ∈ WW k P)
    (e' : (g' : G) = t * g * t⁻¹) (ne : θ g' ≠ θ g) : ∃ π : Cusp k (Fin (1 * d)),
    IsStrongAutomorphicInduction C.le d t σ ϑ.cusp π ∧ π.tw η = π ∧ ∃ b z, π.par (ptk k P hP) = {((b, 0), z)} := by
  let x := ptk k P hP
  let y := ptk k' P hP
  have le : x.IsLocalExtension y := ⟨C.le, rfl⟩
  have fix : ∀ s ∈ x.W, y.P = s • y.P := fun s hs => (mem_Dec.1 ((weil.le x).2 hs).1).symm
  have tr : ∀ s ∈ x.W, GaloisRepresentationBasics.Tr s y.k y.k := fun s hs => CycExt.tr C ((weil.le x).2 hs).2
  have yW := (weil.sub x y le).1
  have O := GaloisRepresentationBasics.parOps B G' 1 y ϑ.cusp
  obtain ⟨b, r, hb⟩ := one_dim (W.laws y) O.2.2.2.2.1
  have rs : ∀ s hs, resP y y s (ϑ.cusp.par y) = {((GaloisRepresentationBasics.trA (fix s hs) (tr s hs) b, 0), r)} := fun s hs => by
    rw [GaloisRepresentationBasics.restrictParam_eq_transport (fix s hs) (tr s hs), hb, Multiset.map_singleton]
  have n1 : resP y y t (ϑ.cusp.par y) ≠ ϑ.cusp.par y := fun e => ne (Units.ext (by
    have m1 : (g : G) ∈ y.W := yW.ge ⟨hg, g.2⟩
    have m2 : (g' : G) ∈ y.W := yW.ge ⟨by rw [e']; exact (WW k P).mul_mem (mul_mem ht hg) (inv_mem ht), g'.2⟩
    have := GaloisRepresentationBasics.Z_tr (fix t ht) (tr t ht) (ϑ.cusp.par y) 1 m2
    rw [e, show t⁻¹ * g' * t = g by rw [e']; group] at this
    exact (Z_par_eq_of_isArt W B G' c a hP 1 ⟨_, m2⟩).symm.trans (this.trans (Z_par_eq_of_isArt W B G' c a hP 1 ⟨_, m1⟩))))
  obtain ⟨π, S, tw⟩ := (G'.ac _ _ _ _ _ _ C hd).2.2 1 ϑ.cusp one_pos fun e => n1
    (O.2.2.2.2.2.2 y t σ ϑ.cusp (fix t ht) C.res (by
      have := isConj_cuspConj B ϑ.cusp σ
      rwa [e] at this)).symm
  have it : ∀ j : ℕ, GaloisRepresentationBasics.trA (fix _ (pow_mem ht j)) (tr _ (pow_mem ht j)) b =
      (GaloisRepresentationBasics.trA (fix t ht) (tr t ht))^[j] b := fun j => by
    induction j with
    | zero => exact Subtype.ext (funext fun g => by
        by_cases hg : g ∈ y.W
        · simp [GaloisRepresentationBasics.trA, restrictConjCharacter_of_mem hg]
        · simp [GaloisRepresentationBasics.trA, BoundedIrreducibleWeilCharacter.not_mem _ hg])
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← ih]
      refine Subtype.ext (funext fun g => ?_)
      by_cases hg : g ∈ y.W
      · simp only [GaloisRepresentationBasics.trA, restrictConjCharacter_of_mem hg, restrictConjCharacter_of_mem ((GaloisRepresentationBasics.trW (fix t ht) (tr t ht)).1 hg)]
        congr 1; group
      · simp only [GaloisRepresentationBasics.trA, restrictConjCharacter_of_not_mem hg]
  refine ⟨π, S, tw, irr (r := r) le ht (fix t ht) (tr t ht) hd b ?_ (fun e => n1 (by rw [rs t ht, e, hb]))
    (W.laws x) ?_⟩
  · rw [← it]
    refine Subtype.ext (funext fun g => ?_)
    by_cases hg : g ∈ y.W
    · exact (restrictConjCharacter_of_mem hg).trans (b.cls weil ((weil.le y).2 (yW.ge ⟨pow_mem ht d, CycExt.pw C _ C.mem⟩)) g)
    · simp [GaloisRepresentationBasics.trA, BoundedIrreducibleWeilCharacter.not_mem _ hg]
  · refine (S.1 P hP fun j => max_smul _ hP).trans (Finset.sum_congr rfl fun j _ => ?_)
    have key : ∀ Q hQ, P = Q → resP (ptk k' Q hQ) y (t ^ j) (ϑ.cusp.par (ptk k' Q hQ)) =
        resP y y (t ^ j) (ϑ.cusp.par y) := by rintro _ _ rfl; rfl
    exact (key _ _ (fix _ (inv_mem (pow_mem ht j)))).trans (by rw [rs _ (pow_mem ht j), it])
theorem l11 (art : T.ArtinFiniteOrderGaloisToHeckeCharacter) (cyc : T.CycOf) (dy : T.DyadicQuadraticCharacter) {X : GaloisHodgeTateData} (A : SymmetricPowerDeduction.AutFacts (world X))
    (L : SymmetricPowerDeduction.LocalFacts (world X)) : T.ExistsTwistedInducedCuspForm := fun K n v₀ hp hv => by
  obtain ⟨M, ξ, θ, N, t, le, hξ, kξ, fN, hN, h2, ht, ξt, g, g', hg, e', ne⟩ := dy K v₀ _ hp (by omega) hv
  obtain ⟨σ, η, C⟩ := cyc K.K M.K _ ξ t hp le hξ kξ ((weil.le _).2 ht).2 ξt
  obtain ⟨ϑ, a, -, p, -⟩ := art.2 M.K θ N fN hN
  obtain ⟨π, S, tw, b, z, hb⟩ := exists_automorphicInduction_supercuspidal W B G' hp C (pt K v₀).max ht (cont_of hN) a hg e' ne
  have q : ForAlmostAllPrimes₂ fun P => Q (2 * n + 1) (st π P) := ((automorphicInduction_satake W B G' hp C S tw).and
    (ForAlmostAllPrimes₂.all (Finset.range (2 * n + 1)) fun j => (st_quad B G' (p 2 h2)).smul (t ^ j)⁻¹)).mono fun P _ h => by
    have k : ∀ a ∈ ∑ j ∈ Finset.range (2 * n + 1), st ϑ.cusp ((t ^ j)⁻¹ • P), a ^ 2 = 1 := fun a ha =>
      let ⟨j, hj, ha⟩ := Multiset.mem_sum.1 ha; h.2 j hj a ha
    rcases h.1 with h | h
    · exact .inl (h.2 ▸ k)
    · exact .inr ⟨h.2.1, fun a ha => k _ (h.2.2 ▸ Multiset.mem_map_of_mem _ ha)⟩
  obtain ⟨ω, cc⟩ := π.exists_cc
  have ω2 := cc_sq cc (sd_of B G' (q.mono fun _ _ h => h.inv hp.pos))
  have q' : ForAlmostAllPrimes₂ fun P => Q (2 * n + 1) (st (π.tw ω) P) := (q.and (st_tw W B G' π ω)).mono fun P hP h =>
    h.2 hP ▸ h.1.tw (by rw [← Units.val_pow_eq_pow_val, ω2, Units.val_one])
  have c1 : ∀ x, (ω.mul (ω.pow (1 * (2 * n + 1) : ℕ))).χ x = 1 := fun x => by
    show ω.χ x * ω.χ x ^ ((1 * (2 * n + 1) : ℕ) : ℤ) = 1
    rw [zpow_natCast, ← pow_succ', show 1 * (2 * n + 1) + 1 = 2 * (n + 1) by ring, pow_mul, ω2, one_pow]
  let τ : UC K.K := ⟨⟨_, π.tw ω⟩, by simp, unit_of_cc (cc_tw cc ω) fun x => by rw [c1, one_pow]⟩
  have sd : τ.dual = τ := UC.ext' (τ.dual_val.trans
    (congrArg _ (sd_of B G' (q'.mono fun _ _ h => h.inv hp.pos))))
  have sp : ∀ v, sat (τ.par (.inl v)) = st (π.tw ω) (ptV K.K v).P := st_pt _
  refine ⟨τ, ⟨by simp, by simp [τ], fun τ' h => Multiset.mem_singleton.1 h ▸ ⟨sd, ?_⟩, ?_⟩, ?_⟩
  · refine pole A L G'.sym2 τ (by simpa [τ] using hp.two_le) sd (r := 2)
      (c := fun v k => DirichletSeriesPositivity.trPow (sat (τ.par (.inl v))) (2 * k)) (.of_forall fun v k => by
        rw [trSym]; push_cast; ring) (away_pos A L (1 * (2 * n + 1) : ℕ) ?_)
    filter_upwards [GaloisRepresentationBasics.ae_cof (q'.and (ae_card B G' (π.tw ω)))] with v h k
    have := h.1.tr hp (by omega) k
    rwa [h.2.1, ← sp] at this
  · filter_upwards [GaloisRepresentationBasics.ae_cof (st_cc B G' (cc_tw cc ω))] with v h
    rw [Sp.parI, Multiset.singleton_bind, sp, h (ptV K.K v).max, c1, Units.val_one]
  · have O := GaloisRepresentationBasics.parOps B G' _ (ptk K.K _ (pt K v₀).max) (π.tw ω)
    obtain ⟨b, z, h⟩ := tr_pt (π.tw ω) (fun _ φ => ∃ b z, φ = {((b, 0), z)}) v₀ (irr_tw (W.laws _) (by
      rw [← char_par W B G' (GaloisRepresentationBasics.parOps B G')]; exact (GaloisRepresentationBasics.parOps B G' 1 _ _).2.2.2.2.1)
      ((O.2.1 ω).symm.trans ((congrArg _ (tw_tw π ω2)).trans hb)))
    have e := (G'.exp K τ (.inl v₀)).2
    have h' : τ.par (.inl v₀) = {((b, 0), z)} := h
    rw [h', Multiset.map_singleton, Multiset.singleton_inj] at e
    exact ⟨b, by rw [h', show z = 0 by linarith [show -z = z from congrArg Prod.snd e]]⟩
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
