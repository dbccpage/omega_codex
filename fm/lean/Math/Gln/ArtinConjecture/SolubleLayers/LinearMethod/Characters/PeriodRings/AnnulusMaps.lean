import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusSheaf
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
noncomputable section
namespace ArtinSoluble.L.CharacterCase.PeriodRingComparison
open Filter Topology PadicHodge PadicHodge.G PadicHodge.W PadicHodge.T BreuilKisin PeriodModulesAndTowers Blk IsUltrametricDist
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_p : ‖(p : ℂ_[p])‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one
theorem p_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
theorem lim_p : Tendsto (‖(p : ℂ_[p])‖ ^ ·) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p

theorem dvd_sub_tm_c0 (a : Ainf p) : (p : Ainf p) ∣ a - tm (c0 a) :=
  Ideal.mem_span_singleton.1 ((WittVector.mem_span_p_iff_coeff_zero_eq_zero _).2 ((map_sub WittVector.constantCoeff a (tm (c0 a))).trans (sub_self (a.coeff 0))))

theorem B_m (m : PadicHodge.Mor p ℤ_[p] ℤ_[p]) (z) : m.B (mB p _ z) = mB p _ (m.M z) := by first | exact m.B_alg z | exact B_alg m z
theorem frobenius_ainfMap (a) : (mφ p ℤ_[p]).B (iB _ a) = iB _ (φA a) := BreuilKisin.PowerSeriesFiltrations.mor_i _ a
theorem galois_ainfMap (g : Γ p) (a) : (mσ ℤ_[p] g).B (iB _ a) = iB _ (σA g a) := BreuilKisin.PowerSeriesFiltrations.mor_i _ a

section
variable (A : Type) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

def ball : Subring A where
  carrier := {a | ‖a‖ ≤ 1}
  one_mem' := norm_one.le
  zero_mem' := by simp
  neg_mem' h := (norm_neg _).trans_le h
  add_mem' a b := (norm_add_le_max _ _).trans (max_le a b)
  mul_mem' a b := (norm_mul_le_of_le a b).trans (one_mul 1).le

variable {A} [Algebra ℂ_[p] A] [IsBoundedSMul ℂ_[p] A]

theorem unit_p : IsUnit (p : A) := by simpa using p_ne.isUnit.map (algebraMap ℂ_[p] A)

theorem ball_dvd {a : ball A} {n : ℕ} : (p : ball A) ^ n ∣ a ↔ ‖a.1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have e : ∀ b : ball A, ((p : ball A) ^ n * b).1 = (p : ℂ_[p]) ^ n • b.1 := fun b => by simp [Algebra.smul_def]
  rw [← norm_pow]
  refine ⟨fun ⟨b, h⟩ => ?_, fun h => ⟨⟨((p : ℂ_[p]) ^ n)⁻¹ • a.1, (norm_smul_le _ _).trans ?_⟩, Subtype.ext ?_⟩⟩
  · rw [h, e]; exact (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) b.2)
  · rw [norm_inv]; exact inv_mul_le_one_of_le₀ h (norm_nonneg _)
  · exact ((e _).trans (smul_inv_smul₀ (pow_ne_zero _ p_ne) _)).symm

theorem ball_eq_zero_of_p_mul_eq_zero (a : ball A) (h : p * a = 0) : a = 0 := Subtype.ext ((unit_p (p := p)).mul_right_eq_zero.1 (congrArg Subtype.val h))

theorem max_ext (F G : BmaxPlusWithCoefficients p ℤ_[p] →+* A) (f : ∀ z, ‖F (mB p _ z)‖ ≤ 1) (g : ∀ z, ‖G (mB p _ z)‖ ≤ 1) (e : ∀ a, F (iB _ a) = G (iB _ a)) (x) : F x = G x :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : AmaxWithCoefficients p ℤ_[p])) (RingHom.ext fun z => congrArg Subtype.val
    (P.DeRhamPeriods₂.Frob.ringHom_ext_bmax_integral ball_eq_zero_of_p_mul_eq_zero (fun _ h => Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' (lim_p (p := p)) fun n => ball_dvd.1 (h n))))
      ((F.comp (mB p _)).codRestrict (ball A) f) ((G.comp (mB p _)).codRestrict (ball A) g) (fun a => Subtype.ext (e a)) z))) x

open PeriodModulesAndTowers.PeriodRingRegularity in
theorem max_lift [CompleteSpace A] (f : Ainf p →+* A) (b : ∀ a, ‖f a‖ ≤ 1) (h : ‖f (tm (pb p))‖ ≤ ‖(p : ℂ_[p])‖) :
    ∃ F : BmaxPlusWithCoefficients p ℤ_[p] →+* A, (∀ z, ‖F (mB p _ z)‖ ≤ 1) ∧ ∀ a, F (iB _ a) = f a := by
  have e : ∀ {a b : ball A} {n : ℕ}, a ≡ b [SMOD (Ideal.span {(p : ball A)} ^ n • ⊤ : Submodule (ball A) (ball A))] ↔ dist a.1 b.1 ≤ ‖(p : ℂ_[p])‖ ^ n := by
    intros; rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ball_dvd, dist_eq_norm]; rfl
  have : IsAdicComplete (Ideal.span {(p : ball A)}) (ball A) :=
    { haus' := fun x h => Subtype.ext (dist_le_zero.1 (ge_of_tendsto' (lim_p (p := p)) fun n => e.1 (h n)))
      prec' := fun u h => by
        obtain ⟨a, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (u n).1) _ (fun _ _ l => e.1 (h l)) lim_p)
        exact ⟨⟨a, le_of_tendsto' t.norm fun n => (u n).2⟩, fun n => e.2 (le_of_tendsto (tendsto_const_nhds.dist t)
          ((eventually_ge_atTop n).mono fun _ l => e.1 (h l)))⟩ }
  obtain ⟨g, hg⟩ : ∃ g : AinfWithCoefficients p ℤ_[p] →+* ball A, ∀ a, (g (iR p _ a)).1 = f a :=
    let e := RingEquiv.ofBijective (iR p ℤ_[p]) (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p))
    ⟨(f.codRestrict (ball A) b).comp e.symm.toRingHom, fun a => congrArg f (e.symm_apply_apply a)⟩
  have d : (p : ball A) ∣ g (iR p _ (tm (pb p))) := by rwa [← pow_one (p : ball A), ball_dvd, hg, pow_one]
  obtain ⟨G, hG⟩ := ex_M ball_eq_zero_of_p_mul_eq_zero g fun a m => by
    obtain ⟨c, e⟩ := BreuilKisin.CoefficientPeriodRings.c0_J (k := 1) (a := a) (by rwa [pow_one])
    obtain ⟨r, f⟩ := dvd_sub_tm_c0 a
    rw [sub_eq_iff_eq_add.1 f, e, pow_one, show tm (pb p * c) = tm (pb p) * tm c from map_mul (WittVector.teichmuller p) _ _]
    simp only [map_mul, map_add, map_natCast]
    exact dvd_add (dvd_mul_right _ _) (d.mul_right _)
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p ℤ_[p] →+* A, ∀ z, F (mB p _ z) = (G z).1 :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p ℤ_[p]) (g := (ball A).subtype.comp G) (by rw [map_natCast]; exact unit_p), IsLocalization.Away.lift_eq _ _⟩
  exact ⟨F, fun z => hF z ▸ (G z).2, fun a => (hF (aM p _ (iR p _ a))).trans (by rw [hG, hg])⟩

end

variable {J J' : Ivl} {m : ℤ}

theorem norm_mon_le (y : Cfl p) (a) {M} (M0 : 0 ≤ M) (h : ∀ s ∈ J, ‖y‖ ^ (p : ℝ) ^ s ≤ M) : ‖Per.res J (Per.tch ℂ_[p] y * Per.inf _ a)‖ ≤ M := by
  have := (Pre.IsSumOfBoundedTerms.mon (J := J) (1 : ℂ_[p]) y a (by simpa using h)).size_le M0
  rwa [← Ann.norm_of, ← Per.res_of, Per.of_mon, map_one, one_mul] at this

theorem norm_inf_le (a : Ainf p) : ‖Per.res J (Per.inf ℂ_[p] a)‖ ≤ 1 := by simpa using norm_mon_le (J := J) 1 a zero_le_one (by simp)

theorem inf_teichmuller₂ (y : Fl p) : Per.inf ℂ_[p] (tm y) = Per.tch _ (algebraMap _ _ y) := by
  unfold Per.inf Per.tch
  exact congrArg (Per.of.comp (Pre.inr ℂ_[p])) (Subtype.ext (WittVector.map_teichmuller ..))

scoped instance : NormOneClass (Ann p ℂ_[p] J) :=
  have : Nontrivial (Ann p ℂ_[p] J) := ((Per.res_injective J).comp (Per.isClosedEmbedding_algebraMap (p := p) (R := ℂ_[p])).injective).nontrivial
  ⟨le_antisymm (by simpa only [map_one] using norm_inf_le (p := p) (J := J) 1) (one_le_norm_one _)⟩

def fr (g : Γ p) (m : ℤ) : Ainf p →+* Ainf p := WittVector.map (tiltGaloisFrobeniusAction (g, .ofAdd m)).toRingHom

theorem fr_coeff (g : Γ p) (m a i) : (fr g m a).coeff i = tiltGaloisFrobeniusAction (g, .ofAdd m) (a.coeff i) := WittVector.map_coeff ..
theorem fr_fr (g h : Γ p) (m n a) : fr g m (fr h n a) = fr (g * h) (m + n) a :=
  WittVector.ext fun i => by rw [fr_coeff, fr_coeff, fr_coeff, ← RingAut.mul_apply, ← map_mul, Prod.mk_mul_mk, ofAdd_add]
theorem σA_fr (g : Γ p) (a) : σA g a = fr g 0 a := rfl
theorem act_fr (w : Weil p) (a) : actInf w a = fr (gal w) (deg w) a := rfl
theorem fr_id (a : Ainf p) : fr 1 0 a = a := WittVector.ext fun i => σF_one (a.coeff i)
theorem φA_fr (a : Ainf p) : φA a = fr 1 1 a := WittVector.ext fun i => by
  rw [fr_coeff, show φA a = WittVector.map (frobenius (Fl p) p) a from rfl, WittVector.map_coeff]
  change _ = σF 1 ((frobeniusEquiv (Fl p) p ^ (1 : ℤ) : RingAut _) _)
  rw [σF_one, zpow_one]; rfl

theorem res_inf_algebraMap (a : ℤ_[p]) : Per.res J (Per.inf ℂ_[p] (algebraMap _ (Ainf p) a)) = algebraMap ℂ_[p] _ (algebraMap _ (Qp p) a : Qp p) := by
  have l : Lifts (p := p) ⟨algebraMap _ _ a, Subalgebra.algebraMap_mem _ a⟩ (algebraMap _ _ a) := by
    refine ⟨by rw [← thetaBdR_ainfToBdRPlus, ← thetaBdR_algClosureToBdRPlus, algClosureToBdRPlus_padicInt], ⟨1, one_pos, φA.commutes a⟩, fun w => ?_⟩
    have e : ∀ m, fr (gal w) (m + 1) (algebraMap _ _ a) = fr (gal w) m (algebraMap _ _ a) := fun m => by
      conv_rhs => rw [← φA.commutes a, φA_fr, fr_fr, mul_one]
    simpa [act_fr, ← σA_fr] using Function.Periodic.int_mul_eq (f := (fr (gal w) · (algebraMap _ _ a))) e (deg w)
  have := (Pre.IsSumOfBoundedTerms.rel (R := ℂ_[p]) (J := J) (Ideal.subset_span ⟨_, _, l, rfl⟩)).size_le le_rfl
  rw [← Ann.norm_of, norm_le_zero_iff, map_sub, sub_eq_zero] at this
  unfold Per.inf
  exact (Per.res_of _ _).trans this.symm

variable (p) in
theorem exists_ev (h : ∀ s ∈ J, 0 ≤ s + m) : ∃ F : BmaxPlusWithCoefficients p ℤ_[p] →+* Ann p ℂ_[p] J, (∀ z, ‖F (mB p _ z)‖ ≤ 1) ∧ ∀ a, F (iB _ a) = Per.res J (Per.inf _ (fr 1 m a)) := by
  refine max_lift ((Per.res J).toRingHom.comp ((Per.inf ℂ_[p]).comp (fr 1 m))) (fun _ => norm_inf_le _) ?_
  change ‖Per.res J (Per.inf ℂ_[p] (fr 1 m _))‖ ≤ _
  obtain ⟨w, rfl⟩ := deg_surjective (p := p) m
  have n : ∀ g (x : Fl p), nF (σF g x) = nF x := tiltNorm_galois₃
  rw [show fr 1 (deg w) (tm (pb p)) = tm (σF 1 ((frobeniusEquiv (Fl p) p ^ deg w : RingAut _) (pb p))) from WittVector.map_teichmuller ..,
    inf_teichmuller₂, ← mul_one (Per.tch _ _), ← map_one (Per.inf ℂ_[p])]
  refine norm_mon_le _ _ (norm_nonneg _) fun s k => ?_
  rw [norm_algebraMap_tilt, n, ← n (gal w), ← norm_algebraMap_tilt, ← weil_smul_algebraMap_tilt, norm_weil_smul, ← Real.rpow_mul (norm_nonneg _), norm_algebraMap_tilt,
    show nF (pb p) = ‖(p : ℂ_[p])‖ from tiltNorm_pFlat₄, mul_comm, ← Real.rpow_add_intCast (mod_cast hp.out.ne_zero)]
  exact Real.rpow_le_self_of_le_one (norm_nonneg _) norm_p.le (Real.one_le_rpow (mod_cast hp.out.one_le) (h s k))

variable (p) in
abbrev Circ : Type := Ann p ℂ_[p] (.pure 0)
abbrev res₀ : Per p ℂ_[p] →ₐ[ℂ_[p]] Circ p := Per.res _

def ev : BmaxPlusWithCoefficients p ℤ_[p] →+* Circ p := (exists_ev p (J := .pure 0) (m := 0) (by simp [-NonemptyInterval.pure_zero])).choose
theorem ev_le (z) : ‖ev (mB p _ z)‖ ≤ 1 := (exists_ev p (J := .pure 0) (m := 0) (by simp [-NonemptyInterval.pure_zero])).choose_spec.1 z
theorem eval_ainfMap (a : Ainf p) : ev (iB _ a) = res₀ (Per.inf _ a) := ((exists_ev p (J := .pure 0) (m := 0) (by simp [-NonemptyInterval.pure_zero])).choose_spec.2 a).trans (by rw [fr_id])

theorem exists_global {k : ℕ} {X} (e : (mφ p ℤ_[p]).B X = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * X) :
    ∃ x : Per p ℂ_[p], ∀ w : Weil p, res₀ (w • x) = ((p : ℂ_[p]) ^ k) ^ deg w • ev ((mσ ℤ_[p] (gal w)).B X) := by
  choose E b i using fun J m => exists_ev p (J := J) (m := m)
  have q := pow_ne_zero k (p_ne (p := p))
  have : ∀ J : Ivl, ∃ x, ∀ m, ⌈-J.fst⌉ ≤ m → ∃ h, E J m h X = ((p : ℂ_[p]) ^ k) ^ m • x := fun J => by
    have h : ∀ s ∈ J, 0 ≤ s + ⌈-J.fst⌉ := fun s h => by linarith [h.1, Int.le_ceil (-J.fst)]
    obtain ⟨x, f⟩ := MulAction.surjective₀ (zpow_ne_zero ⌈-J.fst⌉ q) (E J _ h X)
    refine ⟨x, Int.le_induction ⟨h, f.symm⟩ fun n _ ⟨h, f⟩ => ?_⟩
    have h' : ∀ s ∈ J, 0 ≤ s + (n + 1 : ℤ) := fun s m => by push_cast; linarith [h s m]
    use h'
    rw [max_ext _ ((E J n h).comp (mφ p _).B) (b _ _ h') (fun z => by rw [RingHom.comp_apply, B_m]; apply b)
      (fun a => by rw [i, RingHom.comp_apply, frobenius_ainfMap, i, φA_fr, fr_fr, mul_one]), zpow_add_one₀ q, mul_comm, mul_smul, ← f]
    simp [e, Algebra.smul_def]
  choose x hx using this
  obtain ⟨y, hy⟩ := Per.exists_of_compatible x fun J J' l => by
    obtain ⟨m, ⟨h, e⟩, h', e'⟩ := (((eventually_ge_atTop _).mono (hx J)).and ((eventually_ge_atTop _).mono (hx J'))).exists
    rw [← smul_right_inj (zpow_ne_zero m q), ← map_smul, ← e, ← e']
    exact max_ext ((Ann.res l).toRingHom.comp (E J m h)) _ (fun z => (Ann.norm_mor_le ..).trans (b ..)) (b _ _ _) (fun a => by rw [RingHom.comp_apply, i, i]; exact Ann.res_res ..) X
  refine ⟨y, fun w => ?_⟩
  obtain ⟨h, e⟩ := hx (.pure (deg w)) (-deg w) (Int.ceil_le.2 (by simp))
  have l : ∀ s ∈ (.pure 0 : Ivl), s + deg w ∈ (.pure (deg w) : Ivl) := by simp [-NonemptyInterval.pure_zero]
  rw [← inv_smul_eq_iff₀ (zpow_ne_zero _ q), ← zpow_neg, ← Ann.mor_res w l, hy, ← map_smul, ← e]
  exact max_ext ((Ann.mor w l).toRingHom.comp (E _ _ h)) (ev.comp (mσ ℤ_[p] (gal w)).B) (fun z => (Ann.norm_mor_le ..).trans (b ..))
    (fun z => by rw [RingHom.comp_apply, B_m]; apply ev_le) (fun a => by
      rw [RingHom.comp_apply, i, RingHom.comp_apply, galois_ainfMap, eval_ainfMap]
      exact (Ann.mor_res ..).trans (by rw [Per.smul_inf, act_fr, σA_fr, fr_fr, mul_one, add_neg_cancel])) X

end ArtinSoluble.L.CharacterCase.PeriodRingComparison
