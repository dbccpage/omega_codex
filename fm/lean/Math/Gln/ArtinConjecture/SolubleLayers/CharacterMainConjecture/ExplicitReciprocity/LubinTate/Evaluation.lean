import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.EvaluationUniversalProperty
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Periods.TeichmullerLift
noncomputable section
open PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinSoluble.C.Rec.Leg
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E]
  {𝒢 X : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {U : Unif p K} {L : Cover p K (Fin 1)} {D : Disc p (Fin 1) X} {g s : Γ p}
open PadicHodge.G ReciprocityPeriods
variable {t t' : AddChar (PInvertedNaturals p) (Fl p)} {ev ev' : D.holIn (CoefficientIntegersInCp E) →+* TensorAinf p} {j : Γ p} {v : X}

theorem mon_eq (a : Fin 1 → PInvertedNaturals p) : D.mon a = fun x => D.T x 0 (a 0) := by ext; simp [Disc.mon]

variable (D v) in
def tilt : AddChar (PInvertedNaturals p) (Fl p) :=
  (AddChar.toMonoidHomEquiv.symm (exists_monTilt D v).choose).compAddMonoidHom (Pi.constAddMonoidHom _ _)

theorem isTilt_tilt (b) : IsTilt (tilt D v b) fun n => D.mon (ppow p (-n) • fun _ => b) v := (exists_monTilt D v).choose_spec _

@[simp] theorem untilt_tilt (b) : ((tilt D v b).untilt : ℂ_[p]) = D.T v 0 b :=
  (isTilt_tilt (D := D) (v := v) b 0 _ (pow_one _)).trans (by beta_reduce; rw [ppow_nil, one_smul, mon_eq])

theorem norm_tilt_lt_one : nF (tilt D v 1) < 1 := by rw [nF, untilt_tilt]; exact D.lt v 0

theorem eq_tilt (h : ∀ b, ((t b).untilt : ℂ_[p]) = D.T v 0 b) : t = tilt D v := by
  refine AddChar.ext _ _ fun b => Perfection.ext fun n => ?_
  induction n generalizing b with
  | zero =>
    exact (PreTilt.mk_untilt_eq_coeff_zero (t b)).symm.trans
      ((congrArg _ (Subtype.ext ((h b).trans (untilt_tilt b).symm))).trans (PreTilt.mk_untilt_eq_coeff_zero (tilt D v b)))
  | succ n ih =>
    rw [show b = p • (ppow p (-1) * b) from Subtype.ext (by simp [ppow, Ser.coe_nat, hp.out.ne_zero]), t.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
    exact (Perfection.coeff_pow_p _ _).trans ((ih _).trans (Perfection.coeff_pow_p _ _).symm)

theorem coe_mem_coefficientIntegersInCp {c : Qp p} : (c : ℂ_[p]) ∈ CoefficientIntegersInCp E ↔ c ∈ OE E :=
  and_congr (algebraMap (Qp p) ℂ_[p]).injective.mem_set_image (by simp)

variable (D) in
def con (c : OE E) : D.holIn (CoefficientIntegersInCp E) := ⟨_, Disc.const_mem (coe_mem_coefficientIntegersInCp.2 c.2)⟩

theorem coefficientFieldInCp_mono (h : K ≤ E) : CoefficientFieldInCp K ≤ CoefficientFieldInCp E := fun _ ⟨a, m, e⟩ => ⟨a, h m, e⟩
theorem OI_le_OI_of_le (h : K ≤ E) : CoefficientIntegersInCp K ≤ CoefficientIntegersInCp E := inf_le_inf_right _ (coefficientFieldInCp_mono h)

theorem dense_ind {P : D.holIn (CoefficientIntegersInCp E) → Prop} (n m : ℕ) (add : ∀ f g, P f → P g → P (f + g)) (mon : ∀ c b, P (con D c * D.var _ 0 b))
    (h1 : ∀ f, P (p ^ n * f)) (h2 : ∀ f, P (D.var _ 0 1 ^ m * f)) (f) : P f := by
  obtain ⟨g, hg, h⟩ := Disc.exists_poly f (n + m)
  rw [Disc.defIdeal, Set.range_unique, Ideal.span_insert] at h
  have h := Ideal.sup_pow_add_le_pow_sup_pow h
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow, ← Ideal.span_insert, Ideal.mem_span_pair, Fin.default_eq_zero] at h
  obtain ⟨a, b, h⟩ := h
  rw [show f = (p : D.holIn (CoefficientIntegersInCp E)) ^ n * a + D.var (CoefficientIntegersInCp E) 0 1 ^ m * b + g by linear_combination -h]
  obtain ⟨g', e, k⟩ := Ser.poly_ind (D := D) (P := fun f => ∃ g : D.holIn (CoefficientIntegersInCp E), g.1 = f ∧ P g) (R := CoefficientIntegersInCp E) (fun r hr a => by
    obtain ⟨c, -, rfl⟩ := hr.1
    exact ⟨_, by rw [mon_eq]; rfl, mon ⟨c, coe_mem_coefficientIntegersInCp.1 hr⟩ (a 0)⟩) (by rintro _ _ ⟨f, rfl, a⟩ ⟨g, rfl, b⟩; exact ⟨_, rfl, add _ _ a b⟩) hg
  exact add _ _ (add _ _ (h1 _) (h2 _)) (Subtype.ext e ▸ k)

theorem lat_ind {P : TensorAinf p → Prop} (add : ∀ f g, P f → P g → P (f + g)) (tmul : ∀ c ∈ OE E, ∀ a, P (c ⊗ₜ a)) {y} (h : y ∈ Lat E) : P y := by
  obtain ⟨y, rfl⟩ := h
  induction y with
  | zero => simpa using tmul 0 (zero_mem _) 0
  | tmul c a => exact tmul c c.2 a
  | add x y a b => rw [map_add]; exact add _ _ a b

theorem ofA_apply (a : Ainf p) : ofA a = 1 ⊗ₜ a := rfl
theorem ofA_mem_lattice (a : Ainf p) : ofA a ∈ Lat E := ⟨1 ⊗ₜ a, rfl⟩
theorem alg_mem {c : Qp p} (h : c ∈ OE E) : algebraMap _ (TensorAinf p) c ∈ Lat E := ⟨⟨c, h⟩ ⊗ₜ 1, rfl⟩
@[simp] theorem cmp_ofA_eq_aD (a : Ainf p) : cmp j (ofA a) = aD p a := by simp [ofA_apply]
theorem cmp_alg (c : Qp p) : cmp j (algebraMap _ _ c) = fD p (j c) := by simp
theorem th_tmul (c : Qp p) (a : Ainf p) : th (c ⊗ₜ a) = (c : ℂ_[p]) * θ p a := by simp [th, thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus]
theorem theta_ofA (a : Ainf p) : th (ofA a) = θ p a := by simp [th, thetaBdR_ainfToBdRPlus]
theorem th_alg (c : Qp p) : th (algebraMap _ _ c) = (c : ℂ_[p]) := by simp [th_tmul]
theorem wmap_ofA_eq_wittVector_map (β : Fl p →+* Fl p) (a) : tiltEndomorphismMap β (ofA a) = ofA (WittVector.map β a) := rfl
theorem IsEv.con (h : IsEv t ev) (c) : ev (con D c) = algebraMap _ _ c.1 := h.const _ _ rfl
theorem IsEv.T (h : IsEv t ev) (b) : ev (D.var _ 0 b) = ofA (tm (t b)) := h.var _ _ rfl

structure IsDeRhamEvaluation (j : Γ p) (t : AddChar (PInvertedNaturals p) (Fl p)) (F : D.holIn (CoefficientIntegersInCp E) →+* BdRPlus p) : Prop where
  bdd : ∀ k, ∃ m : ℕ, ∀ f, p ^ m * F f ∈ ReciprocityPeriods.U k 0
  con : ∀ c, F (con D c) = fD p (j c)
  T : ∀ b, F (D.var _ 0 b) = aD p (tm (t b))

theorem IsDeRhamEvaluation.unique {F G : D.holIn (CoefficientIntegersInCp E) →+* BdRPlus p} (h : IsDeRhamEvaluation j t F) (h' : IsDeRhamEvaluation j t G) (lt : nF (t 1) < 1) (f) : F f = G f := by
  refine sub_eq_zero.1 (tendsto_nhds_unique (l := (⊤ : Filter Unit)) tendsto_const_nhds (ReciprocityPeriods.tendsto_zero.2 fun k n => .of_forall fun _ => ?_))
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ f, p ^ m * (F f - G f) ∈ ReciprocityPeriods.U k 0 := by
    obtain ⟨a, ha⟩ := h.bdd k
    obtain ⟨b, hb⟩ := h'.bdd k
    refine ⟨a + b, fun f => ?_⟩
    convert sub_mem (mul_aD_mem_U (ha f) (p ^ b)) (mul_aD_mem_U (hb f) (p ^ a)) using 1
    simp only [map_pow, map_natCast]; ring
  have key {x} (e : F x = G x) (hx : G x ∈ ReciprocityPeriods.U k (n + m)) (f) : F (x * f) - G (x * f) ∈ ReciprocityPeriods.U k n := U_cancel (m' := m) (by
    rw [map_mul, map_mul, e, ← mul_sub, mul_left_comm]; exact U_mul (m' := 0) (m := n + m) hx (hm f))
  obtain ⟨l, hl⟩ := exists_pow_lt_of_lt_one (pow_pos (Ser.norm_p_pos (p := p)) (n + m + k)) lt
  refine dense_ind (P := fun f => F f - G f ∈ ReciprocityPeriods.U k n) (n + m) l (fun f g a b => by simpa only [map_add, add_sub_add_comm] using add_mem a b)
    (by simp [h.con, h'.con, h.T, h'.T]) (key (by simp) (by simpa using pow_mem_U)) (key (by simp only [map_pow, h.T, h'.T]) ?_) f
  simpa only [map_pow, h'.T, tm] using U_cancel (pow_mul_teichmuller_mem_U (y := t 1 ^ l) (m := n + m + k) (by simpa [nF] using hl.le) k)

theorem IsEv.cmp (h : IsEv t ev) (j : Γ p) : IsDeRhamEvaluation j t ((cmp j).comp ev) := by
  refine ⟨fun k => ?_, by simp [h.con], by simp [h.T]⟩
  obtain ⟨n, hn⟩ := small_finite (E.map j.toAlgHom) k 0 (π := p) (by
    rw [← norm_algebraMap' ℂ_[p], map_natCast]; exact PadicHodge.norm_p_lt)
  refine ⟨n, fun f => lat_ind (P := fun y => p ^ n * Leg.cmp j y ∈ ReciprocityPeriods.U k 0) (fun _ _ a b => by simpa [mul_add] using add_mem a b) (fun c hc a => ?_) (h.mem f)⟩
  simpa [mul_assoc] using mul_aD_mem_U (hn (j (p ^ n * c)) ⟨_, E.mul_mem (pow_mem (natCast_mem E p) n) hc.1, rfl⟩ (by
    rw [norm_gal, norm_mul, norm_pow]; exact mul_le_of_le_one_right (by positivity) hc.2)) a

theorem IsEv.unique (h : IsEv (tilt D v) ev) (h' : IsEv (tilt D v) ev') (f) : ev f = ev' f :=
  cmp_injective fun j => (h.cmp j).unique (h'.cmp j) norm_tilt_lt_one f

theorem comp_incl {R R' : Subring ℂ_[p]} (F : D.holIn R' →+* BdRPlus p) (le : D.holIn R ≤ D.holIn R') (f) : F.comp (Subring.inclusion le) f = F ⟨f, le f.2⟩ := rfl

theorem IsEv.res (h : IsEv t ev) (le : K ≤ E) (lt : nF (t 1) < 1) : IsEv t (ev.comp (Subring.inclusion (D.holIn_mono (OI_le_OI_of_le le)))) := by
  obtain ⟨e, he⟩ := exists_ev K D lt
  convert he
  refine RingHom.ext fun f => cmp_injective fun j => IsDeRhamEvaluation.unique (F := ((Leg.cmp j).comp ev).comp (Subring.inclusion (D.holIn_mono (OI_le_OI_of_le le))))
    ⟨fun k => ((h.cmp j).bdd k).imp fun _ h _ => h _, fun c => (h.cmp j).con (PadicHodge.inc le c), (h.cmp j).T⟩ (he.cmp j) lt f

theorem IsEv.map (h : IsEv t ev) {β : Fl p →+* Fl p} (e : ∀ b, β (t b) = t' b) : IsEv t' ((tiltEndomorphismMap β).toRingHom.comp ev) where
  mem f := lat_ind (P := fun y => tiltEndomorphismMap β y ∈ Lat E) (fun _ _ a b => by simpa using add_mem a b) (fun c hc a => ⟨⟨c, hc⟩ ⊗ₜ WittVector.map β a, rfl⟩) (h.mem f)
  const f c k := (congrArg (tiltEndomorphismMap β) (h.const f c k)).trans ((tiltEndomorphismMap β).commutes c)
  var f b k := (congrArg (tiltEndomorphismMap β) (h.var f b k)).trans (by rw [wmap_ofA_eq_wittVector_map, WittVector.map_teichmuller, e])

theorem IsEv.th (h : IsEv (tilt D v) ev) (f) : th (ev f) = f.1 v := by
  let F := Leg.th.comp ev
  let G := (Pi.evalRingHom _ v).comp (D.holIn (CoefficientIntegersInCp E)).subtype
  have T (b) : F (D.var _ 0 b) = G (D.var _ 0 b) := by
    rw [RingHom.comp_apply, h.T, theta_ofA, WittVector.fontaineTheta_teichmuller]; exact untilt_tilt b
  have C (c) : F (Leg.con D c) = G (Leg.con D c) := by rw [RingHom.comp_apply, h.con, th_alg]; rfl
  refine eq_of_forall_dist_le fun ε e => ?_
  have key {x} (k : F x = G x) (l : ‖G x‖ < 1) : ∃ n : ℕ, ∀ f, ‖F (x ^ n * f) - G (x ^ n * f)‖ ≤ ε := (exists_pow_lt_of_lt_one e l).imp fun n hn f => by
    rw [map_mul, map_mul, map_pow, map_pow, k, ← mul_sub, norm_mul, norm_pow]
    refine (mul_le_of_le_one_right (by positivity) (Ser.sub_le' ?_ ((Disc.mem_int.1 (Ser.coe_int f)).2 v))).trans hn.le
    exact lat_ind (P := fun y => Leg.th y ∈ padicComplexIntegers₄ p) (fun _ _ a b => by rw [map_add]; exact add_mem a b)
      (fun c hc a => by rw [th_tmul]; exact mul_mem (coe_mem_coefficientIntegersInCp.2 hc).2 ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2)) (h.mem f)
  obtain ⟨n, hn⟩ := key (x := p) (by simp only [map_natCast]) (by rw [map_natCast]; exact PadicHodge.norm_p_lt)
  obtain ⟨m, hm⟩ := key (T 1) (D.lt v 0)
  rw [dist_eq_norm]
  exact dense_ind (P := fun f => ‖F f - G f‖ ≤ ε) n m (fun f g a b => by simpa only [map_add, add_sub_add_comm] using Ser.add_le' a b)
    (by simp [T, C, e.le]) hn hm f

theorem coefficientFieldInCp_le_completedUnramified : CoefficientFieldInCp (K.map s.toAlgHom) ≤ CompletedUnramifiedField p K := by
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inl ⟨emb K s, ⟨a, ha⟩, rfl⟩))

theorem lift_var (b) : D.lift K v (D.var _ 0 b) = aD p (tm (tilt D v b)) := by
  refine Eq.trans (congrArg _ (Subtype.ext ?_)) (Disc.lift_teich (D := D) (K := K) (fun n => ⟨D.mon (ppow p (-n) • fun _ => b), Disc.mon_mem _⟩) _
    (fun n => by exact Subtype.ext (mon_root (D := D) (fun _ => b) n)) (isTilt_tilt b))
  simp only [ppow_nil, one_smul, mon_eq]; rfl

theorem IsEv.eq_lift (h : IsEv (tilt D v) ev) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (le : E' ≤ E) (w : CoefficientIntegersInCp E' ≤ CompletedUnramifiedField p K) (fix : ∀ a ∈ E', j a = a)
    (f : D.holIn (CoefficientIntegersInCp E)) (hf : f.1 ∈ D.holIn (CoefficientIntegersInCp E')) : Leg.cmp j (ev f) = D.lift K v ⟨f, D.holIn_mono w hf⟩ := by
  refine (((h.res le norm_tilt_lt_one).cmp j).unique (G := (D.lift K v).comp (Subring.inclusion (D.holIn_mono w)))
    ⟨fun k => ?_, fun c => ?_, fun b => (comp_incl _ _ _).trans (lift_var b)⟩ norm_tilt_lt_one ⟨f, hf⟩).trans (comp_incl _ _ _)
  · obtain ⟨ε, e, H⟩ := Disc.lift_cont (D := D) (K := K) (x := v) k 0
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one e (PadicHodge.norm_p_lt (p := p))
    refine ⟨m, fun f => ?_⟩
    have := H (p ^ m * Subring.inclusion (D.holIn_mono w) f) fun y _ => by
      change ‖(p : ℂ_[p]) ^ m * f.1 y‖ ≤ _
      rw [norm_mul, norm_pow]; exact (mul_le_of_le_one_right (by positivity) ((Disc.mem_int.1 (Ser.coe_int f)).2 y)).trans hm.le
    rw [RingHom.comp_apply]; rwa [map_mul, map_pow, map_natCast] at this
  · rw [fix _ c.2.1, comp_incl]; exact Disc.lift_const c.1 (w (coe_mem_coefficientIntegersInCp.2 c.2))

variable (U) in
theorem digit_mem_map {a : Qp p} (h : a ^ p ^ U.f = a) : a ∈ K.map s.toAlgHom := by
  have ne := FiniteField.X_pow_card_pow_sub_X_ne_zero (Qp p) U.f_pos.ne' hp.out.one_lt
  have m {a : Qp p} (h : a ^ p ^ U.f = a) : a ∈ (.X ^ p ^ U.f - .X : Polynomial (Qp p)).rootSet (Qp p) := Polynomial.mem_rootSet.2 ⟨ne, by simp [h]⟩
  have inj : Function.Injective fun t : {t : K // t ^ p ^ U.f = t} =>
      (⟨_, m (a := s.toAlgHom.comp K.val t) (by rw [← map_pow, t.2])⟩ : (.X ^ p ^ U.f - .X : Polynomial (Qp p)).rootSet (Qp p)) :=
    fun a b e => Subtype.ext ((s.toAlgHom.comp K.val).injective (congrArg Subtype.val e))
  obtain ⟨t, e⟩ := (inj.bijective_of_nat_card_le (by
    rw [U.card_digits]
    exact (Polynomial.ncard_rootSet_le _ _).trans (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ U.f_pos.ne' hp.out.one_lt).le)).2 ⟨a, m h⟩
  exact ⟨_, t.1.2, congrArg Subtype.val e⟩

theorem IsEv.comp (h : IsEv (tilt D v) ev) {φ : X → X} (h' : IsEv (tilt D (φ v)) ev') (le : K.map s.toAlgHom ≤ E) (m : D.IsMor D (CoefficientIntegersInCp E) φ)
    (H : ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E], (∀ t : Qp p, t ^ p ^ U.f = t → t ∈ E) → D.IsMor D (CoefficientIntegersInCp E) φ) {u} (hu : InTeichmullerDigitSummand U.f u) (f) :
    u * ev' f = u * ev (m.hom f) := cmp_injective fun j => by
  rw [map_mul, map_mul, mul_eq_mul_left_iff, or_iff_not_imp_right]
  intro ne
  let E₀ := IntermediateField.adjoin ℚ_[p] {t : Qp p | t ^ p ^ U.f = t}
  have l : E₀ ≤ K.map s.toAlgHom := IntermediateField.adjoin_le_iff.2 fun _ => digit_mem_map U
  have : FiniteDimensional ℚ_[p] E₀ := .of_injective (IntermediateField.inclusion l).toLinearMap (IntermediateField.inclusion_injective l)
  have fix : j.toAlgHom.comp E₀.val = E₀.val := IntermediateField.adjoin_algHom_ext _ fun t ht => by
    obtain ⟨y, a, b⟩ := fD_digit_eq_teichmuller U.f_pos ht
    have := congrArg (Leg.cmp j) (hu t y a (by simpa [thetaBdR_algClosureToBdRPlus, thetaBdR_ainfToBdRPlus] using congrArg (thD p) b))
    rw [Algebra.smul_def, map_mul, map_mul, cmp_alg, cmp_ofA_eq_aD, ← b] at this
    exact (fD p).injective (mul_right_cancel₀ ne this)
  have m₀ := H E₀ fun t ht => IntermediateField.subset_adjoin _ _ ht
  have w : CoefficientIntegersInCp E₀ ≤ CompletedUnramifiedField p K := inf_le_left.trans ((coefficientFieldInCp_mono l).trans coefficientFieldInCp_le_completedUnramified)
  exact (h'.cmp j).unique (G := ((Leg.cmp j).comp ev).comp m.hom) ⟨fun k => ((h.cmp j).bdd k).imp fun _ h _ => h _, (h.cmp j).con, fun b =>
    (h.eq_lift (l.trans le) w (fun a ha => congr($fix ⟨a, ha⟩)) _ (m₀ 0 b)).trans ((Disc.lift_comp (m₀.mono w) (D.var _ 0 b)).trans (lift_var b))⟩ norm_tilt_lt_one f

end ArtinSoluble.C.Rec.Leg
