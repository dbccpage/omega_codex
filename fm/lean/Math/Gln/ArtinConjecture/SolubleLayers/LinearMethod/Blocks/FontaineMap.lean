import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.AnnulusCoordinates
open PadicHodge Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.AnnulusFontaineMap
variable {p : ℕ} [hp : Fact p.Prime] {R S : Type} {J J' : Ivl} [NormedCommRing R] [NormedCommRing S]

theorem gw_sup_le_max (y : Cfl p) : gw (J ⊔ J') y ≤ max (gw J y) (gw J' y) := by
  simp only [gw, NonemptyInterval.fst_sup, NonemptyInterval.snd_sup]
  obtain a | a := min_choice J.fst J'.fst <;> obtain b | b := max_choice J.snd J'.snd <;> rw [a, b] <;> exact max_le (by simp) (by simp)

theorem norm_pow_sub [IsUltrametricDist R] {a : R} {c : ℝ} (h : ‖a - 1‖ ≤ c) (c1 : c ≤ 1) {m : ℕ} (hm : ‖(m : R)‖ ≤ c) :
    ‖a ^ m - 1‖ ≤ c * ‖a - 1‖ := by
  have c0 := (norm_nonneg _).trans h
  have add {x y : R} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
  have (i : ℕ) : ‖a ^ i - 1‖ ≤ c := by
    induction i with
    | zero => simpa
    | succ i ih => exact (congrArg _ (by ring)).trans_le (add (add ih h) ((norm_mul_le_of_le ih h).trans (mul_le_of_le_one_left c0 c1)))
  rw [← geom_sum_mul]
  exact norm_mul_le_of_le (by simpa using add (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .range m) c0 fun i _ => this i) hm) le_rfl

section
variable [Algebra (Unr p) R] [hR : Coef p R]

theorem exists_sup {x : Ann p R J} {y : Ann p R J'} (e : ∀ b, Ann.coef b x = Ann.coef b y) :
    ∃ z : Ann p R (J ⊔ J'), Ann.res le_sup_left z = x ∧ Ann.res le_sup_right z = y :=
  (Ann.exists_of_coef (Ann.coef · x) (squeeze_zero (fun _ => mul_nonneg (norm_nonneg _) (gaussWeight_nonneg₂ _))
    (fun b => by rw [← e, ← mul_max_of_nonneg _ _ (norm_nonneg _)]; gcongr; exact gw_sup_le_max _)
    (max_self (0 : ℝ) ▸ (Ann.tendsto_coef x).max (Ann.tendsto_coef y)))).imp fun z h =>
      ⟨Ann.coef_ext (by simp [h]), Ann.coef_ext (by simp [h, e])⟩

theorem norm_sup (z : Ann p R (J ⊔ J')) : max ‖Ann.res le_sup_left z‖ ‖Ann.res le_sup_right z‖ = ‖z‖ :=
  (max_le (Ann.norm_mor_le ..) (Ann.norm_mor_le ..)).antisymm <| Ann.norm_le_iff.2 fun b => by
    refine le_trans ?_ (max_le_max (Ann.coef_le b (Ann.res le_sup_left z)) (Ann.coef_le b (Ann.res le_sup_right z)))
    rw [Ann.coef_res, Ann.coef_res, ← mul_max_of_nonneg _ _ (norm_nonneg _)]; gcongr; exact gw_sup_le_max _

theorem tendsto_teichmuller_weil_smul {x : Cfl p} (x0 : x ≠ 0) : Tendsto (fun w : Weil p => Ann.tch R J (w • x)) (𝓝 1) (𝓝 (Ann.tch R J x)) := by
  obtain ⟨c, hc, c1⟩ := exists_between hR.norm_p
  have c0 := (norm_nonneg _).trans_lt hc
  have key (n : ℕ) : ∀ᶠ w : Weil p in 𝓝 1, ‖Ann.tch R J (w • x / x) - 1‖ ≤ c ^ n * c := by
    induction n generalizing x with
    | zero =>
      have : Continuous fun w : Weil p => gw J (w • x / x - 1) := continuous_gaussWeight.comp (by fun_prop)
      filter_upwards [(this.tendsto' 1 0 (by simp [x0])).eventually (ge_mem_nhds c0), Tilt.eventually_deg] with w a b
      have := Ann.carry_sub (R := R) (J := J) (x := w • x / x) (y := 1) (by simp [Tilt.norm_smul_zero b, x0]) le_rfl
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (this.trans (by simpa using hc.le)) ((Ann.norm_teichmuller_le_gw _).trans a))
    | succ n ih =>
      obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
      filter_upwards [ih (ne_zero_pow hp.out.ne_zero x0)] with w h
      rw [smul_pow', ← div_pow, map_pow, pow_succ', mul_assoc]
      exact (norm_pow_sub (h.trans (mul_le_of_le_one_left c0.le (pow_le_one₀ c0.le c1.le))) c1.le
        (by rw [← map_natCast (algebraMap R _), Ann.norm_algebraMap]; exact hc.le)).trans (by gcongr)
  suffices Tendsto (fun w : Weil p => Ann.tch R J (w • x / x)) (𝓝 1) (𝓝 1) by
    simpa only [← map_mul, div_mul_cancel₀ _ x0, one_mul] using this.mul_const (Ann.tch R J x)
  refine Metric.tendsto_nhds.2 fun ε e0 => ?_
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos e0 c0) c1
  exact (key n).mono fun w h => by rw [dist_eq_norm]; exact h.trans_lt ((lt_div_iff₀ c0).1 hn)

theorem isClosed_tendsto {ι : Type} (l : Filter ι) (A : ι → Ann p R J →ₐ[R] Ann p R J) (h : ∀ i x, ‖A i x‖ ≤ ‖x‖) {f : Ann p R J → Ann p R J}
    (hf : Continuous f) : IsClosed {x | Tendsto (A · x) l (𝓝 (f x))} :=
  (Metric.equicontinuous_of_continuity_modulus id tendsto_id (fun i x => A i x) fun x y i => by
    simpa [dist_eq_norm] using h i (x - y)).isClosed_setOf_tendsto hf

theorem tendsto_smul (x : Per p R) : Tendsto (fun q : Weil p × Per p R => Per.res J (q.1 • q.2)) (𝓝 1 ×ˢ 𝓝 x) (𝓝 (Per.res J x)) := by
  obtain ⟨A, le, eq⟩ : ∃ A : Weil p → Ann p R J →ₐ[R] Ann p R J, (∀ i x, ‖A i x‖ ≤ ‖x‖) ∧ ∀ w (h : deg w = 0), A w = Ann.act h :=
    ⟨fun w => if h : deg w = 0 then Ann.act h else .id _ _, fun w x => by dsimp only; split_ifs; exacts [Ann.norm_mor_le .., le_rfl], fun w h => dif_pos h⟩
  have h (x : Ann p R J) : Tendsto (A · x) (𝓝 1) (𝓝 x) := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tendsto (𝓝 1) A le continuous_id) (Ann.dense_span x)
    refine Submodule.span_induction (p := fun x _ => Tendsto (A · x) (𝓝 1) (𝓝 x)) ?_ (by simp)
      (fun _ _ _ _ a b => by simpa using a.add b) (fun c _ _ a => by simpa using a.const_smul c) hx
    rintro _ ⟨y, rfl⟩
    exact (tendsto_teichmuller_weil_smul (norm_pos_iff.1 (Tilt.basis_pos y))).congr' (Tilt.eventually_deg.mono fun w h => by simp [eq w h])
  have := (squeeze_zero_norm (fun q : Weil p × Per p R => le q.1 (Per.res J q.2 - Per.res J x))
    (tendsto_iff_norm_sub_tendsto_zero.1 (((Per.continuous_res J).tendsto x).comp (tendsto_snd (f := 𝓝 1))))).add ((h (Per.res J x)).comp tendsto_fst)
  rw [zero_add] at this
  exact this.congr' ((Tilt.eventually_deg.prod_inl _).mono fun q h => by simp [eq _ h])

variable [Algebra (Unr p) S] [hS : Coef p S] {f : R →+* S}

theorem exists_norm (h : IsHom p f) : ∃ N : RingSeminorm S, (∀ x y, N (x + y) ≤ max (N x) (N y)) ∧ (∀ x, N (f x) ≤ ‖x‖) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ s, N s < δ → ‖s‖ < ε) ∧ ∀ ε > 0, ∀ᶠ s in 𝓝 0, N s < ε := by
  have := hS.ultra
  obtain ⟨t, t1, -⟩ := hR.tate
  have t0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one t1
  let B (r : ℝ) : AddSubgroup S := .closure {s | ∃ x u, ‖x‖ ≤ r ∧ ‖u‖ ≤ 1 ∧ f x * u = s}
  have gen (t : Rˣ) (s) (h : ‖f t * s‖ ≤ 1) : s ∈ B ‖t⁻¹.1‖ := AddSubgroup.subset_closure ⟨_, _, le_rfl, h, by rw [← mul_assoc, ← map_mul]; simp⟩
  obtain ⟨N, N0, N1, N2⟩ : ∃ N : S → ℝ, (∀ s, 0 ≤ N s) ∧ (∀ {s r}, 0 ≤ r → s ∈ B r → N s ≤ r) ∧ ∀ {s r}, N s < r → s ∈ B r := by
    have ne (s : S) : {r | 0 ≤ r ∧ s ∈ B r}.Nonempty := by
      obtain ⟨n, hn⟩ := ((((h.cont.tendsto 0).comp t0).mul_const s).norm.eventually (ge_mem_nhds (a := 1) (by simp))).exists
      exact ⟨_, norm_nonneg _, gen (t ^ n) s hn⟩
    refine ⟨fun s => sInf {r | 0 ≤ r ∧ s ∈ B r}, fun s => le_csInf (ne s) fun _ h => h.1, fun a b => csInf_le ⟨0, fun _ h => h.1⟩ ⟨a, b⟩, fun h => ?_⟩
    obtain ⟨r, a, b⟩ := exists_lt_of_csInf_lt (ne _) h
    exact AddSubgroup.closure_mono (by exact fun _ ⟨x, u, h, k⟩ => ⟨x, u, h.trans b.le, k⟩) a.2
  have N3 {s r} (r0 : 0 ≤ r) (h : ∀ a > r, s ∈ B a) : N s ≤ r := le_of_forall_gt_imp_ge_of_dense fun a k => N1 (r0.trans k.le) (h a k)
  have add (x y : S) : N (x + y) ≤ max (N x) (N y) :=
    N3 (le_max_of_le_left (N0 x)) fun a h => add_mem (N2 (max_lt_iff.1 h).1) (N2 (max_lt_iff.1 h).2)
  have neg (x : S) : N (-x) ≤ N x := N3 (N0 x) fun a h => neg_mem (N2 h)
  refine ⟨⟨⟨N, (N1 le_rfl (zero_mem _)).antisymm (N0 _), fun x y => (add x y).trans (max_le_add_of_nonneg (N0 _) (N0 _)),
    fun x => (neg x).antisymm (by simpa using neg (-x))⟩, fun x y => le_mul_of_forall_lt₀ fun a ha b hb => ?_⟩, add,
    fun x => N1 (norm_nonneg _) (AddSubgroup.subset_closure ⟨x, 1, le_rfl, by simpa using hS.norm_le 1, mul_one _⟩), fun ε e0 => ?_, fun ε e0 => ?_⟩
  · refine N1 (mul_nonneg ((N0 x).trans ha.le) ((N0 y).trans hb.le)) ((AddSubgroup.closure_le ((B (a * b)).comap (.mulRight y))).2 ?_ (N2 ha))
    rintro _ ⟨x, u, h1, h2, rfl⟩
    refine (AddSubgroup.closure_le ((B (a * b)).comap (.mulLeft (f x * u)))).2 ?_ (N2 hb)
    rintro _ ⟨y, v, h3, h4, rfl⟩
    exact AddSubgroup.subset_closure ⟨x * y, u * v, norm_mul_le_of_le h1 h3, by simpa using norm_mul_le_of_le h2 h4, by simp; ring⟩
  · obtain ⟨δ, d0, k⟩ := Metric.continuous_iff.1 h.cont 0 ε e0
    refine ⟨δ, d0, fun s hs => AddSubgroup.closure_induction (p := fun s _ => ‖s‖ < ε) ?_ (by simpa)
      (fun _ _ _ _ a b => (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)) (by simp) (N2 (exists_between hs).choose_spec.1)⟩
    rintro _ ⟨x, u, h1, h2, rfl⟩
    exact (norm_mul_le_of_le le_rfl h2).trans_lt (by simpa using k x (by rw [dist_zero_right]; exact h1.trans_lt (exists_between hs).choose_spec.2))
  · obtain ⟨n, hn⟩ := (t0.norm.eventually (gt_mem_nhds (a := ε) (by simpa))).exists
    filter_upwards [((tendsto_id (x := 𝓝 0)).const_mul (f (t ^ n)⁻¹.1)).norm.eventually (ge_mem_nhds (a := 1) (by simp))] with s hs
    exact (N1 (norm_nonneg _) (gen _ s hs)).trans_lt hn

theorem exists_copy {A : Type} [CommRing A] (N : RingNorm A) : ∃ (B : Type) (_ : NormedCommRing B) (e : A ≃+* B), ∀ x, ‖e x‖ = N x :=
  ⟨A, { N.toNormedRing with mul_comm := mul_comm }, .refl A, fun _ => rfl⟩

theorem exists_renorm (h : IsHom p f) : ∃ (S' : Type) (_ : NormedCommRing S') (_ : Algebra (Unr p) S') (_ : Coef p S')
    (e : S ≃+* S'), IsHom p e.toRingHom ∧ IsHom p e.symm.toRingHom ∧ ∀ x, ‖e (f x)‖ ≤ ‖x‖ := by
  obtain ⟨N, add, le, h1, h2⟩ := exists_norm h
  obtain ⟨B, _, e, (he : ∀ x, ‖e x‖ = N x)⟩ := exists_copy ⟨N, fun x (z : N x = 0) => by_contra fun ne =>
    (h1 _ (norm_pos_iff.2 ne)).elim fun δ h => (h.2 x (z ▸ h.1)).false⟩
  simp only [← he, map_add] at add le h1 h2
  let _ := (e.toRingHom.comp (algebraMap (Unr p) S)).toAlgebra
  have c1 : UniformContinuous e := uniformContinuous_of_tendsto_zero (Metric.tendsto_nhds.2 (by simpa using h2))
  have c2 : UniformContinuous e.symm := uniformContinuous_of_tendsto_zero (Metric.tendsto_nhds_nhds.2 fun ε e0 =>
    (h1 ε e0).imp fun δ h => ⟨h.1, fun x => by simpa using h.2 (e.symm x)⟩)
  obtain ⟨t, t1, tm⟩ := hR.tate
  refine ⟨B, _, ‹_›, ⟨IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (e.surjective.forall₂.2 add),
    (UniformEquiv.completeSpace_iff ⟨e.toEquiv, c1, c2⟩).1 hS.complete, fun u => (h.comm u ▸ le _ : ‖e (algebraMap _ S u)‖ ≤ _).trans (hR.norm_le u),
    by simpa using (le p).trans_lt hR.norm_p, t.map (e.toRingHom.comp f).toMonoidHom, (le t).trans_lt t1,
    fun x => (norm_mul_le _ _).antisymm ?_⟩, e, ⟨c1.continuous, fun _ => rfl⟩, ⟨c2.continuous, fun _ => e.symm_apply_apply _⟩, le⟩
  change ‖e (f t)‖ * ‖x‖ ≤ ‖e (f t) * x‖
  have := norm_mul_le_of_le (le t⁻¹.1) (le_refl ‖e (f t) * x‖)
  rw [← mul_assoc, ← map_mul, ← map_mul, t.inv_mul, map_one, map_one, one_mul] at this
  grw [le t, this, ← mul_assoc, ← tm]
  exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hR.norm_le 1)

unseal Ann Ann.of Per.map in
theorem exists_map (h : IsHom p f) {M e : ℝ} (M0 : 0 ≤ M) (b : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ (p : ℝ) ^ e) (k : ∀ s ∈ J', s - e ∈ J) :
    ∃ F : Ann p R J →+* Ann p S J', Continuous F ∧ ∀ x, F (Per.res J x) = Per.res J' (Per.map h x) := by
  let F : PreAnn p R J →+* Ann p S J' := (Ann.of J').comp (Pre.mor f 1)
  have pe := Tilt.rad_pos (p := p) e
  have hc : Continuous F := by
    refine (uniformContinuous_of_tendsto_zero ((Metric.nhds_basis_ball.tendsto_iff Metric.nhds_basis_closedBall).2 fun ε e0 => ?_)).continuous
    obtain ⟨δ, d0, (hd : M * δ ^ (p : ℝ) ^ e ≤ ε)⟩ := ((((continuous_const (y := M)).mul (Real.continuous_rpow_const pe.le)).tendsto' 0 0
      (by simp [pe.ne'])).eventually (ge_mem_nhds e0)).exists_gt
    refine ⟨δ, d0, fun u hu => mem_closedBall_zero_iff.2 ((Ann.norm_of J' _).trans_le ?_)⟩
    refine ((Pre.le_of_size_lt (J := J) (u := u) (mem_ball_zero_iff.1 hu)).mor h.comm 1 fun x ρ r0 H s hs => ?_).size_le e0.le
    have := Real.rpow_le_rpow (by positivity) (H _ (k s hs)) pe.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul r0, ← Real.rpow_add Tilt.p_pos, sub_add_cancel] at this
    rw [deg_one, Int.cast_zero, add_zero]
    grw [b, mul_assoc, this, hd]
  obtain ⟨G, e, c⟩ : ∃ G : Ann p R J →+* Ann p S J', (∀ u, G (Ann.of J u) = Ann.of J' (Pre.mor f 1 u)) ∧ Continuous G :=
    ⟨UniformSpace.Completion.extensionHom F hc, UniformSpace.Completion.extensionHom_coe F hc, UniformSpace.Completion.continuous_extension (α := PreAnn p R J)⟩
  exact ⟨G, c, fun x => Per.dense.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun u => by
    rw [Per.res_of, e, show Per.map h = Per.mor h 1 from rfl, Per.mor_of, Per.res_of]⟩
end

local instance : Algebra (Ainf p) (BoundedDigitWittVectors p) := BoundedDigitWittVectors.inf.toAlgebra

variable (p) in
def teichmullerSubmonoid : Submonoid (Ainf p) := (nonZeroDivisors (Fl p)).map (WittVector.teichmuller p)

local instance isLoc : IsLocalization (teichmullerSubmonoid p) (BoundedDigitWittVectors p) := by
  refine (isLocalization_iff ..).2 ⟨?_, fun z => ?_, fun {a b} e => ⟨1, ?_⟩⟩
  · rintro ⟨_, x, hx, rfl⟩
    exact (Tilt.inf_teichmuller x ▸ (IsLocalization.map_units (Cfl p) ⟨x, hx⟩).map BoundedDigitWittVectors.tch : IsUnit (BoundedDigitWittVectors.inf (tm x)))
  · obtain ⟨y, a, rfl⟩ := BoundedDigitWittVectors.exists_eq z
    obtain ⟨⟨u, v⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (Fl p)) y
    refine ⟨⟨tm u * a, tm v.1, v, v.2, rfl⟩, show _ * BoundedDigitWittVectors.inf (tm v.1) = BoundedDigitWittVectors.inf (tm u * a) from ?_⟩
    rw [map_mul, Tilt.inf_teichmuller, Tilt.inf_teichmuller, ← e, map_mul, mul_right_comm]
  · rw [WittVector.map_injective _ (IsFractionRing.injective (Fl p) (Cfl p)) (congrArg Subtype.val e)]

unseal Per.inf in
theorem hom_ext_inf [Algebra (Unr p) R] (F G : Per p R →+* S) (hF : Continuous F) (hG : Continuous G)
    (l : ∀ x, F (algebraMap R _ x) = G (algebraMap R _ x)) (r : ∀ a, F (Per.inf R a) = G (Per.inf R a)) (x) : F x = G x :=
  Per.hom_ext F G hF hG l (RingHom.congr_fun (IsLocalization.ringHom_ext (teichmullerSubmonoid p) (j := F.comp (Per.of.comp (Pre.inr R)))
    (k := G.comp (Per.of.comp (Pre.inr R))) (RingHom.ext r))) x

theorem exists_theta : ∃ T : BoundedDigitWittVectors p →+* ℂ_[p], (∀ a, T (BoundedDigitWittVectors.inf a) = θ p a) ∧ ∀ y, ‖T (BoundedDigitWittVectors.tch y)‖ = ‖y‖ := by
  have nm (x : Fl p) : ‖(θ p (tm x) : ℂ_[p])‖ = ‖algebraMap _ (Cfl p) x‖ := by rw [theta_teichmuller_eq_untilt₂, norm_algebraMap_tilt, nF]
  have ne (x : nonZeroDivisors (Fl p)) := norm_ne_zero_iff.2 (IsLocalization.map_units (Cfl p) x).ne_zero
  obtain ⟨T, h⟩ : ∃ T : BoundedDigitWittVectors p →+* ℂ_[p], ∀ a, T (BoundedDigitWittVectors.inf a) = θ p a :=
    ⟨_, IsLocalization.lift_eq (M := teichmullerSubmonoid p) (S := BoundedDigitWittVectors p) (g := (𝓞_ℂ_[p]).subtype.comp (θ p)) (by
      rintro ⟨_, x, hx, rfl⟩; exact (norm_ne_zero_iff.1 ((nm x).trans_ne (ne ⟨x, hx⟩))).isUnit)⟩
  refine ⟨T, h, fun y => ?_⟩
  obtain ⟨⟨u, v⟩, e⟩ := IsLocalization.surj (nonZeroDivisors (Fl p)) y
  simp only [← h, Tilt.inf_teichmuller] at nm
  exact mul_right_cancel₀ (ne v) (by rw [← norm_mul y, e, ← nm, ← nm, ← e, map_mul, map_mul, norm_mul])

variable [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]

theorem norm_scalarMap (x : ℂ_[p]) : ‖cp p R x‖ = ‖x‖ :=
  UniformSpace.Completion.induction_on x (isClosed_eq (isHom_scalarMap p R).cont.norm continuous_norm) fun a => by simp

variable (p R) in
theorem exists_algHom_eq_fontaineMap : ∃ G : Ann p R (.pure 0) →ₐ[R] R, (∀ x, ‖G x‖ ≤ ‖x‖) ∧ (∀ x, fontaineMap x = G (Per.res _ x)) ∧
    ∀ a, fontaineMap (Per.inf R a) = cp p R (θ p a) := by
  obtain ⟨T, T1, T2⟩ := exists_theta (p := p)
  obtain ⟨G, e, c, b⟩ := Ann.exists_lift (J := .pure 0) (Pre.lift (.id R) ((cp p R).comp T)) 1 fun u => by
    rw [one_mul]
    refine le_csInf (Pre.exists_le _ u) fun M ⟨M0, h⟩ => Pre.IsSumOfBoundedTerms.rec (motive := fun u _ => ‖Pre.lift (.id R) ((cp p R).comp T) u‖ ≤ M)
      (fun h => ?_) (fun x y a h => ?_) (fun _ _ a b => ?_) h
    · rwa [RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h), norm_zero]
      rintro _ ⟨u, a, l, rfl⟩
      rw [SetLike.mem_coe, RingHom.sub_mem_ker_iff, Pre.lift_inl, Pre.lift_inr, RingHom.comp_apply, T1, l.theta, cp_coe_eq_algebraMap]; rfl
    · rw [Pre.mon, map_mul, Pre.lift_inl, Pre.lift_inr]
      refine (norm_mul_le_of_le le_rfl ?_).trans (h 0 ⟨le_rfl, le_rfl⟩)
      rw [RingHom.comp_apply, norm_scalarMap, map_mul, norm_mul, T1, T2, Real.rpow_zero, Real.rpow_one]
      exact mul_le_of_le_one_right (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (θ p a).2)
    · rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  let G' : Ann p R (.pure 0) →ₐ[R] R := ⟨G, fun x => (e _).trans (Pre.lift_inl ..)⟩
  let E := G'.comp (Per.res _)
  have cE : Continuous E := c.comp (Per.continuous_res _)
  have iE (a : Ainf p) : E (Per.inf R a) = cp p R (θ p a) :=
    ((congrArg G (Per.res_inf a)).trans (e (Pre.inr R (BoundedDigitWittVectors.inf a)))).trans (by rw [Pre.lift_inr, ← T1]; rfl)
  obtain ⟨m, i⟩ : (∀ x y : Per p R, fontaineMap (x * y) = fontaineMap x * fontaineMap y) ∧ ∀ a, fontaineMap (Per.inf R a) = cp p R (θ p a) :=
    Classical.epsilon_spec (p := fun e : Per p R →L[R] R => (∀ x y, e (x * y) = e x * e y) ∧ ∀ a, e (Per.inf R a) = cp p R (θ p a))
      ⟨⟨E.toLinearMap, cE⟩, map_mul E, iE⟩
  let F : Per p R →ₐ[R] R := .ofLinearMap fontaineMap.toLinearMap (by simpa using i 1) m
  exact ⟨G', fun x => (b x).trans_eq (one_mul _), hom_ext_inf F.toRingHom E.toRingHom fontaineMap.continuous cE
    (fun x => (F.commutes x).trans (E.commutes x).symm) fun a => (i a).trans (iE a).symm, i⟩

end ArtinSoluble.L.Blk.AnnulusFontaineMap
