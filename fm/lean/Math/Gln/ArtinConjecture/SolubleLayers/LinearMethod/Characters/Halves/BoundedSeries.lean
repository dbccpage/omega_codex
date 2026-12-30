import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk.GalAux
open Tilt
open PadicHodge (Cfl)
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R n : Type} [NormedCommRing R] [Algebra (Unr p) R]
  [hR : Coef p R] [Fintype n] [DecidableEq n] {r : K.fixingSubgroup →ₜ* Matrix n n R} {ρ : ContinuousWeilRep K R n} {J : Ivl} {C M : ℝ} {Φ : weil K}
  {A : Type} [NormedAddCommGroup A] [IsUltrametricDist A]
variable {F : Type} [NormedField F] [Algebra (Unr p) F] [hF : Coef p F] {f : R →+* F} {δ : Kˣ →ₜ* Rˣ} {η : Kˣ →ₜ* Fˣ}

theorem ν_smul (a : R) (x : n → Per p R) : ‖ν J (a • x)‖ ≤ ‖a‖ * ‖ν J x‖ := by
  rw [show ν J (a • x) = a • ν J x by ext; simp]; exact norm_smul_le _ _

theorem summable_map (L : (n → Per p R) →SL[f] n → Per p F) {x : ℕ → n → Per p R} {M : Ivl → ℝ} (bd : ∀ i J, ‖ν J (x i)‖ ≤ M J)
    {Y : F} (lt : ‖Y‖ < 1) : Summable fun i => Y ^ i • L (x i) := by
  obtain ⟨t, t1, -⟩ := hR.tate
  have t0 := (t.isUnit.map f).ne_zero
  obtain ⟨N, le, N0⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually_le_const (norm_pos_iff.2 t0)).and (eventually_ne_atTop 0)).exists
  have z : Tendsto (fun i => t.1 ^ (i / N) • x i) atTop (𝓝 0) := tendsto_pi_nhds.2 fun j =>
    Per.isUniformEmbedding.isEmbedding.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun J => by
      rw [Pi.zero_apply, map_zero]
      exact squeeze_zero_norm (fun i => (norm_le_pi_norm _ j).trans ((ν_smul (t.1 ^ (i / N)) (x i)).trans (mul_le_mul_of_nonneg_left (bd i J) (norm_nonneg _))))
        (by simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one t1).comp (Nat.tendsto_div_const_atTop N0)).norm.mul_const (M J)))
  refine summable (g := fun J i => ‖ν J (L (t.1 ^ (i / N) • x i))‖) (fun J i => ?_) fun J => by
    simpa [Nat.cofinite_eq_atTop] using ((((continuous_ν (J := J)).comp L.continuous).tendsto 0).comp z).norm
  rw [L.map_smulₛₗ, map_pow, ← div_mul_cancel₀ (Y ^ i) (pow_ne_zero (i / N) t0), mul_smul]
  refine (ν_smul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [norm_div, norm_pow, norm_pow]
  exact div_le_one_of_le₀ ((pow_le_pow_of_le_one (norm_nonneg _) lt.le (Nat.mul_div_le i N)).trans (by rw [pow_mul]; gcongr)) (by positivity)

theorem coef_map (h : IsHom p f) (y) (x : Per p R) : Ann.coef y (Per.res J (Per.map h x)) = f (Ann.coef y (Per.res J x)) :=
  Ann.coef_of_hasSum (c := fun y => f (Ann.coef y (Per.res J x))) (by
    simpa [Function.comp_def, mon, co_eq J] using ((Pi.hasSum.1 (hasSum_co (x := fun _ : Unit => x)) ()).map _ (Per.continuous_map h)).map _ (Per.continuous_res J)) y

def mat (χ : K.fixingSubgroup →ₜ* F) : K.fixingSubgroup →ₜ* Matrix Unit Unit F :=
  ⟨⟨⟨fun g => .of fun _ _ => χ g, by ext; simp⟩, fun _ _ => by ext; simp [Matrix.mul_apply]⟩, continuous_matrix fun _ _ => χ.continuous⟩

variable {χ : K.fixingSubgroup →ₜ* F} {y : K.fixingSubgroup → F}
@[simp] theorem mat_mulVec (g v) : mat χ g *ᵥ v = χ g • v := funext fun _ => Fintype.sum_unique fun j => χ g * v j

variable (χ) in
def CharacterCocycles₄ : Submodule F (K.fixingSubgroup → F) := (cocycles (mat χ)).comap (LinearMap.const.compLeft _)

theorem mem_co : y ∈ CharacterCocycles₄ χ ↔ Continuous y ∧ ∀ g h, y (g * h) = y g + χ g * y h :=
  and_congr (continuous_pi_iff.trans (forall_const (b := Continuous y) Unit)) (by simp [funext_iff])

theorem exists_class (h : ∀ w, χ (weilToGalois w) = η (recip w)) : ∃ L : (K.fixingSubgroup → F) →ₗ[F] H η, ∀ y ∈ CharacterCocycles₄ χ,
    L y = ofGal (ofChar η) (fun g _ => y g) ∧ (L y = 0 ↔ ∃ k, ∀ g, y g = (χ g - 1) * k) := by
  have h' (w) : mat χ (weilToGalois w) = ofChar η w := Matrix.ext fun _ _ => h w
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := CharacterCocycles₄ χ) (V' := H η)
    ⟨⟨fun y => ofGal _ fun g _ => y.1 g, fun a b => ofGal_add h' a.2 b.2⟩, fun a b => ofGal_smul h' b.2 a⟩
  refine ⟨L, fun y m => ?_⟩
  rw [show L y = ofGal (ofChar η) (fun g _ => y g) from congr($e ⟨y, m⟩), ofGal_eq_zero (z := fun g _ => y g) h' m]
  exact ⟨rfl, (Equiv.funUnique Unit F).exists_congr fun v => by simp [funext_iff, Unique.forall_iff, sub_mul]⟩

theorem exists_series (hΦ : IsFrob Φ) (h : H δ) : ∃ (a₀ : weil K → R) (a : weil K → ℕ → R), (∀ w, ∃ M, ∀ i, ‖a w i‖ ≤ M) ∧
    ∀ {F : Type} [NormedField F] [Algebra (Unr p) F] [Coef p F] {f : R →+* F} {η} (k : Spec f δ η) {χ : K.fixingSubgroup →ₜ* F},
      (∀ w, χ (weilToGalois w) = η (recip w)) → ‖f (δ (recip Φ) - 1)‖ < 1 → ∃ y ∈ CharacterCocycles₄ χ, ofGal _ (fun g _ => y g) = k.map h ∧
        ∀ w, HasSum (fun i => f (δ (recip Φ) - 1) ^ i * f (a w i)) (f (a₀ w) - y (weilToGalois w)) := by
  obtain ⟨c, hc, rfl⟩ := Coh.exists_cls h
  choose Q le v eq using exists_solve_le (r := 1) (ρ := (1 : ContinuousWeilRep K R Unit)) (fun _ => rfl) zero_le_one (fun _ _ _ => by simpa using hR.norm_le 1) hΦ.1
  simp only [one_mul] at le
  obtain ⟨b, b0, bs⟩ : ∃ b : ℕ → Unit → Per p R, b 0 = c Φ ∧ ∀ i, b (i + 1) = -(b i + Q (b i)) := ⟨Nat.rec _ fun _ b => -(b + Q b), rfl, fun _ => rfl⟩
  have bd (i J) : ‖ν J (Q (b i))‖ ≤ ‖ν J (b 0)‖ := (le _ J).trans (antitone_nat_of_succ_le (f := fun k => ‖ν J (b k)‖)
    (fun k => by rw [bs, map_neg, norm_neg, map_add]; exact le_add le_rfl (le _ J)) (Nat.zero_le i))
  refine ⟨fun w => co 1 (c w) (), fun w i => co 1 (cob (ofChar δ) (Q (b i)) w) (), fun w => ?_, fun {F} _ _ _ f η k χ hχ lt => ?_⟩
  · refine ⟨‖(δ (recip w) : R)‖ * ‖ν (.pure (deg w.1)) (b 0)‖ + ‖ν (.pure 0) (b 0)‖, fun i => (norm_le_pi_norm _ ()).trans ?_⟩
    have := co_le (x := cob (ofChar δ) (Q (b i)) w) (.pure 0) 1
    rw [basis_one, gw_one_eq_one, mul_one] at this
    refine this.trans ?_
    rw [cob_apply, map_sub, show tw (ofChar δ) w (Q (b i)) = (δ (recip w) : R) • w.1 • Q (b i) by ext; simp [tw_apply]]
    refine norm_sub_le_of_le ((ν_smul _ _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonempty _).2 fun j => ?_) (norm_nonneg _))) (bd i _)
    rw [ν_apply, Pi.smul_apply, ← Ann.mor_res (J := .pure (deg w.1)) w.1 fun s h => by simp [NonemptyInterval.mem_pure.1 h]]
    exact (Ann.norm_mor_le _ _ _).trans ((norm_le_pi_norm (ν _ (Q (b i))) j).trans (bd i _))
  have eY : (η (recip Φ) : F) = f (δ (recip Φ) - 1) + 1 := by simp [k.eq]
  generalize f (δ (recip Φ) - 1) = Y at *
  obtain ⟨L, hL⟩ : ∃ L : (Unit → Per p R) →SL[f] Unit → Per p F, ∀ x, L x = fun i => Per.map k.hom (x i) := ⟨k.over.mor.F, fun _ => rfl⟩
  obtain ⟨x, sx⟩ := summable_map L bd lt
  obtain ⟨s, sb⟩ := summable_map L (x := b) (M := (‖ν · (b 0)‖)) (fun i J => by
    induction i with
    | zero => rfl
    | succ i ih => rw [bs, map_neg, norm_neg, map_add]; exact le_add ih (bd i J)) lt
  have sol := (hasSum_err (ρ := ofChar η) (Φ := Φ) sb sx).unique ((((hasSum_nat_add_iff' 1).2 sb).map pr continuous_nonconstPart).congr_fun fun i => by
    rw [Function.comp_apply, ← sub_eq_zero, ← map_sub, ← pr_cst_eq_zero (p := p) fun j => Y ^ i * (Y + 1) * f (v (b i) j)]
    congr 1; ext j
    have := congr(Per.map k.hom ($(eq (b i)) j))
    rw [cst_apply, Per.map_algebraMap] at this
    simp [← this, hL, bs, tw_apply, eY, Algebra.smul_def]; ring)
  rw [map_sub pr s, map_sub pr s, sub_right_inj, Finset.sum_range_one, eq_comm, ← sub_eq_zero, ← map_sub, nonconstPart_apply, sub_eq_zero, pow_zero, one_smul, b0] at sol
  have h' (w) : mat χ (weilToGalois w) = ofChar η w := Matrix.ext fun _ _ => hχ w
  have mem := k.over.mem hc
  have mp : k.map (cls _ c) = _ := k.over.map_cls hc
  rw [← funext fun w => hL (c w)] at mem mp
  obtain ⟨z, cz, e, hz⟩ := main_of (q := fun _ _ => 0) continuous_const h' mem.1 (fun v w => by rw [map_zero]; exact sub_eq_zero.2 (mem.2 v w).symm) hΦ sol
  have coc : z ∈ cocycles (mat χ) := ⟨cz, fun v w => (sub_eq_zero.1 (e v w)).symm⟩
  refine ⟨(z · ()), coc, (mp.trans ((cls_eq_iff mem (gal_mem h' coc)).2 ⟨x, funext fun w => (sub_sub_cancel (L (c w)) _).symm.trans (congrArg _ (hz w))⟩)).symm, fun w => ?_⟩
  have := (sx.mapL (tw (ofChar η) w)).sub sx
  rw [← cob_apply, ← sub_sub_cancel (L (c w)) (cob _ x w), hz] at this
  simpa [co, hL, cob_apply, tw_apply, ← Per.map_act, coef_map, k.eq, mul_sub] using
    ((Pi.hasSum.1 this ()).map (Per.res (.pure 0)) (Per.continuous_res _)).mapL (Ann.coef 1)

def Weak (Y : R) : Prop := ∀ x : ℕ → R, (∃ M, ∀ i, ‖x i‖ ≤ M) → ∃ s : ℕ → R, (∃ M, ∀ i, ‖s i‖ ≤ M) ∧ ∀ i, x i = s i - Y * s (i + 1)

theorem cocycle_apply_commutator {G B : Type} [Group G] [CommRing B] {χ : G →* B} {y : G → B} (h : ∀ g h, y (g * h) = y g + χ g * y h) (a g : G) :
    y (a * g / (g * a)) = (χ a - 1) * y g - (χ g - 1) * y a := by
  have := h (a * g / (g * a)) (g * a)
  rw [div_mul_cancel, h, h, ← χ.coe_toHomUnits (_ / _), map_div, map_mul, map_mul, mul_comm (χ.toHomUnits a), div_self', Units.val_one] at this
  linear_combination -this

theorem exists_values (hΦ : IsFrob Φ) (weak : Weak (δ (recip Φ) - 1 : R)) {γ : weil K} (un : IsUnit (δ (recip γ) - 1 : R)) (h : H δ) :
    ∃ u : K.fixingSubgroup → R,
    ∀ {F : Type} [NormedField F] [Algebra (Unr p) F] [Coef p F] {f : R →+* F} {η} (k : Spec f δ η) {χ : K.fixingSubgroup →ₜ* F},
      (∀ w, χ (weilToGalois w) = η (recip w)) → ‖f (δ (recip Φ) - 1)‖ < 1 → f ∘ u ∈ CharacterCocycles₄ χ ∧ ofGal _ (fun g _ => (f ∘ u) g) = k.map h := by
  obtain ⟨a₀, a, bd, H⟩ := exists_series hΦ h
  choose s bs es using fun w => weak _ (bd w)
  have (g : K.fixingSubgroup) : weilToGalois γ * g / (g * weilToGalois γ) ∈ Set.range fun i => weilToGalois (ofI i) := denseRange_weilToGalois.induction_on g
    ((isCompact_range (f := fun i : inertia K => weilToGalois (ofI i)) (weilToGalois.continuous.comp (continuous_subtype_val.subtype_mk _))).isClosed.preimage (by fun_prop))
    fun w => ⟨⟨(γ * w / (w * γ)).1, mem_inertia.2 ⟨Subtype.prop _, by simp [div_eq_mul_inv]; ring⟩⟩, rfl⟩
  choose w hw using this
  obtain ⟨t, ht⟩ := un.exists_left_inv
  refine ⟨fun g => t * (a₀ (ofI (w g)) - s (ofI (w g)) 0), fun {F} _ _ _ f η k χ hχ lt => ?_⟩
  obtain ⟨y, my, cl, sum⟩ := H k hχ lt
  generalize (δ (recip Φ) - 1 : R) = Y at *
  replace sum (w) : f (s w 0) = f (a₀ w) - y (weilToGalois w) := by
    obtain ⟨M, hM⟩ := bs w
    obtain ⟨C, C0, a, a0, b, b0, hol⟩ := k.hom.holder
    have := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one lt).zero_mul_isBoundedUnder_le (g := fun i => f (s w i))
      (isBoundedUnder_of ⟨max (C * M ^ a) (C * M ^ b), fun i => le_max_iff.2 ((hol (s w i)).imp
        (fun h => h.trans (by gcongr; exact hM i)) fun h => h.trans (by gcongr; exact hM i))⟩)).const_sub (f (s w 0))
    rw [sub_zero] at this
    refine tendsto_nhds_unique (this.congr fun n => ?_) (sum w).tendsto_sum_nat
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ← ih, es, map_sub, map_mul]; ring
  have e : f ∘ (fun g => t * (a₀ (ofI (w g)) - s (ofI (w g)) 0)) = y - fun g => (χ g - 1) * (f t * y (weilToGalois γ)) := funext fun g => by
    have e := cocycle_apply_commutator (χ := (χ : _ →* F)) (mem_co.1 my).2 (weilToGalois γ) g
    have := congrArg f ht
    simp only [Function.comp_apply, map_mul, map_sub, map_one, k.eq, ← hχ, sum, hw, e, Pi.sub_apply, MonoidHom.coe_coe] at this ⊢
    linear_combination y g * this
  have mb (a : F) : (fun g => (χ g - 1) * a) ∈ CharacterCocycles₄ χ := mem_co.2 ⟨by fun_prop, fun _ _ => by rw [map_mul]; ring⟩
  obtain ⟨L, hL⟩ := exists_class hχ
  rw [e, ← (hL _ (sub_mem my (mb _))).1, map_sub, (hL _ (mb _)).2.2 ⟨_, fun _ => rfl⟩, sub_zero, (hL y my).1]
  exact ⟨sub_mem my (mb _), cl⟩

end ArtinSoluble.L.Blk.GalAux
