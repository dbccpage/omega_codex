import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.PolarVectorsContinuity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.PrincipalUnitsGenerators
noncomputable section
open Filter Topology Function
open scoped Nat
namespace ArtinSoluble.L.Loc
open C.Rec
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} {χ χ' : Kˣ →ₜ* ℂ_[p]ˣ}

theorem cEmb_bijective : Bijective (cEmb (K := K)) := (Fintype.bijective_iff_injective_and_card _).2
  ⟨fun _ _ e => AlgHom.ext fun x => (algebraMap (PadicAlgCl p) ℂ_[p]).injective (DFunLike.congr_fun e x), by simp⟩

theorem algHom_apply (k : Emb p K → ℤ) (u : Kˣ) : (algHom k u : ℂ_[p]) = ∏ σ, embIn ℂ_[p] σ u ^ k σ := by
  let ev : (Kˣ →ₜ* ℂ_[p]ˣ) →* ℂ_[p]ˣ := .mk' (· u) fun _ _ => rfl
  change (ev (algHom k)).val = _
  simp only [algHom, map_prod, map_zpow, Units.coe_prod, Units.val_zpow_eq_zpow_val]; rfl

theorem integerWeights_eq_of_wt_eq {σ : Emb p K} {k : ℤ} (h : wt χ σ = (k : ℂ_[p])) : integerWeights χ σ = k := by
  rw [integerWeights, h, leftInverse_invFun Int.cast_injective]

theorem isAlg_of_wt {k : Emb p K → ℤ} (h : ∀ σ, wt χ σ = (k σ : ℂ_[p])) : IsAlg χ ∧ integerWeights χ = k :=
  ⟨fun σ => by rw [integerWeights_eq_of_wt_eq (h σ), h], funext fun σ => integerWeights_eq_of_wt_eq (h σ)⟩

theorem isAlg_algHom (k : Emb p K → ℤ) : IsAlg (algHom k) ∧ integerWeights (algHom k) = k := isAlg_of_wt (wt_prod_char k)

theorem isAlg_of_smooth (h : IsLocallyConstant χ) : IsAlg χ ∧ integerWeights χ = 0 := 
  isAlg_of_wt fun σ => (wt_of_smooth (by simpa using h.eventually_eq 1) σ).trans Int.cast_zero.symm

theorem IsAlg.mul (h : IsAlg χ) (h' : IsAlg χ') : IsAlg (χ * χ') ∧ integerWeights (χ * χ') = integerWeights χ + integerWeights χ' := 
  isAlg_of_wt fun σ => by rw [wt_mul, h, h']; simp

theorem IsAlg.smooth (h : IsAlg χ) : IsLocallyConstant (sm χ) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => by
  rw [← map_mul_left_nhds_one, eventually_map]
  filter_upwards [eventually_eq_of_wt χ (algHom (integerWeights χ)) fun σ => (h σ).trans (wt_prod_char _ σ).symm] with u hu
  rw [map_mul, show sm χ u = 1 from div_eq_one.2 hu, mul_one]

theorem LocalModelProperties.norm_p (A : Type) [NormedField A] [NormedAlgebra ℚ_[p] A] : ‖(p : A)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] A), norm_algebraMap', Padic.norm_p]

theorem LocalModelProperties.of_tendsto_one {S : Type} {l : Filter S} {η : S → Kˣ →ₜ* ℂ_[p]ˣ} {k : S → Emb p K → ℤ}
    (hk : ∀ᶠ n in l, ∀ σ, wt (η n) σ = (k n σ : ℂ_[p]))
    (hl : ∀ u : Kˣ, ‖(u : K)‖ = 1 → Tendsto (fun n => (η n u : ℂ_[p])) l (𝓝 1)) :
    (∀ σ, Tendsto (fun n => (k n σ : ℂ_[p])) l (𝓝 0)) ∧
      ∀ᶠ n in l, ∀ u : Kˣ, ‖u.1 - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 → η n u = algHom (k n) u := by
  have r0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))
  have r1 : (p : ℝ)⁻¹ < 1 := norm_p (p := p) ℚ_[p] ▸ Padic.norm_p_lt_one
  replace hl (u hu) := tendsto_iff_norm_sub_tendsto_zero.1 (hl u hu)
  have near (u hu) := (hl u hu).eventually_lt_const r0
  refine ⟨fun σ => ?_, ?_⟩
  · obtain ⟨c, h1, h2⟩ := exists_logForm_wt ℂ_[p] univ_mem σ
    refine .congr' (hk.mono fun n h => (h2 _).symm.trans (h σ)) ?_
    have t (u : Kˣ) (hu : ‖u.1‖ = 1) : Tendsto (fun n => P.padicLogarithm (η n u : ℂ_[p])) l (𝓝 0) :=
      squeeze_zero_norm' ((near u hu).mono fun _ h => (HasLog.norm_padicLog_eq₂ h).le) (hl u hu)
    simpa only [Chars.logForm, Finsupp.sum, mul_zero, Finset.sum_const_zero] using
      tendsto_finsetSum c.support fun u hu => (t u (h1 u hu).2).const_mul (c u)
  · have := FiniteDimensional.proper ℚ_[p] K
    obtain ⟨T, fin, hT, gen⟩ := exists_gens (norm_p K) r0 r1
    replace hT (t ht) := (hT t ht).trans_lt (pow_lt_self_of_lt_one₀ r0 r1 one_lt_two)
    have one (t ht) := norm_of_near ((hT t ht).trans r1)
    filter_upwards [hk, fin.eventually_all.2 fun t ht => near t (one t ht)] with n h1 h2
    have w (σ : Emb p K) : wt (η n) σ = wt (algHom (k n)) σ := (h1 σ).trans (wt_prod_char _ σ).symm
    refine gen ((η n).toMonoidHom.eqLocus (algHom (k n)).toMonoidHom) (eventually_eq_of_wt _ _ w) fun t ht =>
      Units.ext (HasLog.eq_of_padicLog_eq (x := (η n t : ℂ_[p])) (y := (algHom (k n) t : ℂ_[p])) (h2 t ht) ?_ ?_)
    · rw [show algHom (k n) t = ∏ σ, LocalCharacterWeights.char ℂ_[p] σ t ^ k n σ by ext; simp [algHom_apply, embIn]]
      refine (nearUnits ℂ_[p] r0 r1).prod_mem fun σ _ => zpow_mem (?_ : ‖cEmb σ t - 1‖ < _) _
      rw [← map_one (cEmb σ), ← map_sub, norm_emb]; exact hT t ht
    · rw [← algebraLog_eq_padicLog, alog_eq_sum_padicLog_smul_wt p _ (one t ht), alog_eq_sum_padicLog_smul_wt p _ (one t ht), funext w]


namespace LocalModelProperties

theorem isCc_div {Φ : GL (Fin N) K → ℂ_[p]} (h : IsCc Φ) (hχ : IsAlg χ) : IsCc fun g => Φ g / sm χ g.det :=
  ⟨h.smooth.div ((hχ.smooth.comp Units.val).comp_continuous Matrix.GeneralLinearGroup.continuous_det),
    h.compact.mono fun _ k => (div_ne_zero_iff.1 k).1⟩

theorem exists_pieces {X Y R : Type} [TopologicalSpace X] [MetricSpace Y] [IsUltrametricDist Y] [AddCommGroup R] {Φ : X → R}
    (h : IsCc Φ) {f : X → Y} (hf : Continuous f) {r : ℝ} (r0 : 0 < r) : ∃ (T : Finset (Set Y)) (Ψ : Set Y → X → R),
      ∑ i ∈ T, Ψ i = Φ ∧ ∀ i ∈ T, IsCc (Ψ i) ∧ ∃ a, Φ a ≠ 0 ∧ ∀ x, Ψ i x ≠ 0 → dist (f x) (f a) < r := by
  classical
  have lc : IsLocallyConstant fun x => Metric.ball (f x) r := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    ((hf.tendsto x).eventually_mem (Metric.ball_mem_nhds _ r0)).mono fun _ k => (IsUltrametricDist.ball_eq_of_mem k).symm
  let _ : TopologicalSpace (Set Y) := ⊥
  have := discreteTopology_bot (Set Y)
  obtain ⟨T, hT⟩ := ((h.2.image lc.continuous).finite_of_discrete.subset (Set.image_mono (subset_tsupport Φ))).exists_finset
  refine ⟨T, fun i x => if Metric.ball (f x) r = i then Φ x else 0, funext fun x => ?_, fun i hi =>
    ⟨⟨lc.comp₂ h.1 fun j c => if j = i then c else 0, h.2.mono fun _ k => (ite_ne_right_iff.1 k).2⟩, ?_⟩⟩
  · rw [Finset.sum_apply, Finset.sum_ite_eq, ite_eq_left_iff, not_imp_comm, hT]
    exact fun k => ⟨x, Ne.symm k, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := (hT i).1 hi
    exact ⟨a, ha, fun x k => (ite_ne_right_iff.1 k).1.subset (Metric.mem_ball_self r0)⟩

variable (𝒱 : Weight N)

theorem eval_poly {R : Type} [CommRing R] (A : Matrix (Fin N) (Fin N) R) (u v) :
    ((𝒱.poly u v).map (Int.castRingHom R)).eval (fun e => A e.1 e.2) = 𝒱.ρ A u v := MvPolynomial.eval_map ..

theorem sub_poly {R : Type} [Field R] [Infinite R] (G H : Matrix (Fin N) (Fin N) R) (u v) :
    sub G H ((𝒱.poly u v).map (Int.castRingHom R)) =
      ∑ y, 𝒱.ρ G y v • ∑ x, 𝒱.ρ H u x • (𝒱.poly x y).map (Int.castRingHom R) := MvPolynomial.funext fun x => by
  obtain ⟨A, rfl⟩ : ∃ A : Matrix _ _ R, (fun e => A e.1 e.2) = x := ⟨fun a b => x (a, b), rfl⟩
  simp only [eval_sub, map_sum, MvPolynomial.smul_eval, eval_poly, map_mul]
  exact Fintype.sum_congr _ _ fun _ => mul_comm _ _

theorem apply_sub_poly {R S : Type} [Field R] [Infinite R] [Fintype S] [DecidableEq S]
    (L : MultilinearMap R (fun _ : S => MvPolynomial (Fin N × Fin N) R) R) (G H : S → Matrix (Fin N) (Fin N) R)
    (T : Matrix (S → 𝒱.d) (S → 𝒱.d) R) (hT : ∀ u v, T u v = L fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom R)) (u v) :
    (𝒱.tens (fun σ => 𝒱.ρ (H σ)) * T * 𝒱.tens fun σ => 𝒱.ρ (G σ)) u v =
      L fun σ => sub (G σ) (H σ) ((𝒱.poly (u σ) (v σ)).map (Int.castRingHom R)) := by
  simp only [sub_poly, L.map_sum, L.map_smul_univ, ← hT]
  exact Fintype.sum_congr _ _ fun _ => mul_comm _ _

variable (χ) in
theorem loc_eq (g : GL (Fin N) K) : 𝒱.loc χ g =
    ((sm χ g.det : ℂ_[p]) * ∏ σ, (at' σ g).det ^ (integerWeights χ σ + 𝒱.shift)) • 𝒱.tens fun σ => 𝒱.ρ (at' σ g) := by
  have e : χ g.det = sm χ g.det * algHom (integerWeights χ) g.det := (div_mul_cancel _ _).symm
  ext u v
  change (χ g.det : ℂ_[p]) * ∏ σ, (((g.map (embIn ℂ_[p] σ)).det ^ 𝒱.shift).val * 𝒱.ρ (at' σ g) (u σ) (v σ)) = _
  simp only [e, Units.val_mul, algHom_apply, ← det_at, zpow_add₀ (det_at_ne _ g), Finset.prod_mul_distrib,
    Units.val_zpow_eq_zpow_val, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rfl

end LocalModelProperties

namespace Model
open LocalModelProperties
variable {F : Model 𝔈 K} {s : Bool} {𝒱 : Weight N} {Φ Φ' : GL (Fin N) K → ℂ_[p]}

theorem null_t : Null (F.t s 𝒱 χ Φ) := tendsto_pi_nhds.2 fun u => tendsto_pi_nhds.2 fun v =>
  (zero_at_infty (F.tM s 𝒱 χ Φ u v)).mono_left (cocompact_eq_cofinite _).ge

theorem act_t_apply (g h : GL (Fin N) K) (a u v) : F.act g h (F.t s 𝒱 χ Φ) a u v = F.pull g h (F.tM s 𝒱 χ Φ u v) a := by
  rw [pull, ← 𝔈.op_eq_pull (F.isUnit_mulMat g h)]
  exact 𝔈.map_op (α := F.t s 𝒱 χ Φ) (Matrix.entryLinearMap (Z2 p) ℂ_[p] u v) (continuous_id.matrix_elem u v) null_t _ a


namespace PosOn
variable (hχ : F.PosOn s 𝒱 χ)
include hχ

theorem t_add (hΦ : IsCc Φ) (hΦ' : IsCc Φ') : F.t s 𝒱 χ (Φ + Φ') = F.t s 𝒱 χ Φ + F.t s 𝒱 χ Φ' := by
  ext a u v
  simp only [t, tM, Pi.add_apply, Matrix.add_apply, Matrix.of_apply, add_div]
  exact DFunLike.congr_fun (pol_add (isCc_div hΦ hχ.isAlg) (isCc_div hΦ' hχ.isAlg) _ _) a

theorem t_smul (hΦ : IsCc Φ) (c : ℂ_[p]) : F.t s 𝒱 χ (c • Φ) = c • F.t s 𝒱 χ Φ := by
  ext a u v
  simp only [t, tM, Pi.smul_apply, Matrix.smul_apply, Matrix.of_apply, smul_div_assoc]
  exact DFunLike.congr_fun (pol_smul (isCc_div hΦ hχ.isAlg) c _ _) a

theorem t_sum {ι : Type} (S : Finset ι) {Φ : ι → GL (Fin N) K → ℂ_[p]} (h : ∀ i ∈ S, IsCc (Φ i)) :
    IsCc (∑ i ∈ S, Φ i) ∧ F.t s 𝒱 χ (∑ i ∈ S, Φ i) = ∑ i ∈ S, F.t s 𝒱 χ (Φ i) := by
  induction S using Finset.cons_induction with
  | empty =>
    have z : IsCc (0 : GL (Fin N) K → ℂ_[p]) := ⟨.const 0, .zero⟩
    exact ⟨z, by simpa using hχ.t_smul z 0⟩
  | cons i S _ ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨c, e⟩ := ih h.2
    simp only [Finset.sum_cons, ← e]
    exact ⟨⟨h.1.1.add c.1, h.1.2.add c.2⟩, hχ.t_add h.1 c⟩

theorem t_ne_zero (hΦ : IsCc Φ) (h : Φ ≠ 0) : F.t s 𝒱 χ Φ ≠ 0 := fun z => by
  obtain ⟨g, hg⟩ := ne_iff.1 h
  obtain ⟨u, -⟩ := ne_iff.1 𝒱.vec_ne
  have (σ : Emb p K) : ∃ v, 𝒱.ρ (at' σ g)⁻¹ u v ≠ 0 := by
    by_contra! k
    simpa [Matrix.mul_apply, k] using congrArg (𝒱.ρ · u u) (Matrix.nonsing_inv_mul _ (det_at_ne σ g).isUnit)
  choose v hv using this
  have : F.tM s 𝒱 χ Φ (fun _ => u) v = 0 := DFunLike.ext _ _ fun a => congrFun₃ z a _ v
  rw [tM, pol, cls] at this
  refine (ok_ext0_num (isCc_div hΦ hχ.isAlg) _ _).dfrac_ne_zero _ ?_ (a := g.1) ?_ ?_ this
  · refine Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (MvPolynomial.rename_injective _
      ((Prod.mk_right_injective i).comp Prod.swap_injective))).2
      (mul_ne_zero (fun k => hv (F.emb (s, i)) ?_) (pow_ne_zero _ (Matrix.det_mvPolynomialX_ne_zero _ _)))
    beta_reduce at k
    rw [← eval_poly, k, map_zero]
  · rw [extendByZeroFromUnits_val]; exact div_ne_zero hg (Units.ne_zero _)
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [coord_pt, if_neg (by simp), eval_poly]
    exact mul_ne_zero (hv _) (zpow_ne_zero _ (det_at_ne _ g))

theorem t_mul_smooth (h : IsLocallyConstant χ') : F.t s 𝒱 (χ * χ') Φ = F.t s 𝒱 χ fun g => Φ g / χ' g.det := by
  have w : integerWeights (χ * χ') = integerWeights χ := by rw [(hχ.isAlg.mul (isAlg_of_smooth h).1).2, (isAlg_of_smooth h).2, add_zero]
  have e (u) : sm (χ * χ') u = χ' u * sm χ u := by rw [sm, w, mul_comm χ χ', mul_div_assoc χ' χ]; rfl
  unfold t tM
  simp only [w, e, Units.val_mul, div_div]

theorem act_t (hΦ : IsCc Φ) (g h : GL (Fin N) K) (a) :
    𝒱.loc χ h * F.act g h (F.t s 𝒱 χ Φ) a * 𝒱.loc χ g = F.t s 𝒱 χ (fun k => Φ (g * k * h)) a := by
  suffices F.act g h (F.t s 𝒱 χ Φ) a = 𝒱.loc χ h⁻¹ * F.t s 𝒱 χ (fun k => Φ (g * k * h)) a * 𝒱.loc χ g⁻¹ by
    rw [this, ← mul_assoc, ← mul_assoc, ← map_mul, mul_assoc, ← map_mul]; simp
  have cc := isCc_div (isCc_translate hΦ g h) hχ.isAlg
  obtain ⟨L, hL⟩ := F.pol_multilinear s cc fun σ => integerWeights χ σ + 𝒱.shift
  let ev : M p (F.Idx N) →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨(· a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have inv (σ) (g : GL (Fin N) K) : (at' σ g)⁻¹ = at' σ g⁻¹ := Matrix.inv_eq_left_inv (g.map (embIn ℂ_[p] σ)).inv_val
  have e : (fun x => Φ (g * x * h) / sm χ (g * x * h).det) =
      ((sm χ g⁻¹.det : ℂ_[p]) * sm χ h⁻¹.det) • fun x => Φ (g * x * h) / sm χ x.det := by
    ext x
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, Pi.smul_apply, smul_eq_mul]; ring
  rw [loc_eq, loc_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  ext u v
  rw [act_t_apply, tM, pull_pol (isCc_div hΦ hχ.isAlg) _ _ _ fun i => by have := hχ.pos i; simp only [Weight.shift]; omega,
    e, pol_smul cc, hL, Matrix.smul_apply, Matrix.smul_apply, apply_sub_poly 𝒱 (ev.compMultilinearMap L) _ _
      (F.t s 𝒱 χ (fun k => Φ (g * k * h)) a) fun _ _ => congrArg ev (hL _)]
  simp only [inv, mul_zpow, Finset.prod_mul_distrib, ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul,
    LinearMap.compMultilinearMap_apply, ev, LinearMap.coe_mk, AddHom.coe_mk]
  ring

theorem tM_finset_sum {ι : Type} (S : Finset ι) {Φ : ι → GL (Fin N) K → ℂ_[p]} (h : ∀ i ∈ S, IsCc (Φ i)) (u v) :
    F.tM s 𝒱 χ (∑ i ∈ S, Φ i) u v = ∑ i ∈ S, F.tM s 𝒱 χ (Φ i) u v := DFunLike.ext _ _ fun a => by
  have := congrFun₃ (hχ.t_sum S h).2 a u v
  simp only [Finset.sum_apply, Matrix.sum_apply, t, Matrix.of_apply] at this
  exact this.trans (map_sum (AddMonoidHom.mk' (fun α : M p (F.Idx N) => α a) fun _ _ => rfl) _ S).symm

theorem tendsto_vectorEntries (hΦ : IsCc Φ) (h1 : ∀ g, Φ g ≠ 0 → ‖(g.det : K)‖ = 1) {S : Type} {l : Filter S} {ψ : S → Kˣ →ₜ* ℂ_[p]ˣ}
    (hψ : ∀ᶠ n in l, IsAlg (ψ n) ∧ ∀ σ, side σ = s → integerWeights (ψ n) σ = integerWeights χ σ)
    (hl : ∀ u : Kˣ, ‖(u : K)‖ = 1 → Tendsto (fun n => (ψ n u : ℂ_[p])) l (𝓝 (χ u))) (u v) :
    Tendsto (fun n => F.tM s 𝒱 (ψ n) Φ u v) l (𝓝 (F.tM s 𝒱 χ Φ u v)) := by
  classical
  obtain ⟨lim, cond⟩ := of_tendsto_one (l := l) (η := (ψ · / χ)) (k := fun n σ => integerWeights (ψ n) σ - integerWeights χ σ)
    (hψ.mono fun n h σ => by rw [wt_div, h.1, hχ.isAlg, Int.cast_sub]) fun u hu =>
      show Tendsto (fun n => (ψ n u / χ u).val) _ _ by simpa using (hl u hu).div_const (χ u)
  have alg (k k' : Emb p K → ℤ) (u) : algHom (fun σ => k σ - k' σ) u = algHom k u / algHom k' u := by
    ext; simp [algHom_apply, zpow_sub₀]
  have r0 : 0 < (p : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos p))
  obtain ⟨T, Ψ, rfl, hT⟩ := exists_pieces hΦ (Units.continuous_val.comp Matrix.GeneralLinearGroup.continuous_det) (pow_pos r0 2)
  rw [hχ.tM_finset_sum T fun i hi => (hT i hi).1]
  refine (tendsto_finsetSum (f := fun i n => F.tM s 𝒱 (ψ n) (Ψ i) u v) T fun i hi => ?_).congr' (hψ.mono fun n h =>
    (tM_finset_sum ⟨h.1, fun i => by rw [h.2 _ (F.side_emb s i)]; exact hχ.pos i⟩ T (fun i hi => (hT i hi).1) u v).symm)
  obtain ⟨cc, g₀, h₀, near⟩ := hT i hi
  obtain ⟨a, ha, near⟩ : ∃ a : Kˣ, ‖a.1‖ = 1 ∧ ∀ g, Ψ i g ≠ 0 → ‖(g.det / a).val - 1‖ ≤ (p : ℝ)⁻¹ ^ 2 :=
    ⟨_, h1 g₀ h₀, fun g hg => by
      rw [Units.val_div_eq_div_val, div_sub_one (Units.ne_zero _), norm_div, h1 g₀ h₀, div_one, ← dist_eq_norm]
      exact (near g hg).le⟩
  replace cc := isCc_div cc hχ.isAlg
  have := (((hl a ha).inv₀ (Units.ne_zero _)).mul_const (χ a : ℂ_[p])).smul <| tendsto_pol F s cc a
    (fun g hg => (near g (div_ne_zero_iff.1 hg).1).trans_lt (by
      rw [LocalModelProperties.norm_p]; rw [← LocalModelProperties.norm_p (p := p) ℚ_[p]] at r0 ⊢; exact pow_lt_self_of_lt_one₀ r0 Padic.norm_p_lt_one one_lt_two))
    (n := fun n σ => integerWeights (ψ n) σ - integerWeights χ σ) (hψ.mono fun n h i => sub_eq_zero.2 (h.2 _ (F.side_emb s i))) lim
    (fun σ => (𝒱.poly (u σ) (v σ)).map (Int.castRingHom _)) fun σ => integerWeights χ σ + 𝒱.shift
  rw [inv_mul_cancel₀ (Units.ne_zero _), one_smul] at this
  refine this.congr' (cond.mono fun n hn => ?_)
  beta_reduce
  rw [smul_smul, ← pol_smul cc, ← algHom_apply, tM]
  refine congrArg₂ (F.pol s · _) (funext fun g => ?_) (funext fun σ => by simp only [Pi.add_apply]; ring)
  by_cases hg : Ψ i g = 0
  · simp [hg]
  have e := congrArg Units.val (hn _ (near g hg))
  have d (χ χ' : Kˣ →ₜ* ℂ_[p]ˣ) (u) : (χ / χ') u = χ u / χ' u := rfl
  simp only [Pi.smul_apply, smul_eq_mul, sm, d, alg, map_div, Units.val_div_eq_div_val] at e ⊢
  field_simp at e ⊢
  linear_combination e


variable {R R' : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing R'] [Algebra ℂ_[p] R']

theorem linearForm_algebraVector {Φ : GL (Fin N) K → R} (hΦ : IsCc Φ) (f : R →ₗ[ℂ_[p]] ℂ_[p]) (a u v) :
    f (F.tA s 𝒱 χ Φ a u v) = F.t s 𝒱 χ (f ∘ Φ) a u v := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset R, ∀ g, Φ g ∈ S := by
    let _ : TopologicalSpace R := ⊥
    have := discreteTopology_bot R
    exact ⟨(hΦ.compact.isCompact_range hΦ.smooth.continuous).finite_of_discrete.toFinset, by simp⟩
  have cc (k : R → ℂ_[p]) (h : k 0 = 0) : IsCc (k ∘ Φ) := ⟨hΦ.1.comp k, hΦ.2.comp_left h⟩
  have ind (r) : (Set.indicator (Φ ⁻¹' {r}) 1 : _ → ℂ_[p]) = (fun x => if x = r then 1 else 0) ∘ Φ := by
    ext; simp [Set.indicator_apply]
  have e : f ∘ Φ = ∑ r ∈ S.erase 0, f r • (fun x => if x = r then (1 : ℂ_[p]) else 0) ∘ Φ := by
    rw [Finset.sum_erase _ (by simp)]; ext; simp [hS]
  have c {r} (hr : r ∈ S.erase 0) := cc (fun x => if x = r then 1 else 0) (if_neg (Finset.ne_of_mem_erase hr).symm)
  rw [e, (hχ.t_sum _ fun r hr => ?_).2, tA, finsum_eq_sum_of_support_subset (s := S.erase 0)]
  · simp only [Finset.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hχ.t_smul (c hr), Matrix.map_apply, map_smul, ind]; exact mul_comm _ _
  · refine support_subset_iff'.2 fun r hr => ?_
    obtain rfl | n := eq_or_ne r 0
    · ext; simp
    have z : F.t s 𝒱 χ 0 = 0 := (hχ.t_sum (∅ : Finset R) (Φ := 0) (by simp)).2
    rw [show Φ ⁻¹' {r} = ∅ from Set.eq_empty_of_forall_notMem fun g (k : Φ g = r) => hr (Finset.mem_erase.2 ⟨n, k ▸ hS g⟩),
      Set.indicator_empty', z]
    ext; simp
  · exact ⟨(c hr).1.comp (f r • ·), (c hr).2.comp_left (smul_zero (f r))⟩

theorem algebraVector_eq (hΦ : IsCc Φ) : F.tA s 𝒱 χ Φ = F.t s 𝒱 χ Φ := funext fun a => Matrix.ext (hχ.linearForm_algebraVector hΦ .id a)

theorem map_algebraVector {Φ : GL (Fin N) K → R} (hΦ : IsCc Φ) (f : R →ₗ[ℂ_[p]] R') (a) : (F.tA s 𝒱 χ Φ a).map f = F.tA s 𝒱 χ (f ∘ Φ) a := 
  Matrix.ext fun u v => Module.eval_apply_injective ℂ_[p] <| LinearMap.ext fun k =>
    (hχ.linearForm_algebraVector hΦ (k ∘ₗ f) a u v).trans (hχ.linearForm_algebraVector ⟨hΦ.1.comp f, hΦ.2.comp_left f.map_zero⟩ k a u v).symm

theorem isTest_t {J : Subgroup (GL (Fin N) K)} {ϰ : J →* ℂ_[p]ˣ} (h : IsCc (nebentypusIndicator J ϰ)) :
    F.IsTest J (fun g => (ϰ g : ℂ_[p]) • 𝒱.loc χ g) (F.t s 𝒱 χ (nebentypusIndicator J ϰ)) := by
  refine ⟨null_t, fun g k a => ?_⟩
  have inn (x : J) : nebentypusIndicator J ϰ x = ((ϰ x)⁻¹ : ℂ_[p]ˣ) := Subtype.val_injective.extend_apply ..
  have off {x} (hx : x ∉ J) : nebentypusIndicator J ϰ x = 0 := extend_apply' _ _ _ fun ⟨y, e⟩ => hx (e ▸ y.2)
  have e : (((ϰ g : ℂ_[p]) * ϰ k) • fun x => nebentypusIndicator J ϰ (g * x * k)) = nebentypusIndicator J ϰ := funext fun x => by
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ J
    · lift x to J using hx
      rw [← J.coe_mul, ← J.coe_mul, inn, inn, map_mul, map_mul]; push_cast; field_simp
    · rw [off hx, off (by rwa [J.mul_mem_cancel_right k.2, J.mul_mem_cancel_left g.2]), mul_zero]
  have := hχ.t_smul (isCc_translate h g k) ((ϰ g : ℂ_[p]) * ϰ k)
  rw [e] at this
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hχ.act_t h, smul_smul, this, Pi.smul_apply]


end PosOn
end Model
end ArtinSoluble.L.Loc
