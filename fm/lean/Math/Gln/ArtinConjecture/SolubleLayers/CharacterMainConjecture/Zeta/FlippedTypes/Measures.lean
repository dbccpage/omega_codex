import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Families.Hartogs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.PointsOnArcs
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Integral
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Proj
open Filter Topology Iwasawa
open PadicHodge (Qp)
open Mix (𝕌)
open scoped Iwasawa.Integral
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime]

section
variable {X : Type} [CommGroup X] [TopologicalSpace X]

def fn (χ : Rec.Char p X) : C(X, ℂ_[p]) :=
  ⟨χ.toC, (continuous_algebraMap (Qp p) ℂ_[p]).comp (Units.continuous_val.comp χ.continuous)⟩
@[simp] theorem fn_apply (χ : Rec.Char p X) (x) : fn χ x = χ.toC x := rfl
theorem fn_mul (χ η : Rec.Char p X) : fn (χ * η) = fn χ * fn η := by ext; simp
theorem char_toC_ne_zero (χ : Rec.Char p X) (x) : χ.toC x ≠ 0 := ((Group.isUnit x).map χ.toC).ne_zero
theorem fin_comp {Y : Type} [CommGroup Y] [TopologicalSpace Y] {χ : Rec.Char p X} (h : IsOfFinOrder χ) (f : Y →ₜ* X) :
    IsOfFinOrder (χ.comp f) := Mix.PointsOnArcs.fin_iff.2 ((Mix.PointsOnArcs.fin_iff.1 h).imp fun _ h => ⟨h.1, fun _ => h.2 _⟩)

theorem span_chars (F E Q : Type) [Field F] [CharZero F] [IsAlgClosed F] [Field E] [Algebra F E] [CommGroup Q] [Fintype Q] :
    Submodule.span E (.range fun (χ : Q →* Fˣ) q => algebraMap F E (χ q)) = ⊤ := by
  have := Fintype.ofFinite (Q →* Fˣ)
  refine LinearIndependent.span_eq_top_of_card_eq_finrank ((linearIndependent_monoidHom Q E).comp
    (fun χ : Q →* Fˣ => (algebraMap F E).toMonoidHom.comp ((Units.coeHom F).comp χ))
    fun a b e => MonoidHom.ext fun q => Units.ext ((algebraMap F E).injective (DFunLike.congr_fun e q))) ?_
  simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity Q F

theorem eventually_all [IsTopologicalGroup X] [CompactSpace X] {R : X → X → Prop} (o : IsOpen {x : X × X | R x.1 x.2})
    (r : ∀ x, R x x) : ∀ᶠ u in 𝓝 1, ∀ x, R x (x * u) := by
  simpa using isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : X)) (P := fun u x => R x (x * u))
    fun x _ => (o.preimage (f := fun z : X × X => (z.2, z.2 * z.1)) (by fun_prop)).mem_nhds (by simpa using r x)

theorem mem_of_chars [IsTopologicalGroup X] [CompactSpace X] (V : Submodule ℂ_[p] (X → ℂ_[p]))
    (hV : ∀ χ : Rec.Char p X, IsOfFinOrder χ → IsLocallyConstant χ.toC → ⇑χ.toC ∈ V) {φ} (h : IsLocallyConstant φ) : φ ∈ V := by
  let U : Subgroup X :=
    { carrier := {u | ∀ x, φ x = φ (x * u)}
      one_mem' := by simp
      mul_mem' := fun a b x => by rw [← mul_assoc, ← b, ← a]
      inv_mem' := fun {u} a x => by rw [a (x * u⁻¹), inv_mul_cancel_right] }
  have o := U.isOpen_of_mem_nhds (eventually_all (R := fun a b => φ a = φ b)
    ((h.comp_continuous continuous_fst).prodMk (h.comp_continuous continuous_snd) {x | x.1 = x.2}) fun _ => rfl)
  have := U.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (X ⧸ U)
  have := QuotientGroup.discreteTopology o
  have lc := (IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := U))
  have : ⊤ ≤ V.comap (LinearMap.funLeft ℂ_[p] ℂ_[p] (QuotientGroup.mk (s := U))) := by
    rw [← span_chars (Qp p), Submodule.span_le]
    rintro _ ⟨χ, rfl⟩
    exact hV ⟨χ.comp (QuotientGroup.mk' U), (lc.comp χ).continuous⟩ (Mix.PointsOnArcs.fin_iff.2 ⟨Fintype.card (X ⧸ U), Fintype.card_pos,
      fun g => show χ g ^ _ = 1 by rw [← map_pow, pow_card_eq_one, map_one]⟩) (lc.comp fun q => algebraMap (Qp p) ℂ_[p] (χ q))
  rw [show φ = fun x : X => φ (x : X ⧸ U).out from funext fun x => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U x
    exact e ▸ u.2 x]
  exact @this (fun q => φ q.out) trivial
end

variable {W 𝒞 : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  [CommGroup 𝒞] [TopologicalSpace 𝒞] [IsFiniteZpModule p 𝒞] {ε : ℝ}

theorem unif (φ : C(𝒞, ℂ_[p])) (e : 0 < ε) :
    ∀ᶠ U : OpenSubgroup 𝒞 in atBot, ∀ g h : 𝒞, (g : 𝒞 ⧸ U.toSubgroup) = h → ‖φ g - φ h‖ < ε := by
  obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup (eventually_all (R := fun a b => ‖φ a - φ b‖ < ε)
    (isOpen_lt (by fun_prop) continuous_const) (by simpa))
  filter_upwards [eventually_le_atBot V] with U le g h k
  simpa using hV (le (QuotientGroup.eq.1 k)) g

theorem mem_of_closed (V : Submodule ℂ_[p] C(𝒞, ℂ_[p])) (c : IsClosed (V : Set C(𝒞, ℂ_[p])))
    (h : ∀ χ : Rec.Char p 𝒞, IsOfFinOrder χ → fn χ ∈ V) (φ) : φ ∈ V := by
  refine c.closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨U, hU⟩ := (unif φ e).exists
  obtain ⟨ψ, m, k⟩ := mem_of_chars (V.map (ContinuousMap.coeFnLinearMap ℂ_[p])) (fun χ f _ => ⟨_, h χ f, rfl⟩)
    (((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk (N := U.toSubgroup))).comp fun q => φ q.out)
  exact ⟨ψ, m, (ContinuousMap.dist_lt_iff e).2 fun x => by
    rw [dist_eq_norm, show ψ x = _ from congrFun k x]; exact hU _ _ (by simp)⟩

theorem clm_eq_zero (l : C(𝒞, ℂ_[p]) →L[ℂ_[p]] 𝕌 p) (η : Rec.Char p 𝒞) (h : ∀ χ, IsOfFinOrder (χ / η) → l (fn χ) = 0) (χ) :
    l (fn χ) = 0 := by
  let k := l.comp (ContinuousLinearMap.mul ℂ_[p] C(𝒞, ℂ_[p]) (fn η))
  have e : ∀ χ, k (fn χ) = l (fn (η * χ)) := fun χ => by rw [fn_mul]; rfl
  rw [← mul_inv_cancel_left η χ, ← e]
  exact mem_of_closed _ k.isClosed_ker (fun θ f => (e θ).trans (h _ (by rwa [mul_div_cancel_left]))) _

variable (p W) in
abbrev inW : Subring (𝕌 p) := (algebraMap W (𝕌 p)).range

theorem isClosed_coefficientRing_image : IsClosed (inW p W : Set (𝕌 p)) := isClosed_of_closure_subset fun y hy => by
  have := Mix.Coef.dvr (p := p) (W := W)
  have p0 : 0 < ‖(p : 𝕌 p)‖ := norm_pos_iff.2 (NeZero.ne _)
  have p1 : ‖(p : 𝕌 p)‖ < 1 := by rw [← map_natCast (algebraMap ℂ_[p] (𝕌 p)), norm_algebraMap']; exact Rec.IwasawaFamilies.norm_p
  have le : ∀ {a b : W}, a ∣ b → ‖algebraMap W (𝕌 p) b‖ ≤ ‖algebraMap W (𝕌 p) a‖ := by
    rintro a _ ⟨c, rfl⟩
    rw [map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (Mix.Coef.le c)
  choose x hx using fun n : ℕ => (Metric.mem_closure_range_iff (e := algebraMap W (𝕌 p))).1 hy _ (pow_pos p0 n)
  have sm : ∀ n (a b : W), a ≡ b [SMOD (Ideal.span {(p : W)} ^ n • ⊤ : Submodule W W)] ↔ (p : W) ^ n ∣ a - b := fun n a b => by
    simp [SModEq.sub_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  obtain ⟨w, hw⟩ := (PComplete.out (p := p) (A := W)).prec' x fun {m n} h => (sm ..).2 <|
    (ValuationRing.dvd_total _ _).resolve_right fun d => (le d).not_gt (by
      rw [map_sub, map_pow, map_natCast, ← dist_eq_norm, norm_pow]
      exact (IsUltrametricDist.dist_triangle_max _ y _).trans_lt
        (max_lt (dist_comm y _ ▸ hx m) ((hx n).trans_le (pow_le_pow_of_le_one p0.le p1.le h))))
  refine ⟨w, (dist_le_zero.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one p0.le p1) fun n => ?_)).symm⟩
  exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le (hx n).le (by simpa [dist_eq_norm] using le ((sm ..).1 (hw n))))

theorem norm_smul_le (c : ℂ_[p]) (a : W) : ‖c • algebraMap W (𝕌 p) a‖ ≤ ‖c‖ := by
  rw [norm_smul]; exact mul_le_of_le_one_right (norm_nonneg _) (Mix.Coef.le a)

theorem exists_int (θ : Iwasawa W 𝒞) : ∃ l : C(𝒞, ℂ_[p]) →L[ℂ_[p]] 𝕌 p, ∀ φ : C(𝒞, ℂ_[p]), ‖l φ‖ ≤ ‖φ‖ ∧
    Tendsto (fun U => ∑ d, φ d.out • algebraMap W (𝕌 p) ((proj U θ).coeff d)) atBot (𝓝 (l φ)) := by
  classical
  let R (φ : C(𝒞, ℂ_[p])) (U : OpenSubgroup 𝒞) (y : Level W U) : 𝕌 p := ∑ d, φ d.out • algebraMap W (𝕌 p) (y.coeff d)
  have Rs : ∀ φ U d a, R φ U (.single d a) = φ d.out • algebraMap W (𝕌 p) a := fun φ U d a =>
    (Fintype.sum_eq_single d fun x n => by simp [n]).trans (by simp)
  have Ra : ∀ φ U x y, R φ U (x + y) = R φ U x + R φ U y := by simp [R, Finset.sum_add_distrib]
  have : ∀ φ, ∃ x, Tendsto (fun U => R φ U (proj U θ)) atBot (𝓝 x) := fun φ => by
    refine cauchySeq_tendsto_of_complete (β := (OpenSubgroup 𝒞)ᵒᵈ) (Metric.cauchySeq_iff'.2 fun ε e => ?_)
    obtain ⟨V, hV⟩ := (unif φ e).exists
    refine ⟨V, fun (U : OpenSubgroup 𝒞) (le : U ≤ V) => ?_⟩
    rw [← transition_proj le, dist_eq_norm]
    induction proj U θ using Level.induction with
    | single g a =>
      rw [transition_single, Rs, Rs, ← sub_smul]
      exact (norm_smul_le _ _).trans_lt (hV _ _ (by
        rw [QuotientGroup.out_eq']; exact QuotientGroup.eq.2 (le (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))))
    | add x y a b => rw [map_add, Ra, Ra, add_sub_add_comm]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
  choose l hl using this
  have n : ∀ φ, ‖l φ‖ ≤ ‖φ‖ := fun φ => le_of_tendsto' (hl φ).norm fun U =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d _ => (norm_smul_le _ _).trans (φ.norm_coe_le_norm _)
  refine ⟨LinearMap.mkContinuous ⟨⟨l, fun a b => tendsto_nhds_unique (hl _) (((hl a).add (hl b)).congr fun U => ?_)⟩,
    fun c a => tendsto_nhds_unique (hl _) (((hl a).const_smul c).congr fun U => ?_)⟩ 1 fun φ => (n φ).trans (one_mul _).ge,
    fun φ => ⟨n φ, hl φ⟩⟩
  · simp [R, add_smul, Finset.sum_add_distrib]
  · simp [R, mul_smul, Finset.smul_sum]

def int (θ : Iwasawa W 𝒞) : C(𝒞, ℂ_[p]) →L[ℂ_[p]] 𝕌 p := (exists_int θ).choose
theorem norm_int (θ : Iwasawa W 𝒞) (φ : C(𝒞, ℂ_[p])) : ‖int θ φ‖ ≤ ‖φ‖ := ((exists_int θ).choose_spec φ).1
theorem tendsto_int (θ : Iwasawa W 𝒞) (φ : C(𝒞, ℂ_[p])) :
    Tendsto (fun U => ∑ d, φ d.out • algebraMap W (𝕌 p) ((proj U θ).coeff d)) atBot (𝓝 (int θ φ)) := ((exists_int θ).choose_spec φ).2

theorem int_mem (θ : Iwasawa W 𝒞) {φ : C(𝒞, ℂ_[p])} (h : ∀ x, algebraMap ℂ_[p] _ (φ x) ∈ inW p W) : int θ φ ∈ inW p W :=
  isClosed_coefficientRing_image.mem_of_tendsto (tendsto_int θ φ) (.of_forall fun U => (inW p W).sum_mem fun d _ => by
    rw [Algebra.smul_def]; exact mul_mem (h _) ⟨_, rfl⟩)

theorem exists_meas (l : C(𝒞, ℂ_[p]) →L[ℂ_[p]] 𝕌 p)
    (h : ∀ φ : C(𝒞, ℂ_[p]), (∀ x, algebraMap ℂ_[p] _ (φ x) ∈ inW p W) → l φ ∈ inW p W) : ∃ θ : Iwasawa W 𝒞, int θ = l := by
  let c (φ : LocallyConstant 𝒞 ℤ) : C(𝒞, ℂ_[p]) := (φ.map Int.cast).toContinuousMap
  have hc : ∀ φ x, c φ x = φ x := fun _ _ => rfl
  choose w hw using fun φ => RingHom.mem_range.1 (h (c φ) fun x => by rw [hc, map_intCast]; exact intCast_mem _ _)
  obtain ⟨θ, e⟩ := (integral_bijective (B := W) (G := 𝒞)).2 (.mk' w fun a b => FaithfulSMul.algebraMap_injective W (𝕌 p) (by
    rw [map_add, hw, hw, hw, ← map_add]; congr 1; ext; simp [hc]))
  refine ⟨θ, ContinuousLinearMap.ext fun φ => tendsto_nhds_unique (tendsto_int θ φ) ?_⟩
  simp only [← integral_ind, e, AddMonoidHom.mk'_apply, hw, ← l.map_smul, ← map_sum]
  refine (l.continuous.tendsto φ).comp (Metric.tendsto_nhds.2 fun ε e => (unif φ e).mono fun U hU => (ContinuousMap.dist_lt_iff e).2 fun x => ?_)
  simpa [hc, Integral.ind, dist_eq_norm] using hU _ x (QuotientGroup.out_eq' _)

theorem near_one (χ : Rec.Char p 𝒞) (g) : ‖(χ g).1 - 1‖ < 1 := by
  rw [← norm_algebraMap' ℂ_[p], map_sub, map_one]; exact χ.norm_sub_one g

theorem ev_eq {χ : Rec.Char p 𝒞} {f : Iwasawa W 𝒞 →ₐ[W] 𝕌 p} (h : ∀ g, f (of W g) = algebraMap ℂ_[p] _ (χ.toC g)) (θ) :
    f θ = int θ (fn χ) := by
  classical
  obtain ⟨f', -, le, u⟩ := Mix.PointsOnArcs.exists_pt W χ (near_one χ)
  obtain rfl := u f h
  refine tendsto_nhds_unique (Metric.tendsto_nhds.2 fun ε e => (unif (fn χ) e).mono fun U hU => ?_) (tendsto_int θ _)
  have key : ∀ x ∈ augIdeal W (U : Set 𝒞), ‖f x‖ < ε := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨g, m, rfl⟩ := m
      rw [map_sub, ← map_one (of W), h, h, ← map_sub, norm_algebraMap']
      exact hU _ _ ((QuotientGroup.eq_one_iff g).2 m)
    | zero => simpa
    | add x y _ _ a b => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
    | smul c x _ a => rw [smul_eq_mul, map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (le c)).trans_lt a
  simpa [dist_eq_norm, h, Algebra.smul_def] using
    key (∑ d, of W d.out * algebraMap W _ ((proj U θ).coeff d) - θ) (by
      rw [← ker_proj, RingHom.mem_ker]; ext d; simp [Finsupp.single_apply])

variable (W) in
def ev (χ : Rec.Char p 𝒞) : Iwasawa W 𝒞 →ₐ[W] 𝕌 p := (Mix.PointsOnArcs.exists_pt W χ (near_one χ)).choose
theorem ev_of (χ : Rec.Char p 𝒞) (g) : ev W χ (of W g) = algebraMap ℂ_[p] _ (χ.toC g) :=
  (Mix.PointsOnArcs.exists_pt W χ (near_one χ)).choose_spec.1 g

variable (p W 𝒞) in
def iwasawaWittFunctionRing : Subring (Rec.Char p 𝒞 → 𝕌 p) := (Pi.ringHom fun χ : Rec.Char p 𝒞 => (ev W χ).toRingHom).range

theorem exists_limit {σ : Type} {F : Filter σ} [F.NeBot] (θ : σ → Iwasawa W 𝒞)
    (h : ∀ χ : Rec.Char p 𝒞, ∃ y, Tendsto (fun s => int (θ s) (fn χ)) F (𝓝 y)) :
    ∃ Θ : Iwasawa W 𝒞, ∀ φ : C(𝒞, ℂ_[p]), Tendsto (fun s => int (θ s) φ) F (𝓝 (int Θ φ)) := by
  let V : Submodule ℂ_[p] C(𝒞, ℂ_[p]) :=
    { carrier := {φ | ∃ y, Tendsto (fun s => int (θ s) φ) F (𝓝 y)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, by simpa using a.add b⟩
      smul_mem' := fun c _ ⟨_, a⟩ => ⟨_, by simpa using a.const_smul c⟩ }
  have : ∀ φ : C(𝒞, ℂ_[p]), ∃ y, Tendsto (fun s => int (θ s) φ) F (𝓝 y) := by
    refine mem_of_closed V (isClosed_of_closure_subset fun φ m => cauchy_map_iff_exists_tendsto.1
      (Metric.cauchy_iff.2 ⟨inferInstance, fun ε e => ?_⟩)) fun χ _ => h χ
    obtain ⟨ψ, ⟨y, t⟩, d⟩ := Metric.mem_closure_iff.1 m ε e
    refine ⟨Metric.ball y ε, (Metric.tendsto_nhds.1 t ε e).mono fun s k => ?_, fun a ha b hb =>
      (IsUltrametricDist.dist_triangle_max _ y _).trans_lt (max_lt ha (Metric.mem_ball'.1 hb))⟩
    refine (IsUltrametricDist.dist_triangle_max _ _ _).trans_lt (max_lt ?_ k)
    rw [dist_eq_norm] at d ⊢
    exact (map_sub (int (θ s)) φ ψ ▸ norm_int (θ s) _).trans_lt d
  choose l hl using this
  obtain ⟨Θ, e⟩ := exists_meas (W := W) ((linearMapOfTendsto l (fun s => (int (θ s)).toLinearMap) (tendsto_pi_nhds.2 hl)).mkContinuous 1
    fun φ => le_of_tendsto' (hl φ).norm fun s => (norm_int _ _).trans (one_mul _).ge)
    fun φ m => isClosed_coefficientRing_image.mem_of_tendsto (hl φ) (.of_forall fun s => int_mem _ m)
  exact ⟨Θ, e ▸ hl⟩

theorem isClosed_iwasawaFunctions : IsClosed (iwasawaWittFunctionRing p W 𝒞 : Set (Rec.Char p 𝒞 → 𝕌 p)) := isClosed_of_closure_subset fun y hy => by
  let E (θ : Iwasawa W 𝒞) (χ : Rec.Char p 𝒞) := ev W χ θ
  have : (comap E (𝓝 y)).NeBot := comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 hy)
  have t := fun χ => (tendsto_pi_nhds.1 (tendsto_comap (f := E) (x := 𝓝 y)) χ).congr (ev_eq (ev_of χ))
  obtain ⟨Θ, e⟩ := exists_limit (F := comap E (𝓝 y)) (fun θ => θ) fun χ => ⟨_, t χ⟩
  exact ⟨Θ, funext fun χ => (ev_eq (ev_of χ) Θ).trans (tendsto_nhds_unique (e _) (t χ))⟩

theorem comp_mem_iwasawaFunctions {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢] {R : Subring ℂ_[p]} [Rec.IsRingOfIntegersOfClosed R]
    (hW : ∀ c ∈ R, algebraMap ℂ_[p] _ c ∈ inW p W) (inc : 𝒢 →ₜ* 𝒞) {ω : Rec.Char p 𝒢} (hω : ∀ g, ω.toC g ∈ R) {f}
    (h : f ∈ Rec.iwasawaFunctionRing₂ 𝒢 R) : (fun χ : Rec.Char p 𝒞 => algebraMap ℂ_[p] (𝕌 p) (f (ω * χ.comp inc))) ∈ iwasawaWittFunctionRing p W 𝒞 := by
  let F : (Rec.Char p 𝒢 → ℂ_[p]) →+* Rec.Char p 𝒞 → 𝕌 p :=
    Pi.ringHom fun χ => (algebraMap ℂ_[p] (𝕌 p)).comp (Pi.evalRingHom _ (ω * χ.comp inc))
  have c : ∀ c ∈ R, F (fun _ => c) ∈ iwasawaWittFunctionRing p W 𝒞 := fun c m => (hW c m).elim fun b e =>
    ⟨algebraMap W _ b, funext fun χ => ((ev W χ).commutes b).trans e⟩
  refine Rec.IwasawaFamilies.iwasawa_le_of_isClosed (S := (iwasawaWittFunctionRing p W 𝒞).comap F)
    (isClosed_iwasawaFunctions.preimage (continuous_pi fun χ => (continuous_algebraMap ℂ_[p] (𝕌 p)).comp (continuous_apply _))) c (fun g => ?_) h
  obtain ⟨b, e⟩ := hW _ (hω g)
  refine ⟨algebraMap W _ b * of W (inc g), funext fun χ => ?_⟩
  change ev W χ _ = algebraMap ℂ_[p] (𝕌 p) (Rec.Char.toC (ω * χ.comp inc) g)
  rw [map_mul, AlgHom.commutes, e, ev_of, Rec.IwasawaFamilies.toC_mul, map_mul]; rfl

end ArtinSoluble.C.Zeta.Flip.Proj
