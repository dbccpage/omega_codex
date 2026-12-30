import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Line
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.BoundedFunctions
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Edge
open Chars Laurent
variable {p : ℕ} [hp : Fact p.Prime] {G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C] {r M : ℝ} {c : ℕ}
  {E : Edge p G} {χ δ : Chars G C} {f g : Chars G C → C} {X : Set (Chars G C)} {a : ℤ → C}

variable (E) in
def lcoeff (f : Chars G C → C) (m : ℤ) (δ : Chars G C) : C :=
  Classical.epsilon (fun a : ℤ → C => ∀ᶠ χ in E.along δ, HasSum (fun m => a m * E.t χ ^ m) (f χ)) m

theorem lcoeff_congr (h : ∀ g, E.ℓ g = 1 → χ g = δ g) (f m) : E.lcoeff f m χ = E.lcoeff f m δ := by
  rw [lcoeff, lcoeff, show E.along χ = E.along δ by simp +contextual [along, h]]

variable (E) in
theorem seesOnly_lcoeff (f : Chars G C → C) (m : ℤ) : SeesOnly {g | E.ℓ g = 1} (E.lcoeff f m) :=
  seesOnly_iff.2 fun _ _ h => lcoeff_congr h f m

variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C]

variable (E) in
theorem top_along (δ : Chars G C) : E.top.along δ = E.along δ := along_congr (E := E) (E' := E.top) (fun _ => Iff.rfl) le_top δ

variable [CompleteSpace C] [IsAlgClosed C]

section Top
variable (hD : E.D = ⊤)
include hD

theorem eventually_along_t {P : C → Chars G C → Prop} :
    (∀ᶠ χ in E.along δ, P (E.t χ) χ) ↔ ∀ᶠ x in normFromBelowFilter C 1, P x (E.centre δ * E.line x) := by
  rw [← along_centre, eventually_along hD]
  exact eventually_congr ((eventually_rim_lt_norm C one_pos).mono fun x h => by rw [t_centre_mul, E.t_line h.2])

theorem cauchy_along (h : ∀ᶠ χ in E.along δ, HasSum (fun m => a m * E.t χ ^ m) (f χ)) (k : ∀ᶠ χ in E.along δ, ‖f χ‖ ≤ M)
    (m : ℤ) : ‖a m‖ ≤ M :=
  have := rim_neBot_of_pos p C one_pos
  cauchy_norm_coeff_le_of_eventually_rim ((eventually_along_t hD (P := fun x χ => HasSum (fun m => a m * x ^ m) (f χ) ∧ ‖f χ‖ ≤ M)).1 (h.and k)) m

theorem lcoeff_eq (h : ∀ᶠ χ in E.along δ, HasSum (fun m => a m * E.t χ ^ m) (f χ)) (m : ℤ) : E.lcoeff f m δ = a m := by
  have k : ∀ᶠ χ in E.along δ, HasSum (fun m => E.lcoeff f m δ * E.t χ ^ m) (f χ) :=
    Classical.epsilon_spec (p := fun a : ℤ → C => ∀ᶠ χ in E.along δ, HasSum (fun m => a m * E.t χ ^ m) (f χ)) ⟨a, h⟩
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (cauchy_along hD (f := 0) (a := fun m => E.lcoeff f m δ - a m)
    ((k.and h).mono fun χ h => by simpa [sub_mul] using h.1.sub h.2) (by simp) m))

theorem lcoeff_eq' (h : ∀ᶠ x in normFromBelowFilter C 1, HasSum (fun m => a m * x ^ m) (f (E.centre δ * E.line x))) (m : ℤ) :
    E.lcoeff f m δ = a m := lcoeff_eq hD ((eventually_along_t hD (P := fun x χ => HasSum (fun m => a m * x ^ m) (f χ))).2 h) m

theorem HolAt.hasSum [NeZero c] (hf : E.HolAt c f) (h : χ ∈ E.nearSet C c) : HasSum (fun m => E.lcoeff f m χ * E.t χ ^ m) (f χ) := by
  obtain ⟨a, ha⟩ := (hf.ann hD h).exists_series (E.t_ne_zero h) (E.norm_t_lt χ)
  simpa only [centre_mul_line, lcoeff_eq' hD (f := f) ((eventually_rim_lt_norm C (E.norm_t_lt χ)).mono fun x h => ha x h.1.le h.2)]
    using ha _ le_rfl (E.norm_t_lt χ)

theorem HolAt.hasSum_line [NeZero c] (hf : E.HolAt c f) {x : C} (h1 : ‖x‖ < 1) (h : E.centre δ * E.line x ∈ E.nearSet C c) :
    HasSum (fun m => E.lcoeff f m δ * x ^ m) (f (E.centre δ * E.line x)) := (hf.hasSum hD h).congr_fun fun m => by
  rw [t_centre_mul, E.t_line h1, lcoeff_congr (χ := _ * _) (δ := δ) fun g e => by simp [E.centre_ker δ e, E.line_ker h1 e]]

theorem HolNear.hasSum (hf : E.HolNear f) : ∀ᶠ χ in E.near C, HasSum (fun m => E.lcoeff f m χ * E.t χ ^ m) (f χ) :=
  hf.elim fun _ h => (E.eventually_nearSet C _).mono fun _ => h.hasSum hD

theorem HolNear.hasSum_along (hf : E.HolNear f) (δ : Chars G C) :
    ∀ᶠ χ in E.along δ, HasSum (fun m => E.lcoeff f m δ * E.t χ ^ m) (f χ) :=
  eventually_inf_principal.2 ((hf.hasSum hD).mono fun χ h k => by simpa only [lcoeff_congr k] using h)

theorem HolNear.norm_lcoeff_le (hf : E.HolNear f) (h : ∀ᶠ χ in E.along δ, ‖f χ‖ ≤ M) (m : ℤ) : ‖E.lcoeff f m δ‖ ≤ M :=
  cauchy_along hD (hf.hasSum_along hD δ) h m

theorem HolNear.along_eq_zero_iff (hf : E.HolNear f) : (∀ᶠ χ in E.along δ, f χ = 0) ↔ ∀ m, E.lcoeff f m δ = 0 :=
  ⟨fun h m => norm_le_zero_iff.1 (hf.norm_lcoeff_le hD (by simpa using h) m),
    fun h => (hf.hasSum_along hD δ).mono fun χ k => by simpa [h] using k.tsum_eq.symm⟩

variable (C) in
theorem exists_circle (h1 : r < 1) (c : ℕ) : ∃ x : C, r < ‖x‖ ∧ ‖x‖ < 1 ∧ ∀ δ ∈ ball C .univ r, ∀ y : C, ‖y‖ = ‖x‖ →
    E.centre δ * E.line y ∈ ball C .univ ‖x‖ ∩ E.nearSet C c := by
  have := rim_neBot_of_pos p C one_pos
  obtain ⟨x, ⟨x0, x1⟩, h⟩ := ((eventually_rim_lt_norm C h1).and
    (eventually_rim_forall_norm_le ((E.tendsto_line C).eventually (E.eventually_mul_ball (E.eventually_nearSet C c) h1)))).exists
  refine ⟨x, x0, x1, fun δ hδ y hy => ?_⟩
  have k : E.centre δ ∈ ball C .univ r := div_mem_ball h1 hδ (line_mem_ball hD h1 (hδ _ trivial))
  exact ⟨mul_mem_ball x1 (ball_mono x0.le k) (line_mem_ball hD x1 hy.le),
    mul_comm (E.line y) _ ▸ h y hy.ge (hy ▸ x1) _ (ball_anti (Set.subset_univ _) k)⟩

theorem HolNear.hol_lcoeff (hf : E.HolNear f) (m : ℤ) : Hol (E.lcoeff f m) := hol_iff.2 fun r h0 h1 => by
  obtain ⟨c, hf⟩ := hf
  obtain ⟨x, x0, x1, hx⟩ := exists_circle C hD h1 (c + 1)
  replace x0 := h0.trans x0
  refine UnifLim.approx (.of_approx (‖x‖ ^ m)⁻¹ fun ε hε => ?_)
  obtain ⟨g, hg, h⟩ := hf.unif (affinoid_ball x1) ε hε
  suffices ∃ b : ℤ → Chars G C → C, Hol (b m) ∧ ∀ δ (y : C), ‖y‖ = ‖x‖ → HasSum (fun m => b m δ * y ^ m) (g (E.centre δ * E.line y)) by
    obtain ⟨b, b1, b2⟩ := this
    refine ⟨b m, (b1 _ (affinoid_ball h1)).unif, fun δ hδ => (le_inv_mul_iff₀' (zpow_pos x0 m)).2 ?_⟩
    simpa using (round (· = ‖x‖)).rot.cauchy_sub (fun y hy => hf.hasSum_line hD (lt_of_eq_of_lt hy x1) (hx δ hδ y hy).2) (b2 δ)
      (fun y hy => h _ (hx δ hδ y hy)) m (x := x) rfl
  clear h
  induction hg with
  | add _ _ a b =>
    obtain ⟨⟨a, a1, a2⟩, b, b1, b2⟩ := And.intro a b
    exact ⟨a + b, a1.add b1, fun δ y hy => by simpa [add_mul] using (a2 δ y hy).add (b2 δ y hy)⟩
  | single h v =>
    obtain ⟨g, k, rfl⟩ := h
    obtain ⟨a, ha⟩ := (round fun s => ‖x‖ ≤ s ∧ s ≤ ‖x‖).exists_laurent (fun h => x0.not_ge (h.1.trans_eq norm_zero))
      ((unif_zpow (-k)).mul (bdd_laurentMonomials x0 fun _ h => h) (ann_line hD x0 (Hol.apply (C := C) g) _ x1))
    refine ⟨fun m δ => E.centre δ g * (v * a m), by exact (hol_centre (C := C) hD g).mul (.const (v * a m)), fun δ y hy => ?_⟩
    simpa [E.t_line (hy.trans_lt x1), mul_assoc, mul_comm, mul_left_comm] using (ha y ⟨hy.ge, hy.le⟩).mul_left (E.centre δ g * v)

theorem HolNear.extends_iff (hf : E.HolNear f) :
    (∃ F : Chars G C → C, Hol F ∧ ∀ᶠ χ in E.near C, F χ = f χ) ↔ ∀ m < 0, ∀ δ, E.lcoeff f m δ = 0 := by
  refine ⟨fun ⟨F, hF, h⟩ m hm δ => ?_, fun h => ⟨_, Hol.tsum (F := fun m χ => E.lcoeff f m χ * E.t χ ^ m) (fun m => ?_) fun U hU ε hε => ?_,
    (hf.hasSum hD).mono fun χ h => h.tsum_eq⟩⟩
  · obtain ⟨a, a0, ha⟩ := exists_taylor hD (hF.translate (E.centre δ))
    refine (lcoeff_eq' hD ?_ m).trans (a0 m hm)
    filter_upwards [eventually_rim_lt_norm C one_pos, (eventually_along hD).1 (h.filter_mono (E.along_le (E.centre δ)))] with x h k
    exact k ▸ ha x h.2
  · obtain k | k := lt_or_ge m 0
    · simpa [h m k] using Hol.const (G := G) (C := C) (0 : C)
    lift m to ℕ using k
    simpa only [zpow_natCast, t] using (hf.hol_lcoeff hD m).mul (((Hol.apply (C := C) E.γ).sub (.const 1)).pow m)
  obtain ⟨c, hf⟩ := hf
  obtain ⟨r, h0, h1, hU⟩ := hU.subset_ball
  obtain ⟨x, rx, x1, hx⟩ := exists_circle C hD h1 (c + 1)
  have x0 := h0.trans rx
  obtain ⟨B, hB⟩ := (hf.unif (affinoid_ball x1)).bdd (E.laurent_bdd (affinoid_ball x1))
  rw [Int.cofinite_eq, eventually_sup, ← Nat.map_cast_int_atTop, eventually_map]
  refine ⟨(eventually_lt_atBot 0).mono fun m k => by simp [h m k, hε.le], ?_⟩
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one x0).2 rx)).const_mul B).eventually_le_const
    (u := ε) (by simpa)] with m hm δ hδ
  have := Laurent.cauchy (fun y hy => ⟨hf.hasSum_line hD (hy.trans_lt x1) (hx δ (hU hδ) y hy).2, hB _ (hx δ (hU hδ) y hy)⟩) m
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right this (by positivity)).trans hm)
  rw [zpow_natCast, zpow_natCast, mul_assoc, ← mul_pow, mul_div_cancel₀ _ x0.ne', norm_mul, norm_pow]
  gcongr
  exact hU hδ _ trivial

end Top

theorem HolNear.along_aux (hf : E.HolNear f) : ∀ᶠ χ in E.near C, ((∀ᶠ ψ in E.along χ, f ψ = 0) → f χ = 0) ∧
    ((∀ η ∈ ball C .univ (p : ℝ)⁻¹, f (χ * η) = 0) → ∀ᶠ ψ in E.along χ, f ψ = 0) := by
  have := rim_neBot_of_pos p C one_pos
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  filter_upwards [hf.ann, (E.tendsto_t_near_rim C).eventually (eventually_rim_lt_norm C (Pow.inv_p_lt p))] with χ h ⟨tp, t1⟩
  have t0 := (Pow.inv_p_pos p).trans tp
  obtain ⟨a, ha⟩ := h.exists_series (norm_pos_iff.1 t0) t1
  obtain ⟨x, x1, hx⟩ : ∃ x : C, ‖x‖ < 1 ∧ E.centre χ * E.top.line x = χ :=
    ⟨_, E.top.norm_t_lt (E.line (E.t χ)), by rw [line_t E.top_D (E.line_spec t1).2, centre_mul_line]⟩
  have x0 : ‖E.t χ‖ ≤ ‖x‖ := by rw [← hx, t_centre_mul]; exact line_mem_ball E.top_D x1 le_rfl _ trivial
  have hr := (eventually_rim_lt_norm C t1).mono fun y h => ha y h.1.le h.2
  rw [← along_centre, ← top_along, eventually_along E.top_D]
  constructor <;> intro k
  · have e (m) := norm_le_zero_iff.1 (cauchy_norm_coeff_le_of_eventually_rim (hr.and (k.mono fun _ => norm_le_zero_iff.2)) m)
    simpa [hx, e] using (ha x x0 x1).tsum_eq.symm
  suffices a = 0 from hr.mono fun y h => by simpa [this] using h.tsum_eq.symm
  refine strassmann_circle (t0.trans_le x0) (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + p * n)
    (fun _ _ => by simp [hp.out.ne_zero]) fun n => ?_)
  have d : ‖x + p * n - x‖ ≤ (p : ℝ)⁻¹ := by simpa using norm_mul_le_of_le (Pow.norm_p p C).le (IsUltrametricDist.norm_natCast_le_one C n)
  generalize x + p * n = y at d
  have e := eq_of_lt (d.trans_lt (tp.trans_le x0))
  have y1 := e.trans_lt x1
  have z := k ((E.top.line x)⁻¹ * E.top.line y) (mem_ball_top E.top_D (Pow.inv_p_lt p)
    (by rwa [← E.top.norm_t_mul_sub (E.top.line x), mul_inv_cancel_left, t_line _ x1, t_line _ y1])
    fun g h => by simp [E.top.line_ker x1 h, E.top.line_ker y1 h])
  rw [← hx, mul_assoc, mul_inv_cancel_left] at z
  exact ⟨e, z ▸ ha y (e ▸ x0) y1⟩

theorem HolNear.eq_zero_of_along (hf : E.HolNear f) (h : ∀ δ, ∀ᶠ χ in E.along δ, f χ = 0) : ∀ᶠ χ in E.near C, f χ = 0 :=
  hf.along_aux.mono fun χ k => k.1 (h χ)

omit [CompleteSpace C] [IsAlgClosed C] in
theorem HolNear.toTop (hf : E.HolNear f) : E.top.HolNear f := hf.comp E.isHom_top

theorem HolNear.along_iff (hf : E.HolNear f) : (∀ᶠ χ in E.along δ, f χ = 0) ↔ ∀ m, E.top.lcoeff f m δ = 0 := by
  rw [← top_along, hf.toTop.along_eq_zero_iff E.top_D]

theorem OverFun.eq_zero_of_along (hf : E.OverFun f) (hX : BDense X) (h : ∀ δ ∈ X, ∀ᶠ χ in E.along δ, f χ = 0) :
    ∀ᶠ χ in E.near C, f χ = 0 :=
  hf.1.eq_zero_of_along fun δ => hf.1.along_iff.2 fun m => hX _ (hf.1.toTop.hol_lcoeff E.top_D m)
    (hf.2.imp fun _ k δ => hf.1.toTop.norm_lcoeff_le E.top_D (k.filter_mono ((E.top_along δ).trans_le (E.along_le δ))) m)
    (fun δ k => hf.1.along_iff.1 (h δ k) m) δ

section Torus
variable [IsMulTorsionFree G]

theorem HolNear.eq_zero (hf : E.HolNear f) (h : ∃ᶠ χ in E.near C, GermDense {η | f (χ * η) = 0}) : ∀ᶠ χ in E.near C, f χ = 0 := by
  have h0 := Pow.inv_p_pos p
  have h1 := Pow.inv_p_lt p
  obtain ⟨χ, h, a, b⟩ := (h.and_eventually ((hf.approx (affinoid_ball h1)).and (E.eventually_mul_ball hf.along_aux h1))).exists
  have z := a.eq_zero h0 h (one_mem_ball h0.le) fun η h _ => by rwa [one_mul]
  exact hf.eq_zero_of_along fun δ => hf.along_iff.2 fun m => (hf.toTop.hol_lcoeff E.top_D m).eq_zero (.ball h0) χ
    (fun η k => hf.along_iff.1 ((b η (ball_anti (Set.subset_univ _) k)).2 fun ν l => by
      rw [mul_assoc]; exact z _ (mul_mem_ball h1 k l)) m) δ

theorem HolNear.eq_zero_of_far (hf : E.HolNear f) (hX : GermDense X) (z : Roots p C) (χ₀ : Chars G C)
    (h : E.Far fun n δ => δ ∈ X → f (E.θ z n * (χ₀ * δ)) = 0) : ∀ᶠ χ in E.near C, f χ = 0 :=
  hf.eq_zero ((E.tendsto_θ_mul z χ₀).frequently (Nat.frequently_even.mp ((h _ one_half_lt_one).mono fun n h e =>
    (hX.inter_ball one_half_pos).mono fun η k => by simpa [mul_assoc] using h e η (ball_anti (Set.subset_univ _) k.2) k.1)))

theorem HolNear.eq_zero_of_mul (hf : E.HolNear f) (hg : E.HolNear g) (ne : ∃ᶠ χ in E.near C, g χ ≠ 0)
    (h : ∀ᶠ χ in E.near C, g χ ≠ 0 → f χ = 0) : ∀ᶠ χ in E.near C, f χ = 0 := hf.eq_zero <| ne.mp <| by
  filter_upwards [hg.approx (affinoid_ball one_half_lt_one), E.eventually_mul_ball h one_half_lt_one] with χ a b ne
  exact ((GermDense.of_mem ((a.tendsto_tiny one_half_pos).eventually_ne (b₂ := 0) (by simpa))).inter_ball one_half_pos).mono
    fun η k => b η (ball_anti (Set.subset_univ _) k.2) k.1

theorem HolNear.mul_eq_zero (hf : E.HolNear f) (hg : E.HolNear g) (h : ∀ᶠ χ in E.near C, f χ * g χ = 0) :
    (∀ᶠ χ in E.near C, f χ = 0) ∨ ∀ᶠ χ in E.near C, g χ = 0 :=
  or_iff_not_imp_right.2 fun k => hf.eq_zero_of_mul hg (not_eventually.1 k) (h.mono fun _ h => (_root_.mul_eq_zero.1 h).resolve_right)

end Torus

theorem max_along (hf : Hol f) (h : ∀ᶠ χ in E.along δ, ‖f χ‖ ≤ M) : ‖f δ‖ ≤ M ∧ ∀ x : C, ‖x‖ < 1 → ‖f (δ * E.top.line x) - f δ‖ ≤ M * ‖x‖ := by
  have := rim_neBot_of_pos p C one_pos
  rw [← top_along, eventually_along E.top_D] at h
  obtain ⟨a, a0, ha⟩ := exists_taylor E.top_D (hf.translate δ)
  have b := cauchy_norm_coeff_le_of_eventually_rim (((eventually_rim_lt_norm C one_pos).mono fun x h => ha x h.2).and h)
  have l : E.top.line (0 : C) = 1 := by simpa [t] using line_t (χ := (1 : Chars G C)) E.top_D fun _ _ => rfl
  have e : f δ = a 0 := by simpa [l] using (ha 0 (by simp)).unique (hasSum_single 0 fun m h => by simp [zero_zpow m h])
  refine ⟨e ▸ b 0, fun x h1 => ?_⟩
  have h0 := mul_nonneg ((norm_nonneg _).trans (b 0)) (norm_nonneg x)
  simpa [e] using sum_le (hasSum_ite_sub_hasSum (ha x h1) 0) h0 fun m => by
    obtain k | rfl | k := lt_trichotomy m 0
    · simpa [a0 m k] using h0
    · simpa using h0
    lift m to ℕ using k.le
    rw [if_neg k.ne']
    exact norm_mul_le_of_le (b m) (by simpa using pow_le_of_le_one (n := m) (norm_nonneg x) h1.le (by omega))

theorem _root_.ArtinSoluble.L.Chars.Hol.norm_le_of_along (hf : Hol f) (h : ∀ᶠ χ in E.along δ, ‖f χ‖ ≤ M) : ‖f δ‖ ≤ M := (max_along hf h).1

theorem _root_.ArtinSoluble.L.Chars.Hol.norm_eq_of_along (hf : Hol f) (h : ∀ᶠ χ in E.along δ, ‖f χ‖ = M) : ‖f δ‖ = M := by
  have := rim_neBot_of_pos p C one_pos
  obtain ⟨a, b⟩ := max_along hf (h.mono fun _ h => h.le)
  refine a.eq_or_lt.elim id fun a => ?_
  rw [← top_along, eventually_along E.top_D] at h
  obtain ⟨x, rfl, -, h1⟩ := (h.and (eventually_rim_lt_norm C one_pos)).exists
  exact eq_of_lt (((norm_sub_rev _ _).trans_le (b x h1)).trans_lt (mul_lt_of_lt_one_right ((norm_nonneg _).trans_lt a) h1))

theorem _root_.ArtinSoluble.L.Chars.Hol.norm_le_of_near (hf : Hol f) (h : ∀ᶠ χ in E.near C, ‖f χ‖ ≤ M) (δ) : ‖f δ‖ ≤ M :=
  hf.norm_le_of_along (h.filter_mono (E.along_le δ))

theorem _root_.ArtinSoluble.L.Chars.Hol.norm_eq_of_near (hf : Hol f) (h : ∀ᶠ χ in E.near C, ‖f χ‖ = M) (δ) : ‖f δ‖ = M :=
  hf.norm_eq_of_along (h.filter_mono (E.along_le δ))

theorem _root_.ArtinSoluble.L.Chars.Hol.eq_of_near (hf : Hol f) (hg : Hol g) (h : ∀ᶠ χ in E.near C, f χ = g χ) (δ) : f δ = g δ :=
  sub_eq_zero.1 (norm_le_zero_iff.1 ((hf.sub hg).norm_le_of_near (h.mono fun _ h => by simp [h]) δ))

end ArtinSoluble.L.Edge
