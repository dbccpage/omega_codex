import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
namespace ArtinSoluble.L.LagrangianBundles
open Filter Chars

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [IsMulTorsionFree G] (E : Edge p G) {C : Type}
  [NormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C]

open Edge Laurent in
theorem GenericBoundaryTwist.ann_unif (c : ℕ) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f → Ann ‖E.t χ‖ fun x => f (E.centre χ * E.top.line x) := by
  obtain ⟨d, hd⟩ := (HolNear.t_inv (C := C)).comp E.isHom_top
  obtain ⟨m, hm⟩ := E.top.exists_pow_le C (d := E.γ) trivial E.ℓ_γ
  filter_upwards [E.eventually_nearSet C 1, E.eventually_nearSet C (m * (c + 1)), (E.tendsto_t_near_rim C).eventually
    (eventually_rim_forall_norm_le ((E.top.tendsto_line C).eventually (hm.and (E.top.eventually_nearSet C (d + 1)))))] with χ h0 h k f hf
  refine hf.ann' E.top_D (norm_pos_iff.2 (E.t_ne_zero h0)) (fun x x0 x1 => E.centre_mul_mem h (E.top.line_spec x1).2 ?_) ?_
  · rw [pow_mul]; gcongr
    refine le_trans ?_ (k x x0 x1).1
    rw [E.top.t_line x1]; gcongr
  · have := hd.ann E.top_D (k _ le_rfl (E.norm_t_lt χ)).2
    simp only [centre, E.top.t_line (E.norm_t_lt χ), div_self', one_mul] at this
    simp only [t_centre_mul]
    exact this

open Edge Laurent in
theorem GenericBoundaryTwist.along_unif (c : ℕ) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f →
    ((∀ η ∈ ball C .univ (p : ℝ)⁻¹, f (χ * η) = 0) → ∀ᶠ ψ in E.along χ, f ψ = 0) := by
  have := rim_neBot_of_pos p C one_pos
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  filter_upwards [GenericBoundaryTwist.ann_unif E c, (E.tendsto_t_near_rim C).eventually (eventually_rim_lt_norm C (Pow.inv_p_lt p))] with χ h ⟨tp, t1⟩ f hf k
  have t0 := (Pow.inv_p_pos p).trans tp
  obtain ⟨a, ha⟩ := (h f hf).exists_series (norm_pos_iff.1 t0) t1
  obtain ⟨x, x1, hx⟩ : ∃ x : C, ‖x‖ < 1 ∧ E.centre χ * E.top.line x = χ :=
    ⟨_, E.top.norm_t_lt (E.line (E.t χ)), by rw [line_t E.top_D (E.line_spec t1).2, centre_mul_line]⟩
  have x0 : ‖E.t χ‖ ≤ ‖x‖ := by rw [← hx, t_centre_mul]; exact line_mem_ball E.top_D x1 le_rfl _ trivial
  have hr := (eventually_rim_lt_norm C t1).mono fun y h => ha y h.1.le h.2
  rw [← along_centre, ← top_along, eventually_along E.top_D]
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

open Edge Pow in
theorem GenericBoundaryTwist.approx_unif (c : ℕ) {U : Set (Chars G C)} (hU : Affinoid U) : ∀ᶠ χ in E.near C, ∀ f : Chars G C → C, E.HolAt (c + 1) f → Approx U fun δ => f (χ * δ) := by
  obtain ⟨r, h0, h1, hr⟩ := hU.subset_ball_on E.D
  filter_upwards [E.eventually_mul_ball (E.eventually_nearSet C (c + 1)) h1, (E.tendsto_norm_t C).eventually_const_lt h1] with χ a b f h
  refine ((h.unif ((Affinoid.singleton χ).mul hU)).comp hU.unif (χ * ·) (fun δ h => ⟨⟨χ, rfl, δ, h, rfl⟩, a δ (hr h)⟩) ?_).approx
  rintro _ ⟨g, j, rfl⟩
  have t0 := norm_pos_iff.1 (h0.trans b)
  have m (g : G) := ((Hol.apply g).translate χ U hU).unif
  have := UnifLim.inv (f := fun δ => E.t (χ * δ) * (E.t χ)⁻¹) hU.unif (((m E.γ).sub (.const 1)).mul hU.unif (.const _))
    (by positivity) ((div_lt_one (h0.trans b)).2 b) fun δ h => by
      rw [← div_eq_mul_inv, div_sub_one t0, norm_div, E.norm_t_mul_sub]; gcongr; exact hr h _ E.γ_mem
  exact ((((UnifLim.const (E.t χ)⁻¹).mul hU.unif this).pow hU.unif j).mul hU.unif (m g)).congr fun δ _ => by simp [t0]

theorem exists_generic (c : ℕ) {U} (hU : U ∈ E.near C) : ∃ (𝒰 : Ultrafilter (Chars G C)) (r : ℝ), r < 1 ∧ ball C .univ r ∈ 𝒰 ∧ U ∈ 𝒰 ∧
    (∀ f : Chars G C → C, E.HolAt (c + 1) f → (∀ᶠ χ in 𝒰, f χ = 0) → ∀ᶠ χ in E.near C, f χ = 0) ∧
    ∀ s, r ≤ s → ∀ f : Chars G C → C, Approx (ball C .univ s) f → (∀ᶠ χ in 𝒰, f χ = 0) → ∀ χ ∈ ball C .univ s, f χ = 0 := by
  have h0 := Pow.inv_p_pos p
  have h1 := Pow.inv_p_lt p
  obtain ⟨χ, b, ap⟩ := ((E.eventually_mul_ball ((GenericBoundaryTwist.along_unif E (C := C) c).and hU) h1).and (GenericBoundaryTwist.approx_unif E c (affinoid_ball h1))).exists
  replace b (η) (k : η ∈ ball C .univ (p : ℝ)⁻¹) := b η (ball_anti (Set.subset_univ _) k)
  obtain ⟨𝒰, m, z⟩ : ∃ 𝒰 : Ultrafilter (Chars G C), ball C .univ (p : ℝ)⁻¹ ∈ 𝒰 ∧
      ∀ f : Chars G C → C, Approx (ball C .univ (p : ℝ)⁻¹) f → (∀ᶠ η in 𝒰, f η = 0) → ∀ η ∈ ball C .univ (p : ℝ)⁻¹, f η = 0 := by
    have B : IsBasis (fun f : Chars G C → C => Approx (ball C .univ (p : ℝ)⁻¹) f ∧ ∃ η ∈ ball C .univ (p : ℝ)⁻¹, f η ≠ 0)
        fun f => {η | η ∈ ball C .univ (p : ℝ)⁻¹ ∧ f η ≠ 0} := by
      refine ⟨⟨fun _ => 1, .const _, 1, one_mem_ball h0.le, one_ne_zero⟩, fun {f g} ⟨a, x, hx, nx⟩ ⟨b, y, hy, ny⟩ =>
        ⟨fun η => f η * g η, ⟨a.mul (affinoid_ball h1) b, ?_⟩, fun _ h => ⟨⟨h.1, left_ne_zero_of_mul h.2⟩, h.1, right_ne_zero_of_mul h.2⟩⟩⟩
      by_contra! h
      exact nx (a.eq_zero_of_mul b h0 hy ny (fun η m => (mul_eq_zero.1 (h η m)).resolve_right) x hx)
    have := B.hasBasis.neBot_iff.2 fun h => h.2
    obtain ⟨𝒰, le⟩ := exists_ultrafilter_le B.filter
    rw [B.hasBasis.ge_iff] at le
    refine ⟨𝒰, mem_of_superset (le _ B.nonempty.choose_spec) fun _ h => h.1, fun f a h => ?_⟩
    by_contra! ne
    obtain ⟨η, x, y⟩ := (h.and (le f ⟨a, ne⟩)).exists
    exact y.2 x
  obtain ⟨r, r0, r1, hχ⟩ : ∃ r, (p : ℝ)⁻¹ ≤ r ∧ r < 1 ∧ χ ∈ ball C .univ r :=
    let ⟨_, _, a, b⟩ := exists_ball χ; ⟨_, le_sup_right, max_lt a h1, ball_mono le_sup_left b⟩
  refine ⟨𝒰.map (χ * ·), r, r1, 𝒰.1.mem_of_superset m fun η k => mul_mem_ball r1 hχ (ball_mono r0 k), 𝒰.1.mem_of_superset m fun η k => (b η k).2,
    fun f a h => ?_, fun s le f a h => a.eq_zero (h0.trans_le (r0.trans le)) (.ball h0) (ball_mono le hχ) fun η k _ =>
      z _ (((a.mono (ball_mono le)).translate_ball r1 hχ).mono (ball_mono r0)) h η k⟩
  have hf : E.HolNear f := ⟨c, a⟩
  exact hf.eq_zero_of_along fun δ => hf.along_iff.2 fun m => (hf.toTop.hol_lcoeff E.top_D m).eq_zero (.ball h0) χ
    (fun η k => hf.along_iff.1 ((b η k).1 f a fun ν l => by rw [mul_assoc]; exact z _ (ap f a) h _ (mul_mem_ball h1 k l)) m) δ

end ArtinSoluble.L.LagrangianBundles
