import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys
open Chars
variable {p : ℕ} [Fact p.Prime] {C V W A G ι : Type} [NontriviallyNormedField C] [NormedAddCommGroup V] [NormedSpace C V]
  [NormedAddCommGroup W] [NormedSpace C W] [NormedCommRing A] [NormedAlgebra C A]

variable (p C) in
abbrev Disc : Type := Chars (Multiplicative ℤ_[p]) C

def Disc.t (ξ : Disc p C) : C := ξ (.ofAdd 1) - 1

variable (p C) in
def Disc.centre : Filter (Disc p C) := (𝓝[≠] 0).comap Disc.t

def Lead (F : Disc p C → V) (m : ℕ) (v : V) : Prop := Tendsto (fun ξ : Disc p C => (ξ.t ^ m)⁻¹ • F ξ) (Disc.centre p C) (𝓝 v)

variable [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {F F' : Disc p C → V} {m k : ℕ} {v v' : V}

namespace Disc
variable (p C) in
abbrev half : Set (Disc p C) := ball C .univ 2⁻¹

theorem affinoid : Affinoid (half p C) := affinoid_ball (p := p) (by norm_num)

variable (p) in
theorem basis : TorusBasis p fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p]) :=
  TorusBasis.of_equiv (G := Multiplicative ℤ_[p]) (.mk' (Homeomorph.funUnique Unit ℤ_[p]).symm fun _ _ => rfl)

theorem tendsto_t : Tendsto t (centre p C) (𝓝 0) := tendsto_comap.mono_right nhdsWithin_le_nhds
theorem t_ne : ∀ᶠ ξ in centre p C, t ξ ≠ 0 := tendsto_comap.eventually (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[≠] (0 : C), x ≠ 0)
theorem mem_ball {r : ℝ} (h : 0 < r) : ∀ᶠ ξ in centre p C, ξ ∈ ball C .univ r :=
  (tendsto_t.norm.eventually_le_const (u := r) (by simpa)).mono fun _ k => ((basis p).mem_ball h.le).2 fun _ => k
theorem mem_half : ∀ᶠ ξ in centre p C, ξ ∈ half p C := mem_ball (by norm_num)

instance : (centre p C).NeBot := .comap_of_range_mem inferInstance (nhdsWithin_le_nhds (mem_of_superset (Metric.ball_mem_nhds _ one_pos)
  fun x h => ((basis p).existsUnique (fun _ => x) fun _ => by simpa using h).exists.imp fun _ h => h ()))

theorem exists_series {f : Disc p C → C} (h : Approx (half p C) f) : ∃ a : ℕ → C, ∀ m, (∀ k < m, a k = 0) →
    ∀ M, (∀ ξ ∈ half p C, ‖f ξ‖ ≤ M) → ∀ ξ ∈ half p C, t ξ ≠ 0 → ‖(t ξ ^ m)⁻¹ • f ξ - a m‖ ≤ M * 2 ^ (m + 1) * ‖t ξ‖ := by
  obtain ⟨a, -, s⟩ := ((basis p).approx_iff (by norm_num) (by norm_num)).1 h
  refine ⟨fun m => a fun _ => m, fun m z M hM ξ b ne => ?_⟩
  have c (m) : ‖a fun _ => m‖ ≤ M * 2 ^ m := by
    simpa [mul_inv_le_iff₀] using (basis p).cauchy (by norm_num) (by norm_num) s hM fun _ => m
  have s : HasSum (fun k => a (fun _ => k) * t ξ ^ k) (f ξ) := by
    simpa [mon, t, Function.comp_def] using! (Equiv.funUnique Unit ℕ).symm.hasSum_iff.2 (s ξ b)
  have := ((hasSum_nat_add_iff' (m + 1)).2 s).div_const (t ξ ^ m)
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k h => mul_eq_zero_of_left (z k (Finset.mem_range.1 h)) _, zero_add, sub_div,
    mul_div_cancel_right₀ _ (pow_ne_zero _ ne)] at this
  rw [smul_eq_mul, inv_mul_eq_div, ← this.tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun k => ?_
  convert! norm_mul_le_of_le (norm_mul_le_of_le (c (k + (m + 1)))
    ((norm_pow (t ξ) k).trans_le (pow_le_pow_left₀ (norm_nonneg _) (b _ trivial) k))) (le_refl ‖t ξ‖) using 2 <;>
  simp only [pow_add, inv_pow] <;> field_simp
end Disc

namespace Lead
open Disc
theorem unique (h : Lead F m v) (h' : Lead F m v') : v = v' := tendsto_nhds_unique h h'
theorem congr (h : Lead F m v) (e : ∀ ξ ∈ half p C, F ξ = F' ξ) : Lead F' m v := Tendsto.congr' (mem_half.mono fun ξ k => by simp [e ξ k]) h
theorem const (v : V) : Lead (fun _ : Disc p C => v) 0 v := by simp [Lead]
theorem zero : Lead (fun _ : Disc p C => (0 : V)) m 0 := by simp [Lead]
theorem add (h : Lead F m v) (h' : Lead F' m v') : Lead (fun ξ => F ξ + F' ξ) m (v + v') := by simpa [Lead] using Tendsto.add h h'
theorem sum (s : Finset ι) {F : ι → Disc p C → V} {v : ι → V} (h : ∀ i ∈ s, Lead (F i) m (v i)) :
    Lead (fun ξ => ∑ i ∈ s, F i ξ) m (∑ i ∈ s, v i) := by simpa [Lead, Finset.smul_sum] using tendsto_finsetSum s h
theorem map (h : Lead F m v) (L : V →L[C] W) : Lead (fun ξ => L (F ξ)) m (L v) := by
  simpa [Lead, Function.comp_def] using (L.continuous.tendsto v).comp h
theorem smul {f : Disc p C → C} {c} (h : Lead F m v) (h' : Lead f k c) : Lead (fun ξ => f ξ • F ξ) (m + k) (c • v) :=
  (Tendsto.smul h' h).congr fun ξ => by simp only [smul_smul, smul_eq_mul]; congr 1; ring
theorem mul {F F' : Disc p C → A} {a b} (h : Lead F k a) (h' : Lead F' m b) : Lead (fun ξ => F ξ * F' ξ) (m + k) (a * b) :=
  (Tendsto.mul h h').congr fun ξ => by rw [smul_mul_smul_comm]; congr 1; ring
theorem prod (s : Finset ι) {F : ι → Disc p C → A} {v : ι → A} (h : ∀ i ∈ s, Lead (F i) 1 (v i)) :
    Lead (fun ξ => ∏ i ∈ s, F i ξ) s.card (∏ i ∈ s, v i) := by simpa [Lead, Finset.prod_smul] using tendsto_finsetProd s h
theorem lower (h : Lead F m v) (lt : k < m) : Lead F k 0 := by
  have := (tendsto_t.pow (m - k)).smul h
  rw [zero_pow (by omega), zero_smul] at this
  exact this.congr' (t_ne.mono fun ξ e => by simp only [smul_smul, pow_sub₀ _ e lt.le]; congr 1; field_simp)
theorem of_approx (h : Approx (half p C) F) : Lead F 0 (F 1) := by
  simpa [Lead] using h.tendsto (χ := id) (ψ := 1) mem_half (by simp [ball]) fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e =>
    (mem_ball e).mono fun ξ h => by simpa [dist_eq_norm] using h g trivial

theorem apply (a : Multiplicative ℤ_[p]) : Lead (fun ξ : Disc p C => (ξ a : C) - 1) 1 (algebraMap ℚ_[p] C a.toAdd) := by
  have key (ξ : Disc p C) (a : ℤ_[p]) : ‖(ξ (.ofAdd a) : C) - 1 - algebraMap ℚ_[p] C a * ξ.t‖ ≤ ‖ξ.t ^ 2‖ := by
    refine PadicInt.denseRange_natCast.induction_on a (isClosed_le (((Units.continuous_val.comp ξ.continuous).sub continuous_const).sub
      (((continuous_algebraMap _ _).comp continuous_subtype_val).mul continuous_const)).norm continuous_const) fun n => ?_
    simp only [PadicInt.coe_natCast, map_natCast]
    induction n with
    | zero => simp
    | succ n ih =>
      have b := ((basis p).mem_ball (χ := ξ) (norm_nonneg ξ.t)).2 (fun _ => le_rfl) (.ofAdd n) trivial
      convert! (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih ((norm_mul_le_of_le b (le_refl ‖ξ.t‖)).trans_eq (by simp [sq]))) using 2
      simp [t]; ring
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (t_ne.mono fun ξ e => ?_) (tendsto_norm_zero.comp tendsto_t))
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 e)
  simp only [Function.comp_apply, ← norm_mul]
  convert! key ξ a.toAdd using 2 <;> simp [sq]
  field_simp

variable [FiniteDimensional C V]

theorem scalar {f : Disc p C → C} (h : Approx (half p C) f) (z : ∀ k < m, Lead f k 0) :
    ∃ c, Lead f m c ∧ ∀ M, (∀ ξ ∈ half p C, ‖f ξ‖ ≤ M) → ∀ ξ ∈ half p C, t ξ ≠ 0 → ‖(t ξ ^ m)⁻¹ • f ξ - c‖ ≤ M * 2 ^ (m + 1) * ‖t ξ‖ := by
  obtain ⟨a, c⟩ := exists_series h
  obtain ⟨M, hM⟩ := h.unif.bdd affinoid.unif
  have l (m z) : Lead f m (a m) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ((mem_half.and t_ne).mono fun ξ e => c m z M hM ξ e.1 e.2)
    (by simpa using (tendsto_t (p := p) (C := C)).norm.const_mul (M * 2 ^ (m + 1))))
  suffices _ from ⟨_, l m this, c m this⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih => exact fun lt => (l k fun j h => ih j h (h.trans lt)).unique (z k lt)

theorem next (h : Approx (half p C) F) (z : ∀ k < m, Lead F k 0) : ∃ v, Lead F m v := by
  have e := Module.finBasis C V
  let L (i) := (e.coord i).toContinuousLinearMap
  choose c l b using fun i => scalar (m := m) (h.unif.map (L i)).approx fun k lt => by simpa only [map_zero] using (z k lt).map (L i)
  exact ⟨∑ i, c i • e i, by simpa [L] using sum .univ fun i _ => (const (e i)).smul (l i)⟩

theorem approx [CommGroup G] [TopologicalSpace G] {U : Set (Chars G C)} {F : Chars G C → Disc p C → V} {v : Chars G C → V} {M : ℝ}
    (a : ∀ χ ∈ U, Approx (half p C) (F χ)) (b : ∀ ξ ∈ half p C, Approx U (F · ξ)) (c : ∀ χ ∈ U, ∀ ξ ∈ half p C, ‖F χ ξ‖ ≤ M)
    (h : ∀ χ ∈ U, Lead (F χ) m (v χ)) : Approx U v := by
  have e := Module.finBasis C V
  suffices ∀ L : V →L[C] C, Approx U fun χ => L (v χ) by
    simpa using (UnifLim.sum .univ fun i _ =>
      (this (e.coord i).toContinuousLinearMap).unif.map (ContinuousLinearMap.toSpanSingleton C (e i))).approx
  intro L ε pos
  have : Tendsto (fun ξ : Disc p C => ‖L‖ * M * 2 ^ (m + 1) * ‖ξ.t‖) (centre p C) (𝓝 0) := by
    simpa using (tendsto_t (p := p) (C := C)).norm.const_mul (‖L‖ * M * 2 ^ (m + 1))
  obtain ⟨ξ, le, ne, mem⟩ := ((this.eventually_le_const pos).and (t_ne.and mem_half)).exists
  refine ((b ξ mem).unif.map ((t ξ ^ m)⁻¹ • L)).approx ε pos |>.imp fun q hq χ hχ => ?_
  obtain ⟨x, l, bd⟩ := scalar (m := m) ((a χ hχ).unif.map L).approx fun k lt => by simpa only [map_zero] using ((h χ hχ).lower lt).map L
  obtain rfl := l.unique ((h χ hχ).map L)
  have := ((bd _ fun ξ k => L.le_opNorm_of_le (c χ hχ ξ k)) ξ mem ne).trans le
  rw [norm_sub_rev] at this
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this (hq χ hχ))

end Lead
end ArtinSoluble.L.Crys
