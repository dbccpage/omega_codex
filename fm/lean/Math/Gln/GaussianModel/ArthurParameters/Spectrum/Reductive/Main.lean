import Gln.GaussianModel.ArthurParameters.Spectrum.Reductive.CoverOrbits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Split
open Matrix NumberField IsDedekindDomain MeasureTheory _root_.ArthurParameters.Spectrum Filter Topology
open scoped AdeleRing ENNReal
variable {ι κ n m E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Field E] [NumberField E] {C : Cartan ι} {D : Datum C κ} {G : Split D n} (F : Chevalley C m) {v : HeightOneSpectrum (𝓞 E)} {g : κ → ℂˣ}

set_option maxHeartbeats 800000 in
theorem InSpectrum.cover (h : G.InSpectrum v g) : (G.cover F).InSpectrum v fun i => ∏ k, g k ^ D.coroot i k := by
  classical
  obtain ⟨μ, f, _, _, wave, h⟩ := h
  refine inSpectrum_of_lt _ v (wave.cover F) fun S ε pos => ?_
  obtain ⟨δ, small, δ0⟩ : ∃ δ : ℝ≥0∞, ∑ _ ∈ S, δ ^ 2 < ε ^ 2 ∧ 0 < δ := (Eventually.and (f := 𝓝[>] 0) (nhdsWithin_le_nhds
    (((continuous_finsetSum S fun _ _ => ENNReal.continuous_pow 2).tendsto 0).eventually_lt_const (by simpa using ENNReal.pow_pos pos 2)))
    self_mem_nhdsWithin).exists
  obtain ⟨ψ, mψ, one, fixed, near⟩ := h (S.image (G.proj F)) δ δ0
  have right (ω : G.Space E) (y k) (m : k ∈ G.integral v) : ψ (G.place v (y * k)⁻¹ • ω) = ψ (G.place v y⁻¹ • ω) := by
    rw [_root_.mul_inv_rev, map_mul, mul_smul, fixed _ (inv_mem m)]
  let err (x) (ω : G.Space E) := G.hecke v (G.proj F x) (fun y => ψ (G.place v y⁻¹ • ω)) - G.hecke v (G.proj F x) f * ψ ω
  have merr (x : (G.cover F).points (v.adicCompletion E)) : Measurable (err x) := by
    obtain ⟨s, e⟩ := hecke_eq_sum (G.cover F) v x
    refine .sub ?_ (mψ.const_mul _)
    simp only [fun ω : G.Space E => G.hecke_proj F v x (f := fun y => ψ (G.place v y⁻¹ • ω)) fun _ => right ω _, e]
    exact s.measurable_sum fun y _ => mψ.comp (measurable_const_smul _)
  have msum : Measurable fun ω => ∑ x ∈ S, ‖err x ω‖ₑ ^ 2 := S.measurable_sum fun x _ => (merr x).enorm.pow_const 2
  have sum {X : Type} [MeasurableSpace X] (ν : Measure X) {j : X → G.Space E} (mj : Measurable j) :
      ∫⁻ ω, ∑ x ∈ S, ‖err x (j ω)‖ₑ ^ 2 + ‖ψ (j ω)‖ₑ ^ 2 ∂ν < ∫⁻ ω, (ε ^ 2 + 1) * ‖ψ (j ω)‖ₑ ^ 2 ∂ν ↔
        ∑ x ∈ S, eLpNorm (err x ∘ j) 2 ν ^ 2 + eLpNorm (ψ ∘ j) 2 ν ^ 2 < (ε * eLpNorm (ψ ∘ j) 2 ν) ^ 2 + eLpNorm (ψ ∘ j) 2 ν ^ 2 := by
    clear_value err
    rw [lintegral_add_right _ (by fun_prop), lintegral_finsetSum _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    simp only [mul_pow, eLpNorm_sq _ (mψ.comp mj), eLpNorm_sq _ ((merr _).comp mj), add_one_mul, Function.comp_apply]
  obtain ⟨k, hk, a, comm, lt⟩ := G.exists_fibre F v μ (f := fun ω => ∑ x ∈ S, ‖err x ω‖ₑ ^ 2 + ‖ψ ω‖ₑ ^ 2) (msum.add (mψ.enorm.pow_const 2))
    ((mψ.enorm.pow_const 2).const_mul (ε ^ 2 + 1)) ((sum μ measurable_id).2 (by
      simp only [Function.comp_id, one, mul_one]
      refine ENNReal.add_lt_add_right (by simp) (lt_of_le_of_lt ?_ small)
      gcongr with x m
      exact (near _ (Finset.mem_image_of_mem _ m)).le))
  have inv (x) (ω : G.Space E) : err x (G.place v k • ω) = err x ω := by
    refine congrArg₂ (· - ·) (Eq.trans ?_ (cosetSum_mul_left (G.integral v) (G.proj F x)
      (f := fun y => ψ (G.place v y⁻¹ • ω)) (right ω) ⟨_, inv_mem hk⟩)) (by rw [fixed k hk])
    simp only [_root_.mul_inv_rev, inv_inv, map_mul, mul_smul]
    rfl
  have mj : Measurable (a • G.orbitMap F (E := E) ·) := (measurable_const_smul a).comp (G.measurable_orbitMap F)
  simp only [inv, fixed k hk] at lt
  rw [sum _ mj] at lt
  have equi (y) (ω : (G.cover F).Space E) : a • G.orbitMap F ((G.cover F).place v y • ω) = G.place v (G.proj F y) • a • G.orbitMap F ω := by
    rw [orbitMap_smul, place_proj, smul_smul, (comm _).eq, mul_smul]
  refine ⟨_, mψ.comp mj, fun e => by simp [e] at lt, fun e => by simp [e] at lt,
    fun k m ω => (congrArg ψ (equi k ω)).trans (fixed _ ((G.proj_mem_integral F v).2 m) _), fun x m => ?_⟩
  have := (Finset.single_le_sum (fun _ _ => zero_le) m).trans_lt (lt_of_add_lt_add_right lt)
  refine (congrArg (eLpNorm · 2 _) (funext fun ω => ?_)).trans_lt ((ENNReal.pow_lt_pow_left_iff two_ne_zero).1 this)
  simp only [error, err, Function.comp_apply, equi]
  rw [G.hecke_proj F v x (wave.mul F), G.hecke_proj F v x fun _ => right _ _]
  simp only [map_inv]

theorem InSpectrum.central (h : G.InSpectrum v g) (ν : κ → ℤ) (zero : ∀ i, D.root i ⬝ᵥ ν = 0) : ‖∏ k, (g k : ℂ) ^ ν k‖ = 1 := by
  obtain ⟨μ, f, _, _, ⟨ρ, -, wave⟩, h⟩ := h
  obtain ⟨Δ, -, val⟩ := exists_disc v
  let x := G.tor (Δ.τ ^ ν ·)
  have comm : G.points (v.adicCompletion E) ≤ .centralizer {x.1} := (Subgroup.closure_le _).2 fun y m => by
    refine Subgroup.mem_centralizer_singleton_iff.2 (Units.ext ?_)
    obtain ⟨z, rfl⟩ | ⟨i, c, e | e⟩ := m
    · exact commute_diagonal _ _
    all_goals simp [x, coe_tor, e, torus_mul_e, torus_mul_f, zero]
  have single (f : _ → ℂ) (h : ∀ k ∈ G.integral v, f (x * k) = f x) : G.hecke v x f = f x := by
    have (k : G.integral v) : k • (x : _ ⧸ G.integral v) = x :=
      (congrArg QuotientGroup.mk (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 (comm k.1.2)) : k * x = x * k)).trans
        (QuotientGroup.mk_mul_of_mem _ k.2)
    simp only [hecke, MulAction.orbit, this, Set.range_const, finsum_mem_singleton, apply_out h]
  have value (k) (m : k ∈ G.integral v) : f (x * k) = ∏ k, (g k : ℂ) ^ ν k := by
    simpa [zero] using wave (x * k) 1 ν _ k m ⟨one_mem _, by simp⟩ val (by rw [one_mul]; rfl)
  have fx := mul_one x ▸ value 1 (one_mem _)
  generalize ∏ k, (g k : ℂ) ^ ν k = c at *
  have (ε : NNReal) (pos : 0 < ε) : 1 ≤ ‖c‖ₑ + ε ∧ ‖c‖ₑ ≤ 1 + ε := by
    obtain ⟨ψ, mψ, one, fixed, near⟩ := h {x} ε (by simpa)
    replace near := (near x (by simp)).le
    simp only [single f (fx ▸ value), fx, fun ω : G.Space E => single (fun y => ψ (G.place v y⁻¹ • ω)) fun k m => by
      simp only [_root_.mul_inv_rev, map_mul, mul_smul, fixed _ (inv_mem m)]] at near
    change eLpNorm (ψ ∘ (G.place v x⁻¹ • ·) - c • ψ) 2 μ ≤ ε at near
    have p : eLpNorm (ψ ∘ (G.place v x⁻¹ • ·)) 2 μ = 1 := (eLpNorm_comp_measurePreserving mψ.aestronglyMeasurable (measurePreserving_smul _ μ)).trans one
    have q : eLpNorm (c • ψ) 2 μ = ‖c‖ₑ := by rw [eLpNorm_const_smul, one, mul_one]
    have tri {a b : G.Space E → ℂ} (h : eLpNorm (a - b) 2 μ ≤ ε) : eLpNorm a 2 μ ≤ eLpNorm b 2 μ + ε := by
      simpa using (eLpNorm_add_le (f := b) (g := a - b) one_le_two).trans (add_le_add le_rfl h)
    rw [← p, ← q]
    exact ⟨tri near, tri (by rwa [eLpNorm_sub_comm])⟩
  have : ‖c‖ₑ = 1 := le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε p _ => (this ε p).2) (ENNReal.le_of_forall_pos_le_add fun ε p _ => (this ε p).1)
  simpa using congrArg ENNReal.toReal this

theorem arthur_of_cover (h : (G.cover F).Arthur) : G.Arthur := fun E _ _ v _ s => ⟨s.central, h E v _ (s.cover F)⟩

end ArthurParameters.Split
