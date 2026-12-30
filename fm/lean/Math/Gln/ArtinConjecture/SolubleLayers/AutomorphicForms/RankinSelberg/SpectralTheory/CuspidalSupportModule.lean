import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.InvariantFamilies
noncomputable section
open Matrix Set Filter Topology MeasureTheory
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.FlathNumberField EisensteinContinuation.K ConstantTermBlocks UnitaryConverseTheorem.A
open LocalHarmonicAnalysis.CuspFormDecay (wc)
namespace ArtinSoluble.X.A12.CuspidalSupportModule
section
variable {X Y E : Type} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

def Cpt (μ : Measure X) : Prop := IsFiniteMeasure μ ∧ ∃ Ω, IsCompact Ω ∧ ∀ᵐ x ∂μ, x ∈ Ω

theorem Cpt.prod : Cpt μ → Cpt ν → Cpt (μ.prod ν) := fun ⟨_, _, c, a⟩ ⟨_, _, d, b⟩ =>
  ⟨inferInstance, _, c.prod d, (Measure.quasiMeasurePreserving_fst.ae a).and (Measure.quasiMeasurePreserving_snd.ae b)⟩

variable [BorelSpace X] [SecondCountableTopology X]

theorem Cpt.integrable [NormedAddCommGroup E] (h : Cpt μ) {f : X → E} (c : Continuous f) : Integrable f μ :=
  let ⟨_, _, k, a⟩ := h; let ⟨C, b⟩ := k.exists_bound_of_continuousOn c.continuousOn
  .of_bound c.aestronglyMeasurable C (a.mono b)

theorem Cpt.sums [RegularSpace X] (h : Cpt μ) (x₀ : X) : ∃ (Ω : Set X) (s : ℕ → Finset X) (c : ℕ → X → ℂ), IsCompact Ω ∧
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (f : X → E),
      (∀ k M, (∀ x ∈ Ω, ‖f x‖ ≤ M) → ‖∑ x ∈ s k, c k x • f x‖ ≤ M * μ.real univ) ∧
      (Continuous f → Tendsto (fun k => ∑ x ∈ s k, c k x • f x) atTop (𝓝 (∫ x, f x ∂μ))) := by
  classical
  obtain ⟨_, Ω, cp, ae⟩ := h
  obtain ⟨s, m, t⟩ : ∃ s : ℕ → SimpleFunc X X, (∀ k x, s k x ∈ insert x₀ Ω) ∧ ∀ x ∈ Ω, Tendsto (s · x) atTop (𝓝 x) := by
    let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    exact ⟨_, SimpleFunc.approxOn_mem measurable_id (mem_insert x₀ Ω), fun x m => SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure (.inr m))⟩
  refine ⟨_, fun k => (s k).range, fun k x => μ.real (s k ⁻¹' {x}), cp.insert x₀, fun E _ _ _ f => ?_⟩
  have e (k) : ∑ x ∈ (s k).range, (μ.real (s k ⁻¹' {x}) : ℂ) • f x = ∫ x, f (s k x) ∂μ := by
    simp only [Complex.coe_smul, ← integral_indicator_const _ ((s k).measurableSet_fiber _)]
    rw [← integral_finset_sum _ fun x _ => (integrable_const _).indicator ((s k).measurableSet_fiber x)]
    simp [indicator_apply]
  simp only [e]
  refine ⟨fun k M b => norm_integral_le_of_norm_le_const (.of_forall fun x => b _ (m k x)), fun c => ?_⟩
  obtain ⟨M, b⟩ := (cp.insert x₀).exists_bound_of_continuousOn c.continuousOn
  exact tendsto_integral_of_dominated_convergence _ (fun k => ((s k).map f).aestronglyMeasurable) (integrable_const M)
    (fun k => .of_forall fun x => b _ (m k x)) (ae.mono fun x m => (c.tendsto x).comp (t x m))

theorem Cpt.map_integral [RegularSpace X] (m : Cpt μ) (x₀ : X) {V Z : Type} [AddCommMonoid V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : V →ₗ[ℂ] Z → ℂ) (P : (Z → ℂ) →ₗ[ℂ] E) (dct : ∀ (f : ℕ → V) g M, (∀ k y, ‖T (f k) y‖ ≤ M) →
      (∀ y, Tendsto (fun k => T (f k) y) atTop (𝓝 (T g y))) → Tendsto (fun k => P (T (f k))) atTop (𝓝 (P (T g))))
    {b : X → ℂ} (cb : Continuous b) (F : X → V) (ψ : V) (ct : Continuous fun x => P (T (F x))) (cy : ∀ y, Continuous fun x => T (F x) y)
    (bd : ∀ Ω, IsCompact Ω → ∃ C, ∀ y, ∀ x ∈ Ω, ‖T (F x) y‖ ≤ C) (e : ∀ y, T ψ y = ∫ x, b x * T (F x) y ∂μ) :
    P (T ψ) = ∫ x, b x • P (T (F x)) ∂μ := by
  obtain ⟨Ω, s, c, cp, H⟩ := m.sums x₀
  obtain ⟨B, hB⟩ := cp.exists_bound_of_continuousOn cb.continuousOn
  obtain ⟨C, hC⟩ := bd Ω cp
  have := dct (fun k => ∑ x ∈ s k, c k x • b x • F x) ψ (B * C * μ.real univ)
  simp only [map_sum, LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, e] at this
  exact tendsto_nhds_unique (this (fun k y => (H ℂ _).1 k _ fun x m => norm_mul_le_of_le (hB x m) (hC y x m))
    fun y => (H ℂ _).2 (cb.mul (cy y))) ((H E _).2 (cb.smul ct))
end

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {f : GL (Fin n) (AdeleRingProduct K) → ℂ}

structure Par (β : SymplecticTransfer.Blocks n) (f : GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop where
  sm : UnitaryConverseTheorem.A.Sm f
  V : ∀ u, β.HasLeviComponent (fun _ => 1) u → ∀ g, f (u * g) = f g
  Q : ∀ γ t g, β.HasLeviComponent t γ → f (UnitaryConverseTheorem.A.rat γ * g) = f g

theorem Par.hV (hf : Par l.β f) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) (v : GL (Fin n) (AdeleRingProduct K))
    (hv : (l.β.cut _ (hb' hb)).HasLeviComponent (fun _ => 1) v) : ∃ u0 ∈ ComapUnipotentRadical (jH K _) c, ∀ u ∈ ComapUnipotentRadical (jH K _) c, ∀ g,
      f (leviBlockEmbedding₂ l i u * (v * g)) = f (leviBlockEmbedding₂ l i (u * u0) * g) := by
  obtain ⟨u0, h0, e⟩ := ConstantTermBlocks.SymplecticTransfer.cut_rad (mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 hv))
  have h1 : Rad (wc c) (r' l i u0).val := fun a b h => by
    rw [r'_val, h0 _ _ (((wt_e i c a).trans_le h).trans_eq (wt_e i c b).symm)]; simp [Matrix.one_apply]
  obtain ⟨u1, u2, e1⟩ := exN _ h1
  refine ⟨u1, u2, fun u _ g => ?_⟩
  rw [jB_eq_eB_jH, jB_eq_eB_jH, (jH K _).map_mul, e1]
  exact V_step hf.V e _ g
theorem Par.hQ (hf : Par l.β f) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) (γ : GL (Fin n) K) (t')
    (h' : (l.β.cut _ (hb' hb)).HasLeviComponent t' γ) : ∃ x ∈ AutomorphicRepresentationsGL.Γ1 K _, (∀ u ∈ ComapUnipotentRadical (jH K _) c, x⁻¹ * u * x ∈ ComapUnipotentRadical (jH K _) c) ∧
      (∀ u ∈ ComapUnipotentRadical (jH K _) c, x * u * x⁻¹ ∈ ComapUnipotentRadical (jH K _) c) ∧ ∀ u ∈ ComapUnipotentRadical (jH K _) c, ∀ g,
      f (leviBlockEmbedding₂ l i u * (rat γ * g)) = f (leviBlockEmbedding₂ l i (x⁻¹ * u * x) * g) := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have X := hdK χ (l.m i)
  obtain ⟨t, ht⟩ := (ConstantTermBlocks.SymplecticTransfer.cut_finer (hb := hb' hb)).inQ h'
  have p1 : ∀ a b, wc c a < wc c b → (r' l i (t i)).val a b = 0 := fun a b h =>
    ConstantTermBlocks.SymplecticTransfer.cut_par h' ht _ _ (((wt_e i c a).trans_lt h).trans_eq (wt_e i c b).symm)
  have p2 : ∀ a b, wc c a < wc c b → ((r' l i (t i))⁻¹).val a b = 0 := fun a b h =>
    ConstantTermBlocks.SymplecticTransfer.cut_par h'.inv ht.inv _ _ (((wt_e i c a).trans_lt h).trans_eq (wt_e i c b).symm)
  obtain ⟨x, e⟩ : ∃ x, jH K _ x = rat (r' l i (t i)) := (X.rng _).2 ((adK χ).Ld_rat_eq_zero _)
  refine ⟨x, (X.gam _).2 ⟨_, e.symm⟩, fun u hu => conj_rat p1 p2 e hu, fun u hu => ?_, fun u hu g => ?_⟩
  · have := conj_rat (x := (r' l i (t i))⁻¹) p2 p1 (y := x⁻¹) (by rw [map_inv, e, map_inv]) hu
    rwa [inv_inv] at this
  · rw [jB_eq_eB_jH, jB_eq_eB_jH, (jH K _).map_mul, (jH K _).map_mul, (jH K _).map_inv, e]
    exact Q_step hf.V (ht.map (φK K)) (fun g => hf.Q γ t g ht) (r_map _ i _) _ g

theorem Par.avg (h : Par l.β f) {i} {c : Fin (l.m i)} (hb : ∃ b, c < b) {ν E} (q : IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E) :
    Par (l.β.cut _ (hb' hb)) fun g => ∫ u in E, f (leviBlockEmbedding₂ l i u.1 * g) ∂ν := by
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have : LocallyCompactSpace (ComapUnipotentRadical (jH K _) c) := locallyCompactSpace_closed_subgroup (hdK χ (l.m i)).isClosed_comap_radical
  have := UnitaryConverseTheorem.A.locallyCompactSpace_adelicGL (K := K) (n := n); have := UnitaryConverseTheorem.A.firstCountableTopology_adelicGL₂ (K := K) (n := n)
  have inv (g) : ∀ γ ∈ AutomorphicRepresentationsGL.Γ1 K _, γ ∈ ComapUnipotentRadical (jH K _) c → ∀ u, f (leviBlockEmbedding₂ l i (γ * u) * g) = f (leviBlockEmbedding₂ l i u * g) :=
    fun γ m _ u => by rw [(leviBlockEmbedding₂ l i).map_mul, mul_assoc, jB_eq_eB_jH, invariant_blockEmbedding_rational h.Q m]
  refine ⟨h.sm.avg q (continuous_normOneBlockEmbedding i), fun v hv g => ?_, fun γ t g m => ?_⟩
  · obtain ⟨u, m, e⟩ := h.hV hb v hv
    rw [← q.right (f := fun u => f (leviBlockEmbedding₂ l i u * g)) (inv g) m]
    exact integral_congr_ae (.of_forall fun u => e u u.2 g)
  · obtain ⟨x, hx, h1, h2, e⟩ := h.hQ hb γ t m
    rw [← q.conj (f := fun u => f (leviBlockEmbedding₂ l i u * g)) (inv g) hx h1 h2]
    exact integral_congr_ae (.of_forall fun u => e u u.2 g)

structure IsCuspidalOnLevi (l : UnitaryConverseTheorem.Lev n) (f : GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop extends Par l.β f where
  zero : ∀ i (c : Fin (l.m i)), (∃ b, c < b) → ∀ ν E, IsQ (AutomorphicRepresentationsGL.Γ1 K _) (ComapUnipotentRadical (jH K _) c) ν E → ∀ x, ∫ u in E, f (eB l _ i (jH K _ u.1) * x) ∂ν = 0

theorem IsCuspidalOnLevi.bdd (h : IsCuspidalOnLevi l f) (hn : 1 ≤ n) {Ω} (c : IsCompact Ω) : ∃ C : ℝ, ∀ y : UnitaryConverseTheorem.L1 K l, ∀ a ∈ Ω, ‖f (UnitaryConverseTheorem.A.lA l y * a)‖ ≤ C :=
  UnitaryConverseTheorem.A.decay hn h.sm (UnitaryConverseTheorem.A.apply_lA_mul_of_rational h.Q) h.zero c

theorem IsCuspidalOnLevi.cb (h : IsCuspidalOnLevi l f) (hn : 1 ≤ n) (a) : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l fun y => f (UnitaryConverseTheorem.A.lA l y * a) := by
  refine ⟨h.sm.cont.comp (UnitaryConverseTheorem.A.continuous_lA.mul continuous_const), (h.bdd hn (isCompact_singleton (x := a))).imp fun _ k y => k y a rfl,
    fun i y => ⟨fun γ hγ => ?_, ?_⟩⟩
  · simp only [UnitaryConverseTheorem.A.lA_update_mul, Function.update_eq_self, mul_assoc]
    exact invariant_blockEmbedding_rational h.Q hγ _
  · rintro U ⟨c, hb, e⟩
    obtain rfl := e.trans (UnitaryConverseTheorem.A.rad_eq c)
    intro ν E q g
    simp only [UnitaryConverseTheorem.A.lA_update_mul, mul_assoc]
    exact h.zero i c hb ν E q _

variable {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} (R : UnitaryConverseTheorem.LeviCuspRealisation l ρ)

def sec : (GL (Fin n) (AdeleRingProduct K) → ℂ) →ₗ[ℂ] UnitaryConverseTheorem.GLAdeles K n → R.B.E := .pi fun a => R.pr ∘ₗ .funLeft ℂ ℂ fun y => UnitaryConverseTheorem.A.lA l y * jG a

theorem sec_eq : sec R f = fun a => R.pr fun y => f (UnitaryConverseTheorem.A.lA l y * jG a) := rfl

theorem sec_rightTranslate (g) : sec R (rt (jG g) f) = rt g (sec R f) := funext fun a => by simp only [sec_eq, rt, mul_assoc, map_mul jG]

theorem IsCuspidalOnLevi.cont (h : IsCuspidalOnLevi l f) (hn : 1 ≤ n) : Continuous (sec R f) := by
  rw [sec_eq]
  refine SeqContinuous.continuous fun x a hx => ?_
  have hx' := (isClosedEmbedding_jG.continuous.tendsto _).comp hx
  obtain ⟨C, hC⟩ := h.bdd hn hx'.isCompact_insert_range
  refine R.dct _ _ C (fun k => h.cb hn (jG (x k))) (h.cb hn _) (fun k y => hC y _ (Or.inr ⟨k, rfl⟩)) fun y => ?_
  exact (h.sm.cont.tendsto _).comp (hx'.const_mul _)

theorem IsCuspidalOnLevi.eqv (h : IsCuspidalOnLevi l f) (hn : 1 ≤ n) (y p a) (k : UnitaryConverseTheorem.HasLeviComponent₂ l y p) : sec R f (p * a) = R.B.ρ y (sec R f a) := by
  simp only [sec_eq]
  rw [← R.eqv _ y (h.cb hn _)]
  refine congrArg R.pr (funext fun y' => ?_)
  rw [map_mul jG, ← mul_assoc]
  refine UnitaryConverseTheorem.A.same ((leviElement_in_parabolic _).mul k) ?_ h.V _
  convert leviElement_in_parabolic (l := l) fun i => jH K _ ((y' * y) i) using 2 with i
  · exact (map_mul _ _ _).symm.trans (congrArg _ (map_mul (jH K _) _ _).symm)
  · rfl

variable {V : Submodule ℂ (UnitaryConverseTheorem.GLAdeles K n → ℂ)} {Φ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ}

structure Comm (Φ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ) : Prop where
  tr : ∀ (φ : V) g m, Φ ⟨rt g φ.1, m⟩ = rt (jG g) (Φ φ)
  int : ∀ (φ ψ : V) μ (b : UnitaryConverseTheorem.GLAdeles K n → ℂ), Cpt μ → Continuous b → (∀ g, ψ.1 g = ∫ h, b h * φ.1 (g * h) ∂μ) →
    ∀ g, Φ ψ g = ∫ h, b h * Φ φ (g * jG h) ∂μ

theorem Comm.avg (h : Comm Φ) (c : ∀ φ, Continuous (Φ φ)) {U : Type} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U] {ν : Measure U} (q : Cpt ν) {j : U → GL (Fin n) (AdeleRingProduct K)} (hj : Continuous j) :
    ∃ Ψ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ, Comm Ψ ∧ ∀ φ, Ψ φ = fun g => ∫ u, Φ φ (j u * g) ∂ν := by
  have i (φ g) : Integrable (fun u => Φ φ (j u * g)) ν := q.integrable ((c φ).comp (hj.mul continuous_const))
  obtain ⟨Ψ, e⟩ : ∃ Ψ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ, ∀ φ, Ψ φ = fun g => ∫ u, Φ φ (j u * g) ∂ν :=
    ⟨⟨⟨fun φ g => ∫ u, Φ φ (j u * g) ∂ν, fun φ ψ => funext fun g => by rw [Φ.map_add]; exact integral_add (i φ g) (i ψ g)⟩,
      fun a φ => funext fun g => by simp only [Φ.map_smul, Pi.smul_apply, integral_smul, RingHom.id_apply]⟩, fun _ => rfl⟩
  refine ⟨Ψ, ⟨fun φ g m => funext fun a => by simp only [e, h.tr, rt, mul_assoc], fun φ ψ μ b m cb k g => ?_⟩, e⟩
  simp only [e, h.int φ ψ μ b m cb k, ← integral_const_mul, ← mul_assoc]
  have := c φ; have := q.1; have := m.1
  have : Continuous (jG : UnitaryConverseTheorem.GLAdeles K n → _) := isClosedEmbedding_jG.continuous
  exact integral_integral_swap ((q.prod m).integrable (by fun_prop))

theorem exists_cuspidalOnLevi_map (hn : 1 ≤ n) (ne : V ≠ ⊥) (sm : ∀ φ ∈ V, UnitaryConverseTheorem.A.Sm fun g => φ (tG g)) (aut : ∀ φ ∈ V, ∀ γ a, φ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * a) = φ a) :
    ∃ (l : UnitaryConverseTheorem.Lev n) (Φ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ), Comm Φ ∧ (∀ φ, IsCuspidalOnLevi l (Φ φ)) ∧ ∃ φ g, Φ φ g ≠ 0 := by
  let T : Set ℕ := {r | ∃ β : SymplecticTransfer.Blocks n, β.r = r ∧ ∃ Φ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ, Comm Φ ∧ (∀ φ, Par β (Φ φ)) ∧ ∃ φ g, Φ φ g ≠ 0}
  have bd : BddAbove T := ⟨n, by rintro _ ⟨β, rfl, -⟩; exact β.r_le⟩
  obtain ⟨β, hβ, Φ, co, par, ne⟩ : sSup T ∈ T := by
    obtain ⟨φ, m, ne⟩ := V.exists_mem_ne_zero_of_ne_bot ne
    obtain ⟨g, ne⟩ := Function.ne_iff.1 ne
    obtain ⟨Φ, e⟩ : ∃ Φ : V →ₗ[ℂ] GL (Fin n) (AdeleRingProduct K) → ℂ, ∀ φ, Φ φ = fun g => φ.1 (tG g) := ⟨LinearMap.funLeft ℂ ℂ tG ∘ₗ V.subtype, fun _ => rfl⟩
    refine Nat.sSup_mem ⟨_, ConstantTermBlocks.SymplecticTransfer.Blocks.triv hn, rfl, Φ, ⟨fun _ _ _ => funext fun _ => by simp only [e, rt, toGLAdeles_mul, tG_jG_eq_self],
      fun _ _ _ _ _ _ k _ => by simp only [e, k, toGLAdeles_mul, tG_jG_eq_self]⟩, fun φ => ⟨e φ ▸ sm _ φ.2, fun u hu g => ?_, fun γ _ g _ => ?_⟩, ⟨φ, m⟩, jG g, by rwa [e]⟩ bd
    · rw [show u = 1 from Units.ext (Matrix.ext fun a b => mem_unipotentRadicalGL.1 (Blocks.hasLeviComponent_one_iff.1 hu) a b le_rfl), one_mul]
    · simp only [e, ← adelicEmbedding_rational_eq_map, toGLAdeles_mul (jG _), tG_jG_eq_self, aut _ φ.2]
  obtain ⟨l, rfl⟩ : ∃ l : UnitaryConverseTheorem.Lev n, l.β = β := ⟨⟨β, fun i => Fintype.card (β.B i), fun i => (monoEquivOfFin _ rfl).symm⟩, rfl⟩
  refine ⟨l, Φ, co, fun φ => ⟨par φ, fun i c hb ν E q x => by_contra fun h => ?_⟩, ne⟩
  obtain ⟨χ, -⟩ := exists_chi (K := K) (ι := Fin n)
  have : LocallyCompactSpace (ComapUnipotentRadical (jH K _) c) := locallyCompactSpace_closed_subgroup (hdK χ (l.m i)).isClosed_comap_radical
  obtain ⟨Ψ, co, e⟩ := co.avg (fun φ => (par φ).sm.cont) (ν := ν.restrict E)
    ⟨(integrable_const_iff_isFiniteMeasure (one_ne_zero' ℂ)).1 (q.integrable continuous_const), q.ae⟩ ((continuous_normOneBlockEmbedding i).comp continuous_subtype_val)
  exact Nat.not_succ_le_self _ ((le_csSup bd ⟨l.β.cut _ (hb' hb), rfl, Ψ, co, fun φ => e φ ▸ (par φ).avg hb q, φ, x,
    by simpa only [e, Function.comp, jB_eq_eB_jH] using h⟩).trans hβ.ge)

theorem Comm.sec_int (h : Comm Φ) (hn : 1 ≤ n) (cuspCondition₂ : ∀ φ, IsCuspidalOnLevi l (Φ φ)) (φ ψ : V) (st : ∀ g, rt g φ.1 ∈ V) {μ} {b : UnitaryConverseTheorem.GLAdeles K n → ℂ} (m : Cpt μ)
    (cb : Continuous b) (e : ∀ g, ψ.1 g = ∫ h, b h * φ.1 (g * h) ∂μ) (g) : sec R (Φ ψ) g = ∫ h, b h • sec R (Φ φ) (g * h) ∂μ := by
  have jc : Continuous (jG : UnitaryConverseTheorem.GLAdeles K n → _) := isClosedEmbedding_jG.continuous
  have ct := ((cuspCondition₂ φ).cont R hn).comp (continuous_const_mul g)
  obtain ⟨T, eT⟩ : ∃ T : V →ₗ[ℂ] UnitaryConverseTheorem.L1 K l → ℂ, ∀ φ, T φ = fun y => Φ φ (UnitaryConverseTheorem.A.lA l y * jG g) :=
    ⟨LinearMap.funLeft ℂ ℂ (fun y => UnitaryConverseTheorem.A.lA l y * jG g) ∘ₗ Φ, fun _ => rfl⟩
  have cT (φ) : UnitaryConverseTheorem.IsBoundedLeviCuspForm₂ l (T φ) := by rw [eT]; exact (cuspCondition₂ φ).cb hn _
  obtain ⟨F, eF⟩ : ∃ F : UnitaryConverseTheorem.GLAdeles K n → V, ∀ x, T (F x) = fun y => Φ φ (UnitaryConverseTheorem.A.lA l y * jG (g * x)) :=
    ⟨fun x => ⟨_, st x⟩, fun x => by simp only [eT, h.tr, rt, map_mul jG, mul_assoc]⟩
  obtain eq := m.map_integral 1 T R.pr (fun f g M => R.dct _ _ M (fun k => cT (f k)) (cT g)) cb F ψ
  simp only [eF, eT ψ] at eq
  simp only [sec_eq, Function.comp_def] at ct ⊢
  have := (cuspCondition₂ φ).sm.cont
  refine eq ct (fun y => by fun_prop) (fun Ω c => ?_) fun y => by rw [h.int φ ψ μ b m cb e]; simp only [map_mul jG, mul_assoc]
  exact ((cuspCondition₂ φ).bdd hn (c.image (f := fun x => jG (g * x)) (by fun_prop))).imp fun _ k y => forall_mem_image.1 (k y)

end ArtinSoluble.X.A12.CuspidalSupportModule
