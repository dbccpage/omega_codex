import Gln.Functoriality.SmallRank.HarmonicAnalysis.UnitaryRepresentations.PeterWeyl
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
section
open MeasureTheory Filter Topology Complex Set
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
section cpt
variable {K : Type} [CommGroup K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
def UC {G : Type} [CommGroup G] [TopologicalSpace G] (χ : G →* ℂ) : Prop := Continuous χ ∧ ∀ g, ‖χ g‖ = 1
theorem norm_one (χ : K →* ℂ) (c : Continuous χ) (g : K) : ‖χ g‖ = 1 := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
  have le : ∀ g, ‖χ g‖ ≤ 1 := fun g => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M (not_le.1 h)
    have := hM (g ^ n) trivial
    rw [map_pow, norm_pow] at this; linarith
  have e : ‖χ g‖ * ‖χ g⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul]; simp
  nlinarith [le g, le g⁻¹, norm_nonneg (χ g), norm_nonneg (χ g⁻¹)]
def tr (g : K) : Module.End ℂ (K → ℂ) := LinearMap.funLeft ℂ ℂ (· * g)
theorem eig (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] (i : ∀ g, ∀ f ∈ V, tr g f ∈ V) (ne : V ≠ ⊥) :
    ∃ f ∈ V, f ≠ 0 ∧ ∀ g, ∃ c : ℂ, tr g f = c • f := by
  induction h : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih =>
  by_cases s : ∀ g, ∃ c : ℂ, ∀ f ∈ V, tr g f = c • f
  · obtain ⟨f, a, b⟩ := V.exists_mem_ne_zero_of_ne_bot ne
    exact ⟨f, a, b, fun g => (s g).imp fun c k => k f a⟩
  push Not at s
  obtain ⟨g, s⟩ := s
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 ne
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue ((tr g).restrict (i g))
  obtain ⟨⟨y, yV⟩, hy⟩ := hc.exists_hasEigenvector
  let W : Submodule ℂ (K → ℂ) := V ⊓ Module.End.eigenspace (tr g) c
  have yW : y ∈ W := ⟨yV, Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val hy.apply_eq_smul)⟩
  have lt : W < V := lt_of_le_of_ne inf_le_left fun e => by
    obtain ⟨f, a, b⟩ := s c
    exact b (Module.End.mem_eigenspace_iff.1 (e.ge a).2)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le lt.le
  obtain ⟨f, a, b⟩ := ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt lt) W (fun g' f hf => ⟨i g' f hf.1,
    Module.End.mem_eigenspace_iff.2 (by
      have := Module.End.mem_eigenspace_iff.1 hf.2
      funext x; simpa [tr, mul_right_comm x g g'] using congrFun this (x * g'))⟩)
    (fun e => hy.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 (e ▸ yW)))) rfl
  exact ⟨f, a.1, b⟩
theorem span_char (V : Submodule ℂ (K → ℂ)) [FiniteDimensional ℂ V] (i : ∀ g, ∀ f ∈ V, tr g f ∈ V)
    (c : ∀ f ∈ V, Continuous f) : V ≤ Submodule.span ℂ {f : K → ℂ | ∃ χ : K →* ℂ, UC χ ∧ f = χ} := by
  borelize K
  let μ : Measure K := Measure.haar
  induction h : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with | _ n ih =>
  by_cases ne : V = ⊥
  · simp [ne]
  obtain ⟨f, fV, f0, e⟩ := eig V i ne
  choose l e using e
  have v : ∀ g, f g = l g * f 1 := fun g => by simpa [tr] using congrFun (e g) 1
  have f1 : f 1 ≠ 0 := fun z => f0 (funext fun g => by simp [v g, z])
  let χ : K →* ℂ := ⟨⟨fun g => f g / f 1, div_self f1⟩, fun a b => by
    have := congrFun (e b) a
    simp only [tr, LinearMap.funLeft_apply, Pi.smul_apply, smul_eq_mul] at this
    show f (a * b) / f 1 = f a / f 1 * (f b / f 1)
    rw [this, v b]; field_simp⟩
  have cχ : Continuous χ := (c f fV).div_const _
  have χV : (χ : K → ℂ) ∈ V := by
    convert V.smul_mem (f 1)⁻¹ fV using 1
    funext g; simp [χ, div_eq_inv_mul]
  have it : ∀ φ ∈ V, Integrable (fun x => φ x * χ x⁻¹) μ := fun φ a =>
    ((c φ a).mul (cχ.comp continuous_inv)).integrable_of_hasCompactSupport (.of_compactSpace _)
  let W : Submodule ℂ (K → ℂ) :=
    { carrier := {φ | φ ∈ V ∧ ∫ x, φ x * χ x⁻¹ ∂μ = 0}
      add_mem' := fun a b => ⟨V.add_mem a.1 b.1, by
        simp only [Pi.add_apply, add_mul]; rw [integral_add (it _ a.1) (it _ b.1), a.2, b.2, add_zero]⟩
      zero_mem' := ⟨V.zero_mem, by simp⟩
      smul_mem' := fun r φ a => ⟨V.smul_mem r a.1, by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; rw [integral_const_mul, a.2, mul_zero]⟩ }
  have m0 : (μ.real univ : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos (isOpen_univ.measure_pos μ univ_nonempty).ne' (measure_ne_top _ _)).ne'
  have iχ : ∫ x, χ x * χ x⁻¹ ∂μ = μ.real univ := by simp only [← map_mul]; simp
  have lt : W < V := lt_of_le_of_ne (fun _ a => a.1) fun e => m0 (iχ ▸ (e.ge χV).2)
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le lt.le
  have k := ih _ (h ▸ Submodule.finrank_lt_finrank_of_lt lt) W (fun g φ a => ⟨i g φ a.1, by
    have := integral_mul_right_eq_self (μ := μ) (fun x => φ x * χ x⁻¹) g
    rw [a.2] at this
    have e : ∀ x, tr g φ x * χ x⁻¹ = χ g * (φ (x * g) * χ (x * g)⁻¹) := fun x => by
      rw [mul_left_comm, ← map_mul]; simp [tr]
    simp only [e]; rw [integral_const_mul, this, mul_zero]⟩) (fun φ a => c φ a.1) rfl
  intro φ a
  set r := (∫ x, φ x * χ x⁻¹ ∂μ) / μ.real univ
  have : φ - r • (χ : K → ℂ) ∈ W := ⟨V.sub_mem a (V.smul_mem _ χV), by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, mul_assoc]
    rw [integral_sub (it _ a) ((it _ χV).const_mul _), integral_const_mul, iχ, div_mul_cancel₀ _ m0, sub_self]⟩
  simpa using Submodule.add_mem _ (k this) (Submodule.smul_mem _ r (Submodule.subset_span ⟨χ, ⟨cχ, norm_one χ cχ⟩, rfl⟩))
theorem fourier {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] {μ : Measure X} {Ψ : X → ℂ}
    (hΨ : Integrable Ψ μ) {p : X → K} (cp : Continuous p) [SecondCountableTopology X]
    (h : ∀ χ : K →* ℂ, UC χ → ∫ x, χ (p x) * Ψ x ∂μ = 0) {f : K → ℂ} (cf : Continuous f) : ∫ x, f (p x) * Ψ x ∂μ = 0 := by
  have it : ∀ φ : K → ℂ, Continuous φ → Integrable (fun x => φ (p x) * Ψ x) μ := fun φ c => by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn c.continuousOn
    exact hΨ.bdd_mul (c.comp cp).aestronglyMeasurable (.of_forall fun x => hM _ trivial)
  have sp : ∀ φ ∈ Submodule.span ℂ {f : K → ℂ | ∃ χ : K →* ℂ, UC χ ∧ f = χ}, Continuous φ ∧ ∫ x, φ (p x) * Ψ x ∂μ = 0 := by
    intro φ a
    induction a using Submodule.span_induction with
    | mem _ a => obtain ⟨χ, u, rfl⟩ := a; exact ⟨u.1, h χ u⟩
    | zero => exact ⟨continuous_const, by simp⟩
    | add a b _ _ x y => exact ⟨x.1.add y.1, by
        simp only [Pi.add_apply, add_mul]; rw [integral_add (it _ x.1) (it _ y.1), x.2, y.2, add_zero]⟩
    | smul r a _ x => exact ⟨x.1.const_smul r, by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]; rw [integral_const_mul, x.2, mul_zero]⟩
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun e e0 => ?_)
  set N := ∫ x, ‖Ψ x‖ ∂μ
  have N0 : 0 ≤ N := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨f', c', a, b⟩ := WhittakerFunctionals.peterWeylDensity_holds K f cf (e / (N + 1)) (by positivity)
  have z := (sp f' (span_char (Submodule.span ℂ (range fun p : K × K => fun k => f' (p.1 * k * p.2))) (fun g φ k => by
      induction k using Submodule.span_induction with
      | mem _ k => obtain ⟨q, rfl⟩ := k; exact Submodule.subset_span ⟨(q.1, g * q.2), funext fun x => by simp [tr, mul_assoc]⟩
      | zero => simp
      | add a b _ _ x y => rw [map_add]; exact add_mem x y
      | smul r a _ x => rw [map_smul]; exact Submodule.smul_mem _ _ x) (fun φ k => by
      induction k using Submodule.span_induction with
      | mem _ k => obtain ⟨q, rfl⟩ := k; fun_prop
      | zero => exact continuous_const
      | add a b _ _ x y => exact x.add y
      | smul r a _ x => exact x.const_smul r) (Submodule.subset_span ⟨(1, 1), funext fun x => by simp⟩))).2
  rw [← sub_zero (∫ _, _ ∂μ), ← z, ← integral_sub (it _ cf) (it _ c'), zero_add]
  refine (norm_integral_le_of_norm_le (hΨ.norm.const_mul (e / (N + 1))) (.of_forall fun x => ?_)).trans ?_
  · rw [← sub_mul, norm_mul]; gcongr; exact (a _).le
  · rw [integral_const_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
end cpt
theorem gauss (σ t : ℝ) : ∫ y : ℝ, cexp ((σ + y * I) ^ 2 / 4) * cexp ((σ + y * I) * t) =
    ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) * cexp (-(t : ℂ) ^ 2) := by
  have := integral_cexp_quadratic (b := -(1 / 4 : ℂ)) (by norm_num) (I * (σ / 2 + t)) (σ ^ 2 / 4 + σ * t)
  rw [neg_neg] at this
  convert this using 2
  · funext y; rw [← Complex.exp_add]; congr 1; linear_combination ((y : ℂ) ^ 2 / 4) * I_sq
  · congr 1; linear_combination (-((σ : ℂ) / 2 + t) ^ 2) * I_sq
theorem mb {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {l : X → ℝ} (ml : Measurable l) {Φ : X → ℂ} {σ : ℝ}
    (h : Integrable (fun x => Φ x * cexp (σ * l x)) μ) :
    ∫ y : ℝ, cexp ((σ + y * I) ^ 2 / 4) * ∫ x, Φ x * cexp ((σ + y * I) * l x) ∂μ =
      ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) * ∫ x, Φ x * cexp (-(l x : ℂ) ^ 2) ∂μ := by
  have g : Integrable fun y : ℝ => cexp ((σ + y * I) ^ 2 / 4) := by
    have := integrable_cexp_quadratic (b := (1 / 4 : ℂ)) (by norm_num) (I * σ / 2) (σ ^ 2 / 4)
    convert this using 3 with y
    linear_combination ((y : ℂ) ^ 2 / 4) * I_sq
  have i2 := (g.mul_prod h).bdd_mul (f := fun p : ℝ × X => cexp (p.1 * I * l p.2)) (c := 1)
    (by fun_prop) (.of_forall fun p => by
      rw [show (p.1 : ℂ) * I * l p.2 = (p.1 * l p.2 : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I])
  simp only [← integral_const_mul]
  have e : ∀ (y : ℝ) x, cexp ((σ + y * I) ^ 2 / 4) * (Φ x * cexp ((σ + y * I) * l x)) =
      cexp (y * I * l x) * (cexp ((σ + y * I) ^ 2 / 4) * (Φ x * cexp (σ * l x))) := fun y x => by
    rw [add_mul, Complex.exp_add]; ring
  rw [integral_integral_swap (by simpa only [Function.uncurry_def, e] using i2)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [mul_left_comm _ (Φ x)]
  rw [integral_const_mul, gauss]
theorem am2 {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {l : X → ℝ} (ml : Measurable l) {Φ Φ' : X → ℂ}
    {a b C : ℝ} {N : ℕ} (ab : a ≤ b) {Λ : ℂ → ℂ} (d : Differentiable ℂ Λ)
    (bd : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖Λ s‖ ≤ C * (1 + |s.im|) ^ N)
    (h : Integrable (fun x => Φ x * cexp (b * l x)) μ) (h' : Integrable (fun x => Φ' x * cexp (a * l x)) μ)
    (e : ∀ s : ℂ, s.re = b → Λ s = ∫ x, Φ x * cexp (s * l x) ∂μ) (e' : ∀ s : ℂ, s.re = a → Λ s = ∫ x, Φ' x * cexp (s * l x) ∂μ) :
    ∫ x, Φ x * cexp (-(l x : ℂ) ^ 2) ∂μ = ∫ x, Φ' x * cexp (-(l x : ℂ) ^ 2) ∂μ := by
  have p0 : ((Real.pi : ℂ) / (1 / 4)) ^ (1 / 2 : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  apply mul_left_cancel₀ p0
  rw [← mb ml h, ← mb ml h']
  have dG : Differentiable ℂ fun s => cexp (s ^ 2 / 4) * Λ s := by fun_prop
  have S : CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (fun s => cexp (s ^ 2 / 4) * Λ s) a b
      (Real.exp ((a ^ 2 + b ^ 2) / 4) * |C| * ((N + 2).factorial * Real.exp 2)) :=
    ⟨dG.continuous.continuousOn, dG.differentiableOn, fun s h1 h2 => by
      have n : ‖cexp (s ^ 2 / 4)‖ = Real.exp (s.re ^ 2 / 4) * Real.exp (-s.im ^ 2 / 4) := by
        rw [norm_exp, ← Real.exp_add]; congr 1; simp [sq]; ring
      have r : s.re ^ 2 ≤ a ^ 2 + b ^ 2 := by
        rcases le_total 0 s.re with k | k <;> nlinarith [sq_nonneg a, sq_nonneg b]
      have f : (1 + |s.im|) ^ (N + 2) ≤ (N + 2).factorial * Real.exp (1 + |s.im|) := by
        have := Real.pow_div_factorial_le_exp _ (by positivity : 0 ≤ 1 + |s.im|) (N + 2)
        rwa [div_le_iff₀' (by positivity)] at this
      have x : Real.exp (-s.im ^ 2 / 4) * Real.exp (1 + |s.im|) ≤ Real.exp 2 := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [sq_abs s.im, sq_nonneg (|s.im| - 2)]
      calc _ ≤ Real.exp (s.re ^ 2 / 4) * Real.exp (-s.im ^ 2 / 4) * (|C| * (1 + |s.im|) ^ N) * (1 + |s.im|) ^ 2 := by
            rw [norm_mul, n]; gcongr; exact (bd s h1 h2).trans (by gcongr; exact le_abs_self _)
        _ = Real.exp (s.re ^ 2 / 4) * |C| * (Real.exp (-s.im ^ 2 / 4) * (1 + |s.im|) ^ (N + 2)) := by ring
        _ ≤ _ := by
          refine mul_le_mul (by gcongr) ?_ (by positivity) (by positivity)
          calc _ ≤ Real.exp (-s.im ^ 2 / 4) * ((N + 2).factorial * Real.exp (1 + |s.im|)) := by gcongr
            _ = (N + 2).factorial * (Real.exp (-s.im ^ 2 / 4) * Real.exp (1 + |s.im|)) := by ring
            _ ≤ _ := by gcongr⟩
  have := S.shift ab
  have e1 := fun y : ℝ => e (b + y * I) (by simp)
  have e2 := fun y : ℝ => e' (a + y * I) (by simp)
  simp only [← e1, ← e2]
  exact this.symm
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
section
open MeasureTheory Filter Topology Complex Set
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.GL2ConverseAnalysis
variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
structure Lat (Γ : Subgroup G) (a : ℝ → G) (l : G → ℝ) : Prop where
  fin : ∀ Q, IsCompact Q → (Q ∩ Γ : Set G).Finite
  cpt : ∃ C, IsCompact C ∧ ∀ x, ∃ γ ∈ Γ, ∃ t, γ * a t * x ∈ C
  ac : Continuous a
  am : ∀ s t, a (s + t) = a s * a t
  lc : Continuous l
  lm : ∀ x y, l (x * y) = l x + l y
  lg : ∀ γ ∈ Γ, l γ = 0
  la : ∃ D > (0 : ℝ), ∀ t, l (a t) = D * t
variable {Γ : Subgroup G} {a : ℝ → G} {l : G → ℝ} {μ : Measure G} {Ψ : G → ℂ}
theorem Lat.zp (L : Lat Γ a l) (c : ℝ) (n : ℤ) : a c ^ n = a (n * c) := by
  have z : a 0 = 1 := by simpa using L.am 0 0
  let f : Multiplicative ℝ →* G := ⟨⟨fun t => a t.toAdd, z⟩, fun s t => L.am _ _⟩
  simpa [f] using (map_zpow f (.ofAdd c) n).symm
theorem closed_of {Λ : Subgroup G} (h : ∀ Q, IsCompact Q → (Q ∩ Λ : Set G).Finite) : IsClosed (Λ : Set G) :=
  isClosed_iff_nhds.2 fun x hx => by
    obtain ⟨Q, q, xq⟩ := exists_compact_mem_nhds x
    refine ((h Q q).isClosed.closure_subset (mem_closure_iff_nhds.2 fun U hU => ?_)).2
    simpa [inter_assoc] using hx _ (inter_mem hU xq)
theorem continuous_tsum_discreteSubgroup {Λ : Subgroup G} (h : ∀ Q, IsCompact Q → (Q ∩ Λ : Set G).Finite) {b : G → ℂ} (cb : Continuous b)
    (sb : HasCompactSupport b) : Continuous fun x => ∑' γ : Λ, b (γ * x) := by
  have lf : LocallyFinite fun γ : Λ => Function.support fun x => b (γ * x) := fun x => by
    obtain ⟨Q, q, xq⟩ := exists_compact_mem_nhds x
    refine ⟨Q, xq, ((h _ (sb.isCompact.mul q.inv)).preimage Subtype.val_injective.injOn).subset ?_⟩
    rintro γ ⟨y, y1, y2⟩
    exact ⟨⟨γ * y, subset_tsupport _ y1, y⁻¹, inv_mem_inv.2 y2, by simp⟩, γ.2⟩
  have := continuous_finsum (f := fun (γ : Λ) x => b (γ * x)) (fun γ => by fun_prop) lf
  refine this.congr fun x => (tsum_eq_finsum (lf.point_finite x)).symm
theorem Lat.per (L : Lat Γ a l) (hΨ : Integrable Ψ μ)
    (h : ∀ χ : G →* ℂ, UC χ → (∀ γ ∈ Γ, χ γ = 1) → ∫ x, χ x * Ψ x ∂μ = 0) {c : ℝ} (c0 : 0 < c) {φ : G → ℂ}
    (cφ : Continuous φ) (i : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) (j : ∀ x, φ (a c * x) = φ x) : ∫ x, φ x * Ψ x ∂μ = 0 := by
  let Λ : Subgroup G := Γ ⊔ Subgroup.zpowers (a c)
  have mem : ∀ g, g ∈ Λ ↔ ∃ γ ∈ Γ, ∃ n : ℤ, γ * a (n * c) = g := fun g => by
    simp [Λ, Subgroup.mem_sup, Subgroup.mem_zpowers_iff, L.zp]
  obtain ⟨D, D0, hD⟩ := L.la
  have fin : ∀ Q, IsCompact Q → (Q ∩ Λ : Set G).Finite := fun Q q => by
    obtain ⟨M, hM⟩ := q.exists_bound_of_continuousOn L.lc.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge (M / (D * c))
    refine ((finite_Icc (-N : ℤ) N).biUnion fun n _ => ((L.fin _ (q.image (continuous_mul_const (a (n * c))⁻¹))).image
      (· * a (n * c)))).subset ?_
    rintro g ⟨g1, g2⟩
    obtain ⟨γ, k, n, rfl⟩ := (mem g).1 g2
    have := hM _ g1
    rw [L.lm, L.lg γ k, hD, zero_add, Real.norm_eq_abs, show D * (n * c) = n * (D * c) by ring, abs_mul,
      abs_of_pos (mul_pos D0 c0), ← le_div_iff₀ (mul_pos D0 c0)] at this
    have n1 : |n| ≤ N := by exact_mod_cast this.trans hN
    exact mem_biUnion (abs_le.1 n1) ⟨γ, ⟨⟨_, g1, by simp⟩, k⟩, rfl⟩
  have : IsClosed (Λ : Set G) := closed_of fin
  obtain ⟨C, hC, k⟩ := L.cpt
  have : CompactSpace (G ⧸ Λ) := ⟨((hC.mul (isCompact_Icc.image L.ac : IsCompact (a '' Icc 0 c))).image
      QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ fun q _ => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨γ, g, t, e⟩ := k x
    refine ⟨_, ⟨_, e, _, ⟨toIcoMod c0 0 (-t), Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico c0 0 (-t)), rfl⟩, rfl⟩,
      (QuotientGroup.eq.2 ((mem _).2 ⟨γ, g, -toIcoDiv c0 0 (-t), ?_⟩)).symm⟩
    have : ((-toIcoDiv c0 0 (-t) : ℤ) : ℝ) * c = t + toIcoMod c0 0 (-t) := by
      have := toIcoMod_add_toIcoDiv_zsmul c0 0 (-t)
      rw [zsmul_eq_mul] at this; push_cast; linarith
    rw [this, L.am]
    show _ = x⁻¹ * (γ * a t * x * a _)
    rw [mul_right_comm _ x, mul_comm _ x, inv_mul_cancel_left, mul_assoc]⟩
  have inv : ∀ g ∈ Λ, ∀ x, φ (g * x) = φ x := fun g hg x => by
    obtain ⟨γ, k, n, rfl⟩ := (mem g).1 hg
    rw [mul_assoc, i γ k, ← L.zp]
    clear hg
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, mul_comm _ (a c), mul_assoc, j, ih]
    | pred n ih => rw [← j, ← mul_assoc, zpow_sub_one, mul_comm _ (a c)⁻¹, mul_inv_cancel_left, ih]
  let f : G ⧸ Λ → ℂ := Quotient.lift φ fun x y e => by
    rw [← inv _ (QuotientGroup.leftRel_apply.1 e) x]; simp
  exact fourier hΨ QuotientGroup.continuous_mk (f := f) (fun χ u => h (χ.comp (QuotientGroup.mk' Λ))
    ⟨u.1.comp QuotientGroup.continuous_mk, fun g => u.2 _⟩ fun γ g => by
      show χ (γ : G ⧸ Λ) = 1
      rw [(QuotientGroup.eq_one_iff γ).2 (Subgroup.mem_sup_left g : γ ∈ Λ), map_one]) (cφ.quotient_lift _)
theorem Lat.bdd (L : Lat Γ a l) {φ : G → ℂ} (cφ : Continuous φ) (i : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) {R : ℝ}
    (s : ∀ x, φ x ≠ 0 → |l x| ≤ R) : ∃ M, ∀ x, ‖φ x‖ ≤ M := by
  obtain ⟨D, D0, hD⟩ := L.la
  have z : a 0 = 1 := by simpa using L.am 0 0
  obtain ⟨C, hC, k⟩ := L.cpt
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn L.lc.continuousOn
  obtain ⟨M, hM⟩ := (hC.mul (isCompact_Icc.image L.ac : IsCompact (a '' Icc (-((R + B) / D)) ((R + B) / D)))).exists_bound_of_continuousOn
    cφ.continuousOn
  refine ⟨max M 0, fun x => ?_⟩
  by_cases x0 : φ x = 0
  · simp [x0]
  obtain ⟨γ, g, t, e⟩ := k x
  have b := hB _ e
  rw [L.lm, L.lm, L.lg γ g, hD, zero_add, Real.norm_eq_abs] at b
  have t1 : |(-t)| ≤ (R + B) / D := by
    rw [le_div_iff₀ D0, abs_neg, ← abs_of_pos D0, ← abs_mul, abs_le]
    have := abs_le.1 b; have := abs_le.1 (s x x0); constructor <;> linarith
  have : ‖φ (γ * a t * x * a (-t))‖ ≤ M := hM _ ⟨_, e, _, ⟨-t, abs_le.1 t1, rfl⟩, rfl⟩
  rw [show γ * a t * x * a (-t) = γ * x * (a t * a (-t)) by simp only [mul_comm, mul_left_comm, mul_assoc], ← L.am,
    add_neg_cancel, z, mul_one, i γ g] at this
  exact this.trans (le_max_left _ _)
theorem Lat.inv (L : Lat Γ a l) (hΨ : Integrable Ψ μ)
    (h : ∀ χ : G →* ℂ, UC χ → (∀ γ ∈ Γ, χ γ = 1) → ∫ x, χ x * Ψ x ∂μ = 0) {φ : G → ℂ} (cφ : Continuous φ)
    (i : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) {R : ℝ} (s : ∀ x, φ x ≠ 0 → |l x| ≤ R) : ∫ x, φ x * Ψ x ∂μ = 0 := by
  obtain ⟨D, D0, hD⟩ := L.la
  have z : a 0 = 1 := by simpa using L.am 0 0
  obtain ⟨M, hM⟩ := L.bdd cφ i s
  let r : ℕ → G → ℤ := fun n x => round (l x / (D * (n + 1)))
  let P : ℕ → G → ℂ := fun n x => φ (a (-(r n x) * (n + 1)) * x)
  have key : ∀ᶠ n : ℕ in atTop, ∫ x, P n x * Ψ x ∂μ = 0 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * |R| / D)] with n hn
    have c0 : (0 : ℝ) < n + 1 := by positivity
    have dc : 4 * |R| < D * (n + 1) := by rw [div_le_iff₀ D0] at hn; nlinarith
    have u : ∀ (m : ℤ) x, |l x / (D * (n + 1)) - m| < 3 / 4 → P n x = φ (a (-m * (n + 1)) * x) := fun m x k => by
      by_cases e : r n x = m
      · simp only [P, e]
      have w : ∀ m' : ℤ, φ (a (-m' * (n + 1)) * x) ≠ 0 → |l x / (D * (n + 1)) - m'| < 1 / 4 := fun m' k => by
        have := s _ k
        rw [L.lm, hD] at this
        rw [show l x / (D * (n + 1)) - m' = (D * (-m' * (n + 1)) + l x) / (D * (n + 1)) by field_simp; ring, abs_div,
          abs_of_pos (mul_pos D0 c0), div_lt_iff₀ (mul_pos D0 c0)]
        linarith [le_abs_self R]
      have ne : ∀ p q : ℤ, |l x / (D * (n + 1)) - p| < 1 / 4 → |l x / (D * (n + 1)) - q| < 3 / 4 → p = q := fun p q x y => by
        have : |((p - q : ℤ) : ℝ)| < 1 := by
          rw [abs_lt] at *; push_cast; constructor <;> linarith [x.1, x.2, y.1, y.2]
        have : |p - q| < 1 := by exact_mod_cast this
        rw [abs_lt] at this; omega
      have a1 : φ (a (-m * (n + 1)) * x) = 0 := by_contra fun k' =>
        e (ne _ _ (w _ k') ((abs_sub_round _).trans_lt (by norm_num))).symm
      have a2 : P n x = 0 := by_contra fun k' => e (ne _ _ (w _ k') k)
      rw [a1, a2]
    refine L.per hΨ h c0 (continuous_iff_continuousAt.2 fun x => ?_) (fun γ g x => ?_) fun x => ?_
    · have o : ∀ᶠ y in 𝓝 x, |l y / (D * (n + 1)) - r n x| < 3 / 4 :=
        (((L.lc.div_const _).sub continuous_const).abs.tendsto x).eventually_lt_const ((abs_sub_round _).trans_lt (by norm_num))
      exact ContinuousAt.congr (f := fun y => φ (a (-(r n x) * (n + 1)) * y)) (by fun_prop) (o.mono fun y k => (u _ _ k).symm)
    · simp only [P, r, L.lm, L.lg γ g, zero_add]; rw [mul_left_comm, i γ g]
    · rw [u (r n x + 1) (a (n + 1) * x), ← mul_assoc, ← L.am]
      · simp only [P]; congr 3; push_cast; ring
      · rw [L.lm, hD, add_div, div_self (mul_pos D0 c0).ne']
        push_cast
        rw [show 1 + l x / (D * (n + 1)) - (r n x + 1) = l x / (D * (n + 1)) - r n x by ring]
        exact (abs_sub_round _).trans_lt (by norm_num)
  have mP : ∀ n, Measurable (P n) := fun n => by
    have : Measurable (r n) := by
      simp only [r, round_eq]; exact Int.measurable_floor.comp ((L.lc.measurable.div_const _).add_const _)
    exact cφ.measurable.comp (((measurable_of_countable fun m : ℤ => a (-m * (n + 1))).comp this).mul measurable_id)
  have lim := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun n x => P n x * Ψ x) (f := fun x => φ x * Ψ x)
    (fun x => M * ‖Ψ x‖) (fun n => (mP n).aestronglyMeasurable.mul hΨ.1) (hΨ.norm.const_mul M)
    (fun n => .of_forall fun x => by rw [norm_mul]; gcongr; exact hM _) (.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 * |l x| / D)] with n hn
      have : r n x = 0 := by
        rw [div_le_iff₀ D0] at hn
        have p : 0 < D * (n + 1) := by positivity
        refine round_eq_zero_iff.2 ⟨?_, ?_⟩
        · rw [le_div_iff₀ p]; nlinarith [neg_abs_le (l x), abs_nonneg (l x)]
        · rw [div_lt_iff₀ p]; nlinarith [le_abs_self (l x), abs_nonneg (l x)]
      simp [P, this, z])
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (key.mono fun n k => k.symm))
theorem Lat.am1 (L : Lat Γ a l) [Countable Γ] [μ.IsHaarMeasure] (hΨ : Integrable Ψ μ)
    (h : ∀ χ : G →* ℂ, UC χ → (∀ γ ∈ Γ, χ γ = 1) → ∫ x, χ x * Ψ x ∂μ = 0) {T : G → ℂ} (cT : Continuous T)
    (e : ∀ᶠ x in 𝓝 1, T x = ∑' γ : Γ, Ψ (γ * x)) : T 1 = 0 := by
  by_contra ne
  have o : ∀ᶠ x in 𝓝 (1 : G), 0 < (T x / T 1).re := by
    have : Continuous fun x => (T x / T 1).re := by fun_prop
    exact (this.tendsto 1).eventually_const_lt (by simp [ne])
  obtain ⟨U, hU, oU, u1⟩ := mem_nhds_iff.1 (o.and e)
  obtain ⟨b, b1, b0, bs, bb⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := (1 : G))) oU.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (by simpa))
  have sb : HasCompactSupport fun x => (b x : ℂ) := bs.comp_left (g := ((↑) : ℝ → ℂ)) rfl
  have cb : Continuous fun x => (b x : ℂ) := by fun_prop
  obtain ⟨R, hR⟩ := bs.isCompact.exists_bound_of_continuousOn L.lc.continuousOn
  have i : ∀ γ ∈ Γ, ∀ x, ∑' δ : Γ, (b (δ * (γ * x)) : ℂ) = ∑' δ : Γ, (b (δ * x) : ℂ) := fun γ g x => by
    simpa [mul_assoc] using (Equiv.mulRight (⟨γ, g⟩ : Γ)).tsum_eq fun δ : Γ => (b (δ * x) : ℂ)
  have s : ∀ x, ∑' δ : Γ, (b (δ * x) : ℂ) ≠ 0 → |l x| ≤ R := fun x k => by
    obtain ⟨γ, g⟩ : ∃ γ : Γ, (b (γ * x) : ℂ) ≠ 0 := by_contra fun c => k (by push Not at c; simp [c])
    simpa [L.lm, L.lg _ γ.2] using hR (γ * x) (subset_tsupport _ (by simpa using g))
  have z := L.inv hΨ h (continuous_tsum_discreteSubgroup L.fin cb sb) i s
  obtain ⟨M, hM⟩ := L.bdd (continuous_tsum_discreteSubgroup L.fin cb sb) i s
  have b1' : ∀ x, ‖(b x : ℂ)‖ ≤ 1 := fun x => by rw [norm_real, Real.norm_of_nonneg (bb x).1]; exact (bb x).2
  have it : ∀ γ : Γ, Integrable (fun x => (b (γ * x) : ℂ) * Ψ x) μ := fun γ =>
    hΨ.bdd_mul (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun x => b1' _)
  have it' : ∀ γ : Γ, Integrable (fun x => (b x : ℂ) * Ψ (γ⁻¹ * x)) μ := fun γ =>
    (hΨ.comp_mul_left _).bdd_mul cb.aestronglyMeasurable (.of_forall b1')
  have sm : Summable fun γ : Γ => ∫ x, ‖(b (γ * x) : ℂ) * Ψ x‖ ∂μ :=
    summable_of_sum_le (fun γ => integral_nonneg fun _ => norm_nonneg _) (c := ∫ x, M * ‖Ψ x‖ ∂μ) fun t => by
      rw [← integral_finsetSum _ fun γ _ => (it γ).norm]
      refine integral_mono (integrable_finsetSum _ fun γ _ => (it γ).norm) (hΨ.norm.const_mul M) fun x => ?_
      simp only [norm_mul, ← Finset.sum_mul]
      gcongr
      have f : (Function.support fun γ : Γ => b (γ * x)).Finite :=
        ((L.fin _ (bs.isCompact.image (continuous_mul_const x⁻¹))).preimage Subtype.val_injective.injOn).subset
          fun γ g => ⟨⟨_, subset_tsupport _ g, by simp⟩, γ.2⟩
      refine le_trans ?_ (hM x)
      simp only [← ofReal_tsum, norm_real, Real.norm_of_nonneg (bb _).1]
      exact ((summable_of_hasFiniteSupport f).sum_le_tsum t fun γ _ => (bb _).1).trans (le_abs_self _)
  have sh : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) (γ : Γ),
      ∫ x, F ((b (γ * x) : ℂ) * Ψ x) ∂μ = ∫ x, F ((b x : ℂ) * Ψ (γ⁻¹ * x)) ∂μ := fun F γ => by
    rw [← integral_mul_left_eq_self (fun x => F ((b x : ℂ) * Ψ (γ⁻¹ * x))) (γ : G)]; simp
  have h1 := hasSum_integral_of_summable_integral_norm it sm
  have h2 := hasSum_integral_of_summable_integral_norm it' (by simpa only [sh (‖·‖)] using sm)
  simp only [tsum_mul_right, z, sh fun x => x] at h1
  have q : ∫ x, (b x : ℂ) * T x ∂μ = 0 := by
    rw [← h2.unique h1]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases k : x ∈ U
    · simp only [tsum_mul_left, (hU k).2]
      congr 1; exact ((Equiv.inv Γ).tsum_eq fun γ : Γ => Ψ (γ * x)).symm
    · simp [b0 k]
  have c2 : Continuous fun x => b x * (T x / T 1).re := by fun_prop
  have p := c2.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) bs.mul_right (fun x => by
    by_cases k : x ∈ U
    · exact mul_nonneg (bb x).1 (hU k).1.le
    · simp [b0 k]) (x := 1) (by simp [b1 rfl, ne])
  have : ∫ x, b x * (T x / T 1).re ∂μ = (∫ x, (b x : ℂ) * T x / T 1 ∂μ).re := by
    rw [← RCLike.re_to_complex, ← integral_re (f := fun x => (b x : ℂ) * T x / T 1) (((cb.mul cT).div_const _).integrable_of_hasCompactSupport
      (by simp only [div_eq_mul_inv]; exact sb.mul_right.mul_right))]
    simp [mul_div_assoc]
  rw [this, integral_div, q] at p
  simp at p
end BaseChangeAndInduction.GL2ConverseAnalysis
end
end
