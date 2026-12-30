import Gln.Functoriality.TensorProducts.JacquetIntegral.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanZetaIntegrals.Main
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.J.C
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R UnitaryWhittaker.SectionKernelFamily
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
section ph
open ArchimedeanWhittakerTheory.HolomorphicParameterIntegrals LocalHarmonicAnalysis.Lr
theorem localPowerFunction_add {𝕜 : Type} [RCLike 𝕜] (x y : Fin m → ℂ) (g : G 𝕜 m) : pe (x + y) g = pe x g * pe y g := by
  simp only [pe, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Pi.add_apply, mul_add, Complex.cpow_add _ _ (by exact_mod_cast (L.iwasawaDiag_pos g a).ne')]
theorem localPowerFunction_mul_compact {𝕜 : Type} [RCLike 𝕜] (x : Fin m → ℂ) (g : G 𝕜 m) {κ : G 𝕜 m} (h : κ ∈ MaximalCompactGL 𝕜 m) : pe x (g * κ) = pe x g := by
  simp only [pe, L.dI_mul_maximalCompact LocalHarmonicAnalysis.Lr.ext g h]
theorem archPowerFunction_add (d d' : Par K m) (g : ArchimedeanGL₃ K m) : ArchimedeanSphericalPower (d + d') g = ArchimedeanSphericalPower d g * ArchimedeanSphericalPower d' g := by
  simp only [ArchimedeanSphericalPower, Prod.fst_add, Prod.snd_add, Pi.add_apply, localPowerFunction_add, Finset.prod_mul_distrib]
  ring
theorem archPowerFunction_mul_compact (d : Par K m) (g : ArchimedeanGL₃ K m) {κ : ArchimedeanGL₃ K m} (h : κ ∈ ArchimedeanMaximalCompactGL K m) : ArchimedeanSphericalPower d (g * κ) = ArchimedeanSphericalPower d g := by
  have h1 : ∀ w, κ.1 w ∈ MaximalCompactGL ℝ m := fun w => h.1 w (mem_univ w)
  have h2 : ∀ w, κ.2 w ∈ MaximalCompactGL ℂ m := fun w => h.2 w (mem_univ w)
  simp only [ArchimedeanSphericalPower, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  rw [Finset.prod_congr rfl fun w _ => localPowerFunction_mul_compact (d.1 w) (g.1 w) (h1 w), Finset.prod_congr rfl fun w _ => localPowerFunction_mul_compact (d.2 w) (g.2 w) (h2 w)]
theorem flatSection_self (f : ArchimedeanGL₃ K m → ℂ) (μ : Par K m) : Fl f μ μ = f := funext fun g => by simp [Fl, archimedeanIwasawaPower_zero]
theorem flatSection_flatSection₃ (f : ArchimedeanGL₃ K m → ℂ) (μ μ' μ'' : Par K m) : Fl (Fl f μ μ') μ' μ'' = Fl f μ μ'' := funext fun g => by
  simp only [Fl]
  rw [mul_assoc, ← archPowerFunction_add]
  congr 2
  abel
theorem Fl_rt_of_mem_KI (f : ArchimedeanGL₃ K m → ℂ) (μ μ' : Par K m) {κ : ArchimedeanGL₃ K m} (h : κ ∈ ArchimedeanMaximalCompactGL K m) (g : ArchimedeanGL₃ K m) :
    Fl (SymplecticTransfer.rt κ f) μ μ' g = Fl f μ μ' (g * κ) := by
  simp only [Fl, SymplecticTransfer.rt, archPowerFunction_mul_compact _ g h]
end ph
variable {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {k : RP K → Fin m → ℕ} {c : Par K m} {f f' : ArchimedeanGL₃ K m → ℂ}
theorem kf_of {U : Submodule ℂ (ArchimedeanGL₃ K m → ℂ)} [FiniteDimensional ℂ U] (h : ∀ κ ∈ ArchimedeanMaximalCompactGL K m, SymplecticTransfer.rt κ f ∈ U) : IsMaximalCompactFinite f :=
  Submodule.finiteDimensional_of_le (S₂ := U) (Submodule.span_le.2 (by rintro _ ⟨κ, hκ, rfl⟩; exact h κ hκ))
theorem kf_add (h : IsMaximalCompactFinite f) (h' : IsMaximalCompactFinite f') : IsMaximalCompactFinite (f + f') := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := h
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f') '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := h'
  refine kf_of (U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m))) ⊔
    Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f') '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) fun κ hκ => ?_
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨κ, hκ, rfl⟩) (Submodule.subset_span ⟨κ, hκ, rfl⟩)
theorem kf_smul (t : ℂ) (h : IsMaximalCompactFinite f) : IsMaximalCompactFinite (t • f) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := h
  exact kf_of (U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) fun κ hκ =>
    Submodule.smul_mem _ t (Submodule.subset_span ⟨κ, hκ, rfl⟩)
theorem kFinite_rightTranslate (h : IsMaximalCompactFinite f) {κ : ArchimedeanGL₃ K m} (hκ : κ ∈ ArchimedeanMaximalCompactGL K m) : IsMaximalCompactFinite (SymplecticTransfer.rt κ f) := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := h
  refine kf_of (U := Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) fun κ' hκ' =>
    Submodule.subset_span ⟨κ' * κ, (ArchimedeanMaximalCompactGL K m).mul_mem hκ' hκ, funext fun g => ?_⟩
  simp only [SymplecticTransfer.rt, mul_assoc]
theorem kFinite_flatSection (h : IsMaximalCompactFinite f) (μ μ' : Par K m) : IsMaximalCompactFinite (Fl f μ μ') := by
  have : FiniteDimensional ℂ (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))) := h
  let T : (ArchimedeanGL₃ K m → ℂ) →ₗ[ℂ] (ArchimedeanGL₃ K m → ℂ) :=
    { toFun := fun u => Fl u μ μ'
      map_add' := fun u v => funext fun g => by simp only [Fl, Pi.add_apply, add_mul]
      map_smul' := fun t u => funext fun g => by simp only [Fl, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc] }
  refine kf_of (U := (Submodule.span ℂ ((fun k => SymplecticTransfer.rt k f) '' (ArchimedeanMaximalCompactGL K m : Set (ArchimedeanGL₃ K m)))).map T) fun κ hκ =>
    ⟨SymplecticTransfer.rt κ f, Submodule.subset_span ⟨κ, hκ, rfl⟩, funext fun g => Fl_rt_of_mem_KI f μ μ' hκ g⟩
theorem sect_add {μ : Par K m} (h : Sect e l μ f) (h' : Sect e l μ f') : Sect e l μ fun g => f g + f' g :=
  ⟨h.1.add h'.1, fun b g hb => by simp only [h.2 b g hb, h'.2 b g hb]; ring⟩
theorem blk_add (hc : Continuous f) (hc' : Continuous f') (h : Blk k f) (h' : Blk k f') : Blk k fun g => f g + f' g := by
  intro w i j hi hj r hr p g hp
  have ne : i ≠ j := fun q => by rw [q] at hj; omega
  have c0 : Continuous fun θ : ℝ => ((jR w (r θ) : G K m).1 * g : ArchimedeanGL₃ K m) := ((continuous_jR₂ w).comp (r_cont ne hr)).mul continuous_const
  have ce : Continuous fun θ : ℝ => Complex.exp (-(p * θ * Complex.I)) := by fun_prop
  simp only [add_mul]
  have a : Continuous fun θ : ℝ => f ((jR w (r θ) : G K m).1 * g) * Complex.exp (-(p * θ * Complex.I)) := (hc.comp c0).mul ce
  have b : Continuous fun θ : ℝ => f' ((jR w (r θ) : G K m).1 * g) * Complex.exp (-(p * θ * Complex.I)) := (hc'.comp c0).mul ce
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    h w i j hi hj r hr p g hp, h' w i j hi hj r hr p g hp, add_zero]
theorem blk_smul (t : ℂ) (h : Blk k f) : Blk k fun g => t * f g := by
  intro w i j hi hj r hr p g hp
  simp only [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  have := h w i j hi hj r hr p g hp
  simp only [mul_assoc] at this
  rw [this, mul_zero]
variable (e l k c) in
def KFiniteBlockSectionSubmodule : Submodule ℂ (ArchimedeanGL₃ K m → ℂ) where
  carrier := {f | IsKFiniteBlockSection e l k c f}
  add_mem' h h' := ⟨⟨sect_add h.1.1 h'.1.1, blk_add h.1.1.1 h'.1.1.1 h.1.2 h'.1.2⟩, kf_add h.2 h'.2⟩
  zero_mem' := ⟨⟨ArchimedeanHeightBounds.sect_zero, fun w i j _ _ r _ p g _ => by simp⟩, kf_of (U := ⊥) fun κ _ => rfl⟩
  smul_mem' t f h := ⟨⟨ArchimedeanHeightBounds.sect_smul h.1.1 t, blk_smul t h.1.2⟩, kf_smul t h.2⟩
theorem isKFiniteBlockSection_rightTranslate (h : IsKFiniteBlockSection e l k c f) {κ : ArchimedeanGL₃ K m} (hκ : κ ∈ ArchimedeanMaximalCompactGL K m) : IsKFiniteBlockSection e l k c (SymplecticTransfer.rt κ f) :=
  ⟨⟨sect_rt' h.1.1 κ, blk_right_translate h.1.2 κ⟩, kFinite_rightTranslate h.2 hκ⟩
theorem sk_tw (hk : IsDiscreteSeriesBlockData k) (h : IsKFiniteBlockSection e l k c f) (c' : Par K m) : IsKFiniteBlockSection e l k c' (FlatTwist₂ k c c' f) :=
  ⟨⟨sect_mul_Ph h.1.1 _, blk_flatTwist hk h.1.2 c c'⟩, kFinite_flatSection h.2 _ _⟩
section lim
variable {lN : Measure (ArchUnipotent K m)} [lN.IsHaarMeasure] {Θ J₀ Je : Par K m → ℂ} {c₁ : Par K m} {X X' V V' : Par K m → ArchimedeanGL₃ K m → ℂ}
  {L : ℂ → Par K m} {r : ℕ} {w w' : ArchimedeanGL₃ K m → ℂ}
def IsEntireJacquetContinuation (lN : Measure (ArchUnipotent K m)) (k : RP K → Fin m → ℕ) (Θ J₀ : Par K m → ℂ) (X V : Par K m → ArchimedeanGL₃ K m → ℂ) : Prop := (∀ g, Differentiable ℂ fun c' => V c' g) ∧
  ∀ c', bp k c' ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → ∀ g, V c' g * J₀ (bp k c') = Θ (bp k c') * Jac lN (X c') g
theorem o0_open (k : RP K → Fin m → ℕ) : IsOpen (bp k ⁻¹' BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) :=
  (isOpen_BCone₂ 0).preimage (differentiable_bp k).continuous
theorem zero_of {φ D : Par K m → ℂ} (hφ : ContinuousOn φ (bp k ⁻¹' BlockParameterCone₂ (0 : RP K → Fin m → ℕ)))
    (h1 : bp k c₁ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) (h0 : φ c₁ ≠ 0) (hD : Differentiable ℂ D)
    (hz : ∀ c', bp k c' ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ) → D c' * φ c' = 0) (c' : Par K m) : D c' = 0 :=
  ArchimedeanWhittakerTheory.idThm isOpen_univ convex_univ hD.differentiableOn (hφ.isOpen_inter_preimage (o0_open k) isOpen_compl_singleton) ⟨c₁, h1, h0⟩
    (subset_univ _) (fun x hx => (mul_eq_zero.1 (hz x hx.1)).resolve_right hx.2) c' (mem_univ _)
theorem IsEntireJacquetContinuation.uniq (N : Nrm k Θ J₀ Je c₁) (h : IsEntireJacquetContinuation lN k Θ J₀ X V) (h' : IsEntireJacquetContinuation lN k Θ J₀ X V') (c' g) : V c' g = V' c' g :=
  sub_eq_zero.1 (zero_of (φ := fun c' => J₀ (bp k c')) (D := fun c' => V c' g - V' c' g)
    (N.j0.continuousOn.comp (differentiable_bp k).continuous.continuousOn fun _ hx => hx) N.c1 N.j1 ((h.1 g).sub (h'.1 g))
    (fun x hx => by rw [sub_mul, h.2 x hx, h'.2 x hx, sub_self]) c')
theorem IsEntireJacquetContinuation.congr (h : IsEntireJacquetContinuation lN k Θ J₀ X V) (e1 : ∀ c' g, X' c' g = X c' g) : IsEntireJacquetContinuation lN k Θ J₀ X' V := by
  rwa [show X' = X from funext fun c' => funext (e1 c')]
theorem IsEntireJacquetContinuation.smul (h : IsEntireJacquetContinuation lN k Θ J₀ X V) {q : Par K m → ℂ} (hq : Differentiable ℂ q) :
    IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => q c' * X c' g) fun c' g => q c' * V c' g :=
  ⟨fun g => hq.mul (h.1 g), fun c' hc g => by rw [ArchimedeanHeightBounds.jac_smul, mul_assoc, h.2 c' hc]; ring⟩
theorem jac_add {μ : Par K m} (hμ : μ ∈ BlockParameterCone₂ (0 : RP K → Fin m → ℕ)) (h : Sect e l μ f) (h' : Sect e l μ f') (g : ArchimedeanGL₃ K m) :
    Jac lN (fun x => f x + f' x) g = Jac lN f g + Jac lN f' g := by
  obtain ⟨_, _, a⟩ := jac_pol (lN := lN) UnitaryWhittaker.jac0_holds hμ h
  obtain ⟨_, _, b⟩ := jac_pol (lN := lN) UnitaryWhittaker.jac0_holds hμ h'
  have := ArchimedeanHeightBounds.jac_lin (lN := lN) (a g).1 (b g).1 1 (-1)
  simpa using this
theorem IsEntireJacquetContinuation.add (h : IsEntireJacquetContinuation lN k Θ J₀ X V) (h' : IsEntireJacquetContinuation lN k Θ J₀ X' V') (s : ∀ c', Sect e l (bp k c') (X c'))
    (s' : ∀ c', Sect e l (bp k c') (X' c')) : IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => X c' g + X' c' g) fun c' g => V c' g + V' c' g :=
  ⟨fun g => (h.1 g).add (h'.1 g), fun c' hc g => by rw [jac_add hc (s c') (s' c'), add_mul, h.2 c' hc, h'.2 c' hc]; ring⟩
def IsJacquetTermOfOrder (lN : Measure (ArchUnipotent K m)) (k : RP K → Fin m → ℕ) (Θ J₀ : Par K m → ℂ) (L : ℂ → Par K m) (r : ℕ)
    (X : Par K m → ArchimedeanGL₃ K m → ℂ) (w : ArchimedeanGL₃ K m → ℂ) : Prop := ∃ (D : Par K m → ℂ) (V : Par K m → ArchimedeanGL₃ K m → ℂ),
  Differentiable ℂ D ∧ D (L 0) ≠ 0 ∧ IsEntireJacquetContinuation lN k Θ J₀ (fun c' g => D c' * X c' g) V ∧
  ∀ g, Tendsto (fun τ => V (L τ) g / (D (L τ) * τ ^ r)) (𝓝[≠] 0) (𝓝 (w g))
theorem ev_ne {D : Par K m → ℂ} (hL : Continuous L) (hD : Differentiable ℂ D) (h0 : D (L 0) ≠ 0) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), D (L τ) ≠ 0 ∧ τ ≠ 0 :=
  (((hD.continuous.comp hL).continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
theorem IsJacquetTermOfOrder.uniq (N : Nrm k Θ J₀ Je c₁) (hL : Continuous L) (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (h' : IsJacquetTermOfOrder lN k Θ J₀ L r X w') : w = w' := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  obtain ⟨D', V', d', d0', p', t'⟩ := h'
  have u := (p.smul d').uniq N ((p'.smul d).congr fun c' g => by ring)
  refine funext fun g => tendsto_nhds_unique (t g) ((t' g).congr' ?_)
  filter_upwards [ev_ne hL d d0, ev_ne hL d' d0'] with τ a b
  have := u (L τ) g
  have t0 := pow_ne_zero r a.2
  have a1 := a.1
  have b1 := b.1
  field_simp
  linear_combination -this
theorem IsJacquetTermOfOrder.congr (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (e1 : ∀ c' g, X' c' g = X c' g) (e2 : ∀ g, w' g = w g) : IsJacquetTermOfOrder lN k Θ J₀ L r X' w' := by
  rwa [show X' = X from funext fun c' => funext (e1 c'), show w' = w from funext e2]
theorem IsJacquetTermOfOrder.smul (hL : Continuous L) (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) {q : Par K m → ℂ} (hq : Differentiable ℂ q) :
    IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => q c' * X c' g) fun g => q (L 0) * w g := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  refine ⟨D, _, d, d0, (p.smul hq).congr fun c' g => by ring, fun g => ?_⟩
  have a : Tendsto (fun τ => q (L τ)) (𝓝[≠] 0) (𝓝 (q (L 0))) :=
    (hq.continuous.comp hL).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (a.mul (t g)).congr fun τ => by ring
theorem IsJacquetTermOfOrder.add (hL : Continuous L) (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (h' : IsJacquetTermOfOrder lN k Θ J₀ L r X' w') (s : ∀ c', Sect e l (bp k c') (X c'))
    (s' : ∀ c', Sect e l (bp k c') (X' c')) : IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => X c' g + X' c' g) fun g => w g + w' g := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  obtain ⟨D', V', d', d0', p', t'⟩ := h'
  refine ⟨fun c' => D c' * D' c', _, d.mul d', mul_ne_zero d0 d0', (((p.smul d').add (p'.smul d)
    (fun c' => ArchimedeanHeightBounds.sect_smul (ArchimedeanHeightBounds.sect_smul (s c') _) _) fun c' => ArchimedeanHeightBounds.sect_smul (ArchimedeanHeightBounds.sect_smul (s' c') _) _)).congr
    fun c' g => by ring, fun g => ((t g).add (t' g)).congr' ?_⟩
  filter_upwards [ev_ne hL d d0, ev_ne hL d' d0'] with τ a b
  have t0 := pow_ne_zero r a.2
  have a1 := a.1
  have b1 := b.1
  field_simp
theorem IsJacquetTermOfOrder.zero : IsJacquetTermOfOrder lN k Θ J₀ L r (fun _ _ => 0) fun _ => 0 :=
  ⟨fun _ => 1, fun _ _ => 0, differentiable_const _, one_ne_zero, ⟨fun _ => differentiable_const _, fun c' _ g => by simp [Jac]⟩,
    fun g => by simp⟩
theorem sect_sum {ι : Type} (s : Finset ι) {μ : Par K m} {Y : ι → ArchimedeanGL₃ K m → ℂ} (h : ∀ i, Sect e l μ (Y i)) :
    Sect e l μ fun g => ∑ i ∈ s, Y i g :=
  ⟨continuous_finsetSum _ fun i _ => (h i).1, fun b g hb => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (h i).2 b g hb⟩
theorem IsJacquetTermOfOrder.sum (hL : Continuous L) {ι : Type} (s : Finset ι) {Y : ι → Par K m → ArchimedeanGL₃ K m → ℂ} {v : ι → ArchimedeanGL₃ K m → ℂ}
    (h : ∀ i, IsJacquetTermOfOrder lN k Θ J₀ L r (Y i) (v i)) (hs : ∀ i c', Sect e l (bp k c') (Y i c')) :
    IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => ∑ i ∈ s, Y i c' g) fun g => ∑ i ∈ s, v i g := by
  induction s using Finset.induction_on with
  | empty => simpa using IsJacquetTermOfOrder.zero
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).add hL ih (hs a) fun c' => sect_sum t fun i => hs i c'
theorem IsJacquetTermOfOrder.rt (h : IsJacquetTermOfOrder lN k Θ J₀ L r X w) (x : ArchimedeanGL₃ K m) : IsJacquetTermOfOrder lN k Θ J₀ L r (fun c' g => X c' (g * x)) fun g => w (g * x) := by
  obtain ⟨D, V, d, d0, p, t⟩ := h
  exact ⟨D, fun c' g => V c' (g * x), d, d0, ⟨fun g => p.1 _, fun c' hc g => by
    rw [p.2 c' hc, ← jac_rt']⟩, fun g => t _⟩
end lim
end FontaineMazurTheory.J.C
