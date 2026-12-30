import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Defs
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.DualHomology
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzFiniteModel.Model
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open CategoryTheory Opposite
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Red
variable {W k : Type} [CommRing W] [Field k] (r : W →+* k)

def ResidueFieldModule₂ : ModuleCat.{0} W := (ModuleCat.restrictScalars r).obj (ModuleCat.of k k)

abbrev V (C : ChainComplex (ModuleCat.{0} W) ℕ) : ChainComplex (ModuleCat.{0} k) ℕ :=
  ((ModuleCat.extendScalars r).mapHomologicalComplex _).obj C

def E (M : ModuleCat.{0} W) : ModuleCat.{0} k := (ModuleCat.extendScalars r).obj M

def ExtendScalarsMap {M M' : ModuleCat.{0} W} (g : M' ⟶ M) : E r M' ⟶ E r M := (ModuleCat.extendScalars r).map g

variable {r}
variable {M M' : ModuleCat.{0} W}

def fwd (l : E r M →ₗ[k] k) : M ⟶ ResidueFieldModule₂ r :=
  (ModuleCat.extendRestrictScalarsAdj r).homEquiv M (ModuleCat.of k k) (ModuleCat.ofHom l : ModuleCat.of k (E r M) ⟶ ModuleCat.of k k)

abbrev one (M : ModuleCat.{0} W) (x : M) : E r M :=
  ((ModuleCat.extendRestrictScalarsAdj r).unit.app M).hom x

theorem fwd_apply (l : E r M →ₗ[k] k) (x : M) : (fwd l).hom x = l (one M x) := by
  rfl

def bwd (μ : M ⟶ ResidueFieldModule₂ r) : E r M →ₗ[k] k :=
  (((ModuleCat.extendRestrictScalarsAdj r).homEquiv M (ModuleCat.of k k)).symm μ).hom

theorem forward_backward_residueForm (μ : M ⟶ ResidueFieldModule₂ r) : fwd (bwd μ) = μ := by
  unfold fwd bwd
  exact Equiv.apply_symm_apply _ μ

theorem fwd_inj {l l' : E r M →ₗ[k] k} (h : fwd l = fwd l') : l = l' := by
  have := ((ModuleCat.extendRestrictScalarsAdj r).homEquiv M (ModuleCat.of k k)).injective h
  exact congrArg ModuleCat.Hom.hom this

theorem fwd_comp (g : M' ⟶ M) (l : E r M →ₗ[k] k) :
    fwd (l.comp (ExtendScalarsMap r g).hom) = g ≫ fwd l :=
  (ModuleCat.extendRestrictScalarsAdj r).homEquiv_naturality_left g (ModuleCat.ofHom l : ModuleCat.of k (E r M) ⟶ ModuleCat.of k k)

theorem fwd_zero : fwd (0 : E r M →ₗ[k] k) = 0 := by
  ext x; rw [fwd_apply]; rfl

theorem fwd_sub_sum {n : ℕ} (l : E r M →ₗ[k] k)
    (ls : Fin n → (E r M →ₗ[k] k)) (a : Fin n → W) :
    fwd (l - ∑ j, r (a j) • ls j) = fwd l - ∑ j, a j • fwd (ls j) := by
  ext x
  rw [ModuleCat.hom_sub, ModuleCat.hom_sum, LinearMap.sub_apply, LinearMap.sum_apply, fwd_apply, fwd_apply]
  simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, ModuleCat.hom_smul, fwd_apply]
  rfl

variable (C : ChainComplex (ModuleCat.{0} W) ℕ)

theorem next_eq (i : ℕ) : (ComplexShape.down ℕ).next i = i - 1 := by cases i <;> simp
theorem prev_eq (i : ℕ) : (ComplexShape.down ℕ).prev i = i + 1 := by simp

theorem subsingleton_iff (i : ℕ) : Subsingleton ((V r C).homology i) ↔
    ∀ μ : C.X i ⟶ ResidueFieldModule₂ r, C.d (i + 1) i ≫ μ = 0 → ∃ ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r, C.d i (i - 1) ≫ ν = μ := by
  rw [ShortComplexLinearForms.subsingleton_iff_forms (V r C) (i + 1) i (i - 1) (prev_eq i) (next_eq i)]
  change (∀ l0 : E r (C.X i) →ₗ[k] k,
      l0.comp (ExtendScalarsMap r (C.d (i + 1) i)).hom = 0 →
      ∃ ν : E r (C.X (i - 1)) →ₗ[k] k,
        ν.comp (ExtendScalarsMap r (C.d i (i - 1))).hom = l0) ↔ _
  constructor
  · intro h μ hμ
    obtain ⟨ν, hν⟩ := h (bwd μ) (fwd_inj (by
      rw [fwd_comp, forward_backward_residueForm, hμ, fwd_zero]))
    refine ⟨fwd ν, ?_⟩
    rw [← fwd_comp, ← forward_backward_residueForm μ]
    exact congrArg fwd hν
  · intro h l hl
    obtain ⟨ν, hν⟩ := h (fwd l) (by rw [← fwd_comp]; exact (congrArg fwd hl).trans fwd_zero)
    refine ⟨bwd ν, fwd_inj ?_⟩
    rw [fwd_comp, forward_backward_residueForm, hν]

theorem finite_of_forms (i : ℕ) {n : ℕ} (μs : Fin n → (C.X i ⟶ ResidueFieldModule₂ r))
    (H : ∀ μ : C.X i ⟶ ResidueFieldModule₂ r, C.d (i + 1) i ≫ μ = 0 →
      ∃ (a : Fin n → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = μ - ∑ j, a j • μs j) :
    Module.Finite k ((V r C).homology i) := by
  refine ShortComplexLinearForms.finite_of_forms (V r C) (i + 1) i (i - 1) (prev_eq i) (next_eq i) (fun j => bwd (μs j)) ?_
  change ∀ l0 : E r (C.X i) →ₗ[k] k,
      l0.comp (ExtendScalarsMap r (C.d (i + 1) i)).hom = 0 →
      ∃ (c : Fin n → k) (ν : E r (C.X (i - 1)) →ₗ[k] k),
        ν.comp (ExtendScalarsMap r (C.d i (i - 1))).hom = l0 - ∑ j, c j • bwd (μs j)
  intro l hl
  obtain ⟨a, ν, hν⟩ := H (fwd l) (by rw [← fwd_comp]; exact (congrArg fwd hl).trans fwd_zero)
  refine ⟨fun j => r (a j), bwd ν, fwd_inj ?_⟩
  rw [fwd_comp, forward_backward_residueForm, hν, fwd_sub_sum]
  simp only [forward_backward_residueForm]

theorem forms_of_finite (hr : Function.Surjective r) (i : ℕ) [Module.Finite k ((V r C).homology i)] :
    ∃ (n : ℕ) (μs : Fin n → (C.X i ⟶ ResidueFieldModule₂ r)), (∀ j, C.d (i + 1) i ≫ μs j = 0) ∧
      ∀ μ : C.X i ⟶ ResidueFieldModule₂ r, C.d (i + 1) i ≫ μ = 0 →
        ∃ (a : Fin n → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = μ - ∑ j, a j • μs j := by
  obtain ⟨n, ls, hls, H⟩ := ShortComplexLinearForms.forms_of_finite (V r C) (i + 1) i (i - 1) (prev_eq i) (next_eq i)
  change Fin n → (E r (C.X i) →ₗ[k] k) at ls
  change ∀ l, (ls l).comp (ExtendScalarsMap r (C.d (i + 1) i)).hom = 0 at hls
  change ∀ l0 : E r (C.X i) →ₗ[k] k,
      l0.comp (ExtendScalarsMap r (C.d (i + 1) i)).hom = 0 →
      ∃ (c : Fin n → k) (ν : E r (C.X (i - 1)) →ₗ[k] k),
        ν.comp (ExtendScalarsMap r (C.d i (i - 1))).hom = l0 - ∑ l, c l • ls l at H
  refine ⟨n, fun j => fwd (ls j), fun j => ?_, fun μ hμ => ?_⟩
  · rw [← fwd_comp]; exact (congrArg fwd (hls j)).trans fwd_zero
  · obtain ⟨c, ν, hν⟩ := H (bwd μ) (fwd_inj (by rw [fwd_comp, forward_backward_residueForm, hμ, fwd_zero]))
    choose a ha using fun j => hr (c j)
    refine ⟨a, fwd ν, ?_⟩
    rw [← fwd_comp, hν]
    have : (fun j => c j) = fun j => r (a j) := funext fun j => (ha j).symm
    simp only [this]
    rw [fwd_sub_sum, forward_backward_residueForm]


section Approx
variable {W k : Type} [CommRing W] [Field k] {r : W →+* k} [IsDomain W] [IsLocalRing W]
variable (C : ChainComplex (ModuleCat.{0} W) ℕ)
open Model

def ρl (r : W →+* k) : W →ₗ[W] ResidueFieldModule₂ r where
  toFun a := (show ResidueFieldModule₂ r from r a)
  map_add' a b := by change r (a + b) = r a + r b; rw [map_add]
  map_smul' a b := by change r (a * b) = r a * r b; rw [map_mul]

def ρ (r : W →+* k) : ModuleCat.of W W ⟶ ResidueFieldModule₂ r :=
  (ModuleCat.ofHom (X := W) (Y := ResidueFieldModule₂ r) (ρl r) : ModuleCat.of W W ⟶ ModuleCat.of W (ResidueFieldModule₂ r))

theorem ρ_apply (a : W) : ((ρ r).hom a : k) = r a := rfl

theorem ker_r (hr : Function.Surjective r) (a : W) : r a = 0 ↔ a ∈ IsLocalRing.maximalIdeal W := by
  have hmax : (RingHom.ker r).IsMaximal := RingHom.ker_isMaximal_of_surjective r hr
  rw [← IsLocalRing.eq_maximalIdeal hmax]
  exact (RingHom.mem_ker).symm

theorem lift_free {M : ModuleCat.{0} W} [Module.Free W M] (hr : Function.Surjective r) (μ : M ⟶ ResidueFieldModule₂ r) :
    ∃ φ : M ⟶ ModuleCat.of W W, φ ≫ ρ r = μ := by
  classical
  let b := Module.Free.chooseBasis W M
  choose c hc using fun j => hr (μ.hom (b j))
  refine ⟨ModuleCat.ofHom (b.constr W c), ?_⟩
  ext x
  change (ρl r) (b.constr W c x) = μ.hom x
  have : (ρl r).comp (b.constr W c) = μ.hom := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, Module.Basis.constr_basis]
    exact hc j
  exact LinearMap.congr_fun this x

theorem divide {M : ModuleCat.{0} W} {π : W} (hπ : IsLocalRing.maximalIdeal W = Ideal.span {π}) (hπ0 : π ≠ 0)
    (hr : Function.Surjective r) (φ : M ⟶ ModuleCat.of W W) (h : φ ≫ ρ r = 0) :
    ∃ ψ : M ⟶ ModuleCat.of W W, φ = π • ψ := by
  have hm : ∀ x, ∃ c : W, φ.hom x = π * c := by
    intro x
    have h1 : r (φ.hom x) = 0 := by
      have := congrArg (fun g : M ⟶ ResidueFieldModule₂ r => g.hom x) h
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at this
      exact this
    rw [ker_r hr, hπ, Ideal.mem_span_singleton] at h1
    obtain ⟨c, hc⟩ := h1
    exact ⟨c, hc⟩
  choose c hc using hm
  let ψl : M →ₗ[W] W :=
    { toFun := c
      map_add' := fun x y => mul_left_cancel₀ hπ0 (by rw [mul_add, ← hc, ← hc, ← hc, map_add])
      map_smul' := fun a x => mul_left_cancel₀ hπ0 (by
        rw [← hc, map_smul, hc, RingHom.id_apply, smul_eq_mul, smul_eq_mul]; ring) }
  refine ⟨ModuleCat.ofHom ψl, ?_⟩
  ext x
  change φ.hom x = π * c x
  exact hc x

theorem smul_cancel {M : ModuleCat.{0} W} {π : W} (hπ0 : π ≠ 0) {ψ : M ⟶ ModuleCat.of W W}
    (h : π • ψ = 0) : ψ = 0 := by
  ext x
  have := congrArg (fun g : M ⟶ ModuleCat.of W W => g.hom x) h
  change π * ψ.hom x = 0 at this
  exact (mul_eq_zero.1 this).resolve_left hπ0

theorem smul_ρ {M : ModuleCat.{0} W} {π : W} (hπ : IsLocalRing.maximalIdeal W = Ideal.span {π}) (hr : Function.Surjective r)
    (ψ : M ⟶ ModuleCat.of W W) : (π • ψ) ≫ ρ r = 0 := by
  ext x
  change (r (π * ψ.hom x) : k) = 0
  rw [ker_r hr, hπ]
  exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
end Approx

section Limits
variable {W : Type} [CommRing W] [IsLocalRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]


theorem partial_mem (π : W) (hπm : π ∈ (IsLocalRing.maximalIdeal W)) (c : ℕ → W) (m n : ℕ) (h : m ≤ n) :
    ∑ t ∈ Finset.range n, π ^ t * c t - ∑ t ∈ Finset.range m, π ^ t * c t ∈ (IsLocalRing.maximalIdeal W) ^ m • (⊤ : Submodule W W) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_range_succ, add_sub_right_comm]
    refine Submodule.add_mem _ ih ?_
    have : π ^ n * c n = π ^ m • (π ^ (n - m) * c n) := by
      rw [smul_eq_mul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
    rw [this]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hπm m) trivial

theorem limit_exists (π : W) (hπm : π ∈ (IsLocalRing.maximalIdeal W)) (c : ℕ → W) :
    ∃ L : W, ∀ N, L - ∑ t ∈ Finset.range N, π ^ t * c t ∈ (IsLocalRing.maximalIdeal W) ^ N • (⊤ : Submodule W W) := by
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (IsAdicComplete.toIsPrecomplete (I := (IsLocalRing.maximalIdeal W)) (M := W))
    (f := fun N => ∑ t ∈ Finset.range N, π ^ t * c t) (fun {m n} h => by
      rw [SModEq.sub_mem, ← neg_sub]
      exact Submodule.neg_mem _ (partial_mem π hπm c m n h))
  refine ⟨L, fun N => ?_⟩
  have := (SModEq.sub_mem.1 (hL N))
  rw [← neg_sub]
  exact Submodule.neg_mem _ this

theorem eq_zero_of_mem (x : W) (h : ∀ N, x ∈ (IsLocalRing.maximalIdeal W) ^ N • (⊤ : Submodule W W)) : x = 0 :=
  IsHausdorff.haus (IsAdicComplete.toIsHausdorff (I := (IsLocalRing.maximalIdeal W)) (M := W)) x (fun N => SModEq.sub_mem.2 (by simpa using h N))

theorem smul_pow_mem (π : W) (hπm : π ∈ (IsLocalRing.maximalIdeal W)) (N : ℕ) (s : W) : π ^ N * s ∈ (IsLocalRing.maximalIdeal W) ^ N • (⊤ : Submodule W W) :=
  Submodule.smul_mem_smul (Ideal.pow_mem_pow hπm N) trivial
end Limits

section Approx2
variable {W k : Type} [CommRing W] [Field k] {r : W →+* k} [IsDomain W] [IsLocalRing W]
  [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
variable (C : ChainComplex (ModuleCat.{0} W) ℕ) [∀ i, Module.Free W (C.X i)]
open Model

theorem approx (hr : Function.Surjective r) {π : W} (hπ : IsLocalRing.maximalIdeal W = Ideal.span {π})
    (hπ0 : π ≠ 0) (i : ℕ) {n : ℕ} (z : Fin n → ModelCochains C i) (hz : ∀ j, C.d (i + 1) i ≫ z j = 0)
    (H : ∀ φ : ModelCochains C i, C.d (i + 1) i ≫ φ = 0 →
      ∃ (a : Fin n → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = (φ - ∑ j, a j • z j) ≫ ρ r)
    (φ : ModelCochains C i) (hφ : C.d (i + 1) i ≫ φ = 0) :
    ∃ (a : Fin n → W) (w : ModelCochains C (i - 1)), C.d i (i - 1) ≫ w = φ - ∑ j, a j • z j := by
  classical
  have hπm : π ∈ IsLocalRing.maximalIdeal W := by rw [hπ]; exact Ideal.mem_span_singleton_self π
  let Z := {ψ : ModelCochains C i // C.d (i + 1) i ≫ ψ = 0}
  have step : ∀ ψ : Z, ∃ (a : Fin n → W) (w : ModelCochains C (i - 1)) (ψ' : Z),
      ψ.1 = ∑ j, a j • z j + C.d i (i - 1) ≫ w + π • ψ'.1 := by
    rintro ⟨ψ, hψ⟩
    obtain ⟨a, ν, hν⟩ := H ψ hψ
    obtain ⟨w, hw⟩ := lift_free hr ν
    have he : (ψ - ∑ j, a j • z j - C.d i (i - 1) ≫ w) ≫ ρ r = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hw, hν, sub_self]
    obtain ⟨ψ', hψ'⟩ := divide hπ hπ0 hr _ he
    have hc : C.d (i + 1) i ≫ ψ' = 0 := by
      apply smul_cancel hπ0
      rw [← Linear.comp_smul, ← hψ', Preadditive.comp_sub, Preadditive.comp_sub, hψ, Preadditive.comp_sum]
      simp only [Linear.comp_smul, hz, smul_zero, Finset.sum_const_zero, sub_zero]
      rw [← Category.assoc, C.d_comp_d, Limits.zero_comp, sub_zero]
    refine ⟨a, w, ⟨ψ', hc⟩, ?_⟩
    simp only
    rw [← hψ']
    abel
  choose A Wf Nx hNx using step
  let seq : ℕ → Z := fun m => Nat.rec ⟨φ, hφ⟩ (fun _ s => Nx s) m
  have seq_succ : ∀ m, seq (m + 1) = Nx (seq m) := fun m => rfl
  let SA : ℕ → Fin n → W := fun N j => ∑ t ∈ Finset.range N, π ^ t * A (seq t) j
  let SW : ℕ → ModelCochains C (i - 1) := fun N => ∑ t ∈ Finset.range N, π ^ t • Wf (seq t)
  have ident : ∀ N, φ = ∑ j, SA N j • z j + C.d i (i - 1) ≫ SW N + π ^ N • (seq N).1 := by
    intro N
    induction N with
    | zero => simp [SA, SW, seq]
    | succ N ih =>
      have e1 : ∑ j, SA (N + 1) j • z j = ∑ j, SA N j • z j + π ^ N • ∑ j, A (seq N) j • z j := by
        simp only [SA, Finset.sum_range_succ, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]
      have e2 : C.d i (i - 1) ≫ SW (N + 1) = C.d i (i - 1) ≫ SW N + π ^ N • (C.d i (i - 1) ≫ Wf (seq N)) := by
        simp only [SW, Finset.sum_range_succ, Preadditive.comp_add, Linear.comp_smul]
      rw [e1, e2, seq_succ, ih, hNx (seq N), pow_succ, mul_smul]
      simp only [smul_add]
      abel
  choose aL haL using fun j => limit_exists π hπm (fun t => A (seq t) j)
  choose wf hwf using fun x : C.X (i - 1) => limit_exists π hπm (fun t => (Wf (seq t)).hom x)
  have SWapp : ∀ N x, (SW N).hom x = ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom x := by
    intro N x; simp [SW, ModuleCat.hom_sum]
  let wl : C.X (i - 1) →ₗ[W] W :=
    { toFun := wf
      map_add' := fun x y => by
        rw [← sub_eq_zero]
        apply eq_zero_of_mem
        intro N
        have h1 := hwf (x + y) N
        have h2 := hwf x N
        have h3 := hwf y N
        have : wf (x + y) - (wf x + wf y) = (wf (x + y) - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom (x + y)) -
            (wf x - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom x) -
            (wf y - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom y) := by
          simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
        rw [this]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 h2) h3
      map_smul' := fun c x => by
        rw [← sub_eq_zero]
        apply eq_zero_of_mem
        intro N
        have h1 := hwf (c • x) N
        have h2 := hwf x N
        have : wf (c • x) - (RingHom.id W) c • wf x =
            (wf (c • x) - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom (c • x)) -
            c • (wf x - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom x) := by
          simp only [map_smul, smul_eq_mul, RingHom.id_apply]
          have hs : ∀ t ∈ Finset.range N, π ^ t * (c * (Wf (seq t)).hom x) = c * (π ^ t * (Wf (seq t)).hom x) :=
            fun t _ => by ring
          rw [mul_sub, Finset.mul_sum, Finset.sum_congr rfl hs]; ring
        rw [this]
        exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ c h2) }
  refine ⟨aL, ModuleCat.ofHom wl, ?_⟩
  ext x
  change wl ((C.d i (i - 1)).hom x) = (φ - ∑ j, aL j • z j).hom x
  rw [← sub_eq_zero]
  apply eq_zero_of_mem
  intro N
  have hx := congrArg (fun g : C.X i ⟶ ModuleCat.of W W => g.hom x) (ident N)
  simp only [ModuleCat.hom_add, ModuleCat.hom_sum, ModuleCat.hom_smul, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul] at hx
  rw [SWapp] at hx
  have key : wl ((C.d i (i - 1)).hom x) - (φ - ∑ j, aL j • z j).hom x =
      (wf ((C.d i (i - 1)).hom x) - ∑ t ∈ Finset.range N, π ^ t * (Wf (seq t)).hom ((C.d i (i - 1)).hom x)) -
      ∑ j, (SA N j - aL j) * (z j).hom x - π ^ N * (seq N).1.hom x := by
    change wf _ - _ = _
    rw [ModuleCat.hom_sub, LinearMap.sub_apply, ModuleCat.hom_sum, LinearMap.sum_apply]
    conv_lhs => rw [hx]
    simp only [ModuleCat.hom_smul, LinearMap.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
    ring
  rw [key]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (hwf _ N) (Submodule.sum_mem _ (fun j _ => ?_))) (smul_pow_mem π hπm N _)
  rw [mul_comm, ← neg_sub, mul_neg]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (haL j N))
end Approx2

namespace HomologyFiniteOfGenerators
variable {R : Type} [CommRing R] {ι : Type} {c : ComplexShape ι}

theorem finite_of_gens (K : HomologicalComplex (ModuleCat.{0} R) c) (h i j : ι) (hh : c.prev i = h)
    (hj : c.next i = j) {n : ℕ} (z : Fin n → K.X i) (hz : ∀ l, (K.d i j).hom (z l) = 0)
    (H : ∀ x, (K.d i j).hom x = 0 → ∃ (a : Fin n → R) (w : K.X h), (K.d h i).hom w = x - ∑ l, a l • z l) :
    Module.Finite R (K.homology i) := by
  subst hh hj
  refine (ShortComplexElementwise.finite_iff (K.sc i)).2 ?_
  let S := K.sc i
  let q : Fin n → (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) :=
    fun l => Submodule.Quotient.mk ⟨z l, hz l⟩
  refine Module.Finite.of_surjective (Fintype.linearCombination R q) (fun y => ?_)
  induction y using Submodule.Quotient.induction_on with | H x => ?_
  obtain ⟨a, w, hw⟩ := H x.1 x.2
  refine ⟨a, ?_⟩
  rw [Fintype.linearCombination_apply, eq_comm, ← sub_eq_zero]
  have : (∑ l, a l • q l) = Submodule.Quotient.mk (∑ l, a l • (⟨z l, hz l⟩ : LinearMap.ker S.g.hom)) := by
    simp only [q, ← Submodule.Quotient.mk_smul]
    exact (map_sum (Submodule.mkQ _) _ _).symm
  rw [this, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, ShortComplexElementwise.mem_range_toCycles]
  refine ⟨w, ?_⟩
  have e : ((x - ∑ l, a l • (⟨z l, hz l⟩ : LinearMap.ker S.g.hom)).1 : K.X i) = (show K.X i from x.1) - ∑ l, a l • z l := by
    rw [Submodule.coe_sub, Submodule.coe_sum]; rfl
  rw [e]; exact hw
end HomologyFiniteOfGenerators

section Assembly
variable {W k : Type} [CommRing W] [Field k] {r : W →+* k} [IsDomain W] [IsDiscreteValuationRing W]
  [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
variable (C : ChainComplex (ModuleCat.{0} W) ℕ) [∀ i, Module.Free W (C.X i)]
open Model

theorem coh_finite_of_gens (i : ℕ) {n : ℕ} (z : Fin n → ModelCochains C i) (hz : ∀ l, C.d (i + 1) i ≫ z l = 0)
    (H : ∀ φ : ModelCochains C i, C.d (i + 1) i ≫ φ = 0 → ∃ (a : Fin n → W) (w : ModelCochains C (i - 1)), C.d i (i - 1) ≫ w = φ - ∑ l, a l • z l) :
    Module.Finite W ((ArtinAllFields.Tr.coh W i).obj (op C)) :=
  HomologyFiniteOfGenerators.finite_of_gens ((ArtinAllFields.Tr.cochains W).obj (op C)) (i - 1) i (i + 1) (Model.prev_eq i) (Model.next_eq i) z hz H

theorem gens_of_forms (i : ℕ) {n : ℕ} (μs : Fin n → (C.X i ⟶ ResidueFieldModule₂ r)) (hμs : ∀ j, C.d (i + 1) i ≫ μs j = 0)
    (H : ∀ μ : C.X i ⟶ ResidueFieldModule₂ r, C.d (i + 1) i ≫ μ = 0 →
      ∃ (a : Fin n → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = μ - ∑ j, a j • μs j) :
    ∃ (m : ℕ) (zz : Fin m → ModelCochains C i), (∀ j, C.d (i + 1) i ≫ zz j = 0) ∧
      ∀ φ : ModelCochains C i, C.d (i + 1) i ≫ φ = 0 →
        ∃ (a : Fin m → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = (φ - ∑ j, a j • zz j) ≫ ρ r := by
  classical
  let KZ : Submodule W (C.X i ⟶ ResidueFieldModule₂ r) := LinearMap.ker (Linear.leftComp W (ResidueFieldModule₂ r) (C.d (i + 1) i))
  let KB : Submodule W (C.X i ⟶ ResidueFieldModule₂ r) := LinearMap.range (Linear.leftComp W (ResidueFieldModule₂ r) (C.d i (i - 1)))
  let T := KZ ⧸ KB.comap KZ.subtype
  have hT : Module.Finite W T := by
    refine Module.Finite.of_surjective (Fintype.linearCombination W
      (fun j => (Submodule.Quotient.mk ⟨μs j, hμs j⟩ : T))) (fun y => ?_)
    induction y using Submodule.Quotient.induction_on with | H μ => ?_
    obtain ⟨a, ν, hν⟩ := H μ.1 μ.2
    refine ⟨a, ?_⟩
    rw [Fintype.linearCombination_apply, eq_comm, ← sub_eq_zero]
    have : (∑ j, a j • (Submodule.Quotient.mk ⟨μs j, hμs j⟩ : T)) =
        Submodule.Quotient.mk (∑ j, a j • (⟨μs j, hμs j⟩ : KZ)) := by
      simp only [← Submodule.Quotient.mk_smul]
      exact (map_sum (Submodule.mkQ _) _ _).symm
    rw [this, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    refine ⟨ν, ?_⟩
    change C.d i (i - 1) ≫ ν = (μ - ∑ j, a j • (⟨μs j, hμs j⟩ : KZ)).1
    rw [hν, Submodule.coe_sub, Submodule.coe_sum]
    rfl
  have : IsNoetherian W T := isNoetherian_of_isNoetherianRing_of_finite W T
  let ZW : Submodule W (ModelCochains C i) := LinearMap.ker (Linear.leftComp W (ModuleCat.of W W) (C.d (i + 1) i))
  let g0 : ZW →ₗ[W] KZ := LinearMap.codRestrict KZ ((Linear.rightComp W (C.X i) (ρ r)).comp ZW.subtype)
    (fun φ => by
      change C.d (i + 1) i ≫ (φ.1 ≫ ρ r) = 0
      rw [← Category.assoc]
      have : C.d (i + 1) i ≫ φ.1 = 0 := φ.2
      rw [this, Limits.zero_comp])
  let Φ : ZW →ₗ[W] T := (KB.comap KZ.subtype).mkQ.comp g0
  obtain ⟨m, gg, hgg⟩ := Module.Finite.exists_fin (R := W) (M := LinearMap.range Φ)
  choose zq hzq using fun j => (gg j).2
  refine ⟨m, fun j => (zq j).1, fun j => (zq j).2, fun φ hφ => ?_⟩
  have hmem : (⟨Φ ⟨φ, hφ⟩, ⟨φ, hφ⟩, rfl⟩ : LinearMap.range Φ) ∈ Submodule.span W (Set.range gg) := by
    rw [hgg]; trivial
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun W).1 hmem
  have h0 : Φ (⟨φ, hφ⟩ - ∑ j, a j • zq j) = 0 := by
    rw [map_sub, map_sum]
    have := congrArg Subtype.val ha
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    rw [sub_eq_zero, ← this]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [map_smul, hzq j]
  have h1 := (Submodule.Quotient.mk_eq_zero _).1 (show Submodule.Quotient.mk (g0 _) = 0 from h0)
  obtain ⟨ν, hν⟩ := h1
  refine ⟨a, ν, ?_⟩
  change C.d i (i - 1) ≫ ν = _ at hν
  rw [hν]
  simp [g0, Preadditive.sum_comp, Linear.smul_comp]

theorem finiteCoh_iff_aux (hr : Function.Surjective r) : ArtinAllFields.Tr.FiniteCoh C ↔
    (∀ i, Module.Finite k ((V r C).homology i)) ∧ ∃ d, ∀ i, d ≤ i → (V r C).ExactAt i := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hπ : IsLocalRing.maximalIdeal W = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hπ0 : ϖ ≠ 0 := hϖ.ne_zero
  have hsub_exact : ∀ i, (V r C).ExactAt i ↔ Subsingleton ((V r C).homology i) := fun i => by
    rw [HomologicalComplex.exactAt_iff_isZero_homology, ModuleCat.isZero_iff_subsingleton]
  constructor
  · intro hC
    obtain ⟨p⟩ := pres_exists hC
    obtain ⟨d, hd⟩ := hC.bounded
    refine ⟨fun i => ?_, d, fun i hi => ?_⟩
    · refine finite_of_forms C i (Fin.append (fun k => p.y i k ≫ ρ r) (fun l => p.z i l ≫ ρ r)) ?_
      intro μ hμ
      obtain ⟨φ, hφ⟩ := lift_free hr μ
      have h1 : (C.d (i + 1) i ≫ φ) ≫ ρ r = 0 := by rw [Category.assoc, hφ, hμ]
      obtain ⟨ψ, hψ⟩ := divide hπ hπ0 hr _ h1
      have hψc : C.d (i + 1 + 1) (i + 1) ≫ ψ = 0 := by
        apply smul_cancel hπ0
        rw [← Linear.comp_smul, ← hψ, ← Category.assoc, C.d_comp_d, Limits.zero_comp]
      obtain ⟨a, w, hw⟩ := p.hspan (i + 1) ψ hψc
      obtain ⟨w0, hw'⟩ : ∃ w0 : ModelCochains C i, C.d (i + 1) i ≫ w0 = ∑ l, a l • p.z (i + 1) l - ψ := ⟨w, hw⟩
      have hsum : ∑ l, ϖ • (a l • p.z (i + 1) l) = ∑ l, (ϖ • a) l • p.z (i + 1) l := by
        simp [smul_smul]
      obtain ⟨β, hβ⟩ := p.hrel (i + 1) (ϖ • a) (ϖ • w0 + φ) (by
        change C.d (i + 1) i ≫ (ϖ • w0 + φ) = _
        rw [Preadditive.comp_add, Linear.comp_smul, hw', hψ, smul_sub, sub_add_cancel, Finset.smul_sum, hsum])
      have hcoc : C.d (i + 1) i ≫ (ϖ • w0 + φ - ∑ k, β k • p.y i k) = 0 := by
        rw [Preadditive.comp_sub, Preadditive.comp_add, Linear.comp_smul, hw', hψ, Preadditive.comp_sum]
        simp only [Linear.comp_smul, p.hy]
        rw [smul_sub, sub_add_cancel, sub_eq_zero, Finset.smul_sum, hsum, hβ]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
      obtain ⟨a', w'', hw''⟩ := p.hspan i _ hcoc
      refine ⟨Fin.append β a', -(w'' ≫ ρ r), ?_⟩
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [Preadditive.comp_neg, ← Category.assoc, hw'', ← hφ]
      simp only [Preadditive.sub_comp, Preadditive.add_comp, Preadditive.sum_comp, Linear.smul_comp, smul_ρ hπ hr]
      abel
    · rw [hsub_exact, subsingleton_iff]
      intro μ hμ
      obtain ⟨φ, hφ⟩ := lift_free hr μ
      have h1 : (C.d (i + 1) i ≫ φ) ≫ ρ r = 0 := by rw [Category.assoc, hφ, hμ]
      obtain ⟨ψ, hψ⟩ := divide hπ hπ0 hr _ h1
      have hψc : C.d (i + 1 + 1) (i + 1) ≫ ψ = 0 := by
        apply smul_cancel hπ0
        rw [← Linear.comp_smul, ← hψ, ← Category.assoc, C.d_comp_d, Limits.zero_comp]
      obtain ⟨ρ', hρ'⟩ := (coh_subsingleton_iff (i + 1)).1 (hd (i + 1) (by omega)) ψ hψc
      obtain ⟨ρ0, hρ''⟩ : ∃ ρ0 : ModelCochains C i, C.d (i + 1) i ≫ ρ0 = ψ := ⟨ρ', hρ'⟩
      obtain ⟨σ, hσ⟩ := (coh_subsingleton_iff i).1 (hd i hi) (φ - ϖ • ρ0)
        (by rw [Preadditive.comp_sub, Linear.comp_smul, hρ'', hψ, sub_self])
      refine ⟨σ ≫ ρ r, ?_⟩
      rw [← Category.assoc, hσ, Preadditive.sub_comp, smul_ρ hπ hr, sub_zero, hφ]
  · rintro ⟨hfin, d, hd⟩
    refine ⟨fun i => ?_, d, fun i hi => ?_⟩
    · obtain ⟨n, μs, hμs, H⟩ := @forms_of_finite _ _ _ _ r C hr i (hfin i)
      obtain ⟨m, zz, hzz, H2⟩ := gens_of_forms C i μs hμs H
      exact coh_finite_of_gens C i zz hzz (approx C hr hπ hπ0 i zz hzz H2)
    · rw [coh_subsingleton_iff]
      intro φ hφ
      have H0 : ∀ ψ : ModelCochains C i, C.d (i + 1) i ≫ ψ = 0 →
          ∃ (a : Fin 0 → W) (ν : C.X (i - 1) ⟶ ResidueFieldModule₂ r), C.d i (i - 1) ≫ ν = (ψ - ∑ j, a j • Fin.elim0 j) ≫ ρ r := by
        intro ψ hψ
        obtain ⟨ν, hν⟩ := (subsingleton_iff C i).1 ((hsub_exact i).1 (hd i hi)) (ψ ≫ ρ r)
          (by rw [← Category.assoc, hψ, Limits.zero_comp])
        exact ⟨Fin.elim0, ν, by simpa using hν⟩
      obtain ⟨a, w, hw⟩ := approx C hr hπ hπ0 i (Fin.elim0) (fun j => j.elim0) H0 φ hφ
      exact ⟨w, by simpa using hw⟩
end Assembly
end ArtinAllFieldsProofs.LefschetzFiniteModelHomology.Red
