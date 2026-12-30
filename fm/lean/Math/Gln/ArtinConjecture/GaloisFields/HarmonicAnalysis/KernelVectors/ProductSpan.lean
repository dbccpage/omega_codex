import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.KernelVectors.TensorBasis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open MeasureTheory Complex Matrix
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section
open ArtinGalois.BalanceStatements
namespace ArtinGaloisProofs.A6Kern

lemma rank_factor {M N N' : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup N'] [Module ℂ N'] [FiniteDimensional ℂ N'] (f : M →ₗ[ℂ] N) (g : M →ₗ[ℂ] N')
    (h : LinearMap.ker g ≤ LinearMap.ker f) : Module.finrank ℂ (LinearMap.range f) ≤ Module.finrank ℂ N' := by
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := LinearMap.finrank_range_add_finrank_ker g
  have h3 := Submodule.finrank_mono h
  have h4 := Submodule.finrank_le (LinearMap.range g)
  omega

lemma rank_le {X I : Type} [Fintype I] {d : ℕ} (k : X → EuclideanSpace ℂ (Fin d)) (𝒲 : Submodule ℂ (I → X → ℂ))
    [Module.Finite ℂ 𝒲] (wt : Fin d → ℝ) (y : ℝ) (T : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ T]
    (hT : ∀ a, y ≤ wt a → ∀ w ∈ 𝒲, ∀ t, (fun x => conj (k x a * w t x)) ∈ T) :
    Module.finrank ℂ (Submodule.map (Submodule.span ℂ {u | ∃ x', ∃ w ∈ 𝒲, u = tens (k x') fun s => w s x'}).starProjection.toLinearMap
      (Submodule.span ℂ {v | ∃ a t, y ≤ wt a ∧ v = EuclideanSpace.single (a, t) 1})) ≤ Module.finrank ℂ 𝒲 * Module.finrank ℂ T := by
  set S := Submodule.span ℂ {u | ∃ x', ∃ w ∈ 𝒲, u = tens (k x') fun s => w s x'} with hS
  set A := Submodule.span ℂ {v : EuclideanSpace ℂ (Fin d × I) | ∃ a t, y ≤ wt a ∧ v = EuclideanSpace.single (a, t) 1} with hAd
  set b := Module.finBasis ℂ 𝒲
  set D' := Module.finrank ℂ 𝒲
  let Ψ0 : EuclideanSpace ℂ (Fin d × I) →ₗ[ℂ] (Fin D' → X → ℂ) :=
    { toFun := fun v r x => ∑ p, conj (k x p.1 * (b r : I → X → ℂ) p.2 x) * v p
      map_add' := by intro u v; funext r x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by intro c v; funext r x; simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring }
  have hA : ∀ v ∈ A, ∀ p : Fin d × I, ¬ y ≤ wt p.1 → v p = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, t, ha, rfl⟩ := hx
      intro p hp
      have : p ≠ (a, t) := by rintro rfl; exact hp ha
      simp [EuclideanSpace.single_apply, this]
    | zero => intro p _; simp
    | add x z _ _ hx hz => intro p hp; simp [hx p hp, hz p hp]
    | smul c x _ hx => intro p hp; simp [hx p hp]
  have hmemT : ∀ v ∈ A, ∀ r, Ψ0 v r ∈ T := by
    intro v hv r
    have : Ψ0 v r = ∑ p, v p • (fun x => conj (k x p.1 * (b r : I → X → ℂ) p.2 x)) := by
      funext x; simp [Ψ0, Finset.sum_apply, mul_comm]
    rw [this]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hp : y ≤ wt p.1
    · exact Submodule.smul_mem _ _ (hT p.1 hp _ (b r).2 p.2)
    · rw [hA v hv p hp, zero_smul]; exact Submodule.zero_mem _
  let Ψ : A →ₗ[ℂ] (Fin D' → T) := LinearMap.pi fun r =>
    ((LinearMap.proj r).comp (Ψ0.comp A.subtype)).codRestrict T (fun v => hmemT v v.2 r)
  have hker : LinearMap.ker Ψ ≤ LinearMap.ker (S.starProjection.toLinearMap.comp A.subtype) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h0 : ∀ r, Ψ0 v r = 0 := fun r => congrArg Subtype.val (congrFun hv r)
    have hperp : (v : EuclideanSpace ℂ (Fin d × I)) ∈ Sᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨x', w, hw, rfl⟩ := hx
        have hw' : (⟨w, hw⟩ : 𝒲) = ∑ r, (b.repr ⟨w, hw⟩ r) • b r := (b.sum_repr _).symm
        set cr := b.repr ⟨w, hw⟩ with hcr
        have hw2 : w = ∑ r, cr r • (b r : I → X → ℂ) := by
          have := congrArg Subtype.val hw'
          rw [Submodule.coe_sum] at this
          simpa only [Submodule.coe_smul] using this
        have hwx : ∀ p : Fin d × I, w p.2 x' = ∑ r, cr r * (b r : I → X → ℂ) p.2 x' := by
          intro p
          have := congrFun (congrFun hw2 p.2) x'
          rw [this]; simp [Finset.sum_apply]
        have hin : inner ℂ (tens (k x') fun s => w s x') (v : EuclideanSpace ℂ (Fin d × I)) =
            ∑ p : Fin d × I, conj (k x' p.1 * w p.2 x') * (v : EuclideanSpace ℂ (Fin d × I)) p := by
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          simp [tens, mul_comm]
        have : inner ℂ (tens (k x') fun s => w s x') (v : EuclideanSpace ℂ (Fin d × I)) =
            ∑ r, conj (cr r) * Ψ0 v r x' := by
          rw [hin]
          simp_rw [hwx, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
          show _ = ∑ r, conj (cr r) * ∑ p : Fin d × I, conj (k x' p.1 * (b r : I → X → ℂ) p.2 x') * (v : EuclideanSpace ℂ (Fin d × I)) p
          simp_rw [Finset.mul_sum, map_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring
        rw [this]; simp [h0]
      | zero => simp
      | add x z _ _ hx hz => rw [inner_add_left, hx, hz, add_zero]
      | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, ContinuousLinearMap.coe_coe]
    rw [Submodule.starProjection_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr hperp]; rfl
  have hrange : Submodule.map S.starProjection.toLinearMap A = LinearMap.range (S.starProjection.toLinearMap.comp A.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  rw [hrange]
  refine (rank_factor _ Ψ hker).trans ?_
  rw [Module.finrank_pi_fintype]; simp

section pm
variable {V : Type} [Fintype V] {G : V → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)] [∀ v, CompactSpace (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, OpensMeasurableSpace (G v)]
  {μ : ∀ v, Measure (G v)} [∀ v, IsProbabilityMeasure (μ v)] {E : ∀ v, ℕ → Submodule ℂ (G v → ℂ)} {L L₂ : ℕ}
  {d d₂ : V → ℕ} {e : ∀ v, Fin (d v) → G v → ℂ} {j : ∀ v, Fin (d v) → ℕ} {ε : ∀ v, Fin (d₂ v) → G v → ℂ} {ι : ∀ v, Fin (d₂ v) → ℕ}

lemma prod_mem (hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d₂ v) (ε v) (ι v)) (g : ∀ v, G v → ℂ) (m : V → ℕ) (hm : ∀ v, m v ≤ L₂)
    (hg : ∀ v, g v ∈ E v (m v)) (B : Set (∀ v, Fin (d₂ v))) (hB : ∀ β, (∀ v, ι v (β v) ≤ m v) → β ∈ B) :
    (fun x => ∏ v, g v (x v)) ∈ Submodule.span ℂ (tb ε '' B) := by
  set cf : ∀ v, Fin (d₂ v) → ℂ := fun v b => ∫ y, g v y * conj (ε v b y) ∂μ v with hcf
  have hexp : ∀ v y, g v y = ∑ b, cf v b * ε v b y := by
    intro v y
    have := congrFun ((hgb₂ v).expand (hm v) (hg v)).1 y
    conv_lhs => rw [this]
    simp [Finset.sum_apply, hcf]
  have hz : ∀ v b, m v < ι v b → cf v b = 0 := fun v b h => ((hgb₂ v).expand (hm v) (hg v)).2 b h
  have : (fun x => ∏ v, g v (x v)) = ∑ β, (∏ v, cf v (β v)) • tb ε β := by
    funext x; simp_rw [hexp]; rw [Fintype.prod_sum]
    simp [Finset.sum_apply, tb, Finset.prod_mul_distrib]
  rw [this]; refine Submodule.sum_mem _ fun β _ => ?_
  by_cases hβ : ∀ v, ι v (β v) ≤ m v
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, hB β hβ, rfl⟩)
  · push Not at hβ; obtain ⟨v, hv⟩ := hβ
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (hz v _ hv), zero_smul]; exact Submodule.zero_mem _

lemma deg_le_ceil {q : V → ℕ} (hq : ∀ v, 2 ≤ q v) (j' : V → ℕ) (Y : ℝ) (hY : ((∏ v, q v ^ j' v : ℕ) : ℝ) ≤ Y) (v : V) :
    j' v ≤ ⌈Y⌉₊ := by
  have h1 : q v ^ j' v ≤ ∏ w, q w ^ j' w :=
    Finset.single_le_prod' (f := fun w => q w ^ j' w) (fun w _ => Nat.one_le_pow _ _ (by have := hq w; omega)) (Finset.mem_univ v)
  have h2 : j' v < 2 ^ j' v := Nat.lt_two_pow_self
  have h3 : 2 ^ j' v ≤ q v ^ j' v := Nat.pow_le_pow_left (hq v) _
  have h4 : ((j' v : ℕ) : ℝ) ≤ Y := le_trans (by exact_mod_cast (h2.trans_le (h3.trans h1)).le) hY
  exact Nat.cast_le.mp (h4.trans (Nat.le_ceil Y))

lemma tensorBasis_mul_conj_mem_span (q : V → ℕ) (hq : ∀ v, 2 ≤ q v) (hgb : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L (d v) (e v) (j v))
    (hgb₂ : ∀ v, IsGradedOrthonormalBasis (μ v) (E v) L₂ (d₂ v) (ε v) (ι v))
    (hmul : ∀ v k k', ∀ f ∈ E v k, ∀ f' ∈ E v k', f * f' ∈ E v (k + k')) (hcj : ∀ v k, ∀ f ∈ E v k, star f ∈ E v k)
    (Y : ℝ) (hL : L + ⌈Y⌉₊ ≤ L₂) (α : ∀ v, Fin (d v)) (u : (∀ v, G v) → ℂ) (hu : u ∈ BoundedLengthSpan q E Y) :
    (fun x => tb e α x * conj (u x)) ∈ Submodule.span ℂ (tb ε '' {β | (len q ι β : ℝ) ≤ len q j α * Y}) := by
  induction hu using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨j', f, hf, hl, rfl⟩ := hF
    have hm : ∀ v, j v (α v) + j' v ≤ L₂ := fun v => by
      have := ((hgb v).deg (α v)).1; have := deg_le_ceil hq j' Y hl v; omega
    have key := prod_mem hgb₂ (fun v => e v (α v) * star (f v)) (fun v => j v (α v) + j' v) hm
      (fun v => hmul v _ _ _ ((hgb v).deg (α v)).2 _ (hcj v _ _ (hf v))) {β | (len q ι β : ℝ) ≤ len q j α * Y} (by
        intro β hβ
        show (len q ι β : ℝ) ≤ len q j α * Y
        have h1 : len q ι β ≤ ∏ v, q v ^ (j v (α v) + j' v) :=
          Finset.prod_le_prod' fun v _ => Nat.pow_le_pow_right (by have := hq v; omega) (hβ v)
        have h2 : ∏ v, q v ^ (j v (α v) + j' v) = len q j α * ∏ v, q v ^ j' v := by
          simp only [len, pow_add, Finset.prod_mul_distrib]
        rw [h2] at h1
        calc (len q ι β : ℝ) ≤ ((len q j α * ∏ v, q v ^ j' v : ℕ) : ℝ) := by exact_mod_cast h1
          _ = len q j α * ((∏ v, q v ^ j' v : ℕ) : ℝ) := by push_cast; ring
          _ ≤ len q j α * Y := mul_le_mul_of_nonneg_left hl (by positivity))
    convert key using 1
    funext x; simp [tb, map_prod, Finset.prod_mul_distrib]
  | zero => simp only [Pi.zero_apply, map_zero, mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have : (fun x => tb e α x * conj ((a + b) x)) = (fun x => tb e α x * conj (a x)) + (fun x => tb e α x * conj (b x)) := by
      funext x; simp [mul_add]
    rw [this]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    have : (fun x => tb e α x * conj ((c • a) x)) = conj c • (fun x => tb e α x * conj (a x)) := by
      funext x; simp; ring
    rw [this]; exact Submodule.smul_mem _ _ ha

end pm

end ArtinGaloisProofs.A6Kern
