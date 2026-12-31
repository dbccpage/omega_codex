import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.Means

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
open Filter Topology Nil
open scoped BoundedContinuousFunction ComplexConjugate

section mean
variable {Γ : Type} [AddCommGroup Γ]

theorem hasMean_translate_sub {f : Γ → ℝ} (hf : Bounded f) (a : Γ) :
    HasMean (fun y => f (y + a) - f y) 0 := by
  intro ε hε
  obtain ⟨C, hC⟩ := hf
  obtain ⟨n, hn⟩ := exists_nat_ge ((C + C) / ε)
  refine ⟨⟨Fin (n + 1), fun i => (i : ℕ) • a⟩, fun y => ?_⟩
  have : ∑ i : Fin (n + 1), (f (y + (i : ℕ) • a + a) - f (y + (i : ℕ) • a)) = f (y + (n + 1) • a) - f y := by
    simpa only [Finset.sum_range, succ_nsmul, add_assoc, zero_smul, add_zero] using
      Finset.sum_range_sub (fun i => f (y + i • a)) (n + 1)
  simp only [Sample.avg_eq, this, sub_zero, norm_div, Fintype.card_fin, Real.norm_natCast]
  rw [div_le_iff₀ (by positivity)] at hn ⊢
  exact (norm_sub_le_of_le (hC _) (hC _)).trans (by push_cast; linarith)

variable (Γ) in
theorem exists_invariant : ∃ l : Ultrafilter (Sample Γ), ∀ (f : Γ → ℝ) (c : ℝ) (a : Γ), Bounded f →
    Tendsto (fun A : Sample Γ => A.avg f) l (𝓝 c) →
      Tendsto (fun A : Sample Γ => A.avg fun y => f (y + a)) l (𝓝 c) := by
  let s (B : Sample Γ) := {A : Sample Γ | ∀ (f : Γ → ℝ) c ε, B.Approx f c ε → A.Approx f c ε}
  have : Nonempty (Sample Γ) := ⟨⟨Unit, 0⟩⟩
  have : (⨅ B, 𝓟 (s B)).NeBot := iInf_neBot_of_directed
    (fun A B => ⟨A.conv B, principal_mono.2 fun _ H f c ε h => H f c ε (h.conv_right B),
      principal_mono.2 fun _ H f c ε h => H f c ε (h.conv_left A)⟩)
    fun B => principal_neBot_iff.2 ⟨B, fun _ _ _ h => h⟩
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (⨅ B, 𝓟 (s B))
  refine ⟨l, fun f c a hf h => ?_⟩
  have : Tendsto (fun A : Sample Γ => A.avg fun y => f (y + a) - f y) l (𝓝 0) := by
    refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε hε => ?_
    obtain ⟨B, hB⟩ := hasMean_translate_sub hf a ε hε
    filter_upwards [hl (mem_iInf_of_mem B (mem_principal_self _))] with A hA
    simpa using hA (fun y => f (y + a) - f y) 0 ε hB 0
  simpa [Sample.avg_sub] using this.add h

variable (Γ) in
def banach : Ultrafilter (Sample Γ) := (exists_invariant Γ).choose

end mean

variable {X : Type} [NormedAddCommGroup X]

def meanInner (f g : X →ᵇ ℂ) : ℂ := limUnder (banach X) fun A : Sample X => A.avg fun x => conj (f x) * g x

theorem tendsto_meanInner (f g : X →ᵇ ℂ) :
    Tendsto (fun A : Sample X => A.avg fun x => conj (f x) * g x) (banach X) (𝓝 (meanInner f g)) := by
  obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖star f * g‖).ultrafilter_le_nhds'
    ((banach X).map fun A => A.avg fun x => conj (f x) * g x) (Ultrafilter.mem_map.2 (univ_mem' fun A =>
      mem_closedBall_zero_iff.2 (A.norm_avg_le fun _ => (star f * g).norm_coe_le_norm _)))
  exact tendsto_nhds_limUnder ⟨c, hc⟩

theorem tendsto_meanInner_self (f : X →ᵇ ℂ) :
    Tendsto (fun A : Sample X => A.avg fun x => ‖f x‖ ^ 2) (banach X) (𝓝 (meanInner f f).re) := by
  refine ((Complex.reCLM.continuous.tendsto _).comp (tendsto_meanInner f f)).congr fun A => ?_
  rw [Function.comp_apply, A.map_avg]
  simp [Complex.sq_norm, Complex.normSq_apply]

variable (X) in
def PreBesicovitch : Type := X →ᵇ ℂ

instance instAddCommGroupPreBesicovitch : AddCommGroup (PreBesicovitch X) := inferInstanceAs (AddCommGroup (X →ᵇ ℂ))

instance instModuleComplexPreBesicovitch : Module ℂ (PreBesicovitch X) := inferInstanceAs (Module ℂ (X →ᵇ ℂ))

def PreBesicovitch.equiv : PreBesicovitch X ≃ₗ[ℂ] X →ᵇ ℂ := .refl _ _

abbrev PreBesicovitch.core : PreInnerProductSpace.Core ℂ (PreBesicovitch X) where
  inner f g := meanInner (equiv f) (equiv g)
  conj_inner_symm f g := tendsto_nhds_unique (tendsto_meanInner _ _).star
    ((tendsto_meanInner _ _).congr fun A => by simp [A.map_avg (starRingEnd ℂ), mul_comm])
  re_inner_nonneg f := ge_of_tendsto' (tendsto_meanInner_self _) fun A => A.le_avg fun _ => sq_nonneg _
  add_left f g h := tendsto_nhds_unique (tendsto_meanInner _ _)
    (((tendsto_meanInner _ _).add (tendsto_meanInner _ _)).congr fun A => by simp [add_mul, A.avg_add])
  smul_left f g c := tendsto_nhds_unique (tendsto_meanInner _ _)
    (((tendsto_meanInner _ _).const_mul _).congr fun A => by simp [mul_assoc, A.avg_const_mul])

instance instSeminormedAddCommGroupPreBesicovitch : SeminormedAddCommGroup (PreBesicovitch X) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := PreBesicovitch.core)

instance instInnerProductSpaceComplexPreBesicovitch : InnerProductSpace ℂ (PreBesicovitch X) := .ofCore PreBesicovitch.core

theorem PreBesicovitch.tendsto_sq (f : X →ᵇ ℂ) :
    Tendsto (fun A : Sample X => A.avg fun x => ‖f x‖ ^ 2) (banach X) (𝓝 (‖equiv.symm f‖ ^ 2)) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact tendsto_meanInner_self f

def toHilbert : (X →ᵇ ℂ) →L[ℂ] UniformSpace.Completion (PreBesicovitch X) :=
  UniformSpace.Completion.toComplL ∘L PreBesicovitch.equiv.symm.toLinearMap.mkContinuous 1 fun f => by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    exact le_of_tendsto' (PreBesicovitch.tendsto_sq f) fun A => A.avg_le fun _ =>
      pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm _) 2

theorem tendsto_toHilbert (f : X →ᵇ ℂ) (a : X) :
    Tendsto (fun A : Sample X => A.avg fun x => ‖f (x + a)‖ ^ 2) (banach X) (𝓝 (‖toHilbert f‖ ^ 2)) := by
  rw [show ‖toHilbert f‖ = ‖PreBesicovitch.equiv.symm f‖ from UniformSpace.Completion.norm_coe _]
  exact (exists_invariant X).choose_spec (‖f ·‖ ^ 2) _ a
    ((Bounded.norm ⟨_, f.norm_coe_le_norm⟩).map (continuous_pow 2)) (PreBesicovitch.tendsto_sq f)

theorem norm_toHilbert_eq {f g : X →ᵇ ℂ} (a : X) (h : ∀ x, ‖g x‖ = ‖f (x + a)‖) :
    ‖toHilbert g‖ = ‖toHilbert f‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (tendsto_nhds_unique (tendsto_toHilbert g 0)
    (by simpa only [add_zero, h] using tendsto_toHilbert f a))

theorem eq_zero_of_toHilbert {f : X →ᵇ ℂ} {C : Set X} (hC : IsCompact C)
    (h : ∀ x, ∃ c ∈ C, ∀ a, ‖f (x + a)‖ = ‖f (c + a)‖) (h0 : toHilbert f = 0) : f = 0 := by
  ext x₀
  by_contra hx
  obtain ⟨ε, hε, hεx⟩ := exists_between (pow_pos (norm_pos_iff.2 hx) 2)
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover (fun a => {c | ε < ‖f (c + a)‖ ^ 2})
    (fun a => isOpen_lt continuous_const (by fun_prop)) fun c _ => Set.mem_iUnion.2 ⟨x₀ - c, by simpa⟩
  have : ε ≤ ∑ _ ∈ s, ‖toHilbert f‖ ^ 2 := by
    refine ge_of_tendsto' (tendsto_finsetSum s fun a _ => tendsto_toHilbert f a) fun A => ?_
    rw [← A.avg_sum]
    refine A.le_avg fun i => ?_
    obtain ⟨c, hc, e⟩ := h (A.pt i)
    obtain ⟨a, ha, hca⟩ := Set.mem_iUnion₂.1 (hs hc)
    simp only [e]
    exact (le_of_lt hca).trans (Finset.single_le_sum (fun a _ => sq_nonneg ‖f (c + a)‖) ha)
  simp [h0, hε.not_ge] at this

end MainClauses.AnabelianReciprocity.Forms.Theta.Leaves
