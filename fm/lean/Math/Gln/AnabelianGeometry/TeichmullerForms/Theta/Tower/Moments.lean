import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Forms
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.DensityZeroMixtures
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Tower.Periods
import Gln.AnabelianGeometry.TeichmullerForms.Theta.LagrangianHalf.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Half MeasureTheory Nil Set Siegel Topology Transfer
open scoped Pointwise

theorem denseRange_embedding (σ : Qbar →+* ℂ) : DenseRange σ := by
  obtain h | h := Complex.subfield_eq_of_closed σ.fieldRange.isClosed_topologicalClosure
  · obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Qbar) two_pos
    obtain ⟨r, hr⟩ := h.le (σ.fieldRange.le_topologicalClosure ⟨i, rfl⟩)
    have : r ^ 2 = -1 := Complex.ofRealHom.injective (by rw [map_pow, hr, ← map_pow, hi]; simp)
    nlinarith
  · exact fun x => h.ge (Subfield.mem_top x)

theorem isDominated_of_algebraic {V : Type} {n : ℕ} {K : Set (V → ℂ)} {C : ℝ} {F : (Fin n → V) → ℂ}
    (σ : Qbar →+* ℂ) (hK : IsCompact K) (h : ∀ (s : Finset (Fin n → V)) (c : (Fin n → V) → Qbar),
      (∀ ϑ ∈ K, ‖∑ y ∈ s, σ (c y) * tensorPower n ϑ y‖ ≤ 2) → ‖∑ y ∈ s, σ (c y) * F y‖ ≤ C) :
    IsDominated K C F := fun s c hc => by
  by_contra! hn
  have h1 : ∀ᶠ c in 𝓝 c, ∀ ϑ ∈ K, ‖∑ y ∈ s, c y * tensorPower n ϑ y‖ ≤ 2 :=
    hK.eventually_forall_of_forall_eventually fun ϑ hϑ => Tendsto.eventually_le_const
      ((hc ϑ hϑ).trans_lt one_lt_two) (Continuous.tendsto' (by unfold tensorPower; fun_prop) _ _ rfl)
  have h2 : ∀ᶠ c in 𝓝 c, C < ‖∑ y ∈ s, c y * F y‖ :=
    Tendsto.eventually_const_lt hn (Continuous.tendsto' (by fun_prop) _ _ rfl)
  obtain ⟨a, h1, h2⟩ := (DenseRange.piMap fun _ => denseRange_embedding σ).mem_nhds (h1.and h2)
  exact (h s a h1).not_gt h2

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)

theorem exists_generic : ∃ (x : F →+* ℂ) (ψ : ℚ_[p] → ℂ), IsThetaNull ψ (x ∘ A.θ) := by
  have := Sections.countable A
  have := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  obtain ⟨x⟩ := nonempty_ringHom_complex F
  exact ⟨x, fun t => x (algebraMap _ _ (A.ψ t)), by
    simpa [Function.comp_def] using A.isThetaFamily 1 A.one_mem (x.comp (Subalgebra.val _).toRingHom)⟩

theorem span_half_θ : Submodule.span Qbar (range (half A.θ)) = Submodule.span Qbar (range A.θ) ^ 8 :=
  let ⟨x, _, h⟩ := exists_generic A; span_half x x.injective h

theorem exists_halfFamily (hC : Continuity p (Fin A.genus)) : ∃ K, IsCompact K ∧ IsHalfFamily (weilUnit p) K ∧
    (∀ ϑ ∈ K, IsHomogeneous (weilUnit p) (factor p (Fin A.genus)) ϑ) ∧
    ∀ (σ : Qbar →+* ℂ) (z : Point F) s, z.InChart A.t s → (∀ s' ∈ A.t, ‖σ (z (s' / s))‖ ≤ 1) →
      (half fun y => σ (thetaNull A z s y)) ∈ K := by
  obtain ⟨K, hK, ⟨C, hC, hc, B, H⟩, hx⟩ := exists_compact_periods A hC
  obtain ⟨C', hC', hc', B', H'⟩ := isHalfFamily_half (p := p) hc hC B
  refine ⟨half '' K, hK.image (by unfold half onGraph power; fun_prop),
    ⟨C', hC', hc', B', forall_mem_image.2 fun ϑ hϑ => ?_⟩, forall_mem_image.2 fun ϑ hϑ => ?_,
    fun σ z s hz hs => mem_image_of_mem _ (hx s hz.1 (σ.comp (z.eval _ hz.chart_le).toRingHom) ?_)⟩
  · obtain ⟨τ, hτ, u, ν, κ, hu, hκ, e⟩ := H ϑ hϑ
    exact H' _ ⟨τ, hτ, u, κ, hu.isUnit, hκ, congrArg _ (funext e)⟩
  · obtain ⟨τ, hτ, u, ν, κ, hu, -, e⟩ := H ϑ hϑ
    exact isHomogeneous_half ⟨τ, u, hC hτ, ⟨ν, hu, fun _ => rfl⟩, κ, e⟩
  · rintro ⟨_, _⟩ ⟨s', h, rfl⟩
    exact hs s' h

def thetaMoment (L : F →ₗ[Qbar] Qbar) (f : F) (n : ℕ) (y : Fin n → Index (Fin A.genus) → ℚ_[p]) : Qbar :=
  L (f * tensorPower n (half A.θ) y)

variable {A} {L : F →ₗ[Qbar] Qbar} {f : F} {j n : ℕ} (hC : Continuity p (Fin A.genus))
  (hL : L ∈ finiteHeight A (j + 8 * n)) (hf : f ∈ forms A j)
include hC hL hf

theorem exists_isDominated : ∃ K, IsCompact K ∧ IsHalfFamily (weilUnit p) K ∧
    (∀ ϑ ∈ K, IsHomogeneous (weilUnit p) (factor p (Fin A.genus)) ϑ) ∧ ∃ h : Embedding → ℝ, Integrable h ∧
      ∀ᵐ σ : Embedding, IsDominated K (Real.exp (h σ)) fun y => σ (thetaMoment A L f n y) := by
  obtain ⟨K, hc, hK, hh, hz⟩ := exists_halfFamily A hC
  obtain ⟨h, hi, H⟩ := (AreBounded.const (X := Unit) hf).exists_bound hL
  refine ⟨K, hc, hK, hh, _, (Embedding.integrable_place hi).add (integrable_const (Real.log 2)),
    (Embedding.ae_place H).mono fun σ H => isDominated_of_algebraic σ.hom hc fun I c hc => ?_⟩
  have := H () (∑ y ∈ I, c y • tensorPower n (half A.θ) y)
    (sum_mem fun y _ => A.tower.smul_mem (((areBounded_half A).tensorPower n).1 y)) 2
    (dominated_of_hasValue fun z s h1 h2 => ⟨_, .sum fun y _ => .smul (.tensorPower (hasValue_half h1) y) _, by
      simpa [tensorPower, map_half] using hc _ (hz σ.hom z s h1 h2)⟩)
  simpa [thetaMoment, Finset.mul_sum, Real.exp_add, Real.exp_log] using this

theorem ae_mem_powerMixtures :
    ∀ᵐ σ : Embedding, (fun y => σ (thetaMoment A L f n y)) ∈ powerMixtures _ (weilUnit p) n :=
  let ⟨K, hc, hK, _, _, _, H⟩ := exists_isDominated hC hL hf
  H.mono fun _ H => ⟨K, _, hc, hK, H⟩

theorem ae_isThetaIntegral (hn : 0 < n) : ∀ᵐ σ : Embedding,
    IsThetaIntegral (weilUnit p) (factor p (Fin A.genus)) fun y => σ (thetaMoment A L f n y) :=
  let ⟨_, hc, hK, hh, _, _, H⟩ := exists_isDominated hC hL hf
  H.mono fun _ H => H.isThetaIntegral hn hc hK hh

theorem isMoment_thetaMoment : IsMoment p (thetaMoment A L f n) where
  height := by
    obtain ⟨h, hi, H⟩ := (AreBounded.const (X := Unit) hf).exists_bound hL
    obtain ⟨hm, h', hi', H'⟩ := (areBounded_half A).tensorPower n
    exact ⟨_, hi.add hi', H.mono fun w H y => (H () _ (hm y) _ (H' w y)).trans (Real.exp_add _ _).ge⟩
  mixtures := by
    obtain ⟨K, -, hK, -, h, hi, H⟩ := exists_isDominated hC hL hf
    refine ⟨h, {σ | _}, hi, H, (areMixtures_power hK).of_dominated fun σ s c hc => ?_⟩
    refine (IsDominated.const_mul σ.2 _ s c fun ϑ hϑ => hc ⟨ϑ, hϑ⟩).trans ?_
    rw [Complex.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    simp

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
