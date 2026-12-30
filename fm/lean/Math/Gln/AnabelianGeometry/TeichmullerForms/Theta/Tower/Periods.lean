import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Sections
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Analytic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Tower
open Filter Set Siegel Siegel.Theta Topology Transfer

section points
variable {R : Type} [CommRing R] (T : Set R)

def boundedSubsemiring : Subsemiring R where
  carrier := {r | ∃ B, ∀ x : R →+* ℂ, (∀ t ∈ T, ‖x t‖ ≤ 1) → ‖x r‖ ≤ B}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := fun ⟨B, h⟩ ⟨B', h'⟩ => ⟨B + B', fun x hx => map_add x _ _ ▸ norm_add_le_of_le (h x hx) (h' x hx)⟩
  mul_mem' := fun ⟨B, h⟩ ⟨B', h'⟩ => ⟨B * B', fun x hx => map_mul x _ _ ▸ norm_mul_le_of_le (h x hx) (h' x hx)⟩

theorem bounded_of_isIntegral {S : Type} [CommRing S] (g : S →+* R) (hg : ∀ a, g a ∈ boundedSubsemiring T)
    {r : R} (hr : g.IsIntegralElem r) : r ∈ boundedSubsemiring T := by
  obtain ⟨P, hP, h0⟩ := hr
  choose B hB using hg
  refine ⟨((Finset.range P.natDegree).sup (fun i => (B (P.coeff i)).toNNReal) + 1 : NNReal), fun x hx => ?_⟩
  have : (P.map (x.comp g)).IsRoot (x r) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.hom_eval₂, h0, map_zero]
  refine NNReal.coe_le_coe.2 ((this.norm_lt_cauchyBound (hP.map _).ne_zero).le.trans ?_)
  rw [Polynomial.cauchyBound, (hP.map _).leadingCoeff, hP.natDegree_map, nnnorm_one, div_one]
  refine add_le_add (Finset.sup_mono_fun fun i _ => ?_) le_rfl
  exact NNReal.le_toNNReal_of_coe_le (by simpa using hB (P.coeff i) x hx)

theorem exists_compact_points (h : ∀ r, r ∈ boundedSubsemiring T) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (e : X → R →+* ℂ),
      (∀ r, Continuous (e · r)) ∧ ∀ x : R →+* ℂ, (∀ t ∈ T, ‖x t‖ ≤ 1) → x ∈ range e := by
  choose B hB using h
  have := (((isCompact_univ_pi fun r => isCompact_closedBall (0 : ℂ) (B r)).inter_right
    (isClosed_setOfPred_map_one R ℂ)).inter_right (isClosed_setOfPred_map_mul R ℂ)).inter_right
    (isClosed_setOfPred_map_add R ℂ)
  exact ⟨_, _, isCompact_iff_compactSpace.1 this, fun x => .mk' ⟨⟨x.1, x.2.1.1.2⟩, x.2.1.2⟩ x.2.2,
    fun r => (continuous_apply r).comp continuous_subtype_val, fun x hx =>
    ⟨⟨x, ⟨⟨fun r _ => by simpa using hB r x hx, x.map_one⟩, x.map_mul⟩, x.map_add⟩, rfl⟩⟩

end points

variable {p : ℕ} [Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n] {K K' : Set ((n ⊕ n → ℚ_[p]) → ℂ)}

def HasBoundedPeriods (K : Set ((n ⊕ n → ℚ_[p]) → ℂ)) : Prop :=
  ∃ C ⊆ upperHalfSpace n, IsCompact C ∧ ∃ B : ℝ, ∀ ϑ ∈ K, ∃ τ ∈ C, ∃ (u : _) (ν : _) (κ : ℂ),
    IsSimilitude ν u ∧ ‖κ‖ ≤ B ∧ ∀ y, ϑ y = κ * theta τ (act u y)

omit [DecidableEq n] in
theorem HasBoundedPeriods.iUnion {ι : Type} [Finite ι] {K : ι → Set ((n ⊕ n → ℚ_[p]) → ℂ)}
    (h : ∀ i, HasBoundedPeriods (K i)) (hK : K' ⊆ ⋃ i, K i) : HasBoundedPeriods K' := by
  choose C hC hc B h using h
  obtain ⟨B', hB⟩ := Finite.exists_le B
  refine ⟨⋃ i, C i, iUnion_subset hC, isCompact_iUnion hc, B', fun ϑ hϑ => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hK hϑ)
  obtain ⟨τ, hτ, u, ν, κ, hu, hκ, e⟩ := h i ϑ hi
  exact ⟨τ, mem_iUnion_of_mem i hτ, u, ν, κ, hu, hκ.trans (hB i), e⟩

omit [DecidableEq n] in
theorem continuous_act (y : n ⊕ n → ℚ_[p]) : Continuous fun u : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p] => act u y :=
  (continuous_id.matrix_map continuous_subtype_val).matrix_mulVec continuous_const

theorem exists_nhds_hasBoundedPeriods (hC : Continuity p n) {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ}
    (h : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) : ∃ U ∈ 𝓝 ϑ, HasBoundedPeriods {ϑ' ∈ U | IsThetaNull ψ ϑ'} := by
  obtain ⟨τ, u, h⟩ := h
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have hτ := isPositive_of_posDef h.mem.2
  have : LocallyCompactSpace (Matrix n n ℂ) := inferInstanceAs (LocallyCompactSpace (n → n → ℂ))
  obtain ⟨C, hCτ, hCp, hc⟩ := local_compact_nhds
    (((continuous_id.matrix_map Complex.continuous_im).tendsto τ).eventually hτ.eventually)
  obtain ⟨a, ha, ha'⟩ := exists_between (norm_pos_iff.2 (right_ne_zero_of_mul (h.eq.choose_spec y ▸ hy)))
  have H := hC ψ ϑ τ u h0 h _ (prod_mem_nhds
    (inter_mem hCτ ((continuousAt_theta hτ (act u y)).norm.tendsto.eventually_const_le ha'))
    (((continuous_act y).tendsto u).eventually (eventually_theta_eq _)))
  refine ⟨_, H.and (((continuous_apply y).norm.tendsto ϑ).eventually_le_const (lt_add_one _)),
    C ∩ {τ | τ.IsSymm}, fun τ h => ⟨h.2, .of_dotProduct_mulVec_pos (h.2.map Complex.im) (hCp h.1)⟩,
    hc.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id), (‖ϑ y‖ + 1) / a, ?_⟩
  rintro ϑ' ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨⟨τ', u'⟩, ⟨⟨h4, h5⟩, h6⟩, hτ', ⟨ν, hν, -⟩, κ, e⟩ := h1 h3
  refine ⟨τ', ⟨h4, hτ'.1⟩, u', ν, κ, hν, (le_div_iff₀ ha).2 (le_trans ?_ h2), e⟩
  rw [e, norm_mul, h6 τ']
  exact mul_le_mul_of_nonneg_left h5 (norm_nonneg _)

theorem hasBoundedPeriods_range (hC : Continuity p n) {R X : Type} [CommRing R] [TopologicalSpace X]
    [CompactSpace X] {ψ : ℚ_[p] → R} {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsThetaFamily ψ θ)
    (hθ : IsLocallyConstant θ) (h1 : 1 ∈ range θ) {e : X → R →+* ℂ} (he : ∀ r, Continuous (e · r)) :
    HasBoundedPeriods (range fun x => e x ∘ θ) := by
  let D (ν : ℤ_[p]ˣ) := Matrix.fromBlocks ((ν : ℤ_[p]) • (1 : Matrix n n ℤ_[p])) 0 0 (1 : Matrix n n ℤ_[p])
  have hD (ν y) : act (D ν⁻¹) (act (D ν) y) = y := by
    rw [← act_mul, show D ν⁻¹ * D ν = 1 by simp [D, Matrix.fromBlocks_multiply, smul_smul]]
    rw [act, Matrix.map_one _ PadicInt.coe_zero PadicInt.coe_one, Matrix.one_mulVec]
  let Z : Set (X × ℤ_[p]ˣ) := ⋂ t, {q | e q.1 (ψ t) = stdChar p ((q.2 : ℤ_[p]) * t)}
  let f (q : X × ℤ_[p]ˣ) (y) : ℂ := e q.1 (θ (act (D q.2⁻¹) y))
  have hc : Continuous fun a : ℤ_[p] => (a : ℚ_[p]) := continuous_subtype_val
  have hZ : IsCompact Z := (isClosed_iInter fun t => isClosed_eq ((he _).comp continuous_fst)
    (continuous_stdChar.comp ((hc.comp Units.continuous_val.snd').mul_const t))).isCompact
  have hf : Continuous f := continuous_pi fun y => continuous_iff_continuousAt.2 fun q => by
    have : Continuous fun q : X × ℤ_[p]ˣ => D q.2⁻¹ :=
      (Units.continuous_coe_inv.snd'.smul continuous_const).matrix_fromBlocks continuous_const
        continuous_const continuous_const
    exact ((he _).fst'.tendsto q).congr' (((hθ.comp_continuous ((continuous_act y).comp this)).eventually_eq q).mono
      fun q' h => congrArg (e q'.1) h.symm)
  have hn : ∀ q ∈ Z, IsThetaNull (stdChar p) (f q) := fun q hq => by
    obtain ⟨τ, u, hτ, ⟨ν, hu, hν⟩, κ, hκ⟩ := h (e q.1)
    refine ⟨τ, u * D q.2⁻¹, hτ, ⟨_, hu.mul (isSimilitude_diagonal _), fun t => ?_⟩, κ,
      fun y => by rw [act_mul]; exact hκ _⟩
    have := (mem_iInter.1 hq ((↑q.2⁻¹ : ℤ_[p]) * t)).symm.trans (hν _)
    rwa [← mul_assoc, ← PadicInt.coe_mul, Units.mul_inv, PadicInt.coe_one, one_mul, ← mul_assoc] at this
  obtain ⟨y₁, h1⟩ := h1
  choose U hU hb using fun q hq => exists_nhds_hasBoundedPeriods hC (hn q hq)
    (Function.ne_iff.2 ⟨act (D q.2) y₁, by simp [f, hD, h1]⟩)
  obtain ⟨I, hI⟩ := hZ.elim_nhds_subcover' _ fun q hq => hf.continuousAt.preimage_mem_nhds (hU q hq)
  obtain ⟨C, hC, hc, B, H⟩ : HasBoundedPeriods (f '' Z) := .iUnion (fun i : I => hb _ i.1.2) (by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (hI hq)
    exact mem_iUnion.2 ⟨⟨i, hi⟩, h, hn q hq⟩)
  refine ⟨C, hC, hc, B, forall_mem_range.2 fun x => ?_⟩
  obtain ⟨-, -, -, ⟨ν, -, hν⟩, -⟩ := h (e x)
  obtain ⟨τ, hτ, u, ν', κ, hu, hκ, H⟩ := H _ ⟨(x, ν), mem_iInter.2 hν, rfl⟩
  exact ⟨τ, hτ, u * D ν, _, κ, hu.mul (isSimilitude_diagonal ν), hκ, fun y => by simp [act_mul, ← H, f, hD]⟩

variable {F : Type} [Field F] [Algebra Qbar F] (A : PeriodMap p F)

theorem bounded_chart {s : F} (hs : s ∈ A.t) (f : chart ⊤ A.t s) :
    f ∈ boundedSubsemiring {f : chart ⊤ A.t s | f.1 ∈ (· / s) '' A.t} := by
  have hle : Algebra.adjoin Qbar ((· / s) '' A.t) ≤ chart ⊤ A.t s :=
    Algebra.adjoin_le (forall_mem_image.2 fun _ => div_mem_chart (A.isLinearSystem.mono le_top) hs)
  obtain ⟨P, hP, h0⟩ := (mem_chart.1 f.2).2
  refine bounded_of_isIntegral _ (Subalgebra.inclusion hle).toRingHom (fun ⟨a, ha⟩ => ?_)
    ⟨P, hP, Subtype.ext ((Polynomial.hom_eval₂ _ _ (chart ⊤ A.t s).val.toRingHom _).trans h0)⟩
  induction ha using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, fun x hx => hx _ ha⟩
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'
  | algebraMap c =>
    obtain ⟨P, hP, h0⟩ := ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic c).isIntegral
    change algebraMap Qbar (chart ⊤ A.t s) c ∈ _
    exact bounded_of_isIntegral _ ((algebraMap Qbar _).comp (algebraMap ℚ Qbar))
      (fun q => ⟨‖(q : ℂ)‖, fun x _ => (congrArg norm (eq_ratCast (x.comp _) q)).le⟩)
      ⟨P, hP, (Polynomial.hom_eval₂ _ _ _ _).symm.trans ((congrArg _ h0).trans (map_zero _))⟩

theorem exists_compact_periods (hC : Continuity p (Fin A.genus)) :
    ∃ K, IsCompact K ∧ HasBoundedPeriods K ∧ ∀ s (hs : s ∈ A.t) (x : chart ⊤ A.t s →+* ℂ),
      (∀ f : chart ⊤ A.t s, f.1 ∈ (· / s) '' A.t → ‖x f‖ ≤ 1) →
        (fun y => x ⟨A.θ y / s, A.θ_mem s hs y⟩) ∈ K := by
  have := A.isLinearSystem.finite.to_subtype
  choose X _ _ e he h using fun s : A.t => exists_compact_points _ (bounded_chart A s.2)
  refine ⟨⋃ s, range fun x y => e s x ⟨_, A.θ_mem s s.2 y⟩,
    isCompact_iUnion fun s => isCompact_range (continuous_pi fun y => he s _),
    .iUnion (fun s => ?_) subset_rfl, fun s hs x hx => ?_⟩
  · obtain ⟨y, hy⟩ := A.subset_range s.2
    exact hasBoundedPeriods_range hC (A.isThetaFamily s s.2)
      (.desc _ Subtype.val ((Sections.isLocallyConstant_θ A).comp (· / s.1)) Subtype.val_injective)
      ⟨y, Subtype.ext (by simp [hy, A.isLinearSystem.ne_zero s.2])⟩ (he s)
  · obtain ⟨x, rfl⟩ := h ⟨s, hs⟩ x hx
    exact mem_iUnion.2 ⟨⟨s, hs⟩, x, rfl⟩

end MainClauses.AnabelianReciprocity.Forms.Theta.Tower
