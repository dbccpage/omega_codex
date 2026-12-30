import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Goursat
import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Large.Logarithm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Large
open Filter Topology Matrix ProP.Count

variable {J α : Type} [Fintype J] {r : ℕ} {F : Filter α}

section complete
variable {k : Type} [NontriviallyNormedField k]

def coordinates : (J → Module.End k (Mat r k)) →ₗ[k] J → Fin r × Fin r → Mat r k where
  toFun a i s := a i (stdBasis k _ _ s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype J] in
theorem coordinates_injective : Function.Injective (coordinates (J := J) (k := k) (r := r)) :=
  fun _ _ h => funext fun i => (stdBasis k _ _).ext (congrFun₂ h i)

theorem tendsto_inv {d : α → Mat r k} {u : Mat r k} (hu : IsUnit u) (h : Tendsto d F (𝓝 u)) :
    Tendsto (fun j => (d j)⁻¹) F (𝓝 u⁻¹) :=
  (continuousAt_matrix_inv u (by simpa [isUnit_iff_isUnit_det] using hu)).tendsto.comp h

omit [Fintype J] in
theorem tendsto_adjoint {d : α → J → Mat r k} {u : J → Mat r k} (hu : IsUnit u) (h : Tendsto d F (𝓝 u)) (i Y) :
    Tendsto (fun j => adjoint (d j i) Y) F (𝓝 (adjoint (u i) Y)) :=
  ((h.apply_nhds i).mul_const Y).mul (tendsto_inv (hu.apply i) (h.apply_nhds i))

variable [CompleteSpace k] {T T' : Set (J → Mat r k)}

theorem mem_envelope_of_tendsto [F.NeBot] {a : α → J → Module.End k (Mat r k)} {b : J → Module.End k (Mat r k)}
    (mem : ∀ j, a j ∈ envelope T) (h : ∀ i Y, Tendsto (a · i Y) F (𝓝 (b i Y))) : b ∈ envelope T :=
  coordinates_injective.mem_set_image.1 <|
    ((envelope T).toSubmodule.map coordinates).closed_of_finiteDimensional.mem_of_tendsto
      (f := fun j => coordinates (a j)) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun _ => h i _)
      (.of_forall fun j => ⟨_, mem j, rfl⟩)

theorem envelope_le_of_tendsto (h : ∀ u ∈ T, IsUnit u ∧ ∃ d : ℕ → _, (∀ j, d j ∈ T') ∧ Tendsto d atTop (𝓝 u)) :
    envelope T ≤ envelope T' := envelope_le fun u hu =>
  have ⟨unit, _, mem, limit⟩ := h u hu
  mem_envelope_of_tendsto (fun j => adjoint_mem_envelope (mem j)) (tendsto_adjoint unit limit)

theorem eventually_span_le {V E G : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [NormedAddCommGroup E] [NormedSpace k E] (f : V →ₗ[k] E) (hf : Function.Injective f) {x : G → V}
    {y : G → α → V} {W : α → Submodule k V} (limit : ∀ σ, Tendsto (f <| y σ ·) F (𝓝 (f (x σ))))
    (mem : ∀ σ, ∀ᶠ j in F, y σ j ∈ W j ⊓ .span k (Set.range x)) : ∀ᶠ j in F, .span k (Set.range x) ≤ W j := by
  obtain ⟨K, s, -, span, free⟩ := exists_linearIndependent' k x
  have := free.finite
  have := Fintype.ofFinite K
  filter_upwards [eventually_all.2 fun a => mem (s a), (tendsto_pi_nhds.2 fun a => limit (s a)).eventually
    (free.map' f (LinearMap.ker_eq_bot.2 hf)).eventually] with j hj free'
  have le := le_inf_iff.1 (Submodule.span_le.2 (Set.range_subset_iff.2 hj))
  refine (Submodule.eq_of_le_of_finrank_eq le.2 ?_).ge.trans le.1
  rw [← span, finrank_span_eq_card free, finrank_span_eq_card (free'.of_comp f)]

open scoped Matrix.Norms.Elementwise in
theorem eventually_isLargeAt [DecidableEq J] [CharZero k] [Nontrivial (Fin r)] {G : Type} [Group G]
    (ρ : G →* J → Mat r k) (large : ∀ i, IsLargeAt (Set.range ρ) i) {D : α → Set (J → Mat r k)}
    (h : ∀ σ, ∃ d, Tendsto d F (𝓝 (ρ σ)) ∧ ∀ᶠ j in F, d j ∈ D j ∧ IsUnit (d j)) :
    ∀ᶠ j in F, ∀ i, IsLargeAt (D j) i := by
  choose d limit mem using h
  have near : ∀ᶠ j in F, (envelope (Set.range ρ)).toSubmodule ≤ (envelope (D j)).toSubmodule := by
    rw [envelope_range]
    refine eventually_span_le (coordinates (J := J) (k := k) (r := r)) coordinates_injective
      (y := fun σ j i => adjoint (d σ j i)) (fun σ => ?_) fun σ => ?_
    · refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => ?_
      exact tendsto_adjoint ((Group.isUnit σ).map ρ) (limit σ) i (stdBasis k _ _ s)
    · filter_upwards [mem σ] with j hj
      rw [← envelope_range, Submodule.mem_inf, Subalgebra.mem_toSubmodule, Subalgebra.mem_toSubmodule]
      exact ⟨adjoint_mem_envelope hj.1, adjoint_mem_of_isLargeAt large hj.2⟩
  exact near.mono fun j le i => (large i).mono (Subalgebra.toSubmodule.le_iff_le.1 le)

end complete

variable {p : ℕ} [Fact p.Prime]

theorem exists_mem_tangent {T : Set (J → Mat r ℂ_[p])} {u : J → Mat r ℂ_[p]} (mem : u ∈ T) (unit : IsUnit u)
    (h : ∀ i, HasLogarithm (u i)) {i : J} (hi : traceless (u i) ≠ 0) : ∃ X ∈ tangent T, traceless (X i) ≠ 0 := by
  choose X limit commute using h
  refine ⟨X, mem_tangent.2 ?_, fun e => hi (traceless_eq_zero_iff.2 fun Y => commute i Y (traceless_eq_zero_iff.1 e Y))⟩
  refine mem_envelope_of_tendsto (F := atTop) (fun n : ℕ => (envelope T).smul_mem
    (sub_mem (pow_mem (adjoint_mem_envelope mem) (p ^ n)) (one_mem _)) ((p : ℂ_[p]) ^ n)⁻¹) fun i Y => ?_
  have one : Tendsto (fun n => u i ^ p ^ n) atTop (𝓝 1) := by
    simpa [NeZero.ne p] using
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_prime_lt_one (p := p))).smul (limit i)).add_const 1
  have := (((limit i).mul_const Y).sub ((limit i).const_mul Y)).mul (tendsto_inv isUnit_one one)
  rw [inv_one, mul_one] at this
  refine this.congr fun n => ?_
  have := ((unit.apply i).pow (p ^ n)).invertible
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, ← map_pow, Pi.one_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, adjoint_apply, Module.End.one_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    sub_mul, mul_sub, one_mul, mul_one, sub_sub_sub_cancel_right, mul_inv_cancel_right_of_invertible]

theorem isLargeAt_of_isFull [DecidableEq J] [Nontrivial (Fin r)] {G : Type} [Group G] {ρ : J → α → Mat r ℂ_[p]}
    (full : ∀ i, IsFull F (ρ i)) (unlinked : Pairwise fun i j => ¬IsLinked F (ρ i) (ρ j))
    (θ : G →* J → Mat r ℂ_[p]) (mem : ∀ᶠ σ in F, (ρ · σ) ∈ Set.range θ) (small : ∀ σ i, HasLogarithm (θ σ i))
    (i : J) : IsLargeAt (Set.range θ) i := by
  have isUnit (σ) := (Group.isUnit σ).map θ
  have unit : ∀ᶠ σ in F, ∀ i, IsUnit (ρ i σ) := mem.mono fun σ ⟨s, e⟩ => (e ▸ isUnit s).apply
  obtain ⟨σ, hσ, s, e⟩ :=
    ((frequently_traceless_ne_zero (unit.mono fun _ h => h i) (full i)).and_eventually mem).exists
  obtain ⟨X, hX, hi⟩ := exists_mem_tangent (Set.mem_range_self s) (isUnit s) (small s) (i := i) (e ▸ hσ)
  have stable : IsStable F ρ (tangent (Set.range θ) ⊓ .pi .univ fun _ => (traceLinearMap _ ℂ_[p] _).ker) := by
    refine ⟨fun X hX i => hX.2 i trivial, mem.mono fun σ ⟨s, e⟩ X hX =>
      ⟨?_, fun i hi => Germs.trace_adjoint _ (hX.2 i hi)⟩⟩
    simpa only [e] using! adjoint_mem_tangent (isUnit s)
      (Set.forall_mem_range.2 fun n => ⟨_, ⟨s * n * s⁻¹, rfl⟩, by simp [← map_mul]⟩) hX.1
  refine isLargeAt_of_traceless fun Z hZ => (stable.single_mem unit full unlinked
    (X := fun i => traceless (X i)) ⟨mem_tangent.2 ?_, fun i _ => trace_traceless _⟩ hi hZ).1
  simpa only [bracket_traceless] using mem_tangent.1 hX

end MainClauses.AnabelianReciprocity.ProP.Index.Large
