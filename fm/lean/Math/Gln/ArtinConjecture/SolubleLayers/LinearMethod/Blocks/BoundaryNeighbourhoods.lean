import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundarySize
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Summands
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Twists
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {K' : PField p} [FiniteDimensional ℚ_[p] K'] {R S G C : Type} {c c' : ℕ}

theorem exists_inertiaSubgroupWithElement (h : K ≤ K') : ∃ U : InertiaSubgroupWithElement K, U.L = K' := (StrictBoundaryNorm.exists_tip_recip_eq_gen_pow h).imp fun _ => And.left

section
variable [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedCommRing S] [Algebra (Unr p) S] [Coef p S] {δ : Kˣ →ₜ* Rˣ}
theorem Near.mono (h : Near c' δ) (e : c ≤ c') : Near c δ := StrictBoundaryNorm.near_mono h e
theorem Near.map {f : R →+* S} {η : Kˣ →ₜ* Sˣ} (h : Near c δ) (hf : Continuous f) (e : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → f (δ u) = η u) :
    Near c η := have := Coef.ultra p (R := S); StrictBoundaryNorm.near_map h hf e
end

variable (K) in
theorem exists_tip_near_equivalent_norm (hp : p ≠ 2) : ∃ U : InertiaSubgroupWithElement K, ∀ c', ∃ c, ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [Nontrivial R] (δ : Kˣ →ₜ* Rˣ),
    Near c δ → ∃ (S : Type) (_ : NormedCommRing S) (_ : Algebra (Unr p) S) (_ : Coef p S) (e : R ≃+* S) (η : Kˣ →ₜ* Sˣ) (T : S),
      Spec e.toRingHom δ η ∧ Spec e.symm.toRingHom η δ ∧ U.Near c' T (ofChar η) ∧
      ∀ n, Level n δ → U.centre T = -n ∧ ∃ M, ∀ x, ‖e x‖ ≤ M * ‖x‖ ∧ ‖x‖ ≤ M * ‖e x‖ := by
  refine (StrictBoundaryNorm.near_and_centre_eq_of_strict K hp).imp fun U h c' => (h c').elim fun c h => ⟨c + 1, fun R _ _ _ _ δ n => ?_⟩
  obtain ⟨S, i1, i2, i3, e, η, a, b, s, k⟩ := StrictBoundaryNorm.exists_strict n
  have := e.injective.nontrivial
  exact ⟨S, i1, i2, i3, e, η, _, a, b, (h s).1, fun n l => ⟨by rw [(h s).2, StrictBoundaryNorm.ctr, (k l.1).1, l.2], (k l.1).2⟩⟩

theorem Near.avoids [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
    {δ : Kˣ →ₜ* Rˣ} (h : Near 2 δ) (m) : Avoids δ (Blk.mono m) ∧ Avoids δ (Blk.mono m * absK) := by
  have p0 := NeZero.ne (p : PadicAlgCl p)
  have a : absK (StrictBoundaryNorm.gen K) = 1 := by
    rw [absK, StrictBoundaryNorm.norm_gen, Padic.valuation_pow, ← Nat.cast_succ, Padic.valuation_natCast,
      padicValNat.eq_zero_of_not_dvd (by simp [(Fact.out : p.Prime).ne_one])]; simp
  have b : ‖Blk.mono m (StrictBoundaryNorm.gen K) - 1‖ ≤ (p : ℝ)⁻¹ := by
    have g : Units.mk0 (p + 1 : PadicAlgCl p) (Nat.cast_add_one_ne_zero p) ∈ Pow.nearOne _ (Pow.inv_p_pos p).le (Pow.inv_p_lt p) :=
      show ‖(p + 1 - 1 : PadicAlgCl p)‖ ≤ _ by rw [add_sub_cancel_right, Pow.norm_p]
    simpa [Blk.mono, Pow.nearOne] using Subgroup.prod_mem _ (t := .univ) fun σ _ => Subgroup.zpow_mem _ g (m σ)
  suffices IsUnit ((δ (StrictBoundaryNorm.gen K) : R) - algebraMap _ R (Blk.mono m (StrictBoundaryNorm.gen K))) from
    ⟨.of_isUnit this, .of_isUnit (u := StrictBoundaryNorm.gen K) (by rwa [Pi.mul_apply, a, mul_one])⟩
  obtain ⟨y, hy⟩ : (p : PadicAlgCl p) ∣ Blk.mono m (StrictBoundaryNorm.gen K) - 1 := p0.isUnit.dvd
  rw [hy, norm_mul, Pow.norm_p, mul_le_iff_le_one_right (Pow.inv_p_pos p), ← norm_algebraMap' R] at b
  obtain ⟨τ, e, k⟩ := StrictBoundaryNorm.near_iff.1 h
  obtain ⟨v, hv, -⟩ := StrictBoundaryNorm.big_inv (T := tOf δ) (StrictBoundaryNorm.nil δ StrictBoundaryNorm.gen_lt) ((k.and (StrictBoundaryNorm.big_ball R)).mono fun _ h => mul_mem h.1.1 (h.2 _ b))
  convert h.unit.mul (.of_mul_eq_one_right v hv) using 1
  rw [eq_add_of_sub_eq hy, map_add, map_one, map_mul, map_natCast]
  linear_combination -StrictBoundaryNorm.tOf_eq δ + p * algebraMap _ R y * (τ * tOf δ + 1) * e

theorem Bd₀.pull_h [HasQuad K] [HasQuad K'] (hp : p ≠ 2) {F : Frame K} {F' : Frame K'} (B : Bd₀ F) (B' : Bd₀ F') (s : Weil p) :
    ∃ c, ∀ (R : Type) [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] (δ : Kˣ →ₜ* Rˣ) (δ' : K'ˣ →ₜ* Rˣ) (k : Conj s (ofChar δ) (ofChar δ')),
      Near c δ → Near B'.c δ' ∧ ∀ σ, k.pull (B.h δ σ) ∈ Submodule.span R (B'.h δ' '' cmType K' (side σ ^^ (deg s).bodd)) := by
  have key {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Frame K} (B : Bd₀ F) : ∃ c, ∀ {R : Type} [NormedCommRing R] [Algebra (Unr p) R]
      [Coef p R] [Nontrivial R] {δ : Kˣ →ₜ* Rˣ}, Strict c δ →
      Near B.c δ ∧ ∀ t, Submodule.span R (B.h δ '' cmType K t) = pos (ofChar δ) (StrictBoundaryNorm.ctr δ) t := by
    obtain ⟨U, h⟩ := StrictBoundaryNorm.near_and_centre_eq_of_strict K hp
    obtain ⟨c, k⟩ := B.span_h U
    obtain ⟨c, h⟩ := h c
    exact ⟨c, fun s => (h s).2 ▸ k (h s).1⟩
  obtain ⟨⟨c, h⟩, c', h'⟩ := And.intro (key B) (key B')
  obtain ⟨d, hd⟩ := StrictBoundaryNorm.strict_conj K K' s c'
  refine ⟨max c d + 1, fun R _ _ _ δ δ' k n => ?_⟩
  cases subsingleton_or_nontrivial R
  · exact ⟨⟨isUnit_of_subsingleton _, (Set.toFinite _).isBounded⟩, fun σ => (Module.subsingleton R (H δ')).elim 0 (k.pull _) ▸ zero_mem _⟩
  obtain ⟨S, _, _, _, e, η, a, b, st, -⟩ := StrictBoundaryNorm.exists_strict n
  have := e.injective.nontrivial
  obtain ⟨η', b'⟩ : ∃ η', Spec e.symm.toRingHom η' δ' := ⟨push _ a.hom.cont δ', b.hom, fun _ => e.symm_apply_apply _⟩
  have q : Conj s (ofChar η) (ofChar η') := ⟨k.conj_mem, fun w => Matrix.ext fun i j => e.symm.injective
    ((b.eq _).trans ((congrFun₂ (k.eq w) i j).trans (b'.eq _).symm))⟩
  obtain ⟨st', ct⟩ := hd q (st.mono (le_max_right ..))
  replace h := h (st.mono (le_max_left ..))
  replace h' := h' st'
  refine ⟨h'.1.map b'.hom.cont fun u _ => b'.eq u, fun σ => ?_⟩
  have := q.pull_pos ((h.2 (side σ)).le (Submodule.subset_span ⟨σ, by simp [cmType], rfl⟩))
  rw [← ct, ← h'.2] at this
  have _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  have mp (x) : b'.map (q.pull x) = k.pull (b.map x) := b.over.map_pull b'.over q k x
  simpa only [Set.image_image, mp, B.map_h b h.1, B'.map_h b' h'.1] using Submodule.apply_mem_span_image_of_mem_span b'.map this

variable [CommGroup G] [TopologicalSpace G]

def IsLocal (E : Edge p G) (φ : Kˣ →ₜ* G) : Prop :=
  ∃ e : ℤˣ, ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → φ u ∈ E.D ∧ (E.ℓ (φ u)).toAdd = e • P.padicLogarithm (Algebra.norm ℚ_[p] (u : K))

variable [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  [NormedCommRing R] [Algebra (Unr p) R] [Coef p R] [NormedAlgebra C R] [NormOneClass R] {E : Edge p G} {φ : Kˣ →ₜ* G}

theorem IsLocal.mem (h : IsLocal E φ) {u : Kˣ} (hu : ‖(u : K) - 1‖ < 1) : φ u ∈ E.D := h.elim fun _ h => (h u hu).1
theorem IsLocal.norm_ℓ (h : IsLocal E φ) {u : Kˣ} (hu : ‖(u : K) - 1‖ < 1) : ‖(E.ℓ (φ u)).toAdd‖ = ‖P.padicLogarithm (Algebra.norm ℚ_[p] (u : K))‖ :=
  h.elim fun _ h => by rw [(h u hu).2, norm_units_zsmul]
theorem IsLocal.ℓ_eq_one (h : IsLocal E φ) {u : Kˣ} (hu : ‖(u : K) - 1‖ < 1) (e : Algebra.norm ℚ_[p] (u : K) = 1) : E.ℓ (φ u) = 1 := by
  simpa [e] using h.norm_ℓ hu
theorem IsLocal.gen_ne (h : IsLocal E φ) : E.ℓ (φ (StrictBoundaryNorm.gen K)) ≠ 1 := fun e => by
  have := (h.norm_ℓ StrictBoundaryNorm.gen_lt).symm
  rw [e, toAdd_one, norm_zero, norm_eq_zero, StrictBoundaryNorm.norm_gen, (HasLog.of_lt p (StrictBoundaryNorm.pow_lt p _)).padicLog_eq_zero_iff] at this
  obtain ⟨n, hn, e⟩ := (this.of_pow Module.finrank_pos.ne').exists_pow_eq_one
  exact StrictBoundaryNorm.pow_ne hn.ne' e
variable (C) in
theorem IsLocal.strict (h : IsLocal E φ) (c : ℕ) : ∀ᶠ χ : Chars G C in E.near C, Strict c (χ.comp φ) := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have g := h.mem StrictBoundaryNorm.gen_lt
  obtain ⟨m, hm⟩ := E.exists_pow_le C g h.gen_ne
  filter_upwards [hm, E.eventually_nearSet C (m * c), StrictBoundaryNorm.eventually_lt C E g h.gen_ne one_pos 1] with χ a b l
  replace a := (pow_mul _ _ _).trans_le (pow_le_pow_left₀ (by positivity) a c)
  exact ⟨StrictBoundaryNorm.scale_algebraMap C (l.trans_eq (pow_one _)) (E.norm_lt_of_mem χ g), (Pow.norm_p p C).trans_le (b.1.trans a),
    fun d hd e => (b.2 _ (h.mem hd) (h.ℓ_eq_one hd e)).trans a⟩

theorem IsLocal.near (h : IsLocal E φ) (η : Kˣ →ₜ* Rˣ) (c : ℕ) :
    ∀ᶠ χ : Chars G C in E.near C, ∀ δ : Kˣ →ₜ* Rˣ, (∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → (δ u : R) = (χ (φ u) : C) • (η u : R)) → Near c δ := by
  obtain ⟨n, hn⟩ := StrictBoundaryNorm.near_twist (by simpa using ((NeZero.ne (p : PadicAlgCl p)).isUnit.map (algebraMap _ C)).map (algebraMap C R)) η c
  exact (h.strict C n).mono fun χ s δ e => hn R (.id R) (push _ (continuous_algebraMap C R) (χ.comp φ)) δ continuous_id
    (fun d hd => (e d hd).trans (Algebra.smul_def _ _)) (s.near.map (continuous_algebraMap C R) fun _ _ => rfl)

theorem IsLocal.level (h : IsLocal E φ) (hp : p ≠ 2) (z : Roots p C) (η : Kˣ →ₜ* Rˣ) (hη : ‖tOf η‖ < 1) (c : ℕ) :
    E.Far fun n (χ : Chars G C) => ∀ δ : Kˣ →ₜ* Rˣ,
      (∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → (δ u : R) = ((E.θ z n * χ) (φ u) : C) • (η u : R)) → Near c δ ∧ Level n δ := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  intro r hr
  have g := h.mem StrictBoundaryNorm.gen_lt
  filter_upwards [E.far_of_near z (h.near η c) r hr, StrictBoundaryNorm.centre_θ E z h.gen_ne,
    (E.tendsto_θ z).eventually (StrictBoundaryNorm.eventually_lt C E g h.gen_ne (max_lt hr hη) 1)] with n a b l ev χ hχ δ e
  rw [pow_one] at l
  have one (χ : Chars G C) := Pow.norm_of_sub_one (E.norm_lt_of_mem χ g)
  have := Coef.ultra p (R := R)
  have := Coef.complete p (R := R)
  obtain ⟨s, q⟩ := StrictBoundaryNorm.scale_of_close (y := tOf δ) (StrictBoundaryNorm.scale_algebraMap R (l.trans_le' (by positivity)) (E.norm_lt_of_mem _ g)) <| by
    rw [norm_algebraMap']
    refine (Pow.add_le (x := (E.θ z n (φ (StrictBoundaryNorm.gen K)) : C) • (χ (φ (StrictBoundaryNorm.gen K)) - 1 : C) • (1 : R))
      (y := ((E.θ z n * χ) (φ (StrictBoundaryNorm.gen K)) : C) • tOf η) ?_ ?_ ?_).trans_lt l
    · simp [norm_smul, one, hχ _ g]
    · simp [norm_smul, one]
    · simp only [StrictBoundaryNorm.tOf_eq, e _ StrictBoundaryNorm.gen_lt, Algebra.algebraMap_eq_smul_one, Chars.mul_apply, Units.val_mul]; module
  refine ⟨a ev χ hχ δ e, s, ?_⟩
  rw [q, norm_algebraMap', ← b, h.norm_ℓ StrictBoundaryNorm.gen_lt, StrictBoundaryNorm.norm_gen, StrictBoundaryNorm.norm_padicLog hp (StrictBoundaryNorm.pow_lt p _), StrictBoundaryNorm.norm_pow_sub hp]

theorem IsLocal.tip (h : IsLocal E φ) (hp : p ≠ 2) (z : Roots p C) {m : Type} [Fintype m] [DecidableEq m] (ρ : ContinuousWeilRep K R m) :
    ∃ U : InertiaSubgroupWithElement K, ∀ c, E.Far fun n (χ : Chars G C) => ∀ ρ' : ContinuousWeilRep K R m, (∀ w, ρ' w = ((E.θ z n * χ) (φ (recip w)) : C) • ρ w) →
      ∃ T, U.Near c T ρ' ∧ U.centre T = -n := by
  let _ : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have := Coef.ultra p (R := R)
  obtain ⟨U, hU, -⟩ := StrictBoundaryNorm.exists_tip_inertia_recip_mem_prin (P := fun w => ∀ i j, ‖(ρ w - 1) i j‖ ≤ (p : ℝ)⁻¹) <| eventually_all.2 fun i => eventually_all.2 fun j =>
    ((((map_continuous ρ).sub (continuous_const (y := 1))).matrix_elem i j).norm.tendsto 1).eventually_le_const (by simpa using Pow.inv_p_pos p)
  have g := h.mem (hU _ U.mem).2
  have nl : ‖(E.ℓ (φ (recip U.γ))).toAdd‖ = ‖(cyc U.γ.1 : ℤ_[p]) - 1‖ := by
    rw [h.norm_ℓ (hU _ U.mem).2, ← StrictBoundaryNorm.cyc_eq (mem_inertia.1 U.mem).2]; exact StrictBoundaryNorm.norm_padicLog hp U.lt
  have ne : E.ℓ (φ (recip U.γ)) ≠ 1 := fun e => U.ne (by simpa [e, sub_eq_zero] using nl.symm)
  refine ⟨U, fun c r hr => ?_⟩
  filter_upwards [StrictBoundaryNorm.centre_θ E z ne, (E.tendsto_θ z).eventually ((StrictBoundaryNorm.eventually_lt C E g ne one_pos 1).and
    (StrictBoundaryNorm.eventually_lt C E g ne (max_lt hr (Pow.inv_p_lt p)) c))] with n b l _ χ hχ ρ' e
  rw [pow_one, max_lt_iff] at l
  have key (w : weil K) (hw : w.1 ∈ inertia U.L) (i j) :
      ‖(ρ' w - (E.θ z n (φ (recip w)) : C) • 1 : Matrix m m R) i j‖ ≤ ‖(E.θ z n (φ (recip U.γ)) : C) - 1‖ ^ c := by
    have g := h.mem (hU w hw).2
    have one (χ : Chars G C) := Pow.norm_of_sub_one (E.norm_lt_of_mem χ g)
    refine Pow.add_le (x := (E.θ z n (φ (recip w)) : C) • (χ (φ (recip w)) - 1 : C) • (1 : Matrix m m R) i j)
      (y := ((E.θ z n * χ) (φ (recip w)) : C) • (ρ w - 1) i j) ?_ ?_ ?_
    · by_cases q : i = j <;> simp [norm_smul, one, Matrix.one_apply, q, (hχ _ g).trans l.2.1.le]
    · rw [norm_smul, one, one_mul]; exact ((hU w hw).1 i j).trans l.2.2.le
    · simp only [e, Matrix.sub_apply, Matrix.smul_apply, Chars.mul_apply, Units.val_mul]; module
  refine ⟨_, ⟨StrictBoundaryNorm.scale_algebraMap R l.1 (E.norm_lt_of_mem _ g), ?_, fun w a k => ?_, ?_⟩, ?_⟩ <;> simp only [InertiaSubgroupWithElement.centre, norm_algebraMap']
  · rw [← map_natCast (algebraMap C R), norm_algebraMap', Pow.norm_p]; exact l.2.2.le
  · simpa [E.θ_eq_one z n (h.ℓ_eq_one (hU w a).2 (by rw [← StrictBoundaryNorm.cyc_eq (mem_inertia.1 a).2, k]; rfl))] using key w a
  · simpa using key _ U.mem
  · rwa [← nl]

theorem IsLocal.cut (h : IsLocal E φ) (hp : p ≠ 2) (z : Roots p C) {m : Type} [Fintype m] [DecidableEq m] (ρ : ContinuousWeilRep K R m) :
    E.Far fun n (χ : Chars G C) => ∀ ρ' : ContinuousWeilRep K R m, (∀ w, ρ' w = ((E.θ z n * χ) (φ (recip w)) : C) • ρ w) → Cut ρ' 0 := by
  obtain ⟨U, h⟩ := h.tip hp z ρ
  obtain ⟨c, hc⟩ := U.exists_cut hp
  refine fun r hr => (h c r hr).mono fun n h ev χ hχ ρ' e j => ?_
  obtain ⟨T, a, b⟩ := h ev χ hχ ρ' e
  simpa [b] using hc R m ρ' T a (n + j)

end ArtinSoluble.L.Blk
