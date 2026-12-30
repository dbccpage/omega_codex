import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaugeMatrix.ClausePart05
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalLemmas.Part08

noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups

namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem loc {N : ℕ} (hN : N ≠ 0) (p : Nat.Primes) (b : ℤ_[p]) :
    (N : ℤ_[p]) ∣ b ↔ ‖b‖ ≤ ((p : ℕ) : ℝ) ^ (-(N.factorization p : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
  have h1 : (N : ℤ_[p]) = ((p : ℕ) : ℤ_[p]) ^ N.factorization p * ((ordCompl[(p : ℕ)] N : ℕ) : ℤ_[p]) := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self N p).symm
  have h2 : IsUnit ((ordCompl[(p : ℕ)] N : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    exact Nat.coprime_ordCompl p.2 hN
  conv_lhs => rw [h1]
  exact h2.mul_right_dvd

private theorem glob {N : ℕ} (hN : N ≠ 0) (a : ProfiniteIntegerRing₂) :
    (N : ProfiniteIntegerRing₂) ∣ a ↔ ∀ p : Nat.Primes, ‖a p‖ ≤ ((p : ℕ) : ℝ) ^ (-(N.factorization p : ℤ)) := by
  simp only [← loc hN]
  constructor
  · rintro ⟨c, rfl⟩ p
    exact ⟨c p, rfl⟩
  · intro h
    choose c hc using h
    exact ⟨c, funext hc⟩

theorem isClopen_profinite_multiples {N : ℕ} (hN : N ≠ 0) : IsClopen {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} := by
  have hf : {p : Nat.Primes | (p : ℕ) ≤ N}.Finite :=
    (Set.finite_Iic N).preimage Subtype.val_injective.injOn
  have : {a : ProfiniteIntegerRing₂ | (N : ProfiniteIntegerRing₂) ∣ a} = ⋂ p ∈ {p : Nat.Primes | (p : ℕ) ≤ N},
      (fun a : ProfiniteIntegerRing₂ => a p) ⁻¹' Metric.closedBall 0 (((p : ℕ) : ℝ) ^ (-(N.factorization p : ℤ))) := by
    ext a
    simp only [Set.mem_ofPred_eq, glob hN, Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]
    refine ⟨fun h p _ => h p, fun h p => ?_⟩
    by_cases hp : (p : ℕ) ≤ N
    · exact h p hp
    · rw [Nat.factorization_eq_zero_of_lt (not_le.1 hp)]
      simpa using PadicInt.norm_le_one _
  rw [this]
  refine hf.isClopen_biInter fun p _ => IsClopen.preimage ?_ (continuous_apply p)
  exact IsUltrametricDist.isClopen_closedBall _
    (zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))

theorem int_dvd_of_profinite_dvd_of_ne_zero {N : ℕ} (hN : N ≠ 0) (n : ℤ) (h : (N : ProfiniteIntegerRing₂) ∣ (n : ProfiniteIntegerRing₂)) : (N : ℤ) ∣ n := by
  rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  have := (glob hN _).1 h ⟨p, hp⟩
  have h2 : ((p : ℤ) ^ N.factorization p) ∣ n :=
    (@PadicInt.norm_int_le_pow_iff_dvd p ⟨hp⟩ _ _).1 this
  refine (pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization hN).1 hk)).trans ?_
  rw [← Int.natCast_dvd]
  exact_mod_cast h2

theorem closure_inter_eq_of_isClopen {A : Type} [TopologicalSpace A] {C W : Set A}
    (h : IsClopen {y : closure C | y.1 ∈ W}) : closure (C ∩ W) = closure C ∩ W := by
  obtain ⟨F, hF, eF⟩ := isClosed_induced_iff.1 h.1
  obtain ⟨U, hU, eU⟩ := isOpen_induced_iff.1 h.2
  have f : ∀ y ∈ closure C, y ∈ F ↔ y ∈ W := fun y hy => Set.ext_iff.1 eF ⟨y, hy⟩
  have u : ∀ y ∈ closure C, y ∈ U ↔ y ∈ W := fun y hy => Set.ext_iff.1 eU ⟨y, hy⟩
  refine Set.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
  · have h1 := closure_mono Set.inter_subset_left hy
    exact ⟨h1, (f y h1).1 (closure_minimal (fun z hz => (f z (subset_closure hz.1)).2 hz.2) hF hy)⟩
  · exact closure_mono (fun z hz => Set.mem_inter hz.1 ((u z (subset_closure hz.1)).1 hz.2))
      (hU.closure_inter ⟨hy.1, (u y hy.1).2 hy.2⟩)


theorem fst_image_divisionPairs (hy : Hy) (e : El) (K : Type) [Finite K] (L : ℕ) (x x' : X K) (hL : Odd L)
    (hτ : x.1.1 = x'.1.1) (hx : x.1.2 = (L : ℝ) • x'.1.2) :
    Prod.fst '' e.DivisionRelation L x x' = {y | y ∈ ProfiniteFundamentalGroup (e.Wm K x) ∧ ∀ i k, (L : ProfiniteIntegerRing₂) ∣ e.om x i y (.inr ()) (.inl k)} := by
  have hN : L ≠ 0 := hL.pos.ne'
  have h0 : (L : ℝ) ≠ 0 := by exact_mod_cast hN
  have hr : ∀ (c : ℝ) (v : V) g, rm (c • v) g = c • rm v g := fun c v g => Matrix.smul_vecMul _ _ _
  have hom : ∀ (y : X K) (p : Path x y) g s t i k, IsDeckRelated x y g s t →
      e.om x i (e.w (cls p)) (.inr ()) (.inl k) = ((2 * t i k : ℤ) : ProfiniteIntegerRing₂) := by
    intro y p g s t i k h
    rw [El.w, e.auxiliaryActionDatum K x y p g s t i h]; rfl
  have hc : IsClosedMap (Prod.fst : G (MM K) × G (MM K) → G (MM K)) := continuous_fst.isClosedMap
  rw [El.DivisionRelation, ← hc.closure_image_eq_of_continuous continuous_fst]
  change _ = (ProfiniteFundamentalGroup (e.Wm K x) : Set _) ∩ {y | ∀ i k, (L : ProfiniteIntegerRing₂) ∣ e.om x i y (.inr ()) (.inl k)}
  have hcl : IsClopen {y : (ProfiniteFundamentalGroup (e.Wm K x) : Set (G (MM K))) |
      y.1 ∈ {y | ∀ i k, (L : ProfiniteIntegerRing₂) ∣ e.om x i y (.inr ()) (.inl k)}} := by
    simp only [Set.mem_ofPred_eq]
    simp only [Set.ofPred_forall]
    refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun k => ?_
    exact (isClopen_profinite_multiples hN).preimage
      ((continuous_apply_apply (Sum.inr ()) (Sum.inl k)).comp (e.omega_compatibility K x i).1.restrict)
  rw [profiniteFundamentalGroup_eq_closure_lifts] at hcl ⊢
  rw [← closure_inter_eq_of_isClopen hcl]
  congr 1
  ext q
  constructor
  · rintro ⟨_, ⟨y, y', p, p', h1, h2, rfl⟩, rfl⟩
    obtain ⟨g, s, t, d1, d2, d3⟩ := (e.cov.fib K _ _).1 h2.symm
    have h3 := h1 1
    rw [p.target, p'.target] at h3
    have d : IsDeckRelated x y g s fun i k => L * t i k := by
      refine ⟨d1, by rw [hτ, d2, h3.1], fun i => ?_⟩
      rw [h3.2, hx, Pi.smul_apply, Pi.smul_apply, d3 i, hr]
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    refine ⟨⟨y, p, ((e.cov.fib K _ _).2 ⟨_, _, _, d⟩).symm, rfl⟩, fun i k => ?_⟩
    rw [hom y p _ _ _ i k d]
    exact ⟨2 * t i k, by push_cast; ring⟩
  · rintro ⟨⟨y, p, h1, rfl⟩, h2⟩
    obtain ⟨g, s, t, d⟩ := (e.cov.fib K _ _).1 h1.symm
    have h3 : ∀ i k, (L : ℤ) ∣ t i k := fun i k => by
      have h4 := h2 i k
      rw [hom y p _ _ _ i k d] at h4
      obtain ⟨m, hm⟩ := hL
      obtain ⟨c, hc⟩ := int_dvd_of_profinite_dvd_of_ne_zero hN _ h4
      exact ⟨t i k - m * c, by
        have : (L : ℤ) = 2 * m + 1 := by exact_mod_cast hm
        linear_combination (-(m : ℤ)) * hc - t i k * this⟩
    choose u hu using h3
    have hd : x' = divisionMap h0 x :=
      (Subtype.ext (Prod.ext hτ ((inv_smul_eq_iff₀ h0).2 hx)) : divisionMap h0 x = x').symm
    subst hd
    refine ⟨_, ⟨y, _, p, p.map (divisionMap h0).continuous,
      fun a => ⟨rfl, (smul_inv_smul₀ h0 _).symm⟩, Eq.symm ?_, rfl⟩, rfl⟩
    refine (e.cov.fib K _ _).2 ⟨g, s, u, d.1, d.2.1, fun i => ?_⟩
    change (L : ℝ)⁻¹ • y.1.2 i = _ • rm ((L : ℝ)⁻¹ • x.1.2 i) g + _
    rw [d.2.2 i, hr]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hu]
    push_cast
    field_simp

end PadicSections.GrothendieckTeichmullerTheory.R
