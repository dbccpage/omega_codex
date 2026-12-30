import Gln.AnabelianGeometry.ReciprocityLaw.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Semilinear
open Filter Topology Matrix Polynomial MulAction

theorem mem_span_invariants {G C V : Type} [Group G] [Field C] [AddCommGroup V] [Module C V]
    (φ : G →* RingAut C) (a : G → V →+ V) (hmul : ∀ g h x, a (g * h) x = a g (a h x))
    (hsmul : ∀ g (c : C) x, a g (c • x) = φ g c • a g x) {t : C}
    (ht : (Set.range fun g => φ g t).Finite) {x : V} (hx : ∀ g, φ g t = t → a g x = x) :
    x ∈ Submodule.span C {y | ∀ g, a g y = y} := by
  classical
  let _ : MulSemiringAction G C := .compHom C φ
  have : Fintype (orbit G t) := ht.fintype
  obtain ⟨f, hf⟩ : ∃ f : C → V, ∀ g : G, f (g • t) = a g x := by
    refine ⟨_, Function.FactorsThrough.extend_apply (f := fun g : G => g • t)
      (g := fun g => a g x) (fun g h e => ?_) 0⟩
    have := congrArg (a h) (hx (h⁻¹ * g) ((mul_smul h⁻¹ g t).trans (inv_smul_eq_iff.2 e)))
    rwa [← hmul, mul_inv_cancel_left] at this
  have key (P : C[X]) : ∑ u : orbit G t, P.eval u.1 • f u ∈ Submodule.span C {y | ∀ g, a g y = y} := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => simpa only [eval_add, add_smul, Finset.sum_add_distrib] using add_mem hP hQ
    | monomial n c =>
      simp only [eval_monomial, mul_smul, ← Finset.smul_sum]
      refine Submodule.smul_mem _ _ (Submodule.subset_span fun g => ?_)
      rw [map_sum]
      refine Fintype.sum_equiv (toPerm g) _ _ ?_
      rintro ⟨_, h, rfl⟩
      change a g ((h • t) ^ n • f (h • t)) = φ g (h • t) ^ n • f (g • h • t)
      rw [hsmul, map_pow, ← mul_smul g, hf, hf, hmul]
  let u : orbit G t := ⟨_, mem_orbit t 1⟩
  have h := key (Lagrange.basis .univ Subtype.val u)
  rwa [Fintype.sum_eq_single u fun v hv => by
    rw [Lagrange.eval_basis_of_ne hv.symm (Finset.mem_univ _), zero_smul],
    Lagrange.eval_basis_self Subtype.val_injective.injOn (Finset.mem_univ _), one_smul C, hf,
    hx 1 (one_smul G t)] at h

variable {ℓ N : ℕ} [Fact ℓ.Prime]

theorem denseRange_of_isAlgClosed {k : Type} [Field k] [IsAlgClosed k] (ι : k →+* ℂ_[ℓ]) :
    DenseRange ι := by
  have : CharZero k := ι.charZero
  refine dense_closure.1 (Dense.mono ?_ UniformSpace.Completion.denseRange_coe)
  rintro _ ⟨x, rfl⟩
  have hx : IsIntegral ℚ_[ℓ] (x : ℂ_[ℓ]) :=
    (Algebra.IsIntegral.isIntegral (R := ℚ_[ℓ]) x).algebraMap (B := ℂ_[ℓ])
  generalize (x : ℂ_[ℓ]) = z at hx
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  let n := (minpoly ℚ_[ℓ] z).natDegree
  have hδ : 0 < (ε / max ‖z‖ 1) ^ n / (n + 1) := by positivity
  obtain ⟨P, hP, hdeg, hcoeff⟩ := exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast ℓ) (minpoly.monic hx) hδ
  obtain ⟨y, hy, h⟩ := exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt hδ (minpoly.aeval ℚ_[ℓ] z)
    (minpoly.monic hx) (hP.map _) (by rw [natDegree_map, hdeg]) hcoeff (IsAlgClosed.splits _)
  rw [aroots_def, Polynomial.map_map, Subsingleton.elim (RingHom.comp _ _) (ι.comp (algebraMap ℚ k)),
    ← Polynomial.map_map, (IsAlgClosed.splits _).roots_map] at hy
  obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hy
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity)
    (minpoly.natDegree_pos hx).ne', div_mul_cancel₀ _ (by positivity)] at h
  exact ⟨_, ⟨y, rfl⟩, (dist_eq_norm _ _).trans_lt h⟩

theorem apply_algebraMap {s : RingAut ℂ_[ℓ]} (hs : Continuous s) (c : ℚ_[ℓ]) :
    s (algebraMap _ _ c) = algebraMap _ _ c :=
  (Padic.denseRange_ratCast ℓ).induction_on c
    (isClosed_eq (hs.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) fun q => by
      simp only [map_ratCast]

theorem norm_apply_lt {s : RingAut ℂ_[ℓ]} (hs : Continuous s) {c : ℚ_[ℓ]} {x : ℂ_[ℓ]}
    (hx : ‖x‖ < ‖c‖) : ‖s x‖ < ‖c‖ := by
  have hc := (norm_nonneg x).trans_lt hx
  rw [← div_lt_one hc, ← norm_algebraMap' ℂ_[ℓ] c, ← norm_div,
    ← tendsto_pow_atTop_nhds_zero_iff_norm_lt_one] at hx ⊢
  simpa only [Function.comp_def, map_pow, map_div₀, map_zero, apply_algebraMap hs] using
    (hs.tendsto 0).comp hx

variable {K : Type} [Field K] (ι : AlgebraicClosure K →+* ℂ_[ℓ])

variable (ℓ) in
def cyclotomic : GaloisGroup K →* ℂ_[ℓ] :=
  ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).comp PadicInt.Coe.ringHom).toMonoidHom.comp <| (Units.coeHom _).comp <|
    (cyclotomicCharacter (AlgebraicClosure K) ℓ).comp (MulSemiringAction.toRingAut _ _)

theorem cyclotomic_apply (σ : GaloisGroup K) : cyclotomic ℓ σ =
    algebraMap ℚ_[ℓ] ℂ_[ℓ] (cyclotomicCharacter _ ℓ σ.toRingEquiv : ℤ_[ℓ]) := rfl

@[simp] theorem cyclotomic_ne_zero (σ : GaloisGroup K) : cyclotomic ℓ σ ≠ 0 :=
  ((Group.isUnit σ).map _).ne_zero

theorem continuous_cyclotomic : Continuous (cyclotomic ℓ (K := K)) :=
  (continuous_algebraMap ℚ_[ℓ] ℂ_[ℓ]).comp (continuous_subtype_val.comp
    ((Units.continuous_val (M := ℤ_[ℓ])).comp (cyclotomicCharacter.continuous ℓ K _)))

def decompositionGroup : Subgroup (GaloisGroup K × RingAut ℂ_[ℓ]) where
  carrier := {g | Continuous g.2 ∧ ∀ y, g.2 (ι y) = ι (g.1 y)}
  one_mem' := ⟨continuous_id, fun _ => rfl⟩
  mul_mem' {g _} hg hh := ⟨hg.1.comp hh.1, fun y => (congrArg g.2 (hh.2 y)).trans (hg.2 _)⟩
  inv_mem' {g} hg :=
    ⟨(AlgEquiv.ofRingEquiv (apply_algebraMap hg.1)).toLinearEquiv.continuous_symm hg.1,
      fun y => g.2.symm_apply_eq.2 (by simp [hg.2])⟩

def nearOne : Filter (decompositionGroup ι) := comap (·.1.1) (𝓝 1)

theorem tendsto_apply (z : ℂ_[ℓ]) : Tendsto (·.1.2 z) (nearOne ι) (𝓝 z) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨c, hc, hcε⟩ := NormedField.exists_norm_lt ℚ_[ℓ] (half_pos hε)
  obtain ⟨y, hy⟩ := (denseRange_of_isAlgClosed ι).exists_dist_lt z hc
  refine mem_comap.2 ⟨_, (stabilizer_isOpen_of_isIntegral (K := K) y).mem_nhds (one_mem _),
    fun g (hg : g.1.1 y = y) => (dist_triangle_right _ _ (ι y)).trans_lt ?_⟩
  have := norm_apply_lt g.2.1 ((dist_eq_norm _ _).symm.trans_lt hy)
  rw [map_sub, g.2.2, hg, ← dist_eq_norm] at this
  linarith

variable {ι}

theorem exists_period (hN : N ≠ 0) {z : ℂ_[ℓ]} (hz : z ≠ 0)
    (h : ∀ᶠ g in nearOne ι, g.1.2 z = cyclotomic ℓ g.1.1 ^ N * z) :
    ∃ y ≠ 0, ∀ᶠ g in nearOne ι, g.1.2 y = cyclotomic ℓ g.1.1 * y := by
  obtain ⟨y, rfl⟩ := IsAlgClosed.exists_pow_nat_eq z hN.bot_lt
  have hy : y ≠ 0 := ne_zero_pow hN hz
  have hχ : Tendsto (cyclotomic ℓ ·.1.1) (nearOne ι) (𝓝 1) :=
    (continuous_cyclotomic.tendsto' 1 1 (map_one _)).comp tendsto_comap
  have hsum := tendsto_finsetSum (Finset.range N) fun i _ =>
    ((tendsto_apply ι y).pow i).mul ((hχ.mul_const y).pow (N - 1 - i))
  rw [one_mul, geom_sum₂_self] at hsum
  refine ⟨y, hy, ?_⟩
  filter_upwards [h, hsum.eventually_ne (b₂ := 0) (by simp [hN, hy])] with g hg hne
  rw [← sub_eq_zero, ← mul_eq_zero_iff_left hne, geom_sum₂_mul, ← map_pow, hg, mul_pow, sub_self]

variable [NumberField K] {ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]}

theorem mem_hodgeTatePart {w : ℕ} {x : Fin N → ℂ_[ℓ]} (hx : ∀ᶠ g in nearOne ι,
    matrixOver ρ ℂ_[ℓ] g.1.1 *ᵥ (g.1.2 ∘ x) = cyclotomic ℓ g.1.1 ^ w • x) :
    x ∈ hodgeTatePart ρ ι w := by
  obtain ⟨U, hU, hx⟩ := mem_comap.1 hx
  obtain ⟨F, _, hF⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  let B := Field.powerBasisOfFiniteOfSeparable K F
  let M (σ : GaloisGroup K) := (cyclotomic ℓ σ ^ w)⁻¹ • matrixOver ρ ℂ_[ℓ] σ
  have hM (σ y z) : M σ *ᵥ y = z ↔ matrixOver ρ ℂ_[ℓ] σ *ᵥ y = cyclotomic ℓ σ ^ w • z := by
    rw [smul_mulVec, inv_smul_eq_iff₀ (by simp)]
  refine Submodule.span_mono (fun y hy σ s hs hσ => ?_)
    (mem_span_invariants ((MonoidHom.snd _ _).comp (decompositionGroup ι).subtype)
      (fun g => .mk' (fun y => M g.1.1 *ᵥ (g.1.2 ∘ y)) fun y z => by rw [map_comp_add, mulVec_add])
      (fun g h y => ?_) (fun g c y => ?_) (t := ι B.gen) ?_ fun g hg => (hM _ _ _).2 (hx (hF ?_)))
  · exact (hM _ _ _).1 (hy ⟨(σ, s), hs, hσ⟩)
  · have hmul : M (g.1.1 * h.1.1) = M g.1.1 * M h.1.1 := by
      simp only [M, matrixOver, map_mul, Units.val_mul, Matrix.map_mul, mul_pow, mul_inv,
        smul_mul_smul_comm]
    change M (g.1.1 * h.1.1) *ᵥ (g.1.2 ∘ h.1.2 ∘ y) = M g.1.1 *ᵥ (g.1.2 ∘ (M h.1.1 *ᵥ _))
    rw [hmul, ← mulVec_mulVec]
    congr 1
    ext i
    simp [M, mulVec, dotProduct, matrixOver, cyclotomic_apply, apply_algebraMap g.2.1]
  · exact (congrArg _ (funext fun i => map_mul g.1.2 c (y i))).trans
      (mulVec_smul (M g.1.1) (g.1.2 c) (g.1.2 ∘ y))
  · refine (Set.finite_range fun f : F →ₐ[K] AlgebraicClosure K => ι (f B.gen)).subset ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨g.1.1.toAlgHom.comp F.val, (g.2.2 _).symm⟩
  · exact AlgHom.congr_fun (B.algHom_ext (f := g.1.1.toAlgHom.comp F.val) (g := F.val)
      (ι.injective ((g.2.2 _).symm.trans hg)))

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights.Semilinear
