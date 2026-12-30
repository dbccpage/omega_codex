import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Taylor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Kaplansky
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
open Laurent
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  {f : Chars G C → C} {X Y : Set (Chars G C)}

def toFn : Chars G C →* C(G, C) :=
  ⟨⟨fun χ => ⟨fun g => χ g, Units.continuous_val.comp (map_continuous χ)⟩, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem toFn_apply (χ : Chars G C) (g : G) : toFn χ g = χ g := rfl

theorem BDense.mono (h : BDense X) (e : X ⊆ Y) : BDense Y := fun f a b c => h f a b fun χ k => c χ (e k)

theorem BDense.translate (h : BDense X) (χ₀ : Chars G C) (e : ∀ χ ∈ X, χ₀ * χ ∈ Y) : BDense Y := fun f a b c χ => by
  simpa using h _ (a.translate χ₀) (b.imp fun _ h _ => h _) (fun χ k => c _ (e χ k)) (χ₀⁻¹ * χ)

variable [IsFiniteZpModule p G]
include hp

theorem hol_measure {V : Type} [NormedAddCommGroup V] [NormedSpace C V] (μ : C(G, C) →L[C] V) :
    Hol fun χ : Chars G C => μ (toFn χ) := by
  classical
  refine Hol.map μ fun U hU => UnifLim.approx (.of_approx 1 fun ε hε => ?_)
  obtain ⟨N, hN⟩ := IsFiniteZpModule.exists_openSubgroup (hU.equi ε hε)
  have := Fintype.ofFinite (G ⧸ N.toSubgroup)
  let e (q : G ⧸ N.toSubgroup) : C(G, C) := .comp ⟨Pi.single q 1, continuous_of_discreteTopology⟩ ⟨QuotientGroup.mk, continuous_quot_mk⟩
  refine ⟨fun χ => ∑ q, (χ q.out : C) • e q, .sum _ fun q _ => ((Approx.apply _).smul hU (.const _)).unif, fun χ hχ => ?_⟩
  rw [one_mul, norm_sub_rev, ContinuousMap.norm_le _ hε.le]
  intro g
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N.toSubgroup g
  have he (q) : e q g = if (g : G ⧸ N.toSubgroup) = q then 1 else 0 := Pi.single_apply q (1 : C) g
  simpa [he, hn, ← mul_sub_one, norm_eq_one] using hN n.2 χ hχ

variable [IsUltrametricDist C]

theorem dense_span (S : Submonoid (Chars G C)) (h : ∀ g, (∀ χ ∈ S, χ g = 1) → g = 1) :
    Dense (Submodule.span C (toFn '' (S : Set (Chars G C))) : Set C(G, C)) := by
  refine (kaplansky (Algebra.adjoin C (S.map toFn : Set C(G, C))) fun x y ne => ?_).mono ?_
  · contrapose! ne
    refine eq_of_div_eq_one (h _ fun χ k => ?_)
    rw [map_div, div_eq_one]
    exact Units.ext (ne (toFn χ) (Algebra.subset_adjoin ⟨χ, k, rfl⟩))
  · rw [← Subalgebra.coe_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]; rfl

variable [NormedAlgebra ℚ_[p] C] [IsAlgClosed C]

variable (G C) in
theorem dense_span_range : Dense (Submodule.span C (.range (toFn (G := G) (C := C))) : Set C(G, C)) := by
  simpa using dense_span (⊤ : Submonoid (Chars G C)) fun g h => not_not.1 fun k =>
    (exists_ne_one C k).elim fun χ k => k.2 (h χ trivial)

variable [CompleteSpace C]

theorem Hol.exists_measure [IsMulTorsionFree G] (hf : Hol f) {M : ℝ} (hM : ∀ χ, ‖f χ‖ ≤ M) :
    ∃ μ : C(G, C) →L[C] C, (∀ φ, ‖μ φ‖ ≤ M * ‖φ‖) ∧ ∀ χ, f χ = μ (toFn χ) := by
  let e : (Chars G C →₀ C) →ₗ[C] C(G, C) := Finsupp.linearCombination C toFn
  have de : DenseRange e := by simpa [← Finsupp.range_linearCombination, DenseRange, LinearMap.coe_range, e] using dense_span_range G C
  suffices k : ∀ c, ‖Finsupp.linearCombination C f c‖ ≤ M * ‖e c‖ from
    ⟨(Finsupp.linearCombination C f).extendOfNorm e, LinearMap.norm_extendOfNorm_apply_le de M k, fun χ => by
      simpa [e] using (LinearMap.extendOfNorm_eq de ⟨M, k⟩ (.single χ 1)).symm⟩
  intro c
  obtain ⟨n, g, hg⟩ := exists_torusBasis (p := p) G
  obtain ⟨a, ha⟩ := hg.hol_iff.1 hf
  let P (b : Chars G C → C) : Prop := ∀ x, ‖∑ χ ∈ c.support, b χ * χ x‖ ≤ ‖e c‖
  let S : Submonoid (Chars G C → C) := ⟨⟨{F | ∀ b, P b → P (F * b)}, fun h k b hb => by rw [mul_assoc]; exact h _ (k b hb)⟩, by simp⟩
  have hS (i) : (fun χ : Chars G C => (χ (g i) : C) - 1) ∈ S := fun b h x => Pow.sub_le (h (g i * x)) (h x) (by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by simp; ring)
  refine sum_le (hasSum_sum (s := c.support) fun χ _ => (ha χ).mul_left (c χ))
    (mul_nonneg ((norm_nonneg _).trans (hM 1)) (norm_nonneg _)) fun m => ?_
  simp only [mul_left_comm _ (a m), ← Finset.mul_sum]
  refine norm_mul_le_of_le (by simpa using hg.cauchy one_pos le_rfl (fun χ _ => ha χ) (fun χ _ => hM χ) m) ?_
  simpa [mon, mul_comm] using S.prod_mem (t := .univ) (fun i _ => pow_mem (hS i) (m i)) c
    (fun x => le_of_eq_of_le (by simp [e, Finsupp.linearCombination_apply, Finsupp.sum]) ((e c).norm_coe_le_norm x)) 1

theorem Hol.exists_measure' (hf : Hol f) {M : ℝ} (hM : ∀ χ, ‖f χ‖ ≤ M) : ∃ μ : C(G, C) →L[C] C, ∀ χ, f χ = μ (toFn χ) := by
  classical
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨n, e, -⟩ := IsFiniteZpModule.exists_equiv (p := p) G
  have := Fintype.ofFinite (CommGroup.torsion G)
  generalize CommGroup.torsion G = T at e this
  let H := Multiplicative (Fin n → ℤ_[p])
  let v (ξ : Chars T C) : T →* C := (Units.coeHom C).comp ξ.toMonoidHom
  have hv : v.Injective := fun _ _ h => ext_val fun g => congr($h g)
  have := @Fintype.ofFinite _ ((linearIndependent_monoidHom T C).comp v hv).finite
  let i : T →ₜ* G := (e.symm : T × H →ₜ* G).comp (.inl T H)
  let s : H →ₜ* G := (e.symm : T × H →ₜ* G).comp (.inr T H)
  choose μ _ hμ using fun ξ : Chars T C => (hf.affine ((ξ.comp (.fst T H)).comp (e : G →ₜ* T × H))
    (.comp (.snd T H) (e : G →ₜ* T × H))).exists_measure (p := p) fun _ => hM _
  refine ⟨(Fintype.card T : C)⁻¹ • ∑ ξ : Chars T C, ∑ t, (ξ t : C)⁻¹ • (μ ξ).comp
    (ContinuousMap.compCLM C C ⟨fun h => i t * s h, by fun_prop⟩), fun χ => ?_⟩
  have e1 (t) : ContinuousMap.compCLM C C ⟨fun h => i t * s h, by fun_prop⟩ (toFn χ) = (χ (i t) : C) • toFn (χ.comp s) := by ext; simp
  have e2 (ξ : Chars T C) : ∑ t, (ξ t : C)⁻¹ * χ (i t) = if ξ = χ.comp i then (Fintype.card T : C) else 0 := by
    have := sum_hom_units (v (ξ⁻¹ * χ.comp i))
    simp only [hv.eq_iff' (show v 1 = 1 from rfl), inv_mul_eq_one] at this
    simpa [v] using this
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply, e1, map_smul,
    smul_eq_mul, ← mul_assoc, ← Finset.sum_mul, e2, ← hμ]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq']
  rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  refine congrArg f (ContinuousMonoidHom.ext fun g => ?_)
  change χ g = χ (e.symm ((e g).1, 1)) * χ (e.symm (1, (e g).2))
  rw [← map_mul, ← map_mul, Prod.fst_mul_snd, e.symm_apply_apply]

theorem BDense.of_separates (S : Submonoid (Chars G C)) (h : ∀ g, (∀ χ ∈ S, χ g = 1) → g = 1) :
    BDense (S : Set (Chars G C)) := fun f hf ⟨_, hM⟩ k => by
  obtain ⟨μ, hμ⟩ := hf.exists_measure' hM
  obtain rfl : μ = 0 := ContinuousLinearMap.ext_on (dense_span S h) (Set.forall_mem_image.2 fun χ h => (hμ χ).symm.trans (k χ h))
  exact hμ

theorem BDense.finOrder : BDense {χ : Chars G C | IsOfFinOrder χ} :=
  .of_separates (CommMonoid.torsion (Chars G C)) fun _ h => not_not.1 fun k => (exists_ne_one C k).elim fun χ k => k.2 (h χ k.1)

theorem BDense.of_cosets {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (h : ∀ V : OpenSubgroup G, ∃ U ≤ V, ∃ θ ∈ ball C (U : Set G) r,
    ∀ ξ : Chars G C, (∀ u ∈ U, ξ u = 1) → θ * ξ ∈ X) : BDense X := fun f hf ⟨_, hM⟩ k => by
  obtain ⟨μ, hμ⟩ := hf.exists_measure' hM
  let _ : NontriviallyNormedField C := { non_trivial := ⟨(p : C)⁻¹, by simpa [Pow.norm_p p C] using hp.out.one_lt⟩ }
  suffices ‖μ‖ ≤ ‖μ‖ * r by
    obtain rfl : μ = 0 := (ContinuousLinearMap.opNorm_zero_iff μ).1 (by nlinarith [norm_nonneg μ])
    exact hμ
  refine μ.opNorm_le_bound' (by positivity) fun φ φ0 => ?_
  obtain ⟨V, hV⟩ := IsFiniteZpModule.exists_openSubgroup (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun u g => ‖φ g - φ (g * u)‖ ≤ r * ‖φ‖) fun g _ =>
      (Continuous.tendsto (f := fun z : G × G => ‖φ z.2 - φ (z.2 * z.1)‖) (by fun_prop) (1, g)).eventually_le_const (by
        simp only [mul_one, sub_self, norm_zero]; exact mul_pos h0 ((norm_nonneg _).lt_of_ne' φ0)))
  obtain ⟨U, hU, θ, hθ, h⟩ := h V
  have : IsClosed (U.toSubgroup : Set G) := U.isClosed
  let q : G →ₜ* G ⧸ U.toSubgroup := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  let L := (ContinuousLinearMap.mul C C(G, C) (toFn θ)).comp (ContinuousMap.compCLM C C ⟨q, q.continuous⟩)
  have z : μ.comp L = 0 := ContinuousLinearMap.ext_on (dense_span_range (G ⧸ U.toSubgroup) C) (Set.forall_mem_range.2 fun ξ =>
    (hμ (θ * ξ.comp q)).symm.trans (k _ (h _ fun u hu => (congrArg ξ ((QuotientGroup.eq_one_iff u).2 hu)).trans (map_one ξ))))
  let F : C(G ⧸ U.toSubgroup, C) := ⟨fun x => φ x.out / θ x.out, continuous_of_discreteTopology⟩
  rw [← sub_zero (μ φ), ← show μ (L F) = 0 from congr($z F), ← map_sub, mul_assoc]
  refine μ.le_opNorm_of_le ((ContinuousMap.norm_le _ (by positivity)).2 fun g => ?_)
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup g
  refine Pow.sub_le (hV (hU u.2) g trivial) (norm_mul_le_of_le (hθ _ u⁻¹.2) (φ.norm_coe_le_norm (g * u))) ?_
  change φ g - θ g * (φ (g : G ⧸ U.toSubgroup).out / θ (g : G ⧸ U.toSubgroup).out) = _
  simp only [hu, map_mul, Units.val_mul, Subgroup.coe_inv, map_inv, Units.val_inv_eq_inv_val]
  field_simp; ring

theorem BDense.of_orderOf [Finite ι] {g : ι → G} (hg : IsFreeFamily p g)
    (h : ∀ K : ℕ, ∃ k : ι → ℕ, (∀ i, K ≤ k i) ∧
      ∀ χ : Chars G C, IsOfFinOrder χ → (∀ i, orderOf (χ (g i)) = p ^ k i) → χ ∈ X) : BDense X := by
  classical
  have := Fintype.ofFinite ι
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨r, r0, r1, hr⟩ := Pow.exists_of_pow p C 1 one_pos
  refine .of_cosets r0 r1 fun V => ?_
  obtain ⟨K, hK⟩ := IsFiniteZpModule.exists_pow_mem (p := p) V
  obtain ⟨k, hk, h⟩ := h (K + 1)
  choose j hj using fun i => Nat.exists_eq_add_of_le' (hk i)
  obtain ⟨θ, fin, hθ⟩ : ∃ θ : Chars G C, IsOfFinOrder θ ∧ ∀ i, IsPrimitiveRoot (θ (g i)) (p ^ k i) := by
    choose ζ hζ using fun i => HasEnoughRootsOfUnity.exists_primitiveRoot C (p ^ k i)
    obtain ⟨N, _, e, -, he⟩ := hg.exists_equiv
    obtain ⟨θ, hθ, -⟩ := exists_of_free (IsFreeFamily.of_hom (.id (Multiplicative (ι → ℤ_[p]))) (g := fun i => .ofAdd (Pi.single i 1))
      fun _ => rfl) ζ fun i => Pow.lt_of_pow p (k := k i) (by simp [(hζ i).pow_eq_one])
    refine ⟨pull (.comp (.snd N _) (e : G →ₜ* N × Multiplicative (ι → ℤ_[p]))) θ, MonoidHom.isOfFinOrder _
      (isOfFinOrder_iff.2 ⟨∑ i, k i, IsFiniteZpModule.pi_ext fun i => Units.ext ?_⟩), fun i => IsPrimitiveRoot.coe_units_iff.1 (by simpa [he, hθ] using hζ i)⟩
    rw [pow_apply, Units.val_pow_eq_pow_val, hθ]
    exact ((hζ i).pow_eq_one_iff_dvd _).2 (pow_dvd_pow _ (Finset.single_le_sum (by simp) (Finset.mem_univ i)))
  obtain ⟨W, hW⟩ := exists_level fin
  let U : OpenSubgroup G := V ⊓ ⟨(rootsOfUnity p C).comap θ.toMonoidHom, Subgroup.isOpen_mono (fun x h => by simp [hW x h]) W.isOpen⟩
  refine ⟨U, inf_le_left, θ, fun u hu => hr _ ?_, fun ξ hξ => h _ (fin.mul (isOfFinOrder_of_eventually
    (eventually_of_mem U.mem_nhds_one hξ))) fun i => ?_⟩
  · simp [show (θ u : C) ^ p = 1 from (mem_rootsOfUnity' _ _).1 hu.2]
  have hθ := hθ i
  rw [hj, ← add_assoc] at hθ ⊢
  have e : (θ * ξ) (g i) ^ p ^ (j i + K) = θ (g i) ^ p ^ (j i + K) := by
    rw [mul_apply, mul_pow, ← map_pow ξ, hξ, mul_one]
    exact ⟨by rw [pow_add, pow_mul]; exact hK _, show θ _ ^ p = 1 by rw [map_pow, ← pow_mul]; exact hθ.pow_eq_one⟩
  exact orderOf_eq_prime_pow (e ▸ hθ.pow_ne_one_of_pos_of_lt (NeZero.ne _) (Nat.pow_lt_pow_succ hp.out.one_lt))
    (by rw [pow_succ, pow_mul, e, ← pow_mul]; exact hθ.pow_eq_one)

end ArtinSoluble.L.Chars
