import Gln.ForMathlib.Compatibility02.Lemmas

namespace GeneralLemmas

instance isBotZeroClass_pi {ι : Type*} {α : ι → Type*} [∀ i, LE (α i)] [∀ i, Zero (α i)]
    [∀ i, IsBotZeroClass (α i)] : IsBotZeroClass (∀ i, α i) := ⟨fun _ _ => zero_le⟩

@[scoped simp] theorem single_apply_eq_zero {ι : Type*} {M : ι → Type*} [DecidableEq ι]
    [∀ i, Zero (M i)] {i j : ι} {x : M i} : Pi.single i x j = 0 ↔ j = i → x = 0 := by
  rcases eq_or_ne j i with rfl | ij
  · simp
  · simp [ij]

theorem indicator_le_self {α M : Type*} [Preorder M] [Zero M] [IsBotZeroClass M] (s : Set α)
    (f : α → M) : s.indicator f ≤ f := Set.indicator_le_self' fun _ _ => zero_le

scoped macro "lia" " [" ts:term,* "]" : tactic => do
  let facts ← ts.getElems.mapM fun t => `(tactic| have := $t)
  `(tactic| ($[$facts];*; first | omega | lia))

theorem pow_sub_one_dvd_pow_sub_one_iff {a b c : ℕ} (ha : 1 < a) :
    a ^ b - 1 ∣ a ^ c - 1 ↔ b ∣ c := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one, Nat.sub_eq_zero_iff_le,
    ← pow_zero a, Nat.pow_le_pow_iff_right ha, Nat.le_zero, Nat.dvd_iff_mod_eq_zero]

theorem eq_of_index_dvd_index {G : Type*} [AddGroup G] {H K : AddSubgroup G} [hK : K.FiniteIndex]
    (le : H ≤ K) (dvd : H.index ∣ K.index) : H = K := by
  rw [← le.ge_iff_eq, ← AddSubgroup.relIndex_eq_one, ← Nat.dvd_one]
  exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_ne_zero hK.index_ne_zero)
    (by simpa [AddSubgroup.relIndex_mul_index le])

theorem isFiniteRelIndex_map {G G' : Type*} [AddGroup G] [AddGroup G'] {H K : AddSubgroup G}
    (f : G →+ G') (h : H.IsFiniteRelIndex K) : (H.map f).IsFiniteRelIndex (K.map f) := by
  refine ⟨fun zero => h.relIndex_ne_zero ?_⟩
  rw [← AddSubgroup.relIndex_comap] at zero
  exact AddSubgroup.relIndex_eq_zero_of_le_left (AddSubgroup.le_comap_map f H) zero

theorem finrank_range_add_finrank_ker.{v} {R N : Type*} {M : Type v} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [HasRankNullity.{v} R] [StrongRankCondition R]
    [Module.Finite R M] (f : M →ₗ[R] N) :
    Module.finrank R f.range + Module.finrank R f.ker = Module.finrank R M := by
  rw [← f.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

section
open MeasureTheory Real Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_comp_exp (g : ℝ → E) : ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem measure_lt_top_of_finite {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    {s : Set α} (hs : s.Finite) : μ s < ⊤ := by
  rw [← s.biUnion_of_singleton]
  exact measure_biUnion_lt_top hs fun _ _ ↦ measure_singleton_lt_top

end

theorem riemannZeta_eq_zero_iff_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    riemannZeta s = 0 ↔ ∃ n : ℕ, s = -2 * (n + 1) := by
  refine ⟨fun zero => ?_, fun ⟨n, h⟩ => h ▸ riemannZeta_neg_two_mul_nat_add_one n⟩
  have ne : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at zero
  have le : 1 ≤ (1 - s).re := by simpa
  have other := riemannZeta_ne_zero_of_one_le_re le
  rw [riemannZeta_def_of_ne_zero (Complex.ne_zero_of_re_pos (by linarith)),
    completedRiemannZeta_one_sub] at other
  rw [riemannZeta_def_of_ne_zero ne, div_eq_zero_iff] at zero
  obtain ⟨_ | n, rfl⟩ := Complex.Gammaℝ_eq_zero_iff.1 (zero.resolve_left (div_ne_zero_iff.1 other).1)
  · simp at ne
  · exact ⟨n, by push_cast; ring⟩

section
variable {k G V : Type*} [Group G] [Semiring k] [AddCommMonoid V] [Module k V]

def vectorStabilizer (ρ : Representation k G V) (v : V) : Subgroup G where
  carrier := {g : G | ρ g v = v}
  mul_mem' {a b} (ha : ρ a v = v) (hb : ρ b v = v) := by
    show ρ (a * b) v = v
    rw [map_mul, Module.End.mul_apply, hb, ha]
  one_mem' := by simp
  inv_mem' {g} (hg : ρ g v = v) := by
    show ρ g⁻¹ v = v
    rw [← hg, Representation.inv_self_apply, hg]

@[simp] theorem mem_vectorStabilizer {ρ : Representation k G V} {v : V} {g : G} :
    g ∈ vectorStabilizer ρ v ↔ ρ g v = v := Iff.rfl

theorem vectorStabilizer_conj (ρ : Representation k G V) (g : G) (v : V) :
    vectorStabilizer ρ (ρ g v) = (vectorStabilizer ρ v).map (MulAut.conj g) := by
  ext x
  refine ⟨fun (h : ρ x (ρ g v) = ρ g v) ↦ ⟨g⁻¹ * x * g, by simp [h], by simp [mul_assoc]⟩, ?_⟩
  rintro ⟨y, hy : ρ y v = v, rfl⟩
  simp [hy]

end

open IsDedekindDomain HeightOneSpectrum in
theorem valuationSubring_valuation_injective {R : Type*} [CommRing R] [IsDedekindDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    Function.Injective fun p : HeightOneSpectrum R ↦ (p.valuation K).valuationSubring :=
  fun _ _ h ↦ eq_of_valuation_isEquiv_valuation ((Valuation.isEquiv_iff_valuationSubring ..).mpr h)

open Ideal MulAction
open scoped Pointwise

theorem mem_inertia {R G : Type*} [Ring R] [Group G] [MulAction G R] {I : Ideal R} {σ : G} :
    σ ∈ I.inertia G ↔ ∀ x, σ • x - x ∈ I := Iff.rfl

theorem inertia_smul {M R : Type*} [Group M] [Ring R] [MulSemiringAction M R] (g : M)
    (I : Ideal R) : (g • I).inertia M = (I.inertia M).map (MulAut.conj g) := by
  ext x
  simp_rw [Subgroup.map_equiv_eq_comap_symm, Subgroup.mem_comap, MonoidHom.coe_coe,
    MulAut.conj_symm_apply, mem_inertia, mem_pointwise_smul_iff_inv_smul_mem]
  rw [← (MulAction.toPerm g).forall_congr_right]
  simp [mul_smul, smul_sub]

variable {R S G G' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [Group G] [Group G'] [MulSemiringAction G S] [MulSemiringAction G' R]
  (f : G →* G') (H : Subgroup G) [Finite H] [Algebra.IsInvariant R S H]
  (p : Ideal R) (q : Ideal S) [q.LiesOver p] [q.IsPrime]

theorem map_stabilizer_of_surjective (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (stabilizer G q).map f = stabilizer G' p := by
  replace hf_ker (h : H) : f h = 1 := hf_ker h.2
  have : SMulCommClass H R S := ⟨fun h x y ↦ by simp [Algebra.smul_def, H.smul_def, ← hf, hf_ker]⟩
  apply le_antisymm
  · rintro - ⟨g, hg, rfl⟩
    ext x
    rw [SetLike.mem_coe, mem_stabilizer_iff] at hg
    simp_rw [mem_pointwise_smul_iff_inv_smul_mem, over_def q p, mem_under, ← map_inv, hf,
      ← mem_pointwise_smul_iff_inv_smul_mem, hg]
  · intro g hg
    obtain ⟨g, rfl⟩ := hf_surj g
    have : (g • q).under R = q.under R := by
      ext x
      rw [mem_under, mem_pointwise_smul_iff_inv_smul_mem, ← hf, ← mem_under, ← over_def q p,
        map_inv, ← mem_pointwise_smul_iff_inv_smul_mem, hg]
    obtain ⟨g', hg'⟩ := Algebra.IsInvariant.exists_smul_of_under_eq R S H (g • q) q this
    exact ⟨g' * g, by simpa [mul_smul, eq_comm], by simp [hf_ker]⟩

theorem map_inertia_of_surjective (hf_surj : Function.Surjective f) (hf_ker : H ≤ f.ker)
    (hf : ∀ g x, algebraMap R S (f g • x) = g • algebraMap R S x) :
    (q.inertia G).map f = p.inertia G' := by
  have h_stab := (map_stabilizer_of_surjective f H p q hf_surj hf_ker hf).ge
  replace hf_ker (h : H) : f h = 1 := hf_ker h.2
  have : SMulCommClass H R S := ⟨fun h x y ↦ by simp [Algebra.smul_def, H.smul_def, ← hf, hf_ker]⟩
  apply le_antisymm
  · rintro - ⟨g, hg, rfl⟩ x
    simpa [over_def q p, map_sub, hf] using hg (algebraMap R S x)
  · intro g hg
    obtain ⟨g, rfl⟩ : ∃ g' : stabilizer G q, f g' = g := by
      simpa using h_stab (p.inertia_le_stabilizer hg)
    let φ : (S ⧸ q) ≃ₐ[R ⧸ p] (S ⧸ q) :=
    { __ := Quotient.stabilizerHom q (q.under ℤ) G g
      commutes' x := by
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        specialize hg x
        rw [Submodule.mem_toAddSubgroup, over_def q p, mem_under, map_sub, hf,
          ← Ideal.Quotient.eq] at hg
        exact hg }
    obtain ⟨g', hg'⟩ := Quotient.stabilizerHom_surjective H p q φ
    refine ⟨(g'.1.1)⁻¹ * g, fun x => ?_, by simp [hf_ker]⟩
    have same : g.1 • x - g'.1.1 • x ∈ q :=
      Ideal.Quotient.eq.1 (AlgEquiv.congr_fun hg' (Ideal.Quotient.mk q x)).symm
    have fixes : g'.1.1 • q = q := g'.2
    have moved := mem_pointwise_smul_iff_inv_smul_mem.1 (fixes.ge same)
    simpa [smul_sub, mul_smul] using moved

end GeneralLemmas
