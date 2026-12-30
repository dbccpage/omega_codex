import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.CharacteristicZeroChains.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical Topology
namespace ThetaMeasures.EfAuto.CharacteristicZeroChains
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.EF.An CategoryTheory ArtinAllFieldsProofs.EfAuto ArtinAllFieldsProofs.EfAuto.AlgebraicModule
open ArtinSoluble ArtinSoluble.L Filter

namespace Smooth2

theorem repr_map_of_basis_map {R R' M M' ι : Type} [CommRing R] [CommRing R'] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R' M'] {φ : R →+* R'} (f : M →ₛₗ[φ] M') (b : Module.Basis ι R M) (b' : Module.Basis ι R' M')
    (h : ∀ k, f (b k) = b' k) (x : M) (a : ι) : b'.repr (f x) a = φ (b.repr x a) := by
  conv_lhs => rw [← b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smulₛₗ, h, Module.Basis.repr_self, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · rw [Finsupp.notMem_support_iff.1 ha, map_zero]

theorem continuous_repr {X F W ι κ : Type} [TopologicalSpace X] [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [AddCommGroup W] [Module ℂ W] [Fintype κ] (e : ℂ ≃+* F) (T : X → W →ₗ[ℂ] W)
    (b : Module.Basis κ ℂ W) (h : ∀ x y, Continuous fun g => e (b.repr (T g (b y)) x))
    (b' : Module.Basis ι ℂ W) (a c : ι) : Continuous fun g => e (b'.repr (T g (b' c)) a) := by
  have hs : ∀ g, b'.repr (T g (b' c)) a
      = ∑ y, ∑ x, b.repr (b' c) y * (b.repr (T g (b y)) x * b'.repr (b x) a) := by
    intro g
    conv_lhs => rw [← b.sum_repr (b' c)]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [← b.sum_repr (T g (b y))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
  simp only [hs, map_sum, map_mul]
  exact continuous_finsetSum _ fun y _ => continuous_finsetSum _ fun x _ =>
    continuous_const.mul ((h x y).mul continuous_const)

theorem mem_pow_of_small {p : ℕ} [Fact p.Prime] {E : PField p} (B : EveryFieldAutomorphy.Dom E) (b : B.Pt)
    (hB : Function.Surjective (algebraMap (IntegerSubring₂ E) B)) (n : ℕ) (x : B)
    (hx : ‖b.f x‖ < ‖((p : PadicAlgCl p) ^ n)‖) : x ∈ IsLocalRing.maximalIdeal B ^ n := by
  obtain ⟨a, rfl⟩ := hB x
  rw [b.lin] at hx
  have hp0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : PadicAlgCl p) ^ n ≠ 0 := pow_ne_zero n hp0
  let a' : IntegerSubring₂ E := ⟨(a : PadicAlgCl p) / (p : PadicAlgCl p) ^ n, div_mem a.2.1 (pow_mem (natCast_mem E p) n), by
    rw [norm_div, div_le_one (norm_pos_iff.2 hpn)]
    exact hx.le⟩
  have ha : a = (p : IntegerSubring₂ E) ^ n * a' := Subtype.ext <| by
    simp only [Subring.coe_mul, SubmonoidClass.coe_pow, SubringClass.coe_natCast, a']
    exact (mul_div_cancel₀ _ hpn).symm
  have hp : (p : B) ∈ IsLocalRing.maximalIdeal B := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1 hu
    have h1 : ‖(p : PadicAlgCl p)‖ * ‖b.f v‖ = 1 := by
      rw [← map_natCast b.f p, ← norm_mul, ← map_mul, hv, map_one, norm_one]
    have h2 : ‖(p : PadicAlgCl p)‖ < 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p, norm_algebraMap', Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    nlinarith [b.le v, norm_nonneg (b.f v), norm_nonneg (p : PadicAlgCl p)]
  rw [ha, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)

end Smooth2

open Smooth2 in
theorem s2Smooth_holds : S2Smooth := by
  intro p _ D 𝔫 ι E B b hB J _ W₀ _ _ Wc wc hwc hAlg j Wj w hw
  obtain ⟨I, b₀, bC, hbC⟩ := hwc
  have : Finite I := Module.Finite.finite_basis b₀
  have := Fintype.ofFinite I
  obtain ⟨-, m, d, k, σ, bb, P, hσ, hP⟩ := hAlg
  have hval : ∀ (r s : Fin D.N), Continuous fun g : J => (g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).val r s := fun r s =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem r s
  have hdet : Continuous fun g : J => (g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).val.det :=
    (Units.continuous_val.comp continuous_subtype_val).matrix_det
  have hbb : ∀ x y, Continuous fun g : J => ι.symm (bb.repr (Wc.ρ g (bb y)) x) := by
    intro x y
    have hne : ∀ g : J, (∏ i, σ i (g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).val.det) ^ k ≠ 0 := fun g =>
      pow_ne_zero k (Finset.prod_ne_zero_iff.2 fun i _ =>
        (((Matrix.isUnit_iff_isUnit_det _).1 (g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).isUnit).map (σ i)).ne_zero)
    have heq : ∀ g : J, ι.symm (bb.repr (Wc.ρ g (bb y)) x) =
        MvPolynomial.eval (fun z => σ z.1 ((g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).val z.2.1 z.2.2))
          (MvPolynomial.map (ι.symm : ℂ →+* PadicAlgCl p) (P x y)) /
          (∏ i, σ i (g : ArtinAllFields.Cx.GA (UnderlyingNumberField 𝔫) D.N).val.det) ^ k := by
      intro g
      rw [eq_div_iff (hne g)]
      apply ι.injective
      rw [map_mul, map_pow, map_prod, ι.apply_symm_apply, hP g x y, MvPolynomial.eval_map,
        MvPolynomial.eval₂_eq_eval_map, ← RingEquiv.coe_toRingHom, MvPolynomial.eval_eq', MvPolynomial.eval_map,
        MvPolynomial.eval₂_eq']
      simp [map_sum, map_mul, map_prod, map_pow]
    simp only [heq]
    refine Continuous.div ((MvPolynomial.continuous_eval _).comp (continuous_pi fun z => (hσ z.1).comp (hval z.2.1 z.2.2))) ?_ hne
    exact (continuous_finsetProd _ fun i _ => (hσ i).comp hdet).pow k
  have hcont : ∀ a c, Continuous fun g : J => b.f (b₀.repr (W₀.ρ g (b₀ c)) a) := by
    intro a c
    have h := continuous_repr ι.symm (fun g => Wc.ρ g) bb hbb bC a c
    convert h using 2 with g
    rw [← hbC c, ← wc.eqv, repr_map_of_basis_map wc.f b₀ bC hbC]
    exact (ι.symm_apply_apply _).symm
  have hnear : ∀ a c, ∀ᶠ g : J in 𝓝 1,
      b₀.repr (W₀.ρ g (b₀ c) - b₀ c) a ∈ IsLocalRing.maximalIdeal B ^ (j + 1) := by
    intro a c
    have hr : (0 : ℝ) < ‖((p : PadicAlgCl p) ^ (j + 1))‖ :=
      norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    filter_upwards [Metric.tendsto_nhds.1 ((hcont a c).tendsto 1) _ hr] with g hg
    refine mem_pow_of_small B b hB.2 _ _ ?_
    rw [dist_eq_norm, map_one, Module.End.one_apply, ← map_sub] at hg
    rwa [map_sub, Finsupp.sub_apply]
  have hfix : ∀ v : W₀, ∀ᶠ g : J in 𝓝 1, Wj.ρ g (w.f v) = w.f v := by
    have hbase : ∀ c, ∀ᶠ g : J in 𝓝 1, Wj.ρ g (w.f (b₀ c)) = w.f (b₀ c) := by
      intro c
      filter_upwards [eventually_all.2 fun a => hnear a c] with g hg
      rw [← w.eqv, ← sub_eq_zero, ← map_sub, ← b₀.sum_repr (W₀.ρ g (b₀ c) - b₀ c), map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smulₛₗ]
      have : algebraMap B (Sh.TruncatedStageRing B j) (b₀.repr (W₀.ρ g (b₀ c) - b₀ c) a) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hg a)
      rw [this, zero_smul]
    intro v
    filter_upwards [eventually_all.2 hbase] with g hg
    rw [← b₀.sum_repr v]
    simp only [map_sum, map_smulₛₗ, RingHom.id_apply, hg]
  obtain ⟨K, b₁, bj, hbj⟩ := hw
  have : Finite K := Module.Finite.finite_basis b₁
  have := Fintype.ofFinite K
  intro v
  filter_upwards [eventually_all.2 fun c : K => hfix (b₁ c)] with g hg
  rw [← bj.sum_repr v]
  simp only [map_sum, map_smul, ← hbj, hg]

end ThetaMeasures.EfAuto.CharacteristicZeroChains
