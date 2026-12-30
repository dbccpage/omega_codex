import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.LocalMap
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.Blocks
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.IteratedIntegrals.CoefficientSum
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Characters
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
open C.Rec Loc
open Blk (twist)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {F : Loc.Model 𝔈 K} {Λ : Legs F}
  {J V 𝒜 : Type} [LinearOrder J] [Fintype J] [NormedAddCommGroup V] [NormedSpace ℂ_[p] V] [CompleteSpace V]
  {I : (Node Λ J → ℂ_[p]) →ₗ[ℂ_[p]] V} {ε : J → Kˣ →ₜ* ℂ_[p]ˣ} {v : (Kˣ →ₜ* ℂ_[p]ˣ) → (J → Emb p K) → (J → Kˣ) → V}

theorem exists_far (hε : ∀ j, IsLocallyConstant (ε j)) (D : ℕ) : ∃ n > 0, ∀ (ϑ : Kˣ →ₜ* ℂ_[p]ˣ) (u : Kˣ) (e : Multiset J), ‖(u : K)‖ = 1 → 0 < e.card → e.card ≤ D →
    chr (ε · * ϑ) e u = 1 → ϑ u ^ n = 1 := by
  have H (j) : ∃ n > 0, ∀ u : Kˣ, ‖(u : K)‖ = 1 → ε j u ^ n = 1 := by
    let G : Subgroup Kˣ := ((normHom (α := K)).toMonoidHom.comp (Units.coeHom K)).ker
    have : CompactSpace G := isCompact_iff_compactSpace.1 (isCompact_units K)
    obtain ⟨n, n0, e⟩ := (Chars.isOfFinOrder_of_eventually (χ := (ε j).comp ⟨G.subtype, continuous_subtype_val⟩)
      ((((hε j).comp_continuous continuous_subtype_val).eventually_eq (1 : G)).mono fun _ h => h.trans (map_one (ε j)))).exists_pow_eq_one
    exact ⟨n, n0, fun u h => (Chars.pow_apply _ n _).symm.trans (DFunLike.congr_fun e (⟨u, h⟩ : G)) |>.symm.symm⟩
  choose n n0 h using H
  have : 0 < ∏ j, n j := Finset.prod_pos fun j _ => n0 j
  refine ⟨(∏ j, n j) * D.factorial, by positivity, fun ϑ u e un a b z => ?_⟩
  have key (e : Multiset J) : chr (ε · * ϑ) e u ^ ∏ j, n j = (ϑ u ^ ∏ j, n j) ^ e.card := by
    induction e using Multiset.induction with
    | empty => simp
    | cons j e ih =>
      obtain ⟨d, q⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ j)
      rw [chr_cons, Chars.mul_apply, Chars.mul_apply, mul_pow, mul_pow, ih, Multiset.card_cons, pow_succ', q, pow_mul (ε j u), h j u un, one_pow, one_mul]
  obtain ⟨d, q⟩ := Nat.dvd_factorial a b
  rw [q, pow_mul, pow_mul, ← key, z, one_pow, one_pow]

theorem IsIntegral.exists_sum [NormedCommRing 𝒜] [NormedAlgebra ℂ_[p] 𝒜] {X R : Type} [NormedCommRing R] [NormedAlgebra ℂ_[p] R] (h : IsIntegral ε v I) {L} (g : Grows I L)
    {Φ : Node Λ J → R} (a : Adm .univ Φ) {M : Submonoid (X → ℂ_[p])} {U} (l : (J → ℤ) → X → 𝒜 →L[ℂ_[p]] R →L[ℂ_[p]] ℂ_[p])
    (hol : ∀ k r, UnifLim M U fun χ => (l k χ).flip r) (le : ∀ k, ∀ χ ∈ U, ∀ f, L ^ len k * ‖l k χ f‖ ≤ 2⁻¹ ^ len k * ‖f‖) :
    ∃ t : X → 𝒜 →L[ℂ_[p]] V, UnifLim M U t ∧ ∀ χ ∈ U, ∀ f, HasSum (fun k => integ I 0 k (l k χ f ∘ Φ)) (t χ f) := by
  obtain ⟨C, C0, b⟩ := g.le 0 a
  have H (k χ) : ∃ T : 𝒜 →L[ℂ_[p]] V, ∀ f, T f = integ I 0 k (l k χ f ∘ Φ) :=
    ⟨LinearMap.mkContinuous (integ I 0 k ∘ₗ ⟨⟨fun l : R →L[ℂ_[p]] ℂ_[p] => l ∘ Φ, fun _ _ => rfl⟩, fun _ _ => rfl⟩) (C * L ^ len k)
      (fun l => (b k l).trans_eq (mul_assoc ..).symm) ∘L l k χ, fun _ => rfl⟩
  choose T e using H
  have bd (k χ) (m : χ ∈ U) : ‖T k χ‖ ≤ C * 2⁻¹ ^ len k := (T k χ).opNorm_le_bound (by positivity) fun f => by
    rw [e, mul_assoc]; exact (b k _).trans (mul_le_mul_of_nonneg_left (le k χ m f) C0.le)
  refine ⟨_, UnifLim.tsum_of_summable (fun k => .of_approx (2⁻¹ ^ len k) fun d d0 => ?_) (summable_len.mul_left C) bd, fun χ m f =>
    (((summable_len.mul_left C).of_norm_bounded (bd · χ m)).hasSum.mapL (.apply ℂ_[p] V f)).congr_fun fun k => (e k χ f).symm⟩
  obtain ⟨ι, _, x, y, -, r⟩ := h.finiteRank a ∅ (by simp) k d0
  refine ⟨_, UnifLim.sum .univ fun i _ => (hol k (x i)).map ((ContinuousLinearMap.smulRightL ℂ_[p] 𝒜 V).flip (y i)),
    fun χ m => ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => le_trans (by simpa [e] using r (l k χ f)) (b := d * ‖l k χ f‖) ?_⟩
  have := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ g.1)).trans (le k χ m f)
  nlinarith

variable (Λ) in
theorem exists_pow_bound {U : Set (Chars Kˣ ℂ_[p])} (h : Chars.Affinoid U) : ∃ M ≥ (1 : ℝ), ∀ χ ∈ U, ∀ k : J → ℤ, ‖(χ (∏ j, uniformiserPowers Λ k j) : ℂ_[p])‖ ≤ M ^ len k := by
  obtain ⟨A, a⟩ := h.bdd (.mk0 _ Λ.U.ne)
  obtain ⟨B, b⟩ := h.bdd (.mk0 _ Λ.U.ne)⁻¹
  refine ⟨max 1 (max A B), le_max_left _ _, fun χ m k => ?_⟩
  rw [map_prod, Units.coe_prod, norm_prod, len, ← Finset.prod_pow_eq_pow_sum]
  gcongr with j
  obtain ⟨n, e | e⟩ := (k j).eq_nat_or_neg <;> simp only [uniformiserPowers, e, zpow_neg, zpow_natCast, ← inv_pow, map_pow, Units.val_pow_eq_pow_val, norm_pow, Int.natAbs_neg, Int.natAbs_natCast] <;> gcongr
  exacts [(a χ m).trans (by simp), (b χ m).trans (by simp)]

theorem IsIntegral.hasVectors (h : IsIntegral ε v I) (hp : p ≠ 2) (hε : ∀ j, IsLocallyConstant (ε j)) (m) : ∃ n > 0, HasVectors Λ (PuncturedDisc₂.frame Λ hp) ε m n v := by
  obtain ⟨n, n0, far⟩ := exists_far hε (2 ^ Fintype.card J)
  obtain ⟨L, gr⟩ : ∃ L, Grows I L := h.bound
  refine ⟨n, n0, fun U hU => ?_⟩
  obtain ⟨M, M1, hM⟩ := exists_pow_bound (J := J) Λ hU
  have L1 := gr.1
  refine ⟨2 * L * M, by nlinarith, fun 𝒜 _ _ _ _ _ _ _ b c hb hc R η u x hx lin no z => ?_⟩
  have cx (a : ℂ_[p]) : x (algebraMap _ _ a) = a := UniformSpace.Completion.induction_on a (isClosed_eq (hx.comp (continuous_algebraMap ℂ_[p] R.R)) continuous_id)
    fun a => (congrArg x (IsScalarTower.algebraMap_apply _ ℂ_[p] R.R a)).symm.trans (lin a)
  obtain ⟨Φ, g, adm, ne, H⟩ := exists_integrand_blocks Λ 𝒜 hp ⟨⟨x, cx⟩, hx⟩ no z
  let ev (χ) : R.R →A[ℂ_[p]] 𝒜 := ⟨⟨R.ev χ, R.ev_const χ⟩, R.continuous χ⟩
  obtain ⟨E, hE⟩ : ∃ E : _ → R.R →L[ℂ_[p]] 𝒜, ∀ χ r, E χ r = R.ev χ r := ⟨fun χ => ⟨(ev χ).1.toLinearMap, R.continuous χ⟩, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (J → ℤ) → Chars Kˣ ℂ_[p] → 𝒜 →L[ℂ_[p]] 𝒜 →L[ℂ_[p]] ℂ_[p], ∀ k χ f y, B k χ f y = c ((∏ j, (twist (b j) (.id _) χ (uniformiserPowers Λ (-k) j) : 𝒜)) * (f * y)) :=
    ⟨fun k χ => .compL _ 𝒜 𝒜 _ (c ∘L .mul ℂ_[p] 𝒜 (∏ j, (twist (b j) (.id _) χ (uniformiserPowers Λ (-k) j) : 𝒜))) ∘L .mul ℂ_[p] 𝒜, fun _ _ _ _ => rfl⟩
  have hB' (k χ f y) : B k χ f y = χ (∏ j, uniformiserPowers Λ (-k) j) * c ((∏ j, (b j (uniformiserPowers Λ (-k) j) : 𝒜)) * (f * y)) := by
    rw [hB, ← smul_eq_mul (α := ℂ_[p]), ← map_smul, Algebra.smul_def]
    simp only [Blk.twist_apply, Finset.prod_mul_distrib, map_prod, Units.coe_prod]
    rw [mul_assoc, mul_left_comm]; rfl
  have le (k χ) (m : χ ∈ U) (f) : L ^ len k * ‖B k χ f‖ ≤ 2⁻¹ ^ len k * ‖f‖ := by
    refine (le_div_iff₀' (by positivity)).1 (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_)
    rw [hB']
    refine (norm_mul_le_of_le (hM χ m (-k)) ((le_div_iff₀' (by positivity)).2 ((hc (-k) _).trans (norm_mul_le f y)))).trans_eq ?_
    simp only [len, Pi.neg_apply, Int.natAbs_neg, mul_pow, inv_pow]; field_simp
  obtain ⟨t, hol, sum⟩ := h.exists_sum gr adm (fun k χ => ((B k χ).flip ∘L E χ).flip)
    (fun k r => ((Chars.Approx.apply (∏ j, uniformiserPowers Λ (-k) j)).unif.smul hU.unif ((R.hol r).map (B k 1).flip)).congr fun χ _ => by ext; simp [hB', hE])
    fun k χ m f => (le k χ m f).trans' (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun r =>
      (B k χ f).le_opNorm_of_le (x := E χ r) (hE χ r ▸ R.le_norm χ r)) (by positivity))
  refine ⟨g, t, ne, hol.approx, fun χ mem good => ?_⟩
  obtain ⟨alg, wt⟩ := good.isAlg.mul (isAlg_algHom fun _ => m).1
  rw [(isAlg_algHom _).2] at wt
  obtain ⟨w, hw⟩ : ∃ w : Emb p K → ℕ, ∀ τ, integerWeights (χ * algHom fun _ => m) τ = w τ ∧ 1 ≤ w τ :=
    ⟨fun τ => (integerWeights χ τ + m).toNat, fun τ => by have := good.pos τ; simp only [wt, Pi.add_apply]; omega⟩
  have s : sm (χ * algHom fun _ => m) = sm χ := by
    have (a b : Emb p K → ℤ) : algHom (a + b) = algHom a * algHom b := by simp only [algHom, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
    rw [sm, wt, this, mul_div_mul_right_eq_div, sm]
  obtain ⟨N, res⟩ := h.hasSum 𝒜 gr alg hw
  obtain ⟨θ, e⟩ : ∃ θ : J → Kˣ →ₜ* 𝒜ˣ, ∀ j, twist (b j) (.id _) χ = θ j * xw 𝒜 w := ⟨_, fun j => (div_mul_cancel _ _).symm⟩
  have con (j) : Const (θ j) (ε j * sm (χ * algHom fun _ => m)) := ⟨(hε j).mul alg.smooth, fun u un => by
    rw [← (xw 𝒜 w u).mul_left_inj, ← val_mul, ← e, xw, Blk.push_apply, ← map_mul, ← val_mul, sm, funext fun τ => (hw τ).1, mul_assoc, div_mul_cancel,
      Blk.twist_apply, hb j u un, ← map_mul, mul_right_comm, mul_assoc]; rfl⟩
  obtain ⟨Ψ, a, d, adm', same, ha, r, hd⟩ := H (ev χ) _ (u · χ mem) w θ _ N (fun τ => (hw τ).2) e con fun e a b =>
    good.far.imp fun u k => ⟨k.1, fun z => k.2 (s ▸ far _ u e k.1 a b z)⟩
  refine ⟨a, ha, fun f => (res θ _ d (B · χ f) (t χ f) (fun j => (con j).2) r ⟨(summable_len.mul_right _).of_nonneg_of_le (fun _ => by positivity) (le · χ mem f), fun k n y => ?_⟩
    ((sum χ mem f).congr_fun fun k => ?_)).congr_fun fun k => Finset.sum_congr rfl fun σ _ => ?_⟩
  · rw [hB, hB, ← smul_eq_mul (α := ℂ_[p]), ← map_smul, Algebra.smul_def, map_prod, show -k = -(k + n) + n by abel, uniformiserPowers_add]
    simp only [← xw_eq_algebraMap_prod, Pi.mul_apply, map_mul, Units.val_mul, e, val_mul, Finset.prod_mul_distrib]
    congr 1; ring
  · have := h.cauchy k .univ (Φ := B k χ f ∘ Ψ - B k χ f ∘ E χ ∘ Φ) ((adm'.map _).sub ((adm.map _).map _)) fun ω t => by simp [same ω (t · (by simp)), hE, ev]
    rw [map_sub, sub_eq_zero] at this
    refine (congrArg I (funext fun ω => (?_ : move w k _ ω = move 0 k _ ω))).trans this
    simp only [move, Function.comp, map_smul, smul_eq_mul, Pi.zero_apply, pow_zero, Finset.prod_const_one, div_one]
    exact mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (Node.ne _ j τ))
  · rw [← hB, show R.ev χ g * _ = _ from hd σ, map_smul, smul_eq_mul, mul_comm]
end ArtinSoluble.L.BerkovichSpaces.IteratedIntegrals
