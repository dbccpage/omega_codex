import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryPositions
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.WeilReciprocity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.VectorBundleRank
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Weierstrass
open Filter Topology
open scoped Matrix
noncomputable section
namespace ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] {C : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {F : Frame K}

namespace Euler
open Laurent
variable {Φ : weil K}
omit [HasQuad K]

theorem normalizedAbs_eq_one_iff (u : Kˣ) : absK u = 1 ↔ ‖(u : K)‖ = 1 := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  have p1 : (1 : ℚ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have e : ‖Algebra.norm ℚ_[p] (recip w : K)‖ = ‖(recip w : K)‖ ^ Module.finrank ℚ_[p] K := by
    rw [norm_recip, algNorm_recip]; simp
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne', ← e,
    Padic.norm_eq_zpow_neg_valuation (Algebra.norm_ne_zero_iff.2 (recip w).ne_zero), absK]
  generalize -Padic.valuation (p := p) _ = n
  simpa using (Rat.cast_inj (α := PadicAlgCl p) (p := (p : ℚ) ^ n) (q := 1)).trans (Rat.cast_inj (α := ℝ)).symm

theorem norm_lt (h : IsFrob Φ) : ‖(recip Φ : K)‖ < 1 := lt_of_pow_lt_pow_left₀ (Module.finrank ℚ_[p] K) zero_le_one <| by
  rw [norm_recip, one_pow]
  exact zpow_lt_one_of_neg₀ (mod_cast (Fact.out : p.Prime).one_lt) (neg_neg_of_pos h.1)

theorem exists_ord (h : IsFrob Φ) (u : Kˣ) : ∃ n : ℤ, ‖(recip Φ : K)‖ ^ n = ‖(u : K)‖ := by
  obtain ⟨w, rfl⟩ := recip_surjective u
  obtain ⟨n, hn⟩ := h.2 w
  refine ⟨n, (pow_left_inj₀ (by positivity) (norm_nonneg _) (Module.finrank_pos (R := ℚ_[p]) (M := K)).ne').1 ?_⟩
  rw [← zpow_natCast, zpow_comm, zpow_natCast, norm_recip, norm_recip, hn, ← zpow_mul, neg_mul]

variable (K) in
theorem units_nhds : ∀ᶠ u : Kˣ in 𝓝 1, ‖(u : K)‖ = 1 := by
  have : Continuous fun u : Kˣ => ((u : K) : PadicAlgCl p) := continuous_subtype_val.comp Units.continuous_val
  exact ((this.tendsto 1).eventually (circle_nhds (x := (1 : PadicAlgCl p)) one_ne_zero)).mono fun _ h => h.trans norm_one

theorem ext (h : IsFrob Φ) {δ η : Kˣ →ₜ* Cˣ} (a : ∀ u : Kˣ, ‖(u : K)‖ = 1 → δ u = η u) (b : (δ (recip Φ) : C) = η (recip Φ)) :
    δ = η := ContinuousMonoidHom.ext fun u => by
  obtain ⟨n, hn⟩ := exists_ord h u
  simpa [Units.ext b] using a (recip Φ ^ n / u) (by
    rw [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val, norm_div, norm_zpow, hn, div_self u.norm_pos.ne'])

theorem exists_line (h : IsFrob Φ) (χ : Kˣ →ₜ* Cˣ) (b : Cˣ) : ∃ δ : C → Kˣ →ₜ* Cˣ,
    (∀ z ≠ 0, ∀ u : Kˣ, ‖(u : K)‖ = 1 → δ z u = χ u) ∧ (∀ z ≠ 0, δ z (recip Φ) = z * b) ∧
    ∀ U, 0 ∉ U → UnifLim.Bdd (laurentMonomials C) U → IsFam (laurentMonomials C) U δ := by
  choose o ho using exists_ord h
  have inj {m n : ℤ} (e : ‖(recip Φ : K)‖ ^ m = ‖(recip Φ : K)‖ ^ n) : m = n :=
    zpow_right_injective₀ (recip Φ).norm_pos (norm_lt h).ne e
  have o0 (u : Kˣ) (k : ‖(u : K)‖ = 1) : o u = 0 := inj (by rw [ho, k, zpow_zero])
  have o1 : o (recip Φ) = 1 := inj (by rw [ho, zpow_one])
  have om (u v) : o (u * v) = o u + o v := inj (by rw [zpow_add₀ (recip Φ).norm_pos.ne', ho, ho, ho, Units.val_mul, norm_mul])
  have ex (z : C) (hz : z ≠ 0) : ∃ δ : Kˣ →ₜ* Cˣ, ∀ u, δ u = z ^ o u * ((b / χ (recip Φ) : C) ^ o u * χ u) := by
    let f : Kˣ →* Cˣ := .mk' (fun u => (Units.mk0 z hz * (b / χ (recip Φ))) ^ o u) fun u v => by rw [om, zpow_add]
    let g : Kˣ →ₜ* Cˣ := ⟨f, continuous_of_continuousAt_one f (EventuallyEq.continuousAt (y := 1) ((units_nhds K).mono fun u k => by simp [f, o0 u k]))⟩
    exact ⟨g * χ, fun u => show (f u : C) * χ u = _ by simp [f, mul_zpow, mul_assoc]⟩
  choose! δ hδ using ex
  have e (z) (hz : z ≠ 0) (u : Kˣ) (k : ‖(u : K)‖ = 1) : δ z u = χ u := Units.ext (by simp [hδ z hz, o0 u k])
  refine ⟨δ, e, fun z hz => by simp [hδ z hz, o1], fun U h0 hU => ⟨hU, fun u =>
    ((unif_zpow (o u)).mul hU (.const _)).congr fun z hz => (hδ z (ne_of_mem_of_not_mem hz h0) u).symm, fun ε hε => ?_⟩⟩
  filter_upwards [units_nhds K, (Chars.Affinoid.singleton χ).equi ε hε] with u k l z hz
  rw [e z (ne_of_mem_of_not_mem hz h0) u k]; exact l χ rfl

end Euler

open Euler Laurent in
theorem Bd.euler (hp : p ≠ 2) (B : Bd F) {Φ : weil K} (hΦ : IsFrob Φ) {χ : Kˣ →ₜ* Cˣ} {m : Emb p K → ℤ} (pos : ∀ σ, 0 < m σ)
    (w : ∀ σ, wt χ σ = m σ) : ∃ (c : C) (j k k' : ℤ), c ≠ 0 ∧
      ((∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = algebraMap _ C (mono m u)) ↔ k ≠ 0) ∧ (k = 0 → k' = 0) ∧
      ∀ (δ : Kˣ →ₜ* Cˣ) (z q : C), (∀ u : Kˣ, ‖(u : K)‖ = 1 → δ u = χ u) → δ (recip Φ) = z * algebraMap _ C (mono m (recip Φ)) →
        q = algebraMap _ C (absK (recip Φ)) → z ≠ 1 → z ≠ q → B.vol δ (F.exp δ) = c * z ^ j * (z - 1) ^ k * (z - q) ^ k' := by
  classical
  let _ := Laurent.nontrivial (PadicAlgCl p) C
  have : NormedAlgebra ℚ_[p] C := .restrictScalars ℚ_[p] (PadicAlgCl p) C
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap ℚ_[p] C).injective
  obtain ⟨μ, hμ⟩ : ∃ μ : Kˣ →ₜ* Cˣ, ∀ u, μ u = algebraMap _ C (mono m u) := ⟨∏ σ, emb C σ ^ m σ, fun u => by simp [mono]⟩
  obtain ⟨δ, δu, δΦ, fam⟩ := exists_line hΦ χ (μ (recip Φ))
  replace fam (s r : Cˣ) := fam (Laurent.ann s r) (fun h => ann_ne h rfl) ann_bdd
  set A := ∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = algebraMap _ C (mono m u)
  set q := algebraMap _ C (absK (recip Φ)) with hq
  have q0 : q ≠ 0 := (map_ne_zero _).2 (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have q1 : 1 ≠ q := fun h => (Euler.norm_lt hΦ).ne ((Euler.normalizedAbs_eq_one_iff _).1 ((map_eq_one_iff _ (RingHom.injective _)).1 h.symm))
  have wδ {z} (hz : z ≠ 0) (σ) : wt (δ z) σ = m σ := (wt_congr ((units_nhds K).mono (δu z hz)) σ).trans (w σ)
  have wn {z} (hz : z ≠ 0) (σ) : wt (δ z) σ = (m σ).toNat := by rw [wδ hz, ← Int.cast_natCast, Int.toNat_of_nonneg (pos σ).le]
  have ps {z} (hz : z ≠ 0) (σ) : Pos (δ z) σ := ⟨_, Int.lt_toNat.2 (pos σ), wn hz σ⟩
  have key {z} (hz : z ≠ 0) (n) (κ : Kˣ → PadicAlgCl p) (hκ : ∀ u : Kˣ, ‖(u : K)‖ = 1 → κ u = 1)
      (h : m = n → A → z ≠ algebraMap _ C (κ (recip Φ))) : Avoids (δ z) (mono n * κ) := by
    simp only [avoids_iff, isUnit_iff_ne_zero, sub_ne_zero, Pi.mul_apply]
    by_contra! e
    have e' (u : Kˣ) (k : ‖(u : K)‖ = 1) : δ z u = algebraMap _ C (mono n u) := by rw [e, hκ u k, mul_one]
    obtain rfl : m = n := funext fun σ => Int.cast_injective (α := C)
      ((wδ hz σ).symm.trans ((wt_eq_int_iff (δ z) n).2 ((units_nhds K).mono e') σ))
    exact h rfl (fun u k => δu z hz u k ▸ e' u k) (mul_right_cancel₀ (μ (recip Φ)).ne_zero (by rw [← δΦ z hz, e, hμ, map_mul, mul_comm]))
  have key1 {z} (hz : z ≠ 0) (n) (h : m = n → A → z ≠ 1) : Avoids (δ z) (mono n) := by
    simpa only [mul_one] using key hz n 1 (fun _ _ => rfl) (by rwa [Pi.one_apply, map_one])
  have off {z} (hz : z ≠ 0) (h : A → z ≠ q) : Off (δ z) :=
    ⟨fun n hn => key1 hz n fun e => ((pos K.val).not_ge (e ▸ hn _)).elim,
      fun n _ => key hz n _ (fun u => (Euler.normalizedAbs_eq_one_iff u).2) fun _ => h⟩
  obtain ⟨P, hP⟩ : ∃ P : C → C, ∀ z, P z = B.vol (δ z) (F.exp (δ z)) := ⟨_, fun _ => rfl⟩
  have loc {s r : Cˣ} {z} (hz : z ∈ Laurent.ann s r) (h : A → z ≠ q) : ∃ g v : C → C, IsHolomorphicOnAnnulus s r g ∧ IsHolomorphicOnAnnulus s r v ∧ g z ≠ 0 ∧
      ∀ x ∈ Laurent.ann s r, (A → x ≠ q) → g x ≠ 0 → P x = v x / g x := by
    obtain ⟨N, g, g1, g2, g3⟩ := (fam s r).exists_vol hp B
    obtain ⟨i, hi⟩ : ∃ i, g i z ≠ 0 := not_forall.1 fun k =>
      ((g2 z hz).1 (off (ann_ne hz) h)).trans_ne top_ne_bot (Ideal.span_eq_bot.2 (Set.forall_mem_range.2 k))
    obtain ⟨v, v1, v2⟩ := g3 _ (fun σ => (fam s r).isSec_exp hp F fun x hx => wn (ann_ne hx) σ) i
    exact ⟨g i, v, g1 i, v1, hi, fun x hx h k => by rw [← v2 x hx (off (ann_ne hx) h), mul_div_cancel_left₀ _ k, hP]⟩
  have mero (s r : Cˣ) : Mero s r P := by
    obtain e | ⟨x, hx⟩ := (Laurent.ann s r).eq_empty_or_nonempty
    · exact ⟨_, _, isHolomorphicOnAnnulus_id, isHolomorphicOnAnnulus_id, by simp [e]⟩
    obtain ⟨z, hz, h⟩ := (infinite_of_mem_nhds x (ann_nhds hx)).nontrivial.exists_ne q
    obtain ⟨g, v, hg, hv, ne, e⟩ := loc hz fun _ => h
    exact ⟨g, v, hg, hv, ((hg.finite_zeros hz ne).and (eventually_cofinite_ne q)).mono fun x h k => ⟨h.1 k, e x k (fun _ => h.2) (h.1 k)⟩⟩
  have cont {z} (hz : z ≠ 0) (h : A → z ≠ q) : ContinuousAt P z := by
    obtain ⟨s, r, hz, -⟩ := exists_ann hz 1 1
    obtain ⟨g, v, hg, hv, ne, e⟩ := loc hz h
    refine ((hv.continuousAt hz).div (hg.continuousAt hz) ne).congr_of_eventuallyEq ?_
    filter_upwards [ann_nhds hz, eventually_imp_distrib_left.2 fun a => eventually_ne_nhds (h a), (hg.continuousAt hz).eventually_ne ne] using e
  have good {z} (hz : z ≠ 0) (h1 : A → z ≠ 1) (h : A → z ≠ q) : ContinuousAt P z ∧ P z ≠ 0 := by
    refine ⟨cont hz h, fun e => ?_⟩
    obtain ⟨b, hb⟩ := F.exists_basis_exp hp (ps hz) (off hz h).2 fun n => key1 hz n fun _ => h1
    rw [hP, ← hb, AlternatingMap.map_basis_eq_zero_iff] at e
    exact (B.span_vol (off hz h)).trans_ne top_ne_bot (Ideal.span_eq_bot.2 (Set.forall_mem_range.2 fun x => congr($e x)))
  suffices ∃ (c : C) (j k k' : ℤ), c ≠ 0 ∧ (A ↔ k ≠ 0) ∧ (k = 0 → k' = 0) ∧
      ∀ z ≠ 0, z ≠ 1 → z ≠ q → P z = c * z ^ j * (z - 1) ^ k * (z - q) ^ k' by
    obtain ⟨c, j, k, k', c0, h1, h2, e⟩ := this
    refine ⟨c, j, k, k', c0, h1, h2, fun η z _ a b hq => ?_⟩
    have hz := left_ne_zero_of_mul (b ▸ Units.ne_zero _)
    obtain rfl : η = δ z := Euler.ext hΦ (fun u k => by rw [a u k, δu z hz u k]) (by rw [b, δΦ z hz, hμ])
    rw [hq, ← hP]; exact e z hz
  by_cases a : A
  swap
  · obtain ⟨c, j, n, c0, e⟩ := exists_rational mero (Z := ∅) (by simp) fun x h _ => good h (absurd · a) (absurd · a)
    exact ⟨c, j, 0, 0, c0, by simp [a], id, fun z h _ _ => by simpa using e z h⟩
  obtain ⟨c, j, n, c0, e⟩ := exists_rational mero (Z := {1, q}) (by simp [q0.symm]) fun x h k =>
    good h (fun _ e => k (by simp [e])) fun _ e => k (by simp [e])
  simp only [Finset.prod_pair q1, ← mul_assoc, Finset.mem_insert, Finset.mem_singleton, not_or, and_imp] at e
  suffices k : n 1 ≠ 0 from ⟨c, j, n 1, n q, c0, iff_of_true a k, (absurd · k), e⟩
  intro k
  have z : P 1 = 0 := (hP 1).trans <| AlternatingMap.map_linearDependent _ _ fun h => by
    have e : δ 1 = μ := Euler.ext hΦ (fun u k => Units.ext (by rw [δu 1 one_ne_zero u k, a u k, hμ])) (by rw [δΦ 1 one_ne_zero, one_mul])
    have := (F.exp_independent hp (I := .univ) ⟨K.val, trivial⟩ fun σ _ => ps one_ne_zero σ).1 (h.linearIndepOn _) m (by simp)
    simp [avoids_iff, e, hμ] at this
  have q2 := sub_ne_zero.2 q1
  have := eq_of_punctured (g := fun z => c * z ^ j * (z - q) ^ n q) (cont one_ne_zero fun _ => q1) (by fun_prop (disch := simp [q2]))
    (Eventually.filter_mono (nhdsNE_le_cofinite _) (by
      filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne 1, eventually_cofinite_ne q] with x a b c
      simp [e x a b c, k]))
  simp [z, c0, zpow_ne_zero _ q2] at this

end ArtinSoluble.L.Blk
