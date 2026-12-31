import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Annulus
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateAlgebra
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Chars
open Laurent
open P (padicLogarithm)
variable {p : ℕ} [hp : Fact p.Prime] {ι σ G C : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [NormedField C]
  [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] {f a : Chars G C → C}
  {U : Set (Chars G C)} {r : ℝ}

namespace IrrationalWeightDivisor

variable (C) in
structure Exp where
  e : Chars (Multiplicative C) C
  spec : ∀ᶠ y in 𝓝 0, padicLogarithm (e (.ofAdd y) : C) = y

variable (p C) in
include hp in
theorem nonempty_exp : Nonempty (Exp C) := by
  have : IsUltrametricDist (Multiplicative C) := ‹IsUltrametricDist C›
  let S := IsUltrametricDist.ball_openSubgroup (Multiplicative C) (Pow.inv_p_pos p)
  obtain ⟨χ, h⟩ := exists_char_padicLog_eq_of_norm_lt p (G := S.toSubgroup) (l := fun g => g.1.toAdd) (continuous_toAdd.comp continuous_subtype_val)
    (fun _ _ => rfl) fun g => (mem_ball_zero_iff (a := g.1.toAdd)).1 g.2
  obtain ⟨e, rfl⟩ := exists_extend_of_isOpenMap (φ := ⟨S.toSubgroup.subtype, continuous_subtype_val⟩) S.isOpen.isOpenMap_subtype_val χ
    fun g h => by rw [show g = 1 from Subtype.ext h, map_one]
  exact ⟨e, eventually_of_mem (Metric.ball_mem_nhds _ (Pow.inv_p_pos p)) fun y k => (h ⟨.ofAdd y, k⟩).2⟩

variable (e : Exp C) (l : G →ₜ* Multiplicative ℚ_[p])

def Exp.path (t : C) : Chars G C := e.e.comp ⟨.mk' (fun g => .ofAdd (t * algebraMap ℚ_[p] C (l g).toAdd)) fun _ _ => by simp [mul_add],
  continuous_ofAdd.comp (continuous_const.mul ((continuous_algebraMap ℚ_[p] C).comp (continuous_toAdd.comp l.continuous)))⟩

theorem Exp.path_apply (t : C) (g : G) : e.path l t g = e.e (.ofAdd (t * algebraMap ℚ_[p] C (l g).toAdd)) := rfl

theorem Exp.near (h : 0 < r) : ∀ᶠ y : C in 𝓝 0, ‖(e.e (.ofAdd y) : C) - 1‖ < r :=
  (((continuous_val e.e).comp continuous_ofAdd).tendsto' 0 1 (by simp)).eventually (eventually_norm_sub_lt 1 h)

theorem mul_small {P : C → Prop} (h : ∀ᶠ y in 𝓝 0, P y) (B : ℝ) : ∀ᶠ t in 𝓝 0, ∀ x, ‖x‖ ≤ B → P (x * t) := by
  obtain ⟨ε, hε, h⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 h
  obtain ⟨d, d0, hd⟩ := exists_pos_mul_lt hε B
  exact NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.2 ⟨d, d0, fun t ht x hx => h ((norm_mul_le_of_le hx (le_of_lt ht)).trans_lt hd)⟩

variable (C) in
theorem cont : Continuous fun g => algebraMap ℚ_[p] C (l g).toAdd := (continuous_algebraMap ℚ_[p] C).comp (continuous_toAdd.comp l.continuous)

theorem all_small {P : C → Prop} (h : ∀ᶠ y in 𝓝 0, P y) : ∀ᶠ t in 𝓝 0, ∀ g, P (t * algebraMap ℚ_[p] C (l g).toAdd) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn (cont C l).continuousOn
  exact (mul_small h B).mono fun t h g => mul_comm _ t ▸ h _ (hB g trivial)

theorem Exp.tendsto : Tendsto (e.path l) (𝓝 0) (tiny G C) :=
  tiny_basis.tendsto_right_iff.2 fun _ h => (all_small l (e.near h)).mono fun _ h g _ => (h g).le

theorem Exp.logForm_path (c : G →₀ C) : ∀ᶠ t in 𝓝 0, logForm c (e.path l t) = t * linForm c l :=
  (all_small l e.spec).mono fun t h => by simp only [logForm, linForm, path_apply, h, Finsupp.mul_sum, mul_left_comm]

theorem Exp.affinoid (B : ℝ) : Affinoid (e.path l '' {t | ‖t‖ ≤ B}) := ⟨fun g => ⟨1, fun χ _ => (norm_eq_one χ g).le⟩, fun _ h =>
  (((cont C l).tendsto' 1 0 (by simp)).eventually (mul_small (e.near h) B)).mono fun _ h => Set.forall_mem_image.2 fun t k => (h t k).le⟩

theorem Exp.approx (hf : Hol f) : ∃ S ∈ 𝓝 (0 : C), ∀ U, Affinoid U → ∀ g, (∀ χ ∈ U, f χ * algebraMap ℚ_[p] C (l g).toAdd ∈ S) →
    Approx U fun χ => ((χ * e.path l (f χ)) g : C) := by
  obtain ⟨ε, hε, h⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 (e.spec.and (e.near (Pow.inv_p_pos p)))
  have key {y : C} (k : ‖y‖ < ε) : HasSum (fun n : ℕ => y ^ n * (n.factorial : C)⁻¹) (e.e (.ofAdd y) : C) := by
    simpa only [(h k).1, div_eq_mul_inv] using HasLog.hasSum_exp_padicLog (h k).2
  obtain ⟨x, -, x0, x1⟩ := exists_norm_btwn p C hε hε
  refine ⟨_, NormedAddGroup.nhds_zero_basis_norm_lt.mem_of_mem x0, fun U hU g k => (Approx.apply g).mul hU ?_⟩
  refine (UnifLim.tsum (fun n => (((hf.mul (.const (algebraMap ℚ_[p] C (l g).toAdd))).pow n).mul (.const (n.factorial : C)⁻¹) U hU).unif)
    fun d hd => (small (key x1) hd).mono fun n h χ hχ => le_trans ?_ h).approx.congr fun χ h => (key (lt_trans (k χ h) x1)).tsum_eq
  rw [norm_mul, norm_mul (x ^ n), norm_pow, norm_pow]; gcongr; exact le_of_lt (k χ hχ)

include hp
variable {s : Chars G C → Chars G C} {θ : Chars G C}

theorem trace (hU : Affinoid U) (hs : Affinoid (s '' U)) (h : ∀ g, θ g = 1 → Approx U fun χ => (s χ g : C)) (hf : Hol f) :
    Approx U fun χ => ∑ j ∈ .range (orderOf θ), f (s χ * θ ^ j) := by
  obtain ⟨r, -, r1, hr⟩ := (hs.union (.singleton θ)).subset_ball
  refine UnifLim.approx (.of_approx 1 fun ε hε => ?_)
  obtain ⟨b, hb⟩ := hf _ (affinoid_ball r1) ε hε
  refine ⟨fun χ => ∑ g ∈ b.support, ∑ j ∈ .range (orderOf θ), ((s χ * θ ^ j) g : C) • b g, .sum _ fun g _ => ?_, fun χ k => ?_⟩
  · by_cases k : θ g = 1
    · exact .sum _ fun j _ => by simpa [k] using ((h g k).mul hU (.const (b g))).unif
    have : (θ g : C) ^ orderOf θ = 1 := by rw [← Units.val_pow_eq_pow_val, ← pow_apply, pow_orderOf_eq_one]; rfl
    exact (UnifLim.const 0).congr fun χ _ => by simp [← Finset.sum_mul, ← Finset.mul_sum, geom_sum_eq (mt Units.val_eq_one.1 k), this]
  · dsimp only
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib, one_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε.le fun j _ =>
      hb _ (mul_mem_ball r1 (hr (.inl ⟨χ, k, rfl⟩)) (pow_mem_ball r1 (hr (.inr rfl)) j))

theorem exists_forall_finOrder_twist_near_boundary (E : Edge p G) {P : Chars G C → Prop} {δ : Chars G C} (h : ∀ᶠ χ in E.along δ, P χ) :
    ∃ g, E.ℓ g ≠ 1 ∧ ∀ ξ : Chars G C, IsOfFinOrder ξ → (∀ x, E.ℓ x = 1 → ξ x = 1) → ξ g ≠ 1 → P (δ * ξ) := by
  rw [← E.top_along, Edge.eventually_along E.top_D] at h
  obtain ⟨r, r1, h⟩ := (rim_hasBasis_annuli 1).eventually_iff.1 h
  obtain ⟨k, hk⟩ := (Pow.eventually_pow p C r1 (half_pos (Pow.inv_p_pos p))).exists
  refine ⟨E.top.γ ^ p ^ k, by simpa [hp.out.ne_zero] using E.top.ℓ_γ, fun ξ a b c => ?_⟩
  rw [← Edge.line_t E.top_D b]
  refine h ⟨not_le.1 fun h => c (Units.ext (Pow.eq_one_of_pow p a.orderOf_pos.ne' ?_ ?_)), E.top.norm_t_lt ξ⟩
  · simpa using (hk _ h).trans_lt (half_lt_self (Pow.inv_p_pos p))
  · rw [← Units.val_pow_eq_pow_val, ← pow_apply, pow_orderOf_eq_one]; rfl

variable [IsMulTorsionFree G]

theorem descend [hr : Tate.IsRad C r] {X : Set (Chars G C)} (hX : X ∈ tiny G C) (hs : Affinoid (s '' ball C .univ r)) (fin : IsOfFinOrder θ)
    (h : ∀ g, θ g = 1 → Approx (ball C .univ r) fun χ => (s χ g : C)) (hf : Hol f) (ne : f (s 1) ≠ 0) {g : G}
    (z : ∀ j : ℕ, (θ ^ j) g ≠ 1 → ∀ χ ∈ X, f (s χ * θ ^ j) = 0) :
    ∃ q : Chars G C → C, Approx (ball C .univ r) q ∧ (∀ χ ∈ ball C .univ r, ‖q χ‖ = 1) ∧ ∀ᶠ χ in tiny G C, q χ = s χ g := by
  obtain ⟨r0, r1, ϖ, rfl⟩ := hr
  have hU := affinoid_ball (G := G) (C := C) r1
  have key {u v : Chars G C → C} (hu : Approx (ball C .univ ‖ϖ‖) u) (hv : Approx (ball C .univ ‖ϖ‖) v)
      (k : ∀ᶠ χ in tiny G C, v χ = u χ * s χ g) (χ) (hχ : χ ∈ ball C .univ ‖ϖ‖) : ‖v χ‖ = ‖u χ‖ := by
    have := ((hv.unif.pow hU.unif (orderOf θ)).sub ((hu.unif.pow hU.unif (orderOf θ)).mul hU.unif
      (h (g ^ orderOf θ) (by rw [map_pow, ← pow_apply, pow_orderOf_eq_one]; rfl)).unif)).approx.eq_zero r0 (.of_mem k) (one_mem_ball r0.le)
      (fun η (k : _ = _) _ => by simp [k, mul_pow]) χ hχ
    rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) fin.orderOf_pos.ne', ← norm_pow, sub_eq_zero.1 this, norm_mul, norm_eq_one, mul_one, norm_pow]
  obtain ⟨u, v, hu, hv, u1, k⟩ : ∃ u v : Chars G C → C, Approx (ball C .univ ‖ϖ‖) u ∧ Approx (ball C .univ ‖ϖ‖) v ∧ u 1 ≠ 0 ∧
      ∀ᶠ χ in tiny G C, v χ = u χ * s χ g := by
    choose! x hx using fun j (k : j ∈ (Finset.range (orderOf θ)).erase 0) => DFunLike.ne_iff.1 (show s 1 ≠ s 1 * θ ^ j from
      left_ne_mul.2 (pow_ne_one_of_lt_orderOf (Finset.ne_of_mem_erase k) (Finset.mem_range.1 (Finset.mem_of_mem_erase k))))
    have hF := hf.mul (Hol.prod ((Finset.range (orderOf θ)).erase 0) fun j _ => (Hol.apply (C := C) (x j)).sub (.const ((s 1 * θ ^ j) (x j) : C)))
    refine ⟨_, _, trace hU hs h hF, trace hU hs h (hF.mul (.apply g)), ?_, eventually_of_mem hX fun χ hχ => ?_⟩
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 fin.orderOf_pos), pow_zero, mul_one]
      · exact mul_ne_zero ne (Finset.prod_ne_zero_iff.2 fun j k => sub_ne_zero.2 (Units.val_injective.ne (hx j k)))
      · exact fun j a b => mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨b, a⟩) (sub_self _))
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases k : (θ ^ j) g = 1
      · rw [mul_apply _ _ g, k, mul_one]
      · simp only [z j k χ hχ, zero_mul]
  obtain ⟨q, hq, d⟩ := hv.dvd_of_norm_le (norm_pos_iff.1 r0) r1 hu (M := 1) fun χ h => by rw [key hu hv k χ h, one_mul]
  have : ∀ᶠ χ in tiny G C, q χ = s χ g := by
    filter_upwards [k, tiny_basis.mem_of_mem r0, (hu.tendsto_tiny r0).eventually_ne u1] with χ a b c
    exact mul_left_cancel₀ c ((d χ b).symm.trans a)
  exact ⟨q, hq, by simpa using key (.const 1) hq (by simpa), this⟩

theorem exists_eq (hf : Hol f) (hM : ∀ χ, ‖f χ‖ ≤ 1) {η : Chars G C} {b : C} (h : ∀ n : ℕ, f (η ^ n) = b ^ n) : ∃ g, η g = b := by
  obtain ⟨μ, μ1, μ2⟩ := hf.exists_measure hM
  refine (isCompact_range (continuous_val η)).isClosed.closure_subset ((mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_)
  simp only [Set.exists_range_iff, mem_closedBall_iff_norm]
  by_contra k
  rw [not_exists] at k
  let x : C(G ⊕ Unit, C) := ⟨Sum.elim (fun g => η g) fun _ => b, (continuous_val η).sumElim continuous_const⟩
  obtain ⟨_, ⟨Q, rfl⟩, hQ⟩ := kaplansky_ball (Polynomial.aeval (R := C) x).range ⟨.X - .C b, rfl⟩ hε one_half_pos one_half_lt_one.le
  have e (Q : Polynomial C) : μ (Q.aeval (toFn η)) = Q.eval b := by
    simp only [Polynomial.aeval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum, map_smul, ← map_pow, ← μ2, h, smul_eq_mul]
  have h1 : ‖Q.eval b - 1‖ ≤ 1 / 2 := by simpa [x, hε.le] using hQ (.inr ())
  have h2 : ‖Q.aeval (toFn η)‖ ≤ 1 / 2 := (ContinuousMap.norm_le _ one_half_pos.le).2 fun g => by simpa [x, k g] using hQ (.inl g)
  have := sub_le (((μ1 _).trans_eq (one_mul _)).trans h2) h1
  norm_num [e] at this

end IrrationalWeightDivisor

include hp
variable [IsMulTorsionFree G]

theorem Approx.exists_general [Countable ι] {f : ι → Chars G C → C} (hf : ∀ i, Approx (ball C .univ r) (f i)) (h0 : 0 < r) (h1 : r < 1) :
    ∃ δ ∈ ball C .univ r, ∀ i, f i δ = 0 → ∀ χ ∈ ball C .univ r, f i χ = 0 := by
  obtain ⟨n, g, hg⟩ := exists_torusBasis (p := p) G
  obtain ⟨x, ne, x0, x1⟩ := exists_norm_btwn p C h0 h0
  have le (χ : Chars G C) (i) : ‖x * (χ (g i) - 1)‖ ≤ r := mul_one r ▸ norm_mul_le_of_le x1.le (norm_sub_one_lt χ _).le
  choose φ φ1 φ2 using fun χ => hg.existsUnique _ fun i => (le χ i).trans_lt h1
  have mem (χ) : φ χ ∈ ball C .univ r := (hg.mem_ball h0.le).2 fun i => φ1 χ i ▸ le χ i
  have hol (i) : Hol fun χ => f i (φ χ) := fun U hU => UnifLim.approx <| (hg.unif h1 (hf i)).comp hU.unif φ (fun χ _ => mem χ) <| by
    rintro _ ⟨m, rfl⟩
    simpa only [mon, φ1, mul_pow, Finset.prod_mul_distrib] using ((Hol.const (∏ i, x ^ m i)).mul (hol_mon g m) U hU).unif
  obtain ⟨δ, -, h⟩ := Hol.exists_forall_ne (fun i : {i // ∃ χ, f i (φ χ) ≠ 0} => hol i.1) (·.2) 1 one_pos
  refine ⟨_, mem (1 * δ), fun i k => (hf i).eq_zero h0 (.ball (half_pos x0)) (one_mem_ball h0.le) fun η hη _ => ?_⟩
  obtain ⟨χ, e, -⟩ := hg.existsUnique (fun i => (η (g i) - 1) / x) fun i => by
    rw [norm_div, div_lt_one x0]; exact (hη _ trivial).trans_lt (half_lt_self x0)
  rw [one_mul, φ2 χ η fun i => by rw [e, mul_div_cancel₀ _ ne]]
  exact not_not.1 fun l => h ⟨i, χ, l⟩ k

open IrrationalWeightDivisor in
theorem Hol.eq_zero_of_weight (hf : Hol f) (E : Edge p G) {c : G →₀ C} {μ : G →ₜ* Multiplicative ℚ_[p]} (hℓ : linForm c E.ℓ ≠ 0)
    (hμ : ∀ q : ℚ_[p], linForm c μ ≠ algebraMap _ C q * linForm c E.ℓ) (ha : Hol a) (sees : SeesOnly {g | E.ℓ g = 1} a)
    (a0 : ∃ δ, a δ ≠ 0) (χ₀ : Chars G C) (h : ∀ δ, a δ ≠ 0 → ∀ᶠ χ in E.along δ, logForm c χ = logForm c χ₀ → f χ = 0) : f χ₀ = 0 := by
  by_contra ne
  obtain ⟨e⟩ := nonempty_exp p C
  obtain ⟨z⟩ : Nonempty (Roots p C) := inferInstance
  let w (χ : Chars G C) := logForm c χ * -(linForm c E.ℓ)⁻¹
  have hw : Hol w := (hol_logForm p c).mul (.const _)
  have w0 : Tendsto w (tiny G C) (𝓝 0) := by simpa [w] using (hw _ (affinoid_ball one_half_lt_one)).tendsto_tiny one_half_pos
  let s (χ : Chars G C) := χ * e.path E.ℓ (w χ)
  have aff {U} (hU : Affinoid U) : Affinoid (s '' U) := (hw.bdd hU).elim fun B hB => (hU.mul (e.affinoid E.ℓ B)).mono
    (Set.forall_mem_image.2 fun χ k => ⟨χ, k, _, ⟨_, hB χ k, rfl⟩, rfl⟩)
  obtain ⟨S, hS, ap⟩ := e.approx E.ℓ hw
  obtain ⟨ε', ε0, hε⟩ := tiny_basis.eventually_iff.1 (w0.eventually ((all_small E.ℓ (P := (· ∈ S)) hS).and (e.logForm_path E.ℓ c)))
  obtain ⟨ε, ε0, ε1, le, -⟩ := exists_ball_le (G := G) (C := C) ε0 (one_mem_ball ε0.le) (one_mem_ball ε0.le)
  have hB := affinoid_ball (G := G) (C := C) ε1
  have loc (g) : Approx (ball C .univ ε) fun χ => (s χ g : C) := ap _ hB g fun χ k => (hε (ball_mono le k)).1 g
  obtain ⟨δ, hδ, gen⟩ := Approx.exists_general (r := ε) (f := fun (i : Option (ℕ × ℕ)) χ => i.elim (a (χ₀ * χ)) fun i => f (χ₀ * (s χ * E.θ z i.1 ^ i.2)))
    (Option.forall.2 ⟨ha.translate χ₀ _ hB, fun i => (trace (θ := 1) hB (aff hB) (fun g _ => loc g)
      ((hf.translate χ₀).translate (E.θ z i.1 ^ i.2))).congr fun χ _ => by simp [mul_comm]⟩) ε0 ε1
  obtain ⟨g, g0, hg⟩ := exists_forall_finOrder_twist_near_boundary E (h (χ₀ * s δ) fun k => a0.elim fun χ l => l (ha.eq_zero (.ball ε0) χ₀ (gen none (by
    rwa [← mul_assoc, sees _ _ fun g (k : _ = _) => by simp [e.path_apply, k]] at k)) χ))
  have ext (r) (hr : Tate.IsRad C r) : ∃ q : Chars G C → C, Approx (ball C .univ r) q ∧ (∀ χ ∈ ball C .univ r, ‖q χ‖ = 1) ∧
      ∀ᶠ χ in tiny G C, q χ = s χ g := by
    have hU := affinoid_ball (G := G) (C := C) hr.lt
    obtain ⟨B, hB⟩ := hw.bdd hU
    obtain ⟨d, d0, hd⟩ := NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 (mul_small (P := (· ∈ S)) hS B)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one d0 (Pow.inv_p_lt p)
    have fin := E.isOfFinOrder_θ z n
    refine descend (tiny_basis.mem_of_mem ε0) (aff hU) fin (fun g k => ap _ hU g fun χ hχ => hd (lt_of_le_of_lt ?_ hn) _ (hB χ hχ))
      (hf.translate χ₀) ?_ fun j k => gen (some (n, j)) ?_
    · rw [E.θ_apply, z.ker, norm_div, norm_pow, Padic.norm_p, div_le_one (pow_pos (Pow.inv_p_pos p) n)] at k
      rwa [norm_algebraMap']
    · rwa [show s 1 = 1 from ext_val fun g => by simp [s, w, e.path_apply], mul_one]
    · rw [Option.elim_some, ← mul_assoc]
      refine hg _ fin.pow (fun x k => by simp [E.θ_eq_one z n k]) k ?_
      simp only [s, logForm_mul p, logForm_of_finOrder c fin.pow, (hε (ball_mono le hδ)).2]
      simp [w, hℓ]
  choose q q1 q2 q3 using ext
  obtain ⟨F, hF, eF⟩ := Tate.glue (p := p) (f := fun χ => (s χ g : C)) (.ball ε0) fun r hr => ⟨_, q1 r hr, fun χ k l => sub_eq_zero.1
    ((((q1 r hr).mono (ball_mono (min_le_left r ε))).sub ((loc g).mono (ball_mono (min_le_right r ε)))).eq_zero (lt_min hr.pos ε0)
      (.of_mem (q3 r hr)) (one_mem_ball (lt_min hr.pos ε0).le) (fun η k _ => by rw [one_mul]; exact sub_eq_zero.2 k) χ fun x h => le_min (k x h) (l x h))⟩
  have bd (χ) : ‖F χ‖ ≤ 1 := by
    obtain ⟨r, hr, k⟩ := Tate.exists_subset (p := p) (.singleton χ)
    rw [sub_eq_zero.1 (((hF _ (affinoid_ball hr.lt)).sub (q1 r hr)).eq_zero hr.pos ((GermDense.of_mem (q3 r hr)).inter_ball ε0)
      (one_mem_ball hr.pos.le) (fun η k _ => by rw [one_mul, eF η k.2]; exact sub_eq_zero.2 k.1.symm) χ (k rfl)), q2 r hr χ (k rfl)]
  let _ : NontriviallyNormedField C := { non_trivial := ⟨(p : C)⁻¹, by simpa [Pow.norm_p p C] using hp.out.one_lt⟩ }
  refine (eventually_const (f := 𝓝[≠] (0 : C))).1 (eventually_nhdsWithin_iff.2 ?_)
  filter_upwards [e.tendsto μ (tiny_basis.mem_of_mem ε0), e.logForm_path μ c, all_small μ e.spec,
    (e.tendsto μ).eventually (w0.eventually (all_small E.ℓ e.spec))] with t t1 t2 t3 t4 (t0 : t ≠ 0)
  obtain ⟨x, hx⟩ := IrrationalWeightDivisor.exists_eq hF bd (η := e.path μ t) (b := s (e.path μ t) g) fun n => by
    rw [eF _ (pow_mem_ball ε1 t1 n)]
    simp only [s, w, mul_apply, pow_apply, e.path_apply E.ℓ, logForm_pow p, ← nsmul_eq_mul, smul_mul_assoc, ofAdd_nsmul, map_pow, ← mul_pow,
      Units.val_pow_eq_pow_val]
  have k : e.path μ t (x / g) = e.path E.ℓ (w (e.path μ t)) g := by rw [map_div, div_eq_iff_eq_mul']; exact Units.ext hx
  have k := congr(padicLogarithm ($k).1)
  simp only [e.path_apply, t3, t4] at k
  simp only [w, t2, mul_assoc, mul_right_inj' t0] at k
  have : algebraMap ℚ_[p] C (E.ℓ g).toAdd ≠ 0 := by simpa using g0
  exact hμ (-(μ (x / g)).toAdd / (E.ℓ g).toAdd) (by rw [map_div₀, map_neg, k]; field_simp)

theorem Hol.norm_mul_le_of_mul (hf : Hol f) (ha : Hol a) {M : ℝ} (h : ∀ χ, ‖f χ * a χ‖ ≤ M) (χ δ) : ‖f χ * a δ‖ ≤ M := by
  obtain ⟨r, ⟨r0, r1, ϖ, rfl⟩, k⟩ := Tate.exists_subset (p := p) ((Affinoid.singleton χ).union (.singleton δ))
  obtain ⟨ψ, -, m⟩ := Approx.exists_max (p := p) (norm_pos_iff.1 r0) r1 (f := ![f, a])
    (Fin.forall_fin_two.2 ⟨hf _ (affinoid_ball r1), ha _ (affinoid_ball r1)⟩)
  exact (norm_mul_le_of_le (m 0 χ (k (.inl rfl))) (m 1 δ (k (.inr rfl)))).trans ((norm_mul _ _).ge.trans (h ψ))

end ArtinSoluble.L.Chars
