import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Expansion
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Values
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.StationaryPhase.Scalar
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryExistence

open Filter Topology
open scoped Matrix
set_option linter.unusedSectionVars false

namespace ArtinSoluble.P.Phase.Main
open LT ConjugationScalar
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C]
  [CompleteSpace C] {B : Boundary p C} {f : ℕ} {κ : Type} [Field κ] [Fintype κ] [CharP κ p] [DecidableEq κ]
  (L : Cover B f κ) {d : Type} [Fintype d] [DecidableEq d] {ν : Type} [Fintype ν] [DecidableEq ν]
  {𝔅 : Type} [Ring 𝔅] [Algebra (WittVector p κ) 𝔅] (O : Order p d κ 𝔅) {D : ℕ}

section ideal
variable {S : Type} [CommRing S] {I : Ideal S} {G H : Matrix ν ν S}

theorem mul_mem_pow {k l : ℕ} (a : ∀ i j, G i j ∈ I ^ k) (b : ∀ i j, H i j ∈ I ^ l) (i j) : (G * H) i j ∈ I ^ (k + l) := by
  rw [pow_add]; exact sum_mem fun _ _ => Ideal.mul_mem_mul (a _ _) (b _ _)

theorem pow_p_mem (hI : (p : S) ∈ I) (h : ∀ i j, (G - 1) i j ∈ I) (k : ℕ) : ∀ i j, (G ^ p ^ k - 1) i j ∈ I ^ (k + 1) := by
  have e (H : Matrix ν ν S) : (∀ i j, H i j ∈ I) ↔ (Ideal.Quotient.mk I).mapMatrix H = 0 := by
    simp [← Matrix.ext_iff, Ideal.Quotient.eq_zero_iff_mem]
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ p, pow_mul, ← mul_geom_sum]
    refine mul_mem_pow ih ?_
    rw [e, map_sub, sub_eq_zero, map_one] at h
    rw [pow_one, e, ← (e p).1 (by simp [Matrix.natCast_apply, ite_mem, hI])]
    simp only [map_sum, map_pow, h, map_natCast]; simp
end ideal

theorem near_scalar {A : Type} {m : ℕ} (R : B.Banach m) {k : A → ℕ} (hk : Tendsto (deg k) cofinite atTop) {c : List A → R.R} {M Λ η δ : ℝ} (hΛ : 1 ≤ Λ)
    (hc : ∀ w, ‖c w‖ ≤ M * Λ ^ deg k w) (η0 : 0 < η) (η1 : η < 1) (δ0 : 0 < δ) {G : A → Matrix ν ν C}
    (hG : ∀ l, EntriesNormLe₅ (G l) (η ^ (k l + 1))) (hs : ∀ l, ∃ a : C, ‖a‖ ≤ 1 ∧ EntriesNormLe₅ (G l - a • 1) (δ ^ 2 / 4)) :
    ∀ᶠ n in atTop, ∃ a : C, ‖a‖ ≤ 2 ∧ EntriesNormLe₅ (val G (fun w => B.ιW n (R.incl (c w))) - a • 1) δ := by
  rcases isEmpty_or_nonempty ν with _ | ⟨⟨i₀⟩⟩
  · exact .of_forall fun _ => ⟨0, by simp, isEmptyElim⟩
  obtain ⟨r, r0, r1, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ r ^ 2 = η :=
    ⟨√η, by positivity, (Real.sqrt_lt' one_pos).2 (by simpa), Real.sq_sqrt η0.le⟩
  have sw (w : List A) : ∃ a : C, EntriesNormLe₅ ((w.map G).prod - a • 1) (δ ^ 2 / 4) := by
    induction w with
    | nil => exact ⟨1, fun _ _ => by simp; positivity⟩
    | cons l w ih =>
      obtain ⟨⟨b, hb⟩, a, a1, a2⟩ := And.intro ih (hs l)
      have := ((a2.mul ((EntriesNormLe₅.word hG w).mono (pow_le_one₀ η0.le η1.le))).mono (mul_one _).le).add ((hb.smul a1).mono (one_mul _).le)
      exact ⟨a * b, by simpa [sub_mul, smul_sub, smul_smul] using this⟩
  filter_upwards [eventually_ge_atTop m, (tendsto_root B (x := max M 1) (by positivity)).eventually (ge_mem_nhds one_lt_two),
    (tendsto_root B (x := Λ) (by positivity)).eventually (ge_mem_nhds ((one_lt_inv₀ r0).2 r1))] with n hn n1 n2
  have le (w) {y : C} {b : ℝ} (h : ‖y‖ ≤ b * r ^ deg k w) : ‖y * B.ιW n (R.incl (c w))‖ ≤ b * 2 := by
    have := (B.teich n).e_pos
    refine (norm_mul_le_of_le h (r₂ := 2 * r⁻¹ ^ deg k w) ?_).trans_eq (by rw [inv_pow]; field_simp)
    rw [← R.ι_eq n hn]
    calc _ ≤ _ := (spec R hn).le _
      _ ≤ (max M 1 * Λ ^ deg k w) ^ (B.teich n).e := by gcongr; exact (hc w).trans (by gcongr; simp)
      _ ≤ _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (by positivity)]; gcongr
  have l1 (i j w) := le w (b := r ^ deg k w) ((EntriesNormLe₅.word hG w i j).trans_eq (by ring))
  have su (i j) := summable_of_le (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).comp hk).mul_const 2) (l1 i j)
  refine ⟨_, IsUltrametricDist.norm_tsum_le_of_forall_le fun w => (l1 i₀ i₀ w).trans
    (mul_le_of_le_one_left zero_le_two (pow_le_one₀ r0.le r1.le)), fun i j => ?_⟩
  refine Disc.norm_hasSum_le ((su i j).hasSum.sub ((su i₀ i₀).hasSum.mul_right ((1 : Matrix ν ν C) i j))) δ0.le fun w => ?_
  rw [mul_right_comm, ← sub_mul]
  refine (le w (b := δ / 2) (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_)).trans (by linarith)
  obtain ⟨a, ha⟩ := sw w
  have b1 : ‖(w.map G).prod i j - (w.map G).prod i₀ i₀ * (1 : Matrix ν ν C) i j‖ ≤ δ ^ 2 / 4 :=
    norm_sub_le_trans_ultrametric₂ (b := a * (1 : Matrix ν ν C) i j) (ha i j) (by rw [norm_sub_rev, ← sub_mul]; exact nmul' (by simpa using ha i₀ i₀) (EntriesNormLe₅.one i j))
  rw [sq]
  exact (mul_le_mul b1 (norm_sub_le_of_le_ultrametric₂ (EntriesNormLe₅.word hG w i j) (nmul' (EntriesNormLe₅.word hG w i₀ i₀) (EntriesNormLe₅.one i j))) (norm_nonneg _) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem _root_.ArtinSoluble.P.P2_3_holds : P2_3 p := by
  classical
  intro h7 C _ _ B f κ _ _ _ L d _ _ 𝔅 _ _ O ν _ _ V s σ _ π ℓ hs Vs Vc Vi hℓ
  have := B.ultraC
  have := B.complete
  let S : Val.Gens B := ⟨s, hs⟩
  obtain ⟨δ, δ0, sc⟩ := scalar V (fun g i j => S.norm_le ⟨_, Vs g i j⟩) Vi
  obtain ⟨h₀, hV⟩ := Vc (min (δ ^ 2 / 4) (p : ℝ)⁻¹) (by positivity)
  obtain ⟨h, hh, γ, m, R, Λ, c, c', hγ, hΛ, hc, hc', ex⟩ := ((eventually_ge_atTop h₀).and (expansion L ν O h7)).exists
  replace hV (i a k) : EntriesNormLe₅ _ _ := hV _ ((pow_dvd_pow _ hh).trans (hγ i a k))
  obtain ⟨ι, _, y, hy⟩ := exists_reps L ν O h7 h
  choose u u1 u2 using fun g => S.exists_group (π g)
  let ch (χ : Chars p σ) : 𝔅ˣ →* C := ⟨⟨fun g => algebraMap (PadicAlgCl p) C (χ (π g)), by simp⟩, by simp⟩
  let U (χ : Chars p σ) : 𝔅ˣ →* Matrix ν ν C := ⟨⟨fun g => ch χ g • V g, by simp⟩, fun _ _ => by simp only [map_mul, smul_mul_smul_comm]⟩
  let W (g) : Matrix ν ν (MvPowerSeries σ S.O) := .of fun i j => u g * .C ⟨V g i j, Vs g i j⟩
  have hW (χ g) : (S.at' χ).mapMatrix (W g) = U χ g := by ext; simp [W, U, ch, u2, -algebraMap_smul]
  let G (l : Letter d κ) := W (γ l.1 l.2.2) ^ p ^ l.2.1 - 1
  have hG (χ l) : (S.at' χ).mapMatrix (G l) = U χ (γ l.1 l.2.2 ^ p ^ l.2.1) - 1 := by simp only [G, map_sub, map_pow, hW, map_one]
  have GI (l) : ∀ i j, G l i j ∈ S.I σ ^ (l.2.1 + 1) := pow_p_mem (by simp [S.mem_I, B.norm_prime_eq_inv₈]) (fun i j => by
    have := (hV l.1 l.2.2 0).mono (min_le_right _ _) i j
    by_cases e : i = j <;> simpa [S.mem_I, W, u1, e] using this) _
  have wI (w : List (Letter d κ)) : ∀ i j, (w.map G).prod i j ∈ S.I σ ^ dg w := by
    induction w with
    | nil => simp [dg, deg]
    | cons l w ih => exact mul_mem_pow (GI l) ih
  let v (c : List (Letter d κ) → R.R) (x : Chars p σ × ℕ) := val (fun l => (S.at' x.1).mapMatrix (G l)) fun w => B.ιW x.2 (R.incl (c w))
  have hv (c x i j) : v c x i j = ∑' w : List _, S.at' x.1 ((w.map G).prod i j) * B.ιW x.2 (R.incl (c w)) :=
    tsum_congr fun w => congrArg (fun M : Matrix ν ν C => M i j * _) (List.prod_map_hom w G (S.at' x.1).mapMatrix)
  have F (y i j) : S.Fam fun α x => v (c y α) x i j := by
    obtain ⟨δ, a, b⟩ := hc y
    simpa only [hv] using S.fam_tsum R tendsto_degree₂ hΛ _ (wI · i j) (c y) a b
  choose M hM using hc'
  choose A hA using fun g i j => (S.fam_tsum R tendsto_degree₂ hΛ _ (wI · i j) (fun _ : Unit => c' g) (δ := fun _ => M g) (by simp) fun _ => hM g).pair
  choose V' hV' using fun g i j => S.exists_pair (σ := σ) (.C ⟨V g i j, Vs g i j⟩) 1
  choose P hP using fun g i j => S.exists_pair (W g i j) (L.E (O.lg g • L.ξ))
  obtain ⟨Y, hY⟩ := sc (S.pairs σ) (fun g => .of (V' g)) fun g => .of (A g)
  choose a a1 a2 a3 using fun i j => Val.Gens.Fam.sum (fun e : ι × ν × ν => P (y e.1) i e.2.1 * Y e.2.2 j) fun e => F (y e.1) e.2.1 e.2.2
  refine ⟨fun α i j => a i j α, fun α i j => (a1 i j α).int, fun i j μ => (a2 i j μ).exists,
    fun χ => ⟨(eventually_all.2 fun i => eventually_all.2 fun j => (a3 i j χ).mono fun _ h => h.1).exists, ?_⟩⟩
  obtain ⟨η, η0, η1, hη⟩ := S.at_le χ
  have Gb (l) : EntriesNormLe₅ ((S.at' χ).mapMatrix (G l)) (η ^ (l.2.1 + 1)) := fun i j => hη _ _ (GI l i j)
  let φ (n : ℕ) : S.pairs σ →+* C := (Pi.evalRingHom _ (χ, n)).comp ((RingHom.snd _ _).comp (S.pairs σ).subtype)
  have φA (n g) : (Matrix.of (A g)).map (φ n) = v (c' g) (χ, n) := by ext i j; rw [hv]; exact congrFun (hA g i j) _
  have e1 := hY φ (fun n g => by ext i j; exact (congrFun (hV' g i j) (χ, n)).trans (by simp)) fun g => by
    simp only [φA, v]
    refine near_scalar R (k := fun l : Letter d κ => l.2.1) (c := c' g) tendsto_degree₂ hΛ (hM g) η0 η1 δ0 Gb fun l => ?_
    have b := (hV l.1 l.2.2 l.2.1).mono (min_le_left _ _)
    rw [hG]
    generalize γ l.1 l.2.2 ^ p ^ l.2.1 = g at b
    have n1 : ‖ch χ g‖ ≤ 1 := by have := hη 0 (u g) (by simp); rwa [u2] at this
    exact ⟨ch χ g - 1, norm_sub_le_of_le_ultrametric₂ n1 norm_one.le, by simpa [U, sub_smul, smul_sub] using b.smul n1⟩
  filter_upwards [e1, ex (U χ) _ η (fun l => by rw [hG, add_sub_cancel]) η0 η1 Gb,
    eventually_all.2 fun i => eventually_all.2 fun j => a3 i j χ] with n n1 n2 n3 D Φ Φ0 hΦ
  have hθ (g) : B.tm n (L.E (O.lg g • L.ξ)) = ch (B.θ ℓ n) g := L.weil _ _ n (hℓ g)
  obtain ⟨X, X1, X2⟩ := n2 (ch (B.θ ℓ n)) D Φ hθ (by
    convert hΦ using 2 with g
    exact (smul_smul _ _ _).trans (congrArg (· • V g) (map_mul (algebraMap (PadicAlgCl p) C) _ _).symm))
  obtain ⟨k, rfl⟩ := n1 X fun g => by
    rw [φA]
    refine Eq.trans ?_ (X2 g)
    change _ = ch χ g • V g * X * ch χ g⁻¹ • V g⁻¹
    rw [smul_mul_assoc, smul_mul_smul_comm, ← map_mul (ch χ), mul_inv_cancel, map_one, one_smul]
  have key (α i j) : testVector L O n Φ α i j = k * B.ι n (ev (a i j α) χ) := by
    rw [((B.mem_graph _ _).1 ((n3 i j).2 α)).2, hy n D _ Φ hΦ, Matrix.sum_apply, Finset.sum_apply, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [X1, ← mul_assoc, matrix_mul_mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← hW, ← hθ]
    change _ * S.at' χ (W (y r) i e.1) * (k * (Y e.2 j).1.2 (χ, n)) * v (c (y r) α) (χ, n) e.1 e.2 =
      k * ((P (y r) i e.1).1.2 (χ, n) * (Y e.2 j).1.2 (χ, n) * v (c (y r) α) (χ, n) e.1 e.2)
    rw [hP]; ring
  refine ⟨k, fun k0 => Φ0 ?_, key⟩
  ext m x i j
  obtain ⟨b, rfl⟩ := O.b.equivFun.symm.surjective x
  exact congrFun₂ (Cover.eq_zero_of_sum_testVector_eq_zero h7 (hΦ.analytic · i j) fun α => (key α i j).trans (by simp [k0])) m b

end
end ArtinSoluble.P.Phase.Main
