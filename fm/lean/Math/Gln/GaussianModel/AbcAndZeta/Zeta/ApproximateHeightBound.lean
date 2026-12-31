import Gln.GaussianModel.AbcAndZeta.Lift.Height.Lipschitz
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField IsDedekindDomain ModP
open scoped NNReal RealInnerProductSpace

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {α : Type}

def NearHeightLE (r : ℝ) (x : X) (D : ℝ) : Prop := ∀ Λ, lipschitzHeight Λ 0 x ≤ D + Λ * r

abbrev HeightLE (x : X) (D : ℝ) : Prop := NearHeightLE 0 x D

theorem heightLE_zero : HeightLE (0 : X) 0 := fun _ => lipschitzHeight_zero.trans_le (by simp)

theorem heightLE_info_zero (Z : SampleSpace → α) : HeightLE (info X Z) 0 :=
  fun _ => by simpa using (lipschitzHeight_smul_info 1 Z).le

theorem _root_.ModP.IsOppositeInfo.heightLE {Z : SampleSpace → α} {o : X} (h : IsOppositeInfo Z o) :
    HeightLE o 0 :=
  fun _ => by simp [h.lipschitzHeight_eq_zero]

namespace NearHeightLE

variable {ι : Type} {x x' : X} {D D' r r' : ℝ} (h : NearHeightLE r x D)
include h

theorem mono (hr : r ≤ r') (hD : D ≤ D') : NearHeightLE r' x D' := fun Λ => by grw [h Λ, hr, hD]

theorem of_dist_le (near : dist x x' ≤ r') : NearHeightLE (r + r') x' D := fun Λ => by
  grw [lipschitzHeight_le_add_dist (y := x), h Λ, dist_comm, near, mul_add, add_assoc]

theorem smul (c : ℝ≥0) : NearHeightLE (c * r) (c • x) (c * D) := fun Λ => by
  grw [lipschitzHeight_smul, h Λ, mul_add, mul_left_comm]

theorem coneAdd (h' : NearHeightLE r' x' D') : NearHeightLE (r + r') (x ∔ x') (D + D') :=
  fun Λ => by grw [lipschitzHeight_coneAdd_le, h Λ, h' Λ, mul_add, add_add_add_comm]

theorem coneAdd_smul {o : X} (free : HeightLE o 0) (c : ℝ≥0) : NearHeightLE r (x ∔ c • o) D := by
  simpa using h.coneAdd (free.smul c)

theorem condProj (Z : SampleSpace → α) : NearHeightLE r (condProj Z x) D :=
  fun Λ => (lipschitzHeight_condProj_le x).trans (h Λ)

theorem localPerm_smul (g : LocalPerm) : NearHeightLE r (g • x) D :=
  fun Λ => (lipschitzHeight_localPerm_smul_le fun _ => rfl).trans (h Λ)

omit h in
theorem coneSum {s : Finset ι} {x : ι → X} {D r : ι → ℝ}
    (h : ∀ i ∈ s, NearHeightLE (r i) (x i) (D i)) :
    NearHeightLE (∑ i ∈ s, r i) (coneSum s x) (∑ i ∈ s, D i) :=
  coneSum_induction_on (P := fun t u => NearHeightLE (∑ i ∈ t, r i) u (∑ i ∈ t, D i)) _
    heightLE_zero fun i hi _ _ _ ih => by simpa only [Finset.sum_cons] using (h i hi).coneAdd ih

end NearHeightLE

theorem HeightLE.mem_closure {x : X} {D : ℝ} (h : HeightLE x D) :
    (x, D) ∈ closure (limitHeightBounds X) := by
  refine Metric.mem_closure_iff.2 fun ε pos => ?_
  obtain ⟨Λ, large : D + ε ≤ Λ • ε⟩ := Archimedean.arch (D + ε) pos
  have lt : lipschitzHeight Λ 0 x < D + ε := (h Λ).trans_lt (by simpa)
  obtain ⟨ξ, c, ⟨R, y, b, hy, hb, word⟩, witness⟩ := exists_add_mul_dist_lt lt
  have nonneg : 0 ≤ c := IsBoundedDefinableLimit.nonneg ⟨y, b, hy, hb, word⟩
  have near : dist x ξ < ε := lt_of_nsmul_lt_nsmul_right Λ <| by
    rw [nsmul_eq_mul, dist_comm]
    linarith [NNReal.coe_natCast Λ ▸ witness]
  have low : c < D + ε := witness.trans_le' (le_add_of_nonneg_right (by positivity))
  have raised : (ξ, max c D) ∈ limitHeightBounds X :=
    ⟨R, y, _, hy, hb.max tendsto_const_nhds, fun k => (word k).mono le_rfl (by gcongr; simp)⟩
  exact ⟨_, raised, max_lt near (by grind [Real.dist_eq])⟩

variable {ι : Type} [Fintype ι] {S : Finset (HeightOneSpectrum (𝓞 L))} {W R : ℝ}

theorem nearHeightLE_coneSum_sub_gain {z : ι → X} {D r : ι → ℝ}
    (hz : ∀ i, NearHeightLE (r i) (z i) (D i))
    {o : X} (free : HeightLE o 0) {gain : HeightOneSpectrum (𝓞 L) → ℝ}
    (hW : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm ≤ W) (hR : 0 ≤ R) (test : ∀ 𝔭 ∈ S, ∃ u, ‖u‖ ≤ R ∧
      gain 𝔭 + (X.localPairingAt 𝔭).pair (coneSum .univ z ∔ o) u ≤
        ∑ i, (X.localPairingAt 𝔭).pair (z i) u + (X.localPairingAt 𝔭).pair o u) :
    NearHeightLE (∑ i, r i) (coneSum .univ z ∔ o)
      (∑ i, (D i + 2 * (W * R * r i)) - ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭) := by
  choose! x norm_le gain_le using test
  let b (u) := ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * (limitLatticePairing 𝔭).pair u (x 𝔭)
  have norm_b : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ W * R := by
    grw [← hW, Finset.sum_mul]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 =>
      mul_le_mul_of_nonneg_left (norm_le 𝔭 h𝔭) 𝔭.normalizedLogNorm_pos.le
  let G : ℝ≥0 := ⟨W * R, norm_b.trans' <| Finset.sum_nonneg fun 𝔭 _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le (EuclideanCone.norm_nonneg _)⟩
  have moved : IsLocalSum G b := ⟨S, x, norm_b, rfl⟩
  set w := coneSum .univ z ∔ o
  have gains : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm * gain 𝔭 + b w ≤ ∑ i, b (z i) + b o := by
    simp only [b, Finset.sum_comm (s := .univ (α := ι)), ← Finset.mul_sum,
      ← Finset.sum_add_distrib, ← mul_add, ← localPairingAt_pair]
    exact Finset.sum_le_sum fun 𝔭 h𝔭 => mul_le_mul_of_nonneg_left
      (gain_le 𝔭 h𝔭) 𝔭.normalizedLogNorm_pos.le
  intro Λ
  let ψ := lipschitzHeight (Λ + G) b
  have upper (y) : ψ y ≤ lipschitzHeight (Λ + G + G) 0 y - b y :=
    moved.lipschitzHeight_le_sub le_rfl
  have term (i) : ψ (z i) ≤ D i + 2 * (W * R * r i) + Λ * r i - b (z i) := by
    grw [upper, hz i _, show ((Λ + G + G : ℝ≥0) : ℝ) = Λ + W * R + W * R from rfl]
    exact le_of_eq (by ring)
  have last : ψ o ≤ -b o := by grw [upper, free _, mul_zero, add_zero, zero_sub]
  have total := calc lipschitzHeight Λ 0 w - b w
    _ ≤ ψ w := moved.lipschitzHeight_sub_le
    _ ≤ ∑ i, ψ (z i) + ψ o := by grw [← lipschitzHeight_coneSum_le, ← lipschitzHeight_coneAdd_le]
    _ ≤ ∑ i, (D i + 2 * (W * R * r i)) + Λ * ∑ i, r i - ∑ i, b (z i) + -b o := by
        grw [term, last, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  linarith

theorem NearHeightLE.exists_coneAdd_smul {y u : X} {r D c ε : ℝ} (h : NearHeightLE r y D)
    (free : HeightLE u 0)
    (hR : ‖u‖ ≤ R) (hW : ∑ 𝔭 ∈ S, 𝔭.normalizedLogNorm = W)
    (le : ∀ 𝔭 ∈ S, c ≤ (X.localPairingAt 𝔭).pair y u) (hε : 0 < ε) :
    ∃ t : ℝ≥0, NearHeightLE r (y ∔ t • u) (D + 2 * (W * R * r) - W * (c - ⟪y, u⟫ - ε)) := by
  obtain ⟨t, ht, large⟩ := exists_norm_sq_div_le y hε
  let β (𝔭) := (X.localPairingAt 𝔭).pair
  have gain (𝔭) (h𝔭 : 𝔭 ∈ S) :
      c - ⟪y, u⟫ - ε + β 𝔭 (y ∔ t • u) u ≤ β 𝔭 y u + β 𝔭 (t • u) u := by
    have lower : t * ‖u‖ ^ 2 ≤ β 𝔭 (t • u) u := by
      simpa [EuclideanCone.inner_smul_left, inner_self] using
        (X.localPairingAt 𝔭).inner_le_pairing (t • u) u
    have upper := calc β 𝔭 (y ∔ t • u) u
      _ ≤ ‖y ∔ t • u‖ * ‖u‖ := by
          simpa [mul_comm] using le_of_abs_le ((X.localPairingAt 𝔭).abs_pair_le (y ∔ t • u) u)
      _ ≤ t * ‖u‖ ^ 2 + ⟪y, u⟫ + ε := by grw [norm_coneAdd_smul_mul_norm_le y u ht, large]
    linarith [le 𝔭 h𝔭]
  have bound := nearHeightLE_coneSum_sub_gain (ι := Unit) (fun _ => h) (o := t • u)
    (by simpa using free.smul t) hW.le ((EuclideanCone.norm_nonneg u).trans hR)
    fun 𝔭 h𝔭 => ⟨u, hR, by simpa using gain 𝔭 h𝔭⟩
  rw [← Finset.sum_mul, hW] at bound
  exact ⟨t, by simpa using bound⟩

def houseBall (q : ℝ) : Set (ι → 𝓞 L) := {x | ∀ i, house (x i : L) ≤ q}

omit [Fintype ι] in
@[gcongr] theorem houseBall_subset {q q' : ℝ} (le : q ≤ q') :
    (houseBall q : Set (ι → 𝓞 L)) ⊆ houseBall q' :=
  fun _ small i => (small i).trans le

variable (X) in
def NearHeightLEOn (r : ℝ) (B : Set (ι → 𝓞 L)) (a : ι → DigitProfile) (D : ℝ) : Prop :=
  ∀ V : SampleSpace → ι → 𝓞 L, (∀ o, V o ∈ B) → HasFullNorm X a V →
    NearHeightLE r (X.digitPoint a V) D

variable {a : ι → DigitProfile} {D r : ℝ}

theorem NearHeightLEOn.mono {B B' D' r'} (h : NearHeightLEOn X r B a D)
    (hr : r ≤ r') (hB : B' ⊆ B) (hD : D ≤ D') : NearHeightLEOn X r' B' a D' :=
  fun V mem detached => (h V (hB <| mem ·) detached).mono hr hD

theorem NearHeightLEOn.of_comp {ι' : Type} [Fintype ι'] {B B' b} (h : NearHeightLEOn X r B' b D)
    (e : ι' ↪ ι) (eq : ∀ k, b k = a (e k)) (off : ∀ k ∉ Set.range e, a k = 0)
    (maps : ∀ x ∈ B,
      x ∘ e ∈ B' := by exact fun _ small _ => small _) : NearHeightLEOn X r B a D := by
  obtain rfl := funext eq
  intro V mem detached
  rw [← X.digitPoint_comp e detached.isLocal off]
  exact h _ (maps _ <| mem ·) (detached.comp_of_injective e.injective)

end FiltrationCone
