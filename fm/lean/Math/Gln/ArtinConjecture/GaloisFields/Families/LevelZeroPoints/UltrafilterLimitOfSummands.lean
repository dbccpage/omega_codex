import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.MatrixCongruences
set_option autoImplicit false
open Filter Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.h0lvl0n
open ArtinGalois.Fam

variable {L : Type} [NormedField L] [IsUltrametricDist L]

def HasEntriesBoundedBy₃ (ε : ℝ) {m k : ℕ} (M : Matrix (Fin m) (Fin k) L) : Prop := ∀ a b, ‖M a b‖ ≤ ε

theorem HasEntriesBoundedBy₃.vec {ε : ℝ} (hε : 0 ≤ ε) {m k : ℕ} {M : Matrix (Fin m) (Fin k) L} (h : HasEntriesBoundedBy₃ ε M) (x : Fin k → L) :
    ‖M *ᵥ x‖ ≤ ε * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε (norm_nonneg _))).2 fun a => ?_
  simp only [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hε (norm_nonneg _)) fun b _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h a b) (norm_le_pi_norm x b) (norm_nonneg _) hε

theorem HasEntriesBoundedBy₃.norm_mulVec_le_of_entries_le_one {m k : ℕ} {M : Matrix (Fin m) (Fin k) L} (h : HasEntriesBoundedBy₃ 1 M) (x : Fin k → L) : ‖M *ᵥ x‖ ≤ ‖x‖ := by
  simpa using h.vec zero_le_one x

def E (m k : ℕ) : Matrix (Fin m) (Fin k) L := Matrix.of fun a b => if a.val = b.val then 1 else 0

theorem hasEntriesBoundedBy_auxiliary (m k : ℕ) : HasEntriesBoundedBy₃ (L := L) 1 (E m k) := fun a b => by
  simp only [E, Matrix.of_apply]; split <;> simp

theorem E_self (m : ℕ) : E (L := L) m m = 1 := by
  ext a b; simp [E, Matrix.one_apply, Fin.ext_iff]

theorem E_inv {m k : ℕ} (e : m = k) : E (L := L) m k * E (L := L) k m = 1 := by
  subst e; simp [E_self]

theorem E_cancel {m k : ℕ} (e : m = k) (x : Fin m → L) : E (L := L) m k *ᵥ (E (L := L) k m *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, E_inv e, Matrix.one_mulVec]

def bd {R : ℕ → ℕ} (d : ∀ i, Matrix (Fin (R (i + 1))) (Fin (R i)) L) : ∀ i, Submodule L (Fin (R i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

theorem sub_closed {m : ℕ} (W : Submodule L (Fin m → L)) : IsClosed (W : Set (Fin m → L)) := by
  let e := (Module.finBasis L ((Fin m → L) ⧸ W)).equivFun
  have : (W : Set (Fin m → L)) = (e.toLinearMap.comp W.mkQ) ⁻¹' {0} := by
    ext x; simp
  rw [this]
  exact (isClosed_singleton).preimage (LinearMap.continuous_on_pi _)

theorem mem_of_near {m : ℕ} (W : Submodule L (Fin m → L)) {u : ℕ → Fin m → L} {u0 : Fin m → L}
    (hu : Tendsto u NatHyperfilter₂ (𝓝 u0)) {e : ℕ → ℝ} (he : Tendsto e NatHyperfilter₂ (𝓝 0))
    (h : ∀ᶠ n in NatHyperfilter₂, ∃ v ∈ W, ‖u n - v‖ ≤ e n) : u0 ∈ W := by
  refine (sub_closed W).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨n, hn1, hn2, v, hv, hn3⟩ := (((Metric.tendsto_nhds.1 hu) (ε / 2) (half_pos hε)).and
    ((he.eventually (gt_mem_nhds (half_pos hε))).and h)).exists
  refine ⟨v, hv, ?_⟩
  rw [dist_comm] at hn1
  refine lt_of_le_of_lt (dist_triangle u0 (u n) v) ?_
  rw [dist_eq_norm (u n) v]
  linarith

theorem mulVec_tend {m k : ℕ} {M : ℕ → Matrix (Fin m) (Fin k) L} {M0 : Matrix (Fin m) (Fin k) L}
    (h : Tendsto M NatHyperfilter₂ (𝓝 M0)) {x : ℕ → Fin k → L} {x0 : Fin k → L} (hx : Tendsto x NatHyperfilter₂ (𝓝 x0)) :
    Tendsto (fun n => M n *ᵥ x n) NatHyperfilter₂ (𝓝 (M0 *ᵥ x0)) :=
  tendsto_pi_nhds.2 fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun b _ => (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h a) b).mul (tendsto_pi_nhds.1 hx b)

def ApproxHomotopic (ε : ℝ) {rk rk' : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) L)
    (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) L) (f g : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) L) : Prop :=
  ∃ K : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) L, (∀ i, HasEntriesBoundedBy₃ 1 (K i)) ∧
    ∀ i, HasEntriesBoundedBy₃ ε (f i - g i - (pr d' K i + K i * d i))

structure Dat (L : Type) [NormedField L] [IsUltrametricDist L] where
  R : ℕ → ℕ
  d0 : ∀ i, Matrix (Fin (R (i + 1))) (Fin (R i)) L
  rk : ℕ → ℕ → ℕ
  d : ∀ n i, Matrix (Fin (rk n (i + 1))) (Fin (rk n i)) L
  r : ℕ → ℕ
  dY : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) L
  ρ : ℝ
  h0 : 0 ≤ ρ
  h1 : ρ < 1
  hr : ∀ j, ∀ᶠ n in NatHyperfilter₂, rk n j = r j
  hdY : ∀ j, Tendsto (fun n => E (L := L) (r (j + 1)) (rk n (j + 1)) * d n j * E (L := L) (rk n j) (r j)) NatHyperfilter₂ (𝓝 (dY j))
  I : ∀ n i, Matrix (Fin (R i)) (Fin (rk n i)) L
  P : ∀ n i, Matrix (Fin (rk n i)) (Fin (R i)) L
  nI : ∀ n i, HasEntriesBoundedBy₃ 1 (I n i)
  nP : ∀ n i, HasEntriesBoundedBy₃ 1 (P n i)
  nd : ∀ n i, HasEntriesBoundedBy₃ 1 (d n i)
  cI : ∀ n i, HasEntriesBoundedBy₃ (ρ ^ n) (d0 i * I n i - I n (i + 1) * d n i)
  approxChainMap : ∀ n i, HasEntriesBoundedBy₃ (ρ ^ n) (d n i * P n i - P n (i + 1) * d0 i)
  hPI : ∀ n, ApproxHomotopic (ρ ^ n) (d n) (d n) (fun i => P n i * I n i) 1

namespace Dat
variable (S : Dat L)

def LimitSummandMap (n i : ℕ) : Matrix (Fin (S.R i)) (Fin (S.r i)) L := S.I n i * E (L := L) (S.rk n i) (S.r i)

theorem tend_rho (C : ℝ) : Tendsto (fun n => S.ρ ^ n * C) NatHyperfilter₂ (𝓝 0) := by
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one S.h0 S.h1).mono_left Nat.hyperfilter_le_atTop).mul_const C

def ez (i : ℕ) (x : Fin (S.r i) → L) (n : ℕ) : ℝ := ‖S.d n i *ᵥ (E (L := L) (S.rk n i) (S.r i) *ᵥ x)‖

theorem tendsto_ez_zero (i : ℕ) (x : Fin (S.r i) → L) (hx : S.dY i *ᵥ x = 0) : Tendsto (S.ez i x) NatHyperfilter₂ (𝓝 0) := by
  have h := (mulVec_tend (S.hdY i) (tendsto_const_nhds (x := x))).norm
  rw [hx, norm_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun n => norm_nonneg _) ?_
  refine (S.hr (i + 1)).mono fun n hn => ?_
  simp only [ez]
  conv_lhs => rw [← E_cancel hn (S.d n i *ᵥ (E (L := L) (S.rk n i) (S.r i) *ᵥ x))]
  refine le_trans ((hasEntriesBoundedBy_auxiliary _ _).norm_mulVec_le_of_entries_le_one _) (le_of_eq ?_)
  simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]

theorem Ex_le (n i : ℕ) (x : Fin (S.r i) → L) : ‖E (L := L) (S.rk n i) (S.r i) *ᵥ x‖ ≤ ‖x‖ := (hasEntriesBoundedBy_auxiliary _ _).norm_mulVec_le_of_entries_le_one x

variable {i : ℕ} {Il : Matrix (Fin (S.R i)) (Fin (S.r i)) L} (hIl : Tendsto (fun n => S.LimitSummandMap n i) NatHyperfilter₂ (𝓝 Il))
include hIl

theorem cyc (x : Fin (S.r i) → L) (hx : S.dY i *ᵥ x = 0) : S.d0 i *ᵥ (Il *ᵥ x) = 0 := by
  refine tendsto_nhds_unique (mulVec_tend tendsto_const_nhds (mulVec_tend hIl (tendsto_const_nhds (x := x)))) ?_
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (S.tend_rho ‖x‖).add (S.tendsto_ez_zero i x hx))
  have e : S.d0 i *ᵥ (S.LimitSummandMap n i *ᵥ x) = (S.d0 i * S.I n i - S.I n (i + 1) * S.d n i) *ᵥ (E (L := L) (S.rk n i) (S.r i) *ᵥ x) +
      S.I n (i + 1) *ᵥ (S.d n i *ᵥ (E (L := L) (S.rk n i) (S.r i) *ᵥ x)) := by
    simp [LimitSummandMap, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
  rw [e]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ((S.nI n _).norm_mulVec_le_of_entries_le_one _))
  exact le_trans ((S.cI n i).vec (pow_nonneg S.h0 n) _) (mul_le_mul_of_nonneg_left (S.Ex_le n i x) (pow_nonneg S.h0 n))

theorem bdry (x : Fin (S.r i) → L) (hx : x ∈ bd S.dY i) : Il *ᵥ x ∈ bd S.d0 i := by
  cases i with
  | zero =>
    rw [show x = 0 from (Submodule.mem_bot L).1 hx, Matrix.mulVec_zero]; exact zero_mem _
  | succ j =>
    obtain ⟨w, rfl⟩ := hx
    refine mem_of_near _ (mulVec_tend hIl (mulVec_tend (S.hdY j) (tendsto_const_nhds (x := w)))) (S.tend_rho ‖w‖) ?_
    refine (S.hr (j + 1)).mono fun n hn => ?_
    refine ⟨S.d0 j *ᵥ (S.I n j *ᵥ (E (L := L) (S.rk n j) (S.r j) *ᵥ w)), ⟨_, rfl⟩, ?_⟩
    simp only [LimitSummandMap, ← Matrix.mulVec_mulVec]
    rw [E_cancel hn, ← norm_neg, neg_sub, Matrix.mulVec_mulVec _ (S.d0 j), Matrix.mulVec_mulVec _ (S.I n (j + 1)),
      ← Matrix.sub_mulVec]
    exact le_trans ((S.cI n j).vec (pow_nonneg S.h0 n) _) (mul_le_mul_of_nonneg_left (S.Ex_le n j w) (pow_nonneg S.h0 n))

theorem inj (x : Fin (S.r i) → L) (hx : S.dY i *ᵥ x = 0) (h : Il *ᵥ x ∈ bd S.d0 i) : x ∈ bd S.dY i := by
  choose K hK hE using S.hPI
  let z : Fin (S.R i) → L := Il *ᵥ x
  let e1 : ℕ → ℝ := fun n => ‖S.LimitSummandMap n i *ᵥ x - z‖ + S.ez i x n + S.ρ ^ n * ‖x‖
  have he1 : Tendsto e1 NatHyperfilter₂ (𝓝 0) := by
    have := ((mulVec_tend hIl (tendsto_const_nhds (x := x))).sub (tendsto_const_nhds (x := z))).norm
    simpa [e1, z] using (this.add (S.tendsto_ez_zero i x hx)).add (S.tend_rho ‖x‖)
  have key : ∀ n, ‖E (L := L) (S.rk n i) (S.r i) *ᵥ x -
      (S.P n i *ᵥ z - pr (S.d n) (K n) i *ᵥ (E (L := L) (S.rk n i) (S.r i) *ᵥ x))‖ ≤ e1 n := by
    intro n
    set v := E (L := L) (S.rk n i) (S.r i) *ᵥ x with hv
    have e : v - (S.P n i *ᵥ z - pr (S.d n) (K n) i *ᵥ v) =
        S.P n i *ᵥ (S.LimitSummandMap n i *ᵥ x - z) + (-(K n i *ᵥ (S.d n i *ᵥ v))) +
          (-((S.P n i * S.I n i - 1 - (pr (S.d n) (K n) i + K n i * S.d n i)) *ᵥ v)) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub,
        LimitSummandMap, ← hv]
      abel
    rw [e]
    refine le_trans (norm_add₃_le) ?_
    simp only [norm_neg, e1]
    refine add_le_add (add_le_add ((S.nP n i).norm_mulVec_le_of_entries_le_one _) ((hK n i).norm_mulVec_le_of_entries_le_one _)) ?_
    exact le_trans (((hE n) i).vec (pow_nonneg S.h0 n) v) (mul_le_mul_of_nonneg_left (S.Ex_le n i x) (pow_nonneg S.h0 n))
  cases i with
  | zero =>
    refine mem_of_near _ (tendsto_const_nhds (x := x)) he1 ((S.hr 0).mono fun n hn => ⟨0, zero_mem _, ?_⟩)
    have hk := key n
    rw [show z = 0 from (Submodule.mem_bot L).1 h] at hk
    simp only [Matrix.mulVec_zero, pr, Matrix.zero_mulVec, sub_zero] at hk
    rw [sub_zero]
    calc ‖x‖ = ‖E (L := L) (S.r 0) (S.rk n 0) *ᵥ (E (L := L) (S.rk n 0) (S.r 0) *ᵥ x)‖ := by rw [E_cancel hn.symm]
      _ ≤ _ := le_trans ((hasEntriesBoundedBy_auxiliary _ _).norm_mulVec_le_of_entries_le_one _) hk
  | succ j =>
    obtain ⟨w, hw : S.d0 j *ᵥ w = Il *ᵥ x⟩ := h
    let δ : ℕ → ℝ := fun n =>
      ‖fun a b => (E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) * S.d n j * E (L := L) (S.rk n j) (S.r j) - S.dY j) a b‖
    have hδ : Tendsto δ NatHyperfilter₂ (𝓝 0) := by
      have h2 := (S.hdY j).sub (tendsto_const_nhds (x := S.dY j))
      rw [sub_self] at h2
      have h3 : Continuous fun M : Matrix (Fin (S.r (j + 1))) (Fin (S.r j)) L => ‖fun a b => M a b‖ :=
        continuous_norm.comp (continuous_pi fun a => continuous_pi fun b => continuous_id.matrix_elem a b)
      have h4 := (h3.tendsto 0).comp h2
      have e0 : ‖fun a b => (0 : Matrix (Fin (S.r (j + 1))) (Fin (S.r j)) L) a b‖ = 0 := norm_zero
      rw [e0] at h4
      exact h4
    refine mem_of_near _ (tendsto_const_nhds (x := x))
      (e := fun n => e1 n + S.ρ ^ n * ‖w‖ + δ n * (‖w‖ + ‖x‖))
      (by simpa using (he1.add (S.tend_rho ‖w‖)).add (hδ.mul_const (‖w‖ + ‖x‖))) ?_
    refine ((S.hr j).and (S.hr (j + 1))).mono fun n hn => ?_
    set v := E (L := L) (S.rk n (j + 1)) (S.r (j + 1)) *ᵥ x with hv
    set u := S.P n j *ᵥ w - K n j *ᵥ v with hu
    have hu1 : ‖u‖ ≤ ‖w‖ + ‖x‖ := le_trans (norm_sub_le _ _) (add_le_add ((S.nP n j).norm_mulVec_le_of_entries_le_one _)
      (le_trans ((hK n j).norm_mulVec_le_of_entries_le_one _) (S.Ex_le n _ x)))
    refine ⟨S.dY j *ᵥ (E (L := L) (S.r j) (S.rk n j) *ᵥ u), ⟨_, rfl⟩, ?_⟩
    have hk : ‖v - S.d n j *ᵥ u‖ ≤ e1 n + S.ρ ^ n * ‖w‖ := by
      have e : v - S.d n j *ᵥ u = (v - (S.P n (j + 1) *ᵥ z - pr (S.d n) (K n) (j + 1) *ᵥ v)) +
          (-((S.d n j * S.P n j - S.P n (j + 1) * S.d0 j) *ᵥ w)) := by
        simp only [z, ← hw, hu, pr, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
        abel
      rw [e]
      refine le_trans (norm_add_le _ _) (add_le_add (key n) ?_)
      rw [norm_neg]; exact (S.approxChainMap n j).vec (pow_nonneg S.h0 n) w
    have e : x - S.dY j *ᵥ (E (L := L) (S.r j) (S.rk n j) *ᵥ u) = E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) *ᵥ (v - S.d n j *ᵥ u) +
        (E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) * S.d n j * E (L := L) (S.rk n j) (S.r j) - S.dY j) *ᵥ (E (L := L) (S.r j) (S.rk n j) *ᵥ u) := by
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hv, E_cancel hn.1, E_cancel hn.2.symm]
      abel
    rw [e]
    refine le_trans (norm_add_le _ _) (add_le_add (le_trans ((hasEntriesBoundedBy_auxiliary _ _).norm_mulVec_le_of_entries_le_one _) hk) ?_)
    have hs : HasEntriesBoundedBy₃ (δ n) (E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) * S.d n j * E (L := L) (S.rk n j) (S.r j) - S.dY j) := fun a b =>
      le_trans (norm_le_pi_norm (fun b => (E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) * S.d n j * E (L := L) (S.rk n j) (S.r j) - S.dY j) a b) b)
        (norm_le_pi_norm (fun a b => (E (L := L) (S.r (j + 1)) (S.rk n (j + 1)) * S.d n j * E (L := L) (S.rk n j) (S.r j) - S.dY j) a b) a)
    exact le_trans (hs.vec (norm_nonneg _) _)
      (mul_le_mul_of_nonneg_left (le_trans ((hasEntriesBoundedBy_auxiliary _ _).norm_mulVec_le_of_entries_le_one _) hu1) (norm_nonneg _))

theorem op (X : ∀ n k, Matrix (Fin (S.rk n k)) (Fin (S.rk n k)) L) (Y : ∀ n k, Matrix (Fin (S.R k)) (Fin (S.R k)) L)
    (nY : ∀ n k, HasEntriesBoundedBy₃ 1 (Y n k)) {Xl : Matrix (Fin (S.r i)) (Fin (S.r i)) L}
    (hX : Tendsto (fun n => E (L := L) (S.r i) (S.rk n i) * X n i * E (L := L) (S.rk n i) (S.r i)) NatHyperfilter₂ (𝓝 Xl))
    (h : ∀ n, ApproxHomotopic (S.ρ ^ n) (S.d n) S.d0 (fun k => S.I n k * X n k) (fun k => Y n k * S.I n k))
    (x : Fin (S.r i) → L) (hx : S.dY i *ᵥ x = 0) :
    ∃ b : ℕ → Fin (S.R i) → L, (∀ n, b n ∈ bd S.d0 i) ∧
      Tendsto (fun n => Y n i *ᵥ (Il *ᵥ x) + b n) NatHyperfilter₂ (𝓝 (Il *ᵥ (Xl *ᵥ x))) := by
  choose K hK hE using h
  let v : ∀ n, Fin (S.rk n i) → L := fun n => E (L := L) (S.rk n i) (S.r i) *ᵥ x
  refine ⟨fun n => pr S.d0 (K n) i *ᵥ v n, fun n => ?_, ?_⟩
  · cases i with
    | zero => simp [pr, bd]
    | succ j => exact ⟨K n j *ᵥ v n, by simp [pr, Matrix.mulVec_mulVec]⟩
  have hg : Tendsto (fun n => S.LimitSummandMap n i *ᵥ ((E (L := L) (S.r i) (S.rk n i) * X n i * E (L := L) (S.rk n i) (S.r i)) *ᵥ x)) NatHyperfilter₂
      (𝓝 (Il *ᵥ (Xl *ᵥ x))) := mulVec_tend hIl (mulVec_tend hX tendsto_const_nhds)
  refine hg.congr_dist ?_
  let e : ℕ → ℝ := fun n => ‖S.LimitSummandMap n i *ᵥ x - Il *ᵥ x‖ + S.ez i x n + S.ρ ^ n * ‖x‖
  have he : Tendsto e NatHyperfilter₂ (𝓝 0) := by
    have := ((mulVec_tend hIl (tendsto_const_nhds (x := x))).sub (tendsto_const_nhds (x := Il *ᵥ x))).norm
    simpa [e] using (this.add (S.tendsto_ez_zero i x hx)).add (S.tend_rho ‖x‖)
  refine squeeze_zero' (Eventually.of_forall fun n => dist_nonneg) ((S.hr i).mono fun n hn => ?_) he
  rw [dist_eq_norm]
  have e2 : S.LimitSummandMap n i *ᵥ ((E (L := L) (S.r i) (S.rk n i) * X n i * E (L := L) (S.rk n i) (S.r i)) *ᵥ x) -
      (Y n i *ᵥ (Il *ᵥ x) + pr S.d0 (K n) i *ᵥ v n) =
      Y n i *ᵥ (S.LimitSummandMap n i *ᵥ x - Il *ᵥ x) + K n i *ᵥ (S.d n i *ᵥ v n) +
        (S.I n i * X n i - Y n i * S.I n i - (pr S.d0 (K n) i + K n i * S.d n i)) *ᵥ v n := by
    simp only [v, LimitSummandMap, Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, E_cancel hn]
    abel
  rw [e2]
  refine le_trans (norm_add₃_le) (add_le_add (add_le_add ((nY n i).norm_mulVec_le_of_entries_le_one _) ((hK n i).norm_mulVec_le_of_entries_le_one _)) ?_)
  exact le_trans (((hE n) i).vec (pow_nonneg S.h0 n) _) (mul_le_mul_of_nonneg_left (S.Ex_le n i x) (pow_nonneg S.h0 n))

theorem op_const (X : ∀ n k, Matrix (Fin (S.rk n k)) (Fin (S.rk n k)) L) (Y : ∀ k, Matrix (Fin (S.R k)) (Fin (S.R k)) L)
    (nY : ∀ k, HasEntriesBoundedBy₃ 1 (Y k)) {Xl : Matrix (Fin (S.r i)) (Fin (S.r i)) L}
    (hX : Tendsto (fun n => E (L := L) (S.r i) (S.rk n i) * X n i * E (L := L) (S.rk n i) (S.r i)) NatHyperfilter₂ (𝓝 Xl))
    (h : ∀ n, ApproxHomotopic (S.ρ ^ n) (S.d n) S.d0 (fun k => S.I n k * X n k) (fun k => Y k * S.I n k))
    (x : Fin (S.r i) → L) (hx : S.dY i *ᵥ x = 0) : Il *ᵥ (Xl *ᵥ x) - Y i *ᵥ (Il *ᵥ x) ∈ bd S.d0 i := by
  obtain ⟨b, hb, ht⟩ := S.op hIl X (fun _ => Y) (fun _ => nY) hX h x hx
  refine (sub_closed _).mem_of_tendsto (ht.sub (tendsto_const_nhds (x := Y i *ᵥ (Il *ᵥ x))))
    (Eventually.of_forall fun n => ?_)
  simpa using hb n

end Dat
end ArtinGaloisProofs.h0lvl0n
