import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Carrying
noncomputable section
namespace ArtinSoluble.C.Rec.Tower₄
open Filter Topology
open P.Phase hiding ppow mon norm_emb none ppow_pos coe_ppow
open P.Honda (Mixed pow_tendsto exists_lim_pow shift_mono q_ne)
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ X Y : Type} [Fintype ι] [Fintype κ] {D : Disc p ι X} {E : Disc p κ Y} {ρ ε : ℝ}
  {U : Unif p K} {s : ℝ} {j : ℕ}

theorem slope (U : Unif p K) (h0 : j ≠ 0) (h : j < Module.finrank ℚ_[p] K) : Slope U j (j / Module.finrank ℚ_[p] K) := by
  have n0 : (0 : ℝ) < Module.finrank ℚ_[p] K := Nat.cast_pos.2 (by omega)
  refine ⟨h0, by positivity, (div_lt_one n0).2 (mod_cast h), ?_⟩
  rw [eq_inv_of_mul_eq_one_right U.norm_pow, ← inv_pow, ← Real.rpow_natCast_mul (by positivity), mul_div_cancel₀ _ n0.ne']; simp

theorem tendsto_sz (hs : 0 < s) {φ} (h : D.IsMor E (CompletedUnramifiedIntegers p K) φ) (x) : Tendsto (fun x => sz s (E.rad (φ x))) (nb D x) (𝓝 (sz s (E.rad (φ x)))) := by
  have c {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ContinuousAt (fun r => (-Real.log r)⁻¹) r := by
    obtain rfl | h0 := h0.eq_or_lt
    · rw [continuousAt_iff_punctured_nhds]; simpa using Real.tendsto_log_nhdsNE_zero.inv_tendsto_atBot.neg
    · exact (Real.continuousAt_log h0.ne').neg.inv₀ (neg_ne_zero.2 (Real.log_neg h0 h1).ne)
  exact ((c (norm_nonneg _) (E.rad_lt _)).tendsto.comp ((tendsto_rad _).comp (mor_tendsto h x))).rpow_const (.inr hs.le)

theorem le_of_scaled (hs : 0 < s) {φ} (hφ : D.IsMor E (CompletedUnramifiedIntegers p K) φ) {g : X → ℝ} (hg : ∀ x, Tendsto g (nb D x) (𝓝 (g x))) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ∀ᶠ e : ℝ in 𝓝[>] 1, ∀ y, (∀ t, Hol K D t → ‖t y‖ = ‖t x‖ ^ e) → g x ≤ C * sz s (E.rad (φ y))) (x) : g x ≤ C * sz s (E.rad (φ x)) := by
  refine le_of_tendsto_of_tendsto_of_frequently (hg x) ((tendsto_sz hs hφ x).const_mul C) ((frequently_scales K x).mono fun x hx => ?_)
  obtain ⟨e, ⟨y, hy⟩, k, (e1 : 1 < e)⟩ := ((hx 1 one_pos).and_eventually ((h x).and self_mem_nhdsWithin)).exists
  refine (k y hy).trans (mul_le_mul_of_nonneg_left (sz_mono (r := E.rad _) hs (norm_nonneg _) ?_ (E.rad_lt _)) hC)
  rw [rad_scale (one_pos.trans e1) fun i => hy _ (isMor_iff.1 hφ i)]
  exact Real.rpow_le_self_of_le_one (norm_nonneg _) (E.rad_lt _).le e1.le

def Homog (G : Cover p K κ) : Prop := ∃ B, ∀ (a : K) x, G.size (a • x) ≤ B * ‖a‖ * G.size x

namespace Slope
variable (h : Slope U j s) (F : Disc p (Fin j) Y) (τ : Emb p K)
include h

theorem up (x) : ‖LL U τ (co F x)‖ ≤ wt U s τ * sz s (F.rad x) :=
  norm_sum_le_of_le_ultrametric (mul_nonneg (h.wt_pos τ).le (sz_nonneg (norm_nonneg _) (F.rad_lt x))) fun c _ =>
    nmul (by rw [LF.norm_emb, norm_pow]; exact pow_le_one₀ (norm_nonneg _) U.lt.le)
      ((h.lam_le τ (co_lt ..)).trans (mul_le_mul_of_nonneg_left (sz_mono h.pos (norm_nonneg _) (co_le x c) (F.rad_lt x)) (h.wt_pos τ).le))

theorem low : ∃ C > 0, ∀ x, ∀ᶠ e : ℝ in 𝓝[>] 1, ∀ y, (∀ c, ‖co F y c‖ = ‖co F x c‖ ^ e) → sz s (F.rad x) ≤ C * ‖LL U τ (co F y)‖ := by
  have p0 := hp.1.pos
  have b0 := norm_pos_iff.2 h.b0
  have s0 := h.pos
  refine ⟨(‖U.π ^ j‖ * Real.exp (-2) / ((p : ℝ) ^ U.f) ^ s / ((p : ℝ) ^ U.d τ) ^ s)⁻¹, by positivity, fun x => ?_⟩
  have : NeZero j := ⟨h.ne⟩
  obtain ⟨c, hc⟩ := Finite.exists_max (‖co F x ·‖)
  rw [rad_eq, le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hc) (norm_le_pi_norm _ c)]
  obtain z | c0 := (norm_nonneg (co F x c)).eq_or_lt
  · exact .of_forall fun _ _ _ => by rw [← z, sz_zero s0]; positivity
  have l := neg_pos.2 (Real.log_neg c0 (co_lt ..))
  obtain ⟨u, u0, u1, u2, H⟩ := h.dominant τ (co_lt F x) c0 (inv_pos.2 l)
  filter_upwards [H 1 one_pos, Icc_mem_nhdsGT one_lt_two] with e H he y hy
  rw [le_inv_mul_iff₀ (by positivity)]
  refine le_trans ?_ (H _ hy)
  have h1 : Real.exp (-2) ≤ ‖co F x c‖ ^ (u * e) := by
    rw [← one_div, le_div_iff₀ l] at u1
    rw [Real.rpow_def_of_pos c0, Real.exp_le_exp]; nlinarith [he.1, he.2]
  have h2 : ‖U.π ^ j‖ ≤ ‖U.π ^ c.1‖ := by simpa using pow_le_pow_of_le_one (norm_nonneg _) U.lt.le c.2.le
  have h3 : sz s ‖co F x c‖ ≤ u ^ s * ((p : ℝ) ^ U.f) ^ s := by
    rw [← Real.mul_rpow u0.le (by positivity)]; exact Real.rpow_le_rpow (inv_pos.2 l).le u2.le s0.le
  grw [h3, ← h1, ← h2]
  exact le_of_eq (by field_simp)

include F in
theorem exists_cover : ∃ G : Cover p K (Fin j), (∀ τ x, G.q τ x = LL U τ (co G.D x)) ∧
    ∃ B, ∀ (a : K) x, sz s (G.D.rad (a • x)) ≤ B * ‖a‖ * sz s (G.D.rad x) := by
  choose op hop q using fun a => h.exists_op (D := F.prod F) (F := F) a Disc.isMor_fst Disc.isMor_snd
  obtain ⟨o, ho⟩ := co_surj F (u := 0) (by simp)
  let _ : Zero Y := ⟨o⟩
  let _ : Add Y := ⟨fun x y => op 1 (x, y)⟩
  let _ : SMul K Y := ⟨fun a x => op a (x, 0)⟩
  let _ : Neg Y := ⟨fun x => (-1 : K) • x⟩
  change co F 0 = 0 at ho
  have q0 τ : LL U τ (co F 0) = 0 := by simp [LL, ho]
  have qa τ (x y : Y) : LL U τ (co F (x + y)) = LL U τ (co F x) + LL U τ (co F y) := (q 1 τ _).trans (by simp)
  have qs τ (a : K) (x : Y) : LL U τ (co F (a • x)) = τ a * LL U τ (co F x) := (q a τ _).trans (by simp [q0])
  have m0 : F.IsMor F (CompletedUnramifiedIntegers p K) fun _ => 0 := isMor_iff.2 fun _ => by rw [ho]; exact .const (zero_mem _)
  have ms (a : K) : F.IsMor F (CompletedUnramifiedIntegers p K) (a • ·) := (hop a).comp (Disc.isMor_id.prod m0)
  let M := (F.prod (F.prod F)).IsMor F (CompletedUnramifiedIntegers p K)
  have A {φ ψ} (a : M φ) (b : M ψ) : M fun x => φ x + ψ x := (hop 1).comp (a.prod b)
  have S (a : K) {φ} (b : M φ) : M fun x => a • φ x := (ms a).comp b
  have m1 : M (·.1) := Disc.isMor_fst
  have m2 : M (·.2.1) := (Disc.isMor_fst (E := F)).comp Disc.isMor_snd
  have m3 : M (·.2.2) := (Disc.isMor_snd (D := F)).comp Disc.isMor_snd
  let _ : AddCommGroup Y :=
    { AddGroup.ofLeftAxioms (G := Y) (fun x y z => h.unique (A (A m1 m2) m3) (A m1 (A m2 m3)) (by simp [qa, add_assoc]) (x, y, z))
        (fun x => h.unique (A (m0.comp m1) m1) m1 (by simp [qa, q0]) (x, x, x))
        fun x => h.unique (A (S (-1) m1) m1) (m0.comp m1) (by simp [qa, q0, qs]) (x, x, x) with
      add_comm x y := h.unique (A m1 m2) (A m2 m1) (by simp [qa, add_comm]) (x, y, y) }
  let _ : Module K Y := .ofMinimalAxioms
    (fun a x y => h.unique (S a (A m1 m2)) (A (S a m1) (S a m2)) (by simp [qa, qs, mul_add]) (x, y, y))
    (fun a b x => h.unique (S (a + b) m1) (A (S a m1) (S b m1)) (by simp [qa, qs, add_mul]) (x, x, x))
    (fun a b x => h.unique (S (a * b) m1) (S a (S b m1)) (by simp [qs, mul_assoc]) (x, x, x))
    fun x => h.unique (S 1 m1) m1 (by simp [qs]) (x, x, x)
  obtain ⟨τ⟩ := LF.nonempty_emb p K
  obtain ⟨C, C0, hC⟩ := h.low F τ
  have w := h.wt_pos τ
  have hB (a : K) : ∀ x, sz s (F.rad (a • x)) ≤ C * wt U s τ * ‖a‖ * sz s (F.rad x) :=
    le_of_scaled (K := K) h.pos Disc.isMor_id (tendsto_sz h.pos (ms a)) (by positivity) fun x => (hC (a • x)).mono fun e H y hy => by
      grw [H (a • y) fun c => hy _ (isMor_iff.1 (ms a) c), qs, norm_mul, LF.norm_emb, h.up F τ y]
      exact le_of_eq (by rw [id]; ring)
  refine ⟨{ X := Y, D := F, rad_zero := by rw [rad_eq, ho, norm_zero], add_mor := hop 1, smul_mor := ms, q := fun τ x => LL U τ (co F x)
            q_mem := h.comp_coordinates_mem_holIn, q_add := qa, q_smul := qs, frob := ⟨U.π ^ j, U.f, LF.f_pos U, fun x i b => ?_⟩, contract := fun a ha => ?_ },
    fun _ _ => rfl, _, hB⟩
  · obtain ⟨φ, hφ, c⟩ := exists_mor (K := K) (D := F) F (fun i => (Hol.coord i).frob (U.f * 1)) fun i x => norm_frobenius_lt_one (co_lt ..) _
    obtain ⟨m, n, rfl⟩ := exists_eq_nsmul_ppow_neg b
    rw [h.unique (ms (U.π ^ j)) hφ (fun τ x => ?_) x]
    · simp only [AddChar.map_nsmul_eq_pow, T_eq, c, mul_one, frobeniusIterate_natCast, map_pow]; ring
    · rw [qs, c, LL, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [lam_frobenius_mul U h.b0, zpow_one]; ring
  · refine (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).const_mul (C * wt U s τ)).eventually_le_const
      (u := ((2 : ℝ) ^ s)⁻¹) (by rw [mul_zero]; positivity)).exists.imp fun n hn x => ?_
    have r0 x : 0 ≤ F.rad x := norm_nonneg _
    refine ((sz_strict h.pos).le_iff_le ⟨r0 _, F.rad_lt _⟩ ⟨sq_nonneg _, pow_lt_one₀ (r0 x) (F.rad_lt x) two_ne_zero⟩).1 ((hB _ x).trans ?_)
    rw [← Real.rpow_two, sz_rpow h.pos (r0 x) (F.rad_lt x) two_pos, div_eq_inv_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right hn (sz_nonneg (r0 x) (F.rad_lt x))

variable {G : Cover p K (Fin j)}

theorem isStd_iff : G.IsStd U ↔ ∀ τ x, G.q τ x = LL U τ (co G.D x) := forall₂_congr fun τ x => by
  have : HasSum (fun i : ℤ => ∑ c : Fin j, τ U.π ^ ((c : ℕ) - i * j) * G.D.T x c (ppow p (U.d τ + U.f * i))) (LL U τ (co G.D x)) :=
    hasSum_sum fun c _ => ((hasSum_lam U h.b0 h.b1 τ (co_lt G.D x c)).mul_left _).congr_fun fun i => by
      rw [term, T_eq, ← mul_assoc, zpow_sub₀ ((map_ne_zero τ).2 U.ne), zpow_mul']; simp [div_eq_mul_inv]
  exact ⟨fun h => h.unique this, fun e => e ▸ this⟩

theorem rigid (hG : G.IsStd U) : Rigid G := fun {_ _} _ D _ hφ e =>
  funext (h.unique hφ (discToCoverMaps D G).zero_mem (by simp [← h.isStd_iff.1 hG, e]))

theorem hasCurve (hG : G.IsStd U) : HasCurve G (lam U (U.π ^ j)) := by
  have : NeZero j := ⟨h.ne⟩
  obtain ⟨φ, hφ, c⟩ := exists_mor (K := K) (D := std p Unit) G.D (t := fun i x => if i = 0 then co (std p Unit) x () else 0)
    (fun _ => by split_ifs; exacts [.coord _, .const (zero_mem _)]) fun _ _ => by split_ifs <;> simp [co_lt]
  exact ⟨φ, hφ, fun τ x => by rw [h.isStd_iff.1 hG, c, LL, Fintype.sum_eq_single 0 fun i hi => by simp [hi]]; simp⟩
end Slope

theorem exists_std (U : Unif p K) (h0 : j ≠ 0) (h : j < Module.finrank ℚ_[p] K) : ∃ G : Cover p K (Fin j), G.IsStd U ∧ Homog G :=
  ((slope U h0 h).exists_cover (std p _)).imp fun _ a => ⟨(slope U h0 h).isStd_iff.2 a.1, by simpa only [Homog, Cover.size, sz, Fintype.card_fin] using a.2⟩
end ArtinSoluble.C.Rec.Tower₄
