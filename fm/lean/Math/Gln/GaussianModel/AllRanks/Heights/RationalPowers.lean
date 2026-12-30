import Gln.GaussianModel.AllRanks.Heights.ScalarMatrices

noncomputable section

namespace Grand
open GaussianFoundations Lin.Sub Maass RankTwoForms.Planes Filter Topology Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) {K : Type} [Field K] [NumberField K] {c d : ℚ} {δ Λ : ℝ}

theorem tiltHt_scalar {a : Auto L} (o : On ∅ a.1.graph) (b : Bdl a.1.graph) (l : 0 ≤ Λ) : tiltHt Λ a.1.graph = min Λ (ht a.1.graph) := by
  refine le_antisymm (le_min ((tiltHt_le_dist l Neutral.bot _).trans (by simp [dist_of_le])) (by simpa using tiltHt_le l b a.1.graph)) ?_
  obtain ⟨B, b, on, e⟩ := exists_tiltHt' l a.1.graph
  have one {X : L.Sub Unit} (o : On ∅ X) : ∃ m : ℤ, rk X = m := by
    have := Indep.rk_inf (R := X) (Q := X) ⟨∅, o, by simp⟩
    rw [inf_idem] at this
    exact (IsIdempotentElem.iff_eq_zero_or_one.1 this.symm).elim (⟨0, by simpa using ·⟩) (⟨1, by simpa using ·⟩)
  have two {X : L.Sub (Unit ⊕ Unit)} (o : On ∅ X) : ∃ m : ℤ, rk X = m :=
    have ⟨m, h⟩ := one ((On ∅).map (f := .fst) o); have ⟨n, k⟩ := one ((On ∅).comap (f := .inr) o)
    ⟨m + n, by rw [← rk_map_fst_add X, h, k, Int.cast_add]⟩
  obtain rfl | n := eq_or_ne B a.1.graph
  · simp [← e]
  obtain ⟨m, h⟩ := two ((On ∅).sup (on _ o) o)
  obtain ⟨m', k⟩ := two ((On ∅).inf (on _ o) o)
  have p := dist_pos.2 n
  have : 1 ≤ dist B a.1.graph := by rw [dist_eq_rk, h, k] at p ⊢; exact_mod_cast p
  exact min_le_of_left_le (by nlinarith [ht_nonneg b])

variable (τ) in
def powSeq (c : ℚ) (δ : ℝ) (i : τ) : Qbar := if c = 0 then 1 else (c : Qbar) ^ rounding τ δ i

theorem hasLogs_powSeq (e : K →+* Qbar) (c : ℚ) (δ : ℝ) : HasLogs e (δ • Weil.logs (c : K)) (powSeq τ c δ) := by
  unfold powSeq; split_ifs with h
  · simpa [h] using .one
  · simpa using HasLogs.zpow (e := e) (c := c) (by simpa) (tendsto_rounding (τ := τ) δ)

def numPow (c : ℚ) (δ : ℝ) : Auto L := number W (powSeq τ c δ)

theorem on_numPow (c δ) : On ∅ (numPow W c δ).1.graph := (hasLogs_powSeq (Rat.castHom _) c δ).on_number

theorem bounded_numPow_graph (c δ) : Bdl (numPow W c δ).1.graph := (hasSize_zero.1 (hasLogs_powSeq (Rat.castHom _) c δ).hasSize).1

theorem numPow_mul (h : c ≠ 0) (k : d ≠ 0) (δ) : numPow W (c * d) δ = numPow W c δ * numPow W d δ := by
  rw [numPow, numPow, numPow, ← (hasLogs_powSeq (Rat.castHom _) c δ).number_mul (hasLogs_powSeq _ d δ)]
  exact congrArg (number W) (by ext; simp [powSeq, h, k, mul_zpow])

theorem numPow_add (c δ ε) : numPow W c (δ + ε) = numPow W c δ * numPow W c ε :=
  have h := hasLogs_powSeq (τ := τ) (Rat.castHom _) c
  ((h _).number_congr ((h δ).mul (h ε)) ((rounding_add δ ε).mono fun i e => by unfold powSeq; split <;> simp [zpow_add₀, *])).trans ((h δ).number_mul (h ε))

theorem numPow_zero (c) : numPow W c 0 = 1 := by simpa using numPow_add W c 0 0

theorem numPow_neg (c δ) : numPow W c (-δ) = (numPow W c δ)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← numPow_add, numPow_zero])

theorem eventually_rounding_pos (p : 0 < δ) : ∀ᶠ i in τ.𝒰, 0 < rounding τ δ i :=
  ((tendsto_rounding δ).eventually_const_lt p).mono fun i h => Int.cast_pos.1 ((div_pos_iff_of_pos_right (mod_cast τ.N_pos i)).1 h)

theorem ratio_rounding (p : 0 < δ) : (Width.N τ).Ratio (fun i => (rounding τ δ i).toNat) δ :=
  (tendsto_rounding δ).congr' ((eventually_rounding_pos p).mono fun i h => by simp only [Width.N_val]; rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg h.le])

variable {W} in
theorem val_numPow (z : c ≠ 0) (p : 0 < δ) {Q} (F : RankTwoForms.Planes.Frame W Q) : (numPow W c δ).1 = F.act fun i => (c : Qbar) ^ (rounding τ δ i).toNat • 1 :=
  have h := hasLogs_powSeq (τ := τ) (Rat.castHom _) c δ
  (h.val_eq F).trans (F.act_congr (.scalar h.poles.adm) ((eventually_rounding_pos p).mono fun i h => by simp [powSeq, z, ← zpow_natCast, h.le]))

theorem ht_numPow_eq (z : c ≠ 0) (p : 0 < δ) : ht (numPow W c δ).1.graph = -ddeg (0 ⊓ -(δ • W.size c)) := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  have := F.deg_scalar (.pow c (ratio_rounding p)) (by simpa [W.size_rat_inv, -inv_pow] using AllFields.SizeOn.pow (W := W) (Z := .univ) (c : Qbar)⁻¹ (ratio_rounding p))
    (y := fun i => (c : Qbar)⁻¹ ^ (rounding τ δ i).toNat) (by simp [z]) 0
  rw [← val_numPow z p, zero_sub, Sum.elim_lam_const_lam_const, ← Pi.zero_def] at this
  simp [← this, deg, Degrees.vol_zero]

theorem ht_numPow (c : ℤ) (δ) : ht (numPow W c δ).1.graph = |δ| * log c := by
  obtain rfl | z := eq_or_ne c 0
  · simpa [numPow] using (ht_nonneg (bounded_numPow_graph W 0 δ)).antisymm' ((hasSize_zero.1 (hasLogs_powSeq (Rat.castHom _) 0 δ).hasSize).2.trans (by simp))
  have key {δ} (p : 0 < δ) : ht (numPow W c δ).1.graph = |δ| * log c := by
    have e : 0 ⊓ -(δ • Logs.logs (c : ℚ)) = Finsupp.single none (-(δ * log c)) := by
      ext (_ | 𝔭)
      · simpa [Spot.abs] using mul_nonneg p.le (log_intCast_nonneg c)
      · simpa using! mul_nonpos_of_nonneg_of_nonpos p.le (log_nonpos (by simp) (Weil.abv_int_le (K := ℚ) 𝔭 c))
    rw [ht_numPow_eq W (by simpa) p, W.size_rat, ← map_smul, ← map_neg W.rat.divisor, ← map_zero W.rat.divisor, ← W.rat.divisor_inf, e, W.rat.divisorDegree_divisor_eq_sum_mul_unit,
      Finsupp.sum_single_index rfl]
    simp [AllFields.rat, W.unit_wide, abs_of_pos p]
  obtain l | rfl | l := lt_trichotomy δ 0
  · have le δ : ht (numPow W c (-δ)).1.graph ≤ ht (numPow W c δ).1.graph := by rw [numPow_neg, Auto.graph_inv]; exact ht_comap_le _ (bounded_numPow_graph ..)
    rw [← abs_neg, ← key (neg_pos.2 l)]; exact (le δ).antisymm' (by simpa using le (-δ))
  · simpa [numPow_zero] using (Auto.one_mem (Neutral : Class L)).2
  · exact key l

theorem tiltHt_numPow (c : ℤ) (δ) (l : 0 ≤ Λ) : tiltHt Λ (numPow W c δ).1.graph = min Λ (|δ| * log c) := by
  rw [tiltHt_scalar (on_numPow ..) (bounded_numPow_graph ..) l, ht_numPow]

end Grand
