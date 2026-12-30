import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Main
import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Layer

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings
open Set

variable {I : Index}

theorem Index.K.le_of_mesh {a b x y : I.K} (le : a ≤ b) (M : I.K) (h : ∀ δ > 0,
    (∀ f : I.K → I.K, Internal f → (∀ u, a ≤ u → u + δ ≤ b → f (u + δ) ≤ f u) → f b ≤ f a) → x ≤ y + M * δ) : x ≤ y := by
  refine le_of_forall_pos_le_add fun ε pos => ?_
  obtain ⟨η, pos, small⟩ := exists_pos_mul_lt pos |M|
  suffices ∃ δ ∈ Ioc 0 η, ∃ n : I.N, a + n.val * δ = b by
    obtain ⟨δ, ⟨pos, le⟩, n, rfl⟩ := this
    refine (h δ pos fun f hf k => ?_).trans (by nlinarith [le_abs_self M, abs_nonneg M])
    simpa using n.le_add_mul (c := 0) (fun j => f (a + j.val * δ)) fun j lt => by
      simpa [add_mul, add_assoc] using k (a + j.val * δ) (by nlinarith [j.val_nonneg]) (by nlinarith [N.val_add_one_le lt])
  rcases le.eq_or_lt with rfl | lt
  · exact ⟨η, ⟨pos, le_rfl⟩, 0, by simp⟩
  have n := N.val_pos.2 (ceil_pos (div_pos (sub_pos.2 lt) pos))
  exact ⟨(b - a) / _, ⟨div_pos (sub_pos.2 lt) n, (div_le_comm₀ n pos).2 (le_ceil _)⟩, ((b - a) / η).ceil, by field_simp; ring⟩

namespace Fibre.State.Seesaw
variable {φ : Fibre I} {A : FinAb I} {Y Z N C : φ.State A} {a b c e u δ : I.K}

theorem above_zero : Y.above 0 = Y := by simpa using above_add (Y := Y) (u := 0)

theorem above_eq_bot (h : Y ≤ a • 1) (le : a ≤ b) : Y.above b = ⊥ :=
  le_bot_iff.1 (above_le_iff.2 (by rw [bot_add]; exact h.trans (smul_le_smul le le_rfl)))

theorem pair_above_inf_smul_one (Y Z : φ.State A) (hu : 0 ≤ u) (h : 0 ≤ δ) :
    (Y.above u ⊓ δ • 1).pair Z = (Y.above u).pair Z - (Y.above (u + δ)).pair Z := by
  rw [← pair_cut (Y.above u) Z δ, above_above hu h]; ring

theorem dim_above_inf_smul_one (Y : φ.State A) (hu : 0 ≤ u) (h : 0 ≤ δ) :
    (Y.above u ⊓ δ • 1).dim = (Y.above u).dim - (Y.above (u + δ)).dim := pair_above_inf_smul_one Y 1 hu h

theorem dim_above_sub_mem_Icc (Y : φ.State A) (hu : 0 ≤ u) (h : 0 ≤ δ) :
    (Y.above u).dim - (Y.above (u + δ)).dim ∈ Icc 0 (δ * A.size) :=
  dim_above_inf_smul_one Y hu h ▸ ⟨dim_nonneg _, (dim_mono inf_le_right).trans (by rw [dim_smul h, dim_one])⟩

theorem sqDist_le_mul_dim_sub (h : Y ≤ Z) (k : Z ≤ Y + δ • 1) (pos : 0 ≤ δ) : Z.flag.sqDist₂ Y.flag ≤ δ * (Z.dim - Y.dim) := by
  have := pair_supermodular k h
  rw [shift_pair pos, shift_pair pos, Y.pair_comm Z] at this
  show Z.pair Z + Y.pair Y - 2 * Z.pair Y ≤ _
  linarith

theorem pair_above_sub_mem_Icc (Y : φ.State A) (hu : 0 ≤ u) (h : 0 ≤ δ) : (Y.above u).pair (Y.above u) -
    (Y.above (u + δ)).pair (Y.above (u + δ)) - 2 * δ * (Y.above (u + δ)).dim ∈ Icc 0 (δ * (δ * A.size)) := by
  rw [← above_above hu h]
  generalize Y.above u = Y
  have e (S T : φ.State A) : (S + T).pair (S + T) = S.pair S + T.pair T + 2 * S.pair T := Flag.pair_add_add _ _
  have e := e (Y ⊓ δ • 1) (Y.above δ)
  have le := pair_mono (inf_le_right (a := Y) (b := δ • 1)) (inf_le_right (a := Y) (b := δ • 1))
  rw [below_add_above, pair_below_above h] at e
  rw [smul_pair h, pair_smul h, pair_one, dim_one] at le
  constructor <;> linarith [(Y ⊓ δ • 1).pair_nonneg (Y ⊓ δ • 1)]

theorem energy_le (ha : 0 ≤ a) (le : a ≤ b) (h : ∀ u > 0, (Z.above u).dim ≤ (Y.above u).dim)
    (k : ∀ u ∈ Icc a b, (Z.above u).dim + c ≤ (Y.above u).dim) : Z.pair Z + 2 * c * (b - a) ≤ Y.pair Y := by
  let E (u) := (Y.above u).pair (Y.above u) - (Z.above u).pair (Z.above u)
  have part {a b} (c) (ha : 0 ≤ a) (le : a ≤ b) (k : ∀ u ∈ Ioc a b, (Z.above u).dim + c ≤ (Y.above u).dim) :
      E b + 2 * c * (b - a) ≤ E a := by
    refine Index.K.le_of_mesh le ((b - a) * A.size) fun δ pos tel => ?_
    linarith [tel (fun u => E u + u * (2 * c - δ * A.size)) (by fun_prop) fun u l r => by
      have := k (u + δ) ⟨by linarith, r⟩
      simp only [E]
      nlinarith [(pair_above_sub_mem_Icc Y (ha.trans l) pos.le).1, (pair_above_sub_mem_Icc Z (ha.trans l) pos.le).2]]
  obtain ⟨t, -, top⟩ := (Y ⊔ Z).exists_le_smul_one
  have h₁ := part 0 le_rfl ha fun u m => by simpa using h u m.1
  have h₂ := part c ha le fun u m => k u (Ioc_subset_Icc_self m)
  have h₃ := part 0 (ha.trans le) (le_max_left b t) fun u m => by simpa using h u (by linarith [m.1])
  simp only [E, above_zero, above_eq_bot (le_sup_left.trans top) (le_max_right b t),
    above_eq_bot (le_sup_right.trans top) (le_max_right b t)] at h₁ h₂ h₃
  linarith

theorem pair_add_le {ψ : I.K → I.K} (hN : N.IsSelfPairedStateNoise) (hψ : Internal ψ) (ha : 0 ≤ a) (le : a ≤ u)
    (h : ∀ x ∈ Icc a u, ∃ P, Y.IsLayer x P ∧ ∀ x' ∈ Icc a x, ψ x - ψ x' ≤ (x - x') * N.gap P) :
    Y.pair N + ψ u - ψ a ≤ u * N.dim + (Y.above u).dim := by
  refine Index.K.le_of_mesh le N.dim fun δ pos tel => ?_
  have h₁ := tel (fun x => ψ x - (Y.above (x + δ)).pair N - x * N.dim) (by fun_prop) fun x l r => by
    obtain ⟨P, hP, k⟩ := h (x + δ) ⟨by linarith, r⟩
    have := pair_mono (hP.above_inf_smul_one_le (b := δ)) (le_refl N)
    rw [pair_above_inf_smul_one _ _ (by linarith) pos.le, smul_pair pos.le, hN.pair_eq (Y := P) (b := 1) (by simpa using hP.isSelfPairedNoise.le_one),
      State.one_smul, inf_comm] at this
    have k := k x ⟨l, by linarith⟩
    rw [gap_eq] at k
    linarith
  have h₂ := pair_mono (le_refl (Y.above (u + δ))) hN.le_one
  have h₃ := pair_mono (inf_le_right (a := Y) (b := (a + δ) • 1)) (le_refl N)
  rw [smul_pair (by linarith), one_pair] at h₃
  rw [pair_one] at h₂
  linarith [pair_cut Y N (a + δ), (dim_above_sub_mem_Icc Y (ha.trans le) pos.le).1]

theorem le_of_layers {σ : φ.State A → I.K} {B : I.K} (hσ : Internal σ) (hB : 0 ≤ B)
    (cut : ∀ Y (u : I.K), σ Y ≤ σ (Y ⊓ u • 1) + σ (Y.above u)) (smul : ∀ Y, ∀ t ≥ 0, σ (t • Y) ≤ t * σ Y)
    (lip : ∀ Y Z, (σ Y - σ Z) ^ 2 ≤ B * Y.flag.sqDist₂ Z.flag) (ha : 0 ≤ a) (le : a ≤ b)
    (h : ∀ u > 0, ∃ N, Y.IsLayer u N ∧ σ N ≤ if u ∈ Ioc a b then e else 0) : σ Y ≤ (b - a) * e := by
  have part {a b} (e) (ha : 0 ≤ a) (le : a ≤ b) (h : ∀ u ∈ Ioc a b, ∃ N, Y.IsLayer u N ∧ σ N ≤ e) :
      σ (Y.above a) ≤ σ (Y.above b) + (b - a) * e := by
    refine le_of_forall_pos_le_add fun ε pos => ?_
    obtain ⟨η, hη, small⟩ := exists_pos_mul_lt pos (b - a)
    obtain ⟨M, hM, rfl⟩ : ∃ M ≥ 0, B = M * η := ⟨B / η, by positivity, by field_simp⟩
    refine Index.K.le_of_mesh le (M * A.size) fun δ pos tel => ?_
    have := tel (fun u => M * ((Y.above u).dim - (Y.above (u + δ)).dim) - σ (Y.above u) - u * (e + η)) (by fun_prop) ?_
    · nlinarith [(dim_above_sub_mem_Icc Y ha pos.le).2, (dim_above_sub_mem_Icc Y (ha.trans le) pos.le).1]
    intro u l r
    have hu := ha.trans l
    obtain ⟨N, hN, k⟩ := h (u + δ) ⟨by linarith, r⟩
    have c := cut (Y.above u) δ
    rw [above_above hu pos.le] at c
    rw [← dim_above_inf_smul_one Y hu pos.le, ← dim_above_inf_smul_one Y (by linarith) pos.le]
    have sub := hN.smul_le_above_inf_of_isLayer hu
    have d := sqDist_le_mul_dim_sub sub (inf_le_right.trans (le_sup_right.trans sup_le_add)) pos.le
    have g := sub_nonneg.2 (dim_mono sub)
    have : σ (Y.above u ⊓ δ • 1) - σ (δ • N) ≤ δ * η + M * ((Y.above u ⊓ δ • 1).dim - (δ • N).dim) := by
      refine le_of_sq_le_sq ((lip _ _).trans ((mul_le_mul_of_nonneg_left d hB).trans ?_)) (by positivity)
      generalize (Y.above u ⊓ δ • 1).dim - (δ • N).dim = x at g
      nlinarith [sq_nonneg (δ * η), sq_nonneg (M * x), show 0 ≤ M * η * (δ * x) by positivity]
    nlinarith [smul N δ pos.le, dim_mono (hN.above_inf_smul_one_le (b := δ))]
  obtain ⟨t, -, top⟩ := Y.exists_le_smul_one
  have h₁ := part 0 le_rfl ha fun u m => by simpa [m.2.not_gt] using h u m.1
  have h₂ := part e ha le fun u m => by simpa only [m, ite_true] using h u (ha.trans_lt m.1)
  have h₃ := part 0 (ha.trans le) (le_max_left b t) fun u m => by simpa [m.1.not_ge] using h u (by linarith [m.1])
  rw [above_zero] at h₁
  rw [above_eq_bot top (le_max_right b t)] at h₃
  linarith [show σ ⊥ ≤ 0 by simpa using smul ⊥ 0 le_rfl]

theorem isLayer_sup (h : Y.IsLayer u N) (k : Z.IsLayer u C) : (Y ⊔ Z).IsLayer u (N ⊔ C) := by
  obtain ⟨a, l⟩ := h.above_le
  obtain ⟨b, r⟩ := k.above_le
  exact ⟨h.pos, h.isSelfPairedNoise.sup k.isSelfPairedNoise, State.smul_sup.trans_le (sup_le_sup h.smul_le k.smul_le), max a b, above_le_iff.2 <|
    sup_le (above_le_iff.1 (l.trans (smul_le_smul (le_max_left _ _) le_sup_left)))
      (above_le_iff.1 (r.trans (smul_le_smul (le_max_right _ _) le_sup_right)))⟩

theorem isLayer_bot (h : C ≤ 1) (pos : 0 < u) (le : a ≤ u) : (a • C).IsLayer u ⊥ :=
  ⟨pos, isSelfPairedNoise_bot, by simp, 0, (above_eq_bot (smul_le_smul le_rfl h) le).trans_le bot_le⟩

theorem sqDist_sup_smul_le (hC : C.IsSelfPairedStateNoise) (hN : Y.IsLayer (a + b) N) (le : a • C ≤ Y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Y ⊔ (a + b) • C).flag.sqDist₂ Y.flag ≤ b * (b * C.gap N) := by
  refine (sqDist_le_mul_dim_sub le_sup_left (sup_le (le_sup_left.trans sup_le_add) ?_) hb).trans (mul_le_mul_of_nonneg_left ?_ hb)
  · rw [State.add_smul ha hb]; exact State.add_le_add le (smul_le_smul le_rfl hC.le_one)
  have h₁ : a • C ⊔ (a + b) • (C ⊓ N) ≤ (a + b) • C ⊓ Y := sup_le (le_inf (smul_le_smul (by linarith) le_rfl) le)
    (le_inf (smul_le_smul le_rfl inf_le_left) ((smul_le_smul le_rfl inf_le_right).trans hN.smul_le))
  have h₂ : a • C ⊓ (a + b) • (C ⊓ N) ≤ a • (C ⊓ N) := by
    rw [← (hC.inf hN.isSelfPairedNoise).smul_inf (a := a) (b := a + b) (by linarith)]
    exact le_inf inf_le_right (inf_le_left.trans (smul_le_smul le_rfl hC.le_one))
  have := (dim_sup_add_inf _ _).symm.trans_le (_root_.add_le_add (dim_mono h₁) (dim_mono h₂))
  have e := dim_sup_add_inf ((a + b) • C) Y
  simp only [dim_smul ha, dim_smul (add_nonneg ha hb)] at this e
  rw [gap_eq, sup_comm]
  linarith

end Fibre.State.Seesaw
end FiniteCoverTheory.DivisibilityMarkings
