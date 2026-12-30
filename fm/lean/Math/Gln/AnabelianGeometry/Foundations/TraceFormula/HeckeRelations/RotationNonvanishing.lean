import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.RotationDoubleCosets
import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.BiInvariance
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.LatticeSum
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Lo B2 Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k p : ℕ} [Fact p.Prime] {V : P ka K} {t : Kˣ}

variable (p) in
def IsOneModPOnSupport {H : Type} (A : H → Prop) (z : H → ℤ) : Prop := ∀ y, (z y ≠ 0 → A y) ∧ (z y : ZMod p) = if A y then 1 else 0

theorem exists_int_weight_isOneModPOnSupport (ht : B.IsUnif V (t : K)) (hp : (Nat.card ka : ZMod p) = 0) (hd : V.deg ≠ 0) (n : ℕ) :
    ∃ w : GL (Fin k) K → ℤ, IsOneModPOnSupport p (Len V.1 t · n) w ∧ ∀ c, (fp V n c : Om) = w c := by
  have e : ∀ c : GL (Fin k) K, (∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = c.val ∧ ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t ^ (n : ℤ)) ↔
      Len V.1 t c n := fun c => ⟨fun ⟨M, a, b⟩ => ⟨fun x y => a ▸ (M x y).2, by simpa using b t ht⟩,
    fun h => ⟨fun a b => ⟨_, h.1 a b⟩, rfl, fun s hs => by rw [h.2, unif_eq ht hs, zpow_natCast]⟩⟩
  refine ⟨fun c => if h : Len V.1 t c n then ∏ i ∈ Finset.Ico 1 (k - (((e c).2 h).choose.map (IsLocalRing.residue V.1)).rank), (1 - (Nat.card ka : ℤ) ^ (V.deg * i)) else 0,
    fun c => ⟨fun a => by_contra fun b => a (dif_neg b), ?_⟩, fun c => ?_⟩
  · dsimp only
    split_ifs
    · rw [Int.cast_prod]
      refine Finset.prod_eq_one fun i hi => ?_
      have : i ≠ 0 := by have := Finset.mem_Ico.1 hi; omega
      simp [hp, hd, this]
    · simp
  · by_cases h : Len V.1 t c n
    · simp only [fp, dif_pos h, dif_pos ((e c).2 h)]; simp
    · simp only [fp, dif_neg h, dif_neg (mt (e c).1 h)]; simp

theorem exists_isOneModPOnSupport_convolution {H : Type} [Group H] {J : Subgroup H} {D A A' : H → Prop} {w z : H → ℤ} (hf : {c : H ⧸ J | D c.out}.Finite) (hw : IsOneModPOnSupport p D w) (hz : IsOneModPOnSupport p A z)
    (h1 : ∀ y c, D c → A (y * c) → A' y) (h2 : ∀ y, ∑ᶠ c : H ⧸ J, (if D c.out then (1 : ZMod p) else 0) * (if A (y * c.out) then 1 else 0) = if A' y then 1 else 0) :
    ∃ z', IsOneModPOnSupport p A' z' ∧ ∀ y, (z' y : Om) = ∑ᶠ c : H ⧸ J, (w c.out : Om) * z (y * c.out) ∧ ∀ c, (w c : Om) ≠ 0 → z (y * c) ≠ 0 → z' y ≠ 0 := by
  have e : ∀ (S : Type) [Field S] y, ((∑ c ∈ hf.toFinset, w c.out * z (y * c.out) : ℤ) : S) = ∑ᶠ c : H ⧸ J, (w c.out : S) * z (y * c.out) := fun S _ y => by
    rw [finsum_eq_sum_of_support_subset (s := hf.toFinset)]
    · simp
    · exact fun c a => hf.mem_toFinset.2 ((hw _).1 fun b => a (by simp [b]))
  have : IsOneModPOnSupport p A' fun y => ∑ c ∈ hf.toFinset, w c.out * z (y * c.out) := fun y => ⟨fun a => by
    obtain ⟨c, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    exact h1 _ _ ((hw _).1 (left_ne_zero_of_mul b)) ((hz _).1 (right_ne_zero_of_mul b)), by simp only [e, (hw _).2, (hz _).2, h2]⟩
  refine ⟨_, this, fun y => ⟨e _ y, fun c a b d => ?_⟩⟩
  have := (this y).2
  rw [if_pos (h1 _ _ ((hw _).1 fun b => a (by simp [b])) ((hz _).1 b))] at this
  simp only [d] at this
  simp at this

theorem exists_convolution_isOneModPOnSupport [Finite ka] (hF : B.IsFunField ka K) (ht : B.IsUnif V (t : K)) (hp : (Nat.card ka : ZMod p) = 0) (hk : 1 ≤ k) (j : ℤ) {I J} {z : GL (Fin k) K → ℤ}
    (hz : IsOneModPOnSupport p (IsColengthRatio V.1 t I J) z) : ∃ I' J' z', IsOneModPOnSupport p (IsColengthRatio V.1 t I' J') z' ∧ ∀ y,
      (z' y : Om) = ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, (fj V j c.out : Om) * z (y * c.out) ∧ ∀ c, (fj V j c : Om) ≠ 0 → z (y * c) ≠ 0 → z' y ≠ 0 := by
  obtain ⟨ψ, F⟩ := exists_local_addChar_frame₂ hF V t ht
  have hd : V.deg ≠ 0 := (Nat.lt_of_succ_le ((FunctionFieldLFunctionRoots.base_holds _ _ hF).2.2.2.2.2.2.1 V).1).ne'
  have hq : (Nat.card (κ V.1) : ZMod p) = 0 := by rw [show Nat.card (κ V.1) = _ from ResidueFieldCardPowDegree.card_res hF V]; simp [hp, hd]
  have u : ∀ I J n (y c : GL (Fin k) K), Len V.1 t c n → IsColengthRatio V.1 t I J (y * c) → IsColengthRatio V.1 t (I + n) J y := fun I J n y c a ⟨d, b, e⟩ =>
    ⟨c * d, add_comm n I ▸ length_mul_add a b, by rwa [← mul_assoc]⟩
  unfold fj
  split_ifs with h
  · lift j to ℕ using h
    obtain ⟨w, a, b⟩ := exists_int_weight_isOneModPOnSupport (Om := Om) (k := k) ht hp hd j
    simp only [b]
    exact ⟨_, _, exists_isOneModPOnSupport_convolution (finite_cosets_length F j) a hz (u I J j) (finsum_isColengthRatio_add_left F hq hk I J j)⟩
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -j by omega)
    obtain ⟨w, a, b⟩ := exists_int_weight_isOneModPOnSupport (Om := Om) (k := k) ht hp hd n
    simp only [hn, b]
    refine ⟨_, _, exists_isOneModPOnSupport_convolution (w := fun c => w c⁻¹) ?_ (fun c => a c⁻¹) hz (fun y c d e => ?_) (finsum_isColengthRatio_add_right F hq hk I J n)⟩
    · refine (finite_coset_support_reindex (w := (ColengthIndicator V t n : _ → Om)) InverseTransposeHom inverseTransposeHom_inverseTransposeHom inverseTransposeHom_mem_Kg_iff ((finite_cosets_length F n).subset fun c h => by_contra fun a => h (if_neg a))
        fun g h hh => (colengthIndicator_biinvariant g h hh).2).subset fun c h => (if_pos ?_).trans_ne one_ne_zero
      rw [← len_inverseTransposeHom_inv_iff, inverseTransposeHom_inverseTransposeHom]; exact h
    · rw [← isColengthRatio_inverseTranspose_iff F] at e ⊢
      exact u _ _ _ _ (InverseTransposeHom c) (by rwa [← len_inverseTransposeHom_inv_iff, inverseTransposeHom_inverseTransposeHom]) (by rwa [← map_mul])

theorem kr_cons_ne_zero [Finite ka] [CharZero Om] (hF : B.IsFunField ka K) (hk : 1 ≤ k) {N} {Φ : Fam ka K k → Om} (b : IsBiinvariant₂ N Φ) (hV : N V = 0)
    (h0 : ∀ u, IsAdelicFamily u → Φ u ≠ 0 → u V ∈ Kx k V) (l j) {u c} (hu : IsAdelicFamily u) (h1 : (fj V j c : Om) ≠ 0) (h2 : kr l Φ ((Pi.mulSingle V c)⁻¹ * u) ≠ 0) :
    kr ((V, j) :: l) Φ u ≠ 0 := by
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ hF V
  lift t to Kˣ using (show t ≠ 0 by simpa using (valuation_unif_pos₃ ht).ne').isUnit
  obtain ⟨p, pp, hp⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := ka)).ne'
  have := Fact.mk pp
  rw [← ZMod.natCast_eq_zero_iff] at hp
  have e1 : ∀ (c : GL (Fin k) K) (u : Fam ka K k), update ((Pi.mulSingle V c : Fam ka K k)⁻¹ * u) V 1 = update u V 1 ∧
      (((Pi.mulSingle V c : Fam ka K k)⁻¹ * u) V)⁻¹ = (u V)⁻¹ * c := fun c u => ⟨funext fun W => by
    by_cases e : W = V
    · subst e; simp
    · simp [e], by simp⟩
  have key : ∀ l, ∃ (I J : ℕ) (z : _) (R : Fam ka K k → Om), IsOneModPOnSupport p (IsColengthRatio V.1 t I J) z ∧ ∀ u, IsAdelicFamily u → kr l Φ u = z (u V)⁻¹ * R (update u V 1) := fun l => by
    induction l with
    | nil =>
      have e : ∀ y : GL (Fin k) K, IsColengthRatio V.1 t 0 0 y ↔ y ∈ Kx k V := fun y => ⟨fun ⟨c, a, b⟩ => (mul_mem_cancel_right (length_zero_iff_mem_integralGeneralLinearSubgroup.1 a)).1 (length_zero_iff_mem_integralGeneralLinearSubgroup.1 b),
        fun a => ⟨1, length_zero_iff_mem_integralGeneralLinearSubgroup.2 (one_mem _), length_zero_iff_mem_integralGeneralLinearSubgroup.2 (by rwa [mul_one])⟩⟩
      refine ⟨0, 0, fun y => if y ∈ Kx k V then 1 else 0, Φ, fun y => by simp [e], fun u hu => ?_⟩
      simp only [inv_mem_iff, kr]
      split_ifs with a
      · rw [← (b u _ hu (kn_inv (kn_mulSingle hV a))).1, Int.cast_one, one_mul, ← (e1 (u V) u).1, update_eq_self_iff.2 (by simp)]
      · rw [Int.cast_zero, zero_mul]; exact by_contra fun d => a (h0 u hu d)
    | cons a l ih =>
      obtain ⟨W, i⟩ := a
      obtain ⟨I, J, z, R, hz, H⟩ := ih
      by_cases e : V = W
      · subst e
        obtain ⟨I, J, z', hz', H'⟩ := exists_convolution_isOneModPOnSupport (Om := Om) hF ht hp hk i hz
        refine ⟨I, J, z', R, hz', fun u hu => ?_⟩
        simp only [kr_cons_eq_finsum, H _ (isAdelicFamily_mulSingle_inv_mul hu _ _), e1, (H' _).1, finsum_mul, mul_assoc]
      · refine ⟨I, J, z, kr [(W, i)] R, hz, fun u hu => ?_⟩
        rw [kr_cons_eq_finsum, kr_cons_eq_finsum, mul_finsum]
        refine finsum_congr fun c => ?_
        rw [H _ (isAdelicFamily_mulSingle_inv_mul hu _ _), mul_left_comm, kr]
        congr 3
        · simp [e]
        · funext U
          by_cases d : U = V
          · subst d; simp [e]
          · simp [d]
  obtain ⟨I, J, z, R, hz, H⟩ := key l
  obtain ⟨I, J, z', hz', H'⟩ := exists_convolution_isOneModPOnSupport (Om := Om) hF ht hp hk j hz
  simp only [kr_cons_eq_finsum, H _ (isAdelicFamily_mulSingle_inv_mul hu _ _), e1, ← mul_assoc, ← finsum_mul, ← (H' _).1] at h2 ⊢
  exact mul_ne_zero (Int.cast_ne_zero.2 ((H' _).2 c h1 (Int.cast_ne_zero.1 (left_ne_zero_of_mul h2)))) (right_ne_zero_of_mul h2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
