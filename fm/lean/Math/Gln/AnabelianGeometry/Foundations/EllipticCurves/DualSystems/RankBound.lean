import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.InductionStep
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.PrimaryTorsionStatement
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.PicardMap
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
namespace DualSystemBaseCase

theorem zsmul_inv_pow_eq_zero_iff_dvd (p : ℕ) [Fact p.Prime] {G : Type} [AddCommGroup G] (e : ℚ_[p] →+ G) (he : ∀ t, e t = 0 ↔ ‖t‖ ≤ 1)
    (t : ℕ) (z : ℤ) : z • e (((p : ℚ_[p]) ^ t)⁻¹) = 0 ↔ (p ^ t : ℤ) ∣ z := by
  rw [← map_zsmul, he, zsmul_eq_mul, norm_mul, norm_inv, Padic.norm_p_pow, ← Padic.norm_int_le_pow_iff_dvd]
  have hp : (0 : ℝ) < (p : ℝ) ^ (-(t : ℤ)) := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [mul_inv_le_iff₀ hp, one_mul]

theorem exists_pow_dvd_of_pow_add_dvd_mul (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : N ≠ 0) :
    ∃ e : ℕ, ∀ (s : ℕ) (z : ℤ), (p ^ (s + e) : ℤ) ∣ z * N → (p ^ s : ℤ) ∣ z := by
  have hpp : p.Prime := Fact.out
  obtain ⟨e, m, hm, hNm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN p hpp.one_lt.ne'
  refine ⟨e, fun s z hz => ?_⟩
  have hcop : IsCoprime ((p : ℤ) ^ s) (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, show ((p : ℤ) ^ s) = ((p ^ s : ℕ) : ℤ) by push_cast; ring, Int.gcd_natCast_natCast]
    exact Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hm)
  have h1 : (p : ℤ) ^ e * (p : ℤ) ^ s ∣ (p : ℤ) ^ e * (z * m) := by
    have : z * (N : ℤ) = (p : ℤ) ^ e * (z * m) := by rw [hNm]; push_cast; ring
    rw [← pow_add, add_comm]; rw [this] at hz; exact_mod_cast hz
  have h2 := (mul_dvd_mul_iff_left (pow_ne_zero e (by exact_mod_cast hpp.ne_zero : (p : ℤ) ≠ 0))).mp h1
  exact hcop.dvd_of_dvd_mul_right h2


theorem exists_injOn_pic_torsion_zmod {k F : Type} [Field k] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] (T : ArtinSchreierPicard.PicardTorsionBasis p k F) (t : ℕ) :
    ∃ g : Pic k F → (Fin T.w → ZMod (p ^ t)), ∀ x y, p ^ t • x = 0 → p ^ t • y = 0 → g x = g y → x = y := by
  have hv : ∀ x : Pic k F, p ^ t • x = 0 → ∃ v, T.b v = x := fun x hx => T.rng x t hx
  let V : Pic k F → (Fin T.w → ℚ_[p]) := fun x => if h : p ^ t • x = 0 then (hv x h).choose else 0
  have hVb : ∀ x, p ^ t • x = 0 → T.b (V x) = x := fun x hx => by
    simp only [V, dif_pos hx]; exact (hv x hx).choose_spec
  have hint : ∀ x, p ^ t • x = 0 → ∀ i, ‖(p : ℚ_[p]) ^ t * V x i‖ ≤ 1 := by
    intro x hx i
    have h0 : T.b ((p ^ t : ℕ) • V x) = 0 := by rw [map_nsmul, hVb x hx, hx]
    have := (T.ker _).mp h0 i
    simpa [nsmul_eq_mul] using this
  let g : Pic k F → (Fin T.w → ZMod (p ^ t)) := fun x i =>
    if h : p ^ t • x = 0 then PadicInt.toZModPow t ⟨(p : ℚ_[p]) ^ t * V x i, hint x h i⟩ else 0
  refine ⟨g, fun x y hx hy hg => ?_⟩
  have hp0 : (p : ℚ_[p]) ^ t ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hdiff : ∀ i, ‖V x i - V y i‖ ≤ 1 := by
    intro i
    have hgi := congrFun hg i
    simp only [g, dif_pos hx, dif_pos hy] at hgi
    have hker : ((show ℤ_[p] from ⟨_, hint x hx i⟩) - (show ℤ_[p] from ⟨_, hint y hy i⟩)) ∈ RingHom.ker (PadicInt.toZModPow (p := p) t) :=
      RingHom.mem_ker.mpr (by rw [map_sub, hgi, sub_self])
    rw [PadicInt.ker_toZModPow] at hker
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hker
    have hq : (c : ℚ_[p]) * (p : ℚ_[p]) ^ t = (p : ℚ_[p]) ^ t * V x i - (p : ℚ_[p]) ^ t * V y i := by
      have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hc
      simp only [PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at this
      exact this
    have e : V x i - V y i = c := by
      apply mul_left_cancel₀ hp0; rw [mul_sub, ← hq, mul_comm]
    rw [e]; exact c.norm_le_one
  have h0 : T.b (V x - V y) = 0 := (T.ker _).mpr (fun i => by simpa using hdiff i)
  rw [map_sub, hVb x hx, hVb y hy, sub_eq_zero] at h0
  exact h0


theorem exists_bound_dualSystem_size (hTB : ArtinSchreierPicard.PicardTorsionBasisExists) (hEQ : JacobianPrimaryTorsionStatement.PrimaryTorsionContainsPrufer) {κ F : Type} [Field κ] [Field F] [Algebra κ F] [IsAlgClosed κ]
    (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ) (hF : IsFunField κ F) (p : ℕ) [Fact p.Prime] (hp : (p : κ) ≠ 0) {a : κ} (ha : IsLegendreParameter a) :
    ∃ w : ℕ, ∀ (k : ℕ) (u u' : Fin k → PtL a F) (N : ℕ), 0 < N →
      (∀ i j P, pu a (u' i) (pl a (u j) P) = if i = j then N • P else 0) → k ≤ w := by
  obtain ⟨T⟩ := hTB p κ F (Or.inr hFb) hF hp
  obtain ⟨eQ, heQ⟩ := hEQ p κ a hFb hp ha
  refine ⟨T.w, fun k u u' N hN hd => ?_⟩
  by_contra hk; push Not at hk
  have hpp : p.Prime := Fact.out
  obtain ⟨e, he⟩ := exists_pow_dvd_of_pow_add_dvd_mul p N hN.ne'
  set s := e * T.w + 1 with hs
  set t := s + e with ht
  set Q := eQ (((p : ℚ_[p]) ^ t)⁻¹) with hQdef
  have hQ : ∀ z : ℤ, z • Q = 0 ↔ (p ^ t : ℤ) ∣ z := zsmul_inv_pow_eq_zero_iff_dvd p eQ heQ t
  obtain ⟨g, hg⟩ := exists_injOn_pic_torsion_zmod p T t
  have : NeZero (p ^ s) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have : NeZero (p ^ t) := ⟨pow_ne_zero _ hpp.ne_zero⟩
  have hQt : (p ^ t) • Q = 0 := by
    have := (hQ ((p ^ t : ℕ) : ℤ)).mpr (by push_cast; exact dvd_refl _)
    rwa [natCast_zsmul] at this
  let f : (Fin k → ZMod (p ^ s)) → Pic κ F := fun c => ∑ i, (c i).val • pl a (u i) Q
  have hft : ∀ c, p ^ t • f c = 0 := by
    intro c
    simp only [f, Finset.smul_sum]
    apply Finset.sum_eq_zero; intro i _
    rw [smul_comm, ← map_nsmul, hQt, map_zero, smul_zero]
  have hpuf : ∀ c j, pu a (u' j) (f c) = ((c j).val * N) • Q := by
    intro c j
    simp only [f, map_sum, map_nsmul, hd]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, smul_smul]
    · intro i _ hij; rw [if_neg (Ne.symm hij), smul_zero]
    · simp
  have hf : Function.Injective f := by
    intro c c' e1
    funext j
    have h1 := congrArg (pu a (u' j)) e1
    rw [hpuf, hpuf] at h1
    have h2 : ((((c j).val : ℤ) - ((c' j).val : ℤ)) * (N : ℤ)) • Q = 0 := by
      rw [sub_mul, sub_smul, show (((c j).val : ℤ) * N) = (((c j).val * N : ℕ) : ℤ) by push_cast; ring,
        show (((c' j).val : ℤ) * N) = (((c' j).val * N : ℕ) : ℤ) by push_cast; ring, natCast_zsmul, natCast_zsmul, h1, sub_self]
    have h3 := he s _ ((hQ _).mp h2)
    rw [← ZMod.natCast_zmod_val (c j), ← ZMod.natCast_zmod_val (c' j), ← Int.cast_natCast, ← Int.cast_natCast ((c' j).val)]
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr ?_
    rw [dvd_sub_comm]; exact_mod_cast h3
  have hinj : Function.Injective (fun c => g (f c)) := fun c c' e1 => hf (hg _ _ (hft c) (hft c') e1)
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
  rw [← pow_mul, ← pow_mul] at hcard
  have h4 := (Nat.pow_le_pow_iff_right hpp.one_lt).mp hcard
  nlinarith

end DualSystemBaseCase
end PadicSections.G.LocalCurveModels
