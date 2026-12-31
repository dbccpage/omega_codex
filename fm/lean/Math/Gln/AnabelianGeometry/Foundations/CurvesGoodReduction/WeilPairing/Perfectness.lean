import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.WeilPairing.PrimeLevelPerfectness

namespace PadicSections
namespace V

open B

theorem CPPerf_pow {k F : Type} [Field k] [Field F] [Algebra k F] {d : ℕ}
    {e : PicardZero k F → PicardZero k F → k} (hP : WeilPairingProperties₂ d e) (x w : PicardZero k F) (hx : d • x = 0)
    (hw : d • w = 0) : ∀ m : ℕ, e ((m + 1) • x) w = e x w ^ (m + 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : d • ((m + 1) • x) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hx, smul_zero]
    rw [succ_nsmul, hP.2.1 _ _ _ ha hx hw, ih, ← pow_succ]

theorem CPPerf_main : WeilPairingPerfectOfPrimeLevels := by
  intro _hBase hPP hDiv _hMove hPairStatement hLev k F _ _ _ _ hFF N hN hNk e he x hx hx0
  have hdN : addOrderOf x ∣ N := addOrderOf_dvd_of_nsmul_eq_zero hx
  obtain ⟨dN, hdN'⟩ := hdN
  have hd0 : addOrderOf x ≠ 0 := by
    intro h; rw [h, zero_mul] at hdN'; omega
  have hd1 : addOrderOf x ≠ 1 := fun h => hx0 (AddMonoid.addOrderOf_eq_one_iff.1 h)
  have hl : (addOrderOf x).minFac.Prime := Nat.minFac_prime hd1
  obtain ⟨dl, hdl⟩ := Nat.minFac_dvd (addOrderOf x)
  have cast_ne : ∀ a b : ℕ, a * b = N → (a : k) ≠ 0 := fun a b h ha =>
    hNk (by rw [← h, Nat.cast_mul, ha, zero_mul])
  have hdN0 : dN ≠ 0 := by rintro rfl; rw [mul_zero] at hdN'; omega
  have hdl0 : dl ≠ 0 := by rintro rfl; rw [mul_zero] at hdl; exact hd0 hdl
  have hlk : ((addOrderOf x).minFac : k) ≠ 0 :=
    cast_ne _ (dl * dN) (by rw [← mul_assoc, ← hdl, hdN'])
  have hdk : ((addOrderOf x : ℕ) : k) ≠ 0 := cast_ne _ dN hdN'.symm
  have hdlk : (dl : k) ≠ 0 :=
    cast_ne dl ((addOrderOf x).minFac * dN) (by rw [← mul_assoc, mul_comm dl, ← hdl, hdN'])
  have hdNk : (dN : k) ≠ 0 := cast_ne dN (addOrderOf x) (by rw [mul_comm, hdN'])
  obtain ⟨e', he', hP'⟩ := hPairStatement k F hFF (addOrderOf x) (by omega) hdk
  obtain ⟨el, hel, -⟩ := hPairStatement k F hFF _ hl.one_lt.le hlk
  have hz : (addOrderOf x).minFac • (dl • x) = 0 := by
    rw [smul_smul, ← hdl, addOrderOf_nsmul_eq_zero]
  have hlt : dl < addOrderOf x := by
    have := hl.two_le
    conv_rhs => rw [hdl]
    nlinarith [Nat.pos_of_ne_zero hdl0]
  have hz0 : dl • x ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hdl0 hlt
  have hDl : ∀ (F' : Type) [Field F'] [Algebra k F'], IsFunField k F' →
      ∀ z : PicardZero k F', ∃ w : PicardZero k F', (addOrderOf x).minFac • w = z :=
    fun F' _ _ hF' z => hDiv k F' hF' _ hl.one_lt.le hlk z
  obtain ⟨u, hu, heu⟩ := hPP k _ hl hlk hDl F hFF el hel (dl • x) hz hz0
  obtain ⟨w, hw⟩ := hDiv k F hFF dl (by omega) hdlk u
  have hdw : ((addOrderOf x).minFac * dl) • w = 0 := by rw [← smul_smul, hw, hu]
  have he'2 : IsWeilPairingOfLevel ((addOrderOf x).minFac * dl) e' := by rw [← hdl]; exact he'
  have hL1 := hLev k F hFF _ dl hl.one_lt.le (by omega) (by rw [← hdl]; exact hdk) el e' hel he'2
    (dl • x) w hz hdw
  rw [hw] at hL1
  have hxw : e' x w ≠ 1 := by
    intro h1
    apply heu
    rw [← hL1]
    obtain ⟨m, hm⟩ : ∃ m, dl = m + 1 := ⟨dl - 1, by omega⟩
    have hdw' : addOrderOf x • w = 0 := by rw [hdl]; exact hdw
    rw [hm, CPPerf_pow hP' x w (addOrderOf_nsmul_eq_zero x) hdw' m, h1, one_pow]
  obtain ⟨y, hy⟩ := hDiv k F hFF dN (by omega) hdNk w
  have hNy : (addOrderOf x * dN) • y = 0 := by
    rw [← smul_smul, hy, hdl]; exact hdw
  refine ⟨y, by rw [hdN']; exact hNy, ?_⟩
  have he2 : IsWeilPairingOfLevel (addOrderOf x * dN) e := by rw [← hdN']; exact he
  have hL2 := hLev k F hFF _ dN (by omega) (by omega) (by rw [← hdN']; exact hNk) e' e he' he2
    x y (addOrderOf_nsmul_eq_zero x) hNy
  rw [hL2, hy]
  exact hxw

end V
end PadicSections
