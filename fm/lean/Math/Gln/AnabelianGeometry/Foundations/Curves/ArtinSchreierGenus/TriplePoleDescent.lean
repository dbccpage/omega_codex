import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.InvariantRiemannRochSpace
noncomputable section
open Classical
namespace PadicSections.G.BaseFieldMembership
open PadicSections.B PadicSections.G.UniformizerUnderAutomorphism PadicSections.G.PulledBackPlace

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L]

theorem mem_base (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    (huniq : ∀ W' : HPlace k L, W'.1.comap (algebraMap F L) = V.1 → W' = W)
    (hunif : ∀ Q : HPlace k L, ∃ s : L, IsUnif Q s)
    {p : ℕ} (hp : p.Prime) {t : F} (ht : IsUnif V t) {t' : L} (ht' : IsUnif W t')
    (hram : W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ p)
    (hdivF : ∀ a : F, a ≠ 0 → ∃ D : HDiv k F, IsDivOf k F a D)
    (hconst : ∀ a : F, (∀ Q : HPlace k F, a ∈ Q.1) → ∃ c : k, algebraMap k F c = a)
    (hext : ∀ Q : HPlace k F, ∃ Q' : HPlace k L, Q'.1.comap (algebraMap F L) = Q.1)
    {n : ℕ} (hn : 3 < n) (hpn : ¬ p ∣ n) {z : L}
    (hz : W.1.valuation z = W.1.valuation t' ^ (-(n : ℤ)))
    (γ : L ≃ₐ[F] L) (hγz : γ z = z + 1) (hfix : ∀ y : L, γ y = y → ∃ a : F, algebraMap F L a = y)
    (hnil : ∀ y : L, ((γ.toLinearMap - 1) ^ p) y = 0)
    (h : L) (hh : InL (Finsupp.single W 3) h) : ∃ a : F, algebraMap F L a = h := by
  by_contra hnot
  set N : L → L := fun y => γ y - y with hN
  have hNin : ∀ y, InL (Finsupp.single W 3) y → InL (Finsupp.single W 3) (N y) := fun y hy =>
    inL_sub (inL_map V W hW huniq hunif γ hy) hy
  have hiter : ∀ i : ℕ, InL (Finsupp.single W 3) (N^[i] h) := by
    intro i
    induction i with
    | zero => exact hh
    | succ i ih => rw [Function.iterate_succ_apply']; exact hNin _ ih
  have hlin : ∀ i : ℕ, ∀ y : L, ((γ.toLinearMap - 1) ^ i) y = N^[i] y := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
      simp [hN]
  have hP : ∃ i : ℕ, ∃ a : F, algebraMap F L a = N^[i] h :=
    ⟨p, 0, by rw [map_zero, ← hlin, hnil]⟩
  set i₀ := Nat.find hP with hi₀
  have hi₀0 : i₀ ≠ 0 := by
    intro h0
    have := Nat.find_spec hP
    rw [← hi₀, h0] at this
    exact hnot this
  have hprev : ¬ ∃ a : F, algebraMap F L a = N^[i₀ - 1] h := Nat.find_min hP (by omega)
  obtain ⟨a, ha⟩ : ∃ a : F, algebraMap F L a = N (N^[i₀ - 1] h) := by
    have := Nat.find_spec hP
    rw [← hi₀] at this
    obtain ⟨a, ha⟩ := this
    refine ⟨a, ?_⟩
    rw [ha, ← Function.iterate_succ_apply' N (i₀ - 1), Nat.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hi₀0)]
  set h' := N^[i₀ - 1] h with hh'
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    apply hprev
    exact hfix h' (sub_eq_zero.1 ha.symm)
  obtain ⟨b, hb⟩ : ∃ b : F, algebraMap F L b = h' - algebraMap F L a * z := by
    apply hfix
    have hγh : γ h' = h' + algebraMap F L a := by rw [ha]; simp [hN]
    rw [map_sub, map_mul, AlgEquiv.commutes, hγh, hγz]; ring
  have hin := hiter (i₀ - 1)
  rw [← hh'] at hin
  have hain : InL (Finsupp.single W 3) (algebraMap F L a) := by rw [ha]; exact hNin _ hin
  rw [inL_single_iff W 3 hunif ht'] at hin hain
  have hsplit : h' = algebraMap F L a * z + algebraMap F L b := by rw [hb]; ring
  rw [hsplit] at hin
  exact PadicSections.G.LinearPoleOrder.no_lin V W hW hp ht ht' hram hdivF hconst hext hn hpn hz ha0 hain.1 hin.2

end PadicSections.G.BaseFieldMembership
