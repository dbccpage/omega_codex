import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTorsion.Statements

namespace PadicSections
namespace G

private theorem nsmul_zsmul_comm {G : Type} [AddCommGroup G] (m : ℕ) (a : ℤ) (y : G) :
    m • (a • y) = a • (m • y) := by
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]

theorem exists_torsion_basis_lift_succ {G : Type} [AddCommGroup G] (S : AddSubgroup G) (l c n : ℕ)
    (hl : l.Prime) (hc : 1 ≤ c) (hdiv : ∀ x ∈ S, ∃ y ∈ S, l • y = x) (x : Fin n → G)
    (hx : ∀ i, x i ∈ S ∧ (l ^ c : ℕ) • x i = 0)
    (hind : ∀ a : Fin n → ℤ, ∑ i, a i • x i = 0 → ∀ i, ((l ^ c : ℕ) : ℤ) ∣ a i)
    (hsp : ∀ y ∈ S, (l ^ c : ℕ) • y = 0 → ∃ a : Fin n → ℤ, y = ∑ i, a i • x i) :
    ∃ y : Fin n → G, (∀ i, y i ∈ S ∧ (l ^ (c + 1) : ℕ) • y i = 0 ∧ l • y i = x i) ∧
    (∀ a : Fin n → ℤ, ∑ i, a i • y i = 0 → ∀ i, ((l ^ (c + 1) : ℕ) : ℤ) ∣ a i) ∧
    (∀ z ∈ S, (l ^ (c + 1) : ℕ) • z = 0 → ∃ a : Fin n → ℤ, z = ∑ i, a i • y i) := by
  choose y hyS hyx using fun i => hdiv (x i) (hx i).1
  have hlc : l ^ c = l ^ (c - 1) * l := by rw [← pow_succ]; congr 1; omega
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hp0 : ((l ^ (c - 1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (pow_pos hl.pos _).ne'
  have e1 : ((l ^ c : ℕ) : ℤ) = ((l ^ (c - 1) : ℕ) : ℤ) * l := by rw [hlc]; push_cast; ring
  have hyc : ∀ i, (l ^ c) • y i = (l ^ (c - 1)) • x i := by
    intro i; rw [hlc, ← smul_smul, hyx]
  refine ⟨y, fun i => ⟨hyS i, ?_, hyx i⟩, ?_, ?_⟩
  · rw [pow_succ, ← smul_smul, hyx, (hx i).2]
  · intro a ha i
    have h1 : ∑ i, a i • x i = 0 := by
      have := congrArg (fun w => l • w) ha
      simp only [smul_zero, Finset.smul_sum, nsmul_zsmul_comm, hyx] at this
      exact this
    choose b hb using fun i => hind a h1 i
    have h2 : ∑ i, (b i * ((l ^ (c - 1) : ℕ) : ℤ)) • x i = 0 := by
      have : ∑ i, a i • y i = ∑ i, (b i * ((l ^ (c - 1) : ℕ) : ℤ)) • x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hb i, mul_comm (((l ^ c : ℕ) : ℤ)), ← smul_smul, ← smul_smul, natCast_zsmul,
          natCast_zsmul, hyc]
      rw [← this, ha]
    have h3 := hind _ h2 i
    have h4 : (l : ℤ) ∣ b i := by
      have : ((l ^ (c - 1) : ℕ) : ℤ) * l ∣ ((l ^ (c - 1) : ℕ) : ℤ) * b i := by
        rw [mul_comm _ (b i), ← e1]; exact h3
      exact (mul_dvd_mul_iff_left hp0).1 this
    obtain ⟨e, he⟩ := h4
    rw [hb i, he]
    exact ⟨e, by push_cast; ring⟩
  · intro z hz hz0
    have hlz : l • z ∈ S := S.nsmul_mem hz l
    have hlz0 : (l ^ c : ℕ) • (l • z) = 0 := by rw [smul_smul, ← pow_succ, hz0]
    obtain ⟨b, hb⟩ := hsp _ hlz hlz0
    set w := z - ∑ i, b i • y i with hw
    have hwS : w ∈ S := S.sub_mem hz (S.sum_mem fun i _ => S.zsmul_mem (hyS i) _)
    have hlw : l • w = 0 := by
      rw [hw, smul_sub, hb, Finset.smul_sum]
      simp only [nsmul_zsmul_comm, hyx, sub_self]
    have hw0 : (l ^ c : ℕ) • w = 0 := by
      rw [hlc, ← smul_smul, hlw, smul_zero]
    obtain ⟨a, ha⟩ := hsp w hwS hw0
    have hla : ∑ i, ((l : ℤ) * a i) • x i = 0 := by
      have : ∑ i, ((l : ℤ) * a i) • x i = l • w := by
        rw [ha, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_smul, natCast_zsmul]
      rw [this, hlw]
    have he : ∀ i, ∃ e : ℤ, a i = ((l ^ (c - 1) : ℕ) : ℤ) * e := by
      intro i
      have h := hind _ hla i
      have : ((l ^ (c - 1) : ℕ) : ℤ) * l ∣ a i * (l : ℤ) := by
        rw [← e1, mul_comm]; exact h
      exact (mul_dvd_mul_iff_right hl0).1 this
    choose e he using he
    refine ⟨fun i => b i + e i * ((l ^ c : ℕ) : ℤ), ?_⟩
    have hw' : w = ∑ i, (e i * ((l ^ c : ℕ) : ℤ)) • y i := by
      rw [ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [he i, mul_comm (((l ^ (c - 1) : ℕ) : ℤ)), ← smul_smul, ← smul_smul, natCast_zsmul,
        natCast_zsmul, hyc]
    calc z = w + ∑ i, b i • y i := by rw [hw]; abel
      _ = ∑ i, (b i + e i * ((l ^ c : ℕ) : ℤ)) • y i := by
        rw [hw', ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_smul, add_comm]

theorem torsionBasisLifts_holds : TorsionBasisLifts := by
  intro G _ S l c n hl hc hdiv x hx hind hsp v
  induction v with
  | zero =>
    exact ⟨x, fun i => ⟨(hx i).1, by simpa using (hx i).2, by simp⟩, by simpa using hind,
      by simpa using hsp⟩
  | succ v ih =>
    obtain ⟨y, hy, hyind, hysp⟩ := ih
    obtain ⟨y', hy', hy'ind, hy'sp⟩ := exists_torsion_basis_lift_succ S l (c + v) n hl (by omega) hdiv y
      (fun i => ⟨(hy i).1, (hy i).2.1⟩) hyind hysp
    have e : c + (v + 1) = c + v + 1 := by omega
    refine ⟨y', fun i => ⟨(hy' i).1, ?_, ?_⟩, ?_, ?_⟩
    · rw [e]; exact (hy' i).2.1
    · rw [pow_succ, ← smul_smul, (hy' i).2.2, (hy i).2.2]
    · rw [e]; exact hy'ind
    · rw [e]; exact hy'sp

end G
end PadicSections
