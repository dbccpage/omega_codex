import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreier.DivisorClassRelation
noncomputable section
open Classical Polynomial
namespace PadicSections.G.ArtinSchreierPicard.AutomorphismOnValues
open PadicSections.B PadicSections.H PadicSections.G.ArtinSchreierPicard PadicSections.G.ArtinSchreierPicard.FiniteUniformizer PadicSections.G.ArtinSchreierPicard.ArtinSchreierPoleOrder PadicSections.G.ArtinSchreierPicard.DivisorClassRelation

variable {k F : Type} [Field k] [Field F] [Algebra k F]

abbrev cl (V Q : HPlace k F) : Pic k F := QuotientAddGroup.mk (Finsupp.single V 1 - Finsupp.single Q 1)

theorem one_step {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a)
    (P P' Q : HPlace k F) (hP : Val P Y b ∧ Val P w a)
    (hP' : Val P' Y ((-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l) ∧ Val P' w ((a ^ l) ^ l))
    (hQ : Y ∉ Q.1) : cl P' Q = -((l : ℤ) • cl P Q) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_add,
    QuotientAddGroup.eq_zero_iff]
  have h := key hA a b hab P P' Q hP hP' hQ
  have e : (l : ℤ) • (Finsupp.single P 1 - Finsupp.single Q 1) + (Finsupp.single P' 1 - Finsupp.single Q 1) =
      Finsupp.single P (l : ℤ) + Finsupp.single P' 1 - Finsupp.single Q ((l : ℤ) + 1) := by
    rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_add Q (l : ℤ) 1]
    abel
  rwa [e]

theorem eps_sq {l : ℕ} : ((-1 : k) ^ ((l + 1) / 2)) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem eps_pow {l : ℕ} (ho : l % 2 = 1) : ((-1 : k) ^ ((l + 1) / 2)) ^ l = (-1 : k) ^ ((l + 1) / 2) := by
  have hs := eps_sq (k := k) (l := l)
  generalize (-1 : k) ^ ((l + 1) / 2) = ε at hs ⊢
  obtain ⟨m, hm⟩ : ∃ m, l = 2 * m + 1 := ⟨l / 2, by omega⟩
  rw [hm, pow_succ, pow_mul, hs, one_pow, one_mul]

theorem rel_next {l : ℕ} [Fact l.Prime] [CharP k l] (a b : k) (hab : b ^ 2 = a ^ l - a) :
    ((-1 : k) ^ ((l + 1) / 2) * (b ^ l) ^ l) ^ 2 = ((a ^ l) ^ l) ^ l - (a ^ l) ^ l := by
  have e0 : (b ^ l) ^ 2 = (a ^ l) ^ l - a ^ l := by
    rw [show (b ^ l) ^ 2 = (b ^ 2) ^ l by ring, hab, sub_pow_char]
  rw [mul_pow, eps_sq, one_mul, show ((b ^ l) ^ l) ^ 2 = ((b ^ l) ^ 2) ^ l by ring, e0, sub_pow_char]

theorem two_step {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (a b : k) (hab : b ^ 2 = a ^ l - a)
    (P P2 Q : HPlace k F) (hP : Val P Y b ∧ Val P w a)
    (hP2 : Val P2 Y (b ^ (l ^ 4)) ∧ Val P2 w (a ^ (l ^ 4))) (hQ : Y ∉ Q.1) :
    cl P2 Q = ((l : ℤ) ^ 2) • cl P Q := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  have ho := odd_l hA
  set ε : k := (-1 : k) ^ ((l + 1) / 2)
  have h1 := rel_next a b hab
  obtain ⟨P1, hP1, -⟩ := ArtinSchreierPoints.Pt_of l k F Y w hA _ _ h1.symm
  have s1 := one_step hA a b hab P P1 Q hP hP1 hQ
  have e1 : ε * ((ε * (b ^ l) ^ l) ^ l) ^ l = b ^ (l ^ 4) := by
    rw [mul_pow, mul_pow, eps_pow ho, eps_pow ho, ← mul_assoc, ← sq, eps_sq, one_mul]
    simp only [← pow_mul]; ring_nf
  have e2 : (((a ^ l) ^ l) ^ l) ^ l = a ^ (l ^ 4) := by simp only [← pow_mul]; ring_nf
  have s2 := one_step hA ((a ^ l) ^ l) (ε * (b ^ l) ^ l) h1 P1 P2 Q hP1 (by rw [e1, e2]; exact hP2) hQ
  rw [s2, s1, smul_neg, neg_neg, smul_smul, sq]

theorem iter {l : ℕ} {Y w : F} (hA : IsArtinSchreierCurve (k := k) l Y w) (Q : HPlace k F) (hQ : Y ∉ Q.1) (f : ℕ) :
    ∀ (a b : k), b ^ 2 = a ^ l - a → ∀ P Pf : HPlace k F, (Val P Y b ∧ Val P w a) →
      (Val Pf Y (b ^ (l ^ (4 * f))) ∧ Val Pf w (a ^ (l ^ (4 * f)))) →
      cl Pf Q = ((l : ℤ) ^ (2 * f)) • cl P Q := by
  have : Fact l.Prime := ⟨hA.1⟩
  have := hA.2.2.1
  induction f with
  | zero =>
    intro a b hab P Pf hP hPf
    simp only [mul_zero, pow_zero, pow_one] at hPf
    rw [(sp hA P b a hP.1 hP.2).2 Pf hPf.1 hPf.2, pow_zero, one_smul]
  | succ f ih =>
    intro a b hab P Pf hP hPf
    have hm : (b ^ (l ^ (4 * f))) ^ 2 = (a ^ (l ^ (4 * f))) ^ l - a ^ (l ^ (4 * f)) := by
      rw [← pow_mul, mul_comm, pow_mul, hab, sub_pow_char_pow, ← pow_mul, ← pow_mul, mul_comm (l ^ (4 * f)) l]
    obtain ⟨Pm, hPm, -⟩ := ArtinSchreierPoints.Pt_of l k F Y w hA _ _ hm.symm
    have hs := ih a b hab P Pm hP hPm
    have e : ∀ x : k, x ^ (l ^ (4 * (f + 1))) = (x ^ (l ^ (4 * f))) ^ (l ^ 4) := fun x => by
      rw [← pow_mul, ← pow_add, mul_add, mul_one]
    have ht := two_step hA _ _ hm Pm Pf Q hPm (by rw [← e, ← e]; exact hPf) hQ
    rw [ht, hs, smul_smul, ← pow_add, show 2 * (f + 1) = 2 + 2 * f by ring]

theorem push_val (s : ConstantPreservingAut₃ k F) (g : k ≃+* k) (hs : OnK s g) (V : HPlace k F) (x : F) (c : k)
    (hx : s.σ x = x) (h : Val V x c) : Val (HPlace.push s V) x (g c) := by
  show (HPlace.push s V).1.valuation (x - algebraMap k F (g c)) < 1
  have e : s.σ.symm (x - algebraMap k F (g c)) = x - algebraMap k F c := by
    rw [RingEquiv.symm_apply_eq, map_sub, hx, ← hs c]
  have := (HPlace.push_lt_iff s V (x - algebraMap k F (g c)) 1).2
  rw [map_one, map_one, e] at this
  have h3 := this h
  rwa [map_one] at h3
end PadicSections.G.ArtinSchreierPicard.AutomorphismOnValues
