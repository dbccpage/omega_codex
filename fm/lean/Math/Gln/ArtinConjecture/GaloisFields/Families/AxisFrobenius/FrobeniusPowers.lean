import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.FrobeniusPowerStatements
import Gln.ArtinConjecture.GaloisFields.Families.AxisFrobenius.CosetRepresentatives
import Gln.ArtinConjecture.GaloisFields.Families.AxisValues.PairValuation
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.FrobeniusPowerAction
open ArtinGalois.Fam ArtinGalois.Fam.FrobeniusPowerValuation
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob qN)
open ArtinGalois.Data (LieOverSamePlace Over)

theorem eventually_frobenius_pow_mem_gal_iff_resDeg_dvd (k : Fld) (hk : FiniteDimensional ℚ k) : RegularReciprocity.AEv fun P => ∀ s : AbsGaloisRat,
    Ine (s • P) ≤ Gal k ∧ ∀ f, IsFrob ⊥ (s • P) f → IsFrob k (s • P) (f ^ RegularReciprocity.resDeg k (s • P)) ∧
      ∀ N : ℕ, f ^ N ∈ Gal k ↔ RegularReciprocity.resDeg k (s • P) ∣ N := by
  have h := RegularReciprocity.fFrob k hk
  exact (h.2.2 _ h.2.1).2

theorem moves_self {k : Fld} {s : AbsGaloisRat} (hs : s ∈ Gal k) : RegularReciprocity.Moves s k k := fun g => by
  constructor
  · intro h; exact mul_mem (mul_mem (inv_mem hs) h) hs
  · intro h
    have := mul_mem (mul_mem hs h) (inv_mem hs)
    simpa [mul_assoc] using this

theorem nat_mem_of_same {k : Fld} {Q Q' : Ideal Zb} (h : LieOverSamePlace k Q Q') {n : ℕ} (hn : (n : Zb) ∈ Q') :
    (n : Zb) ∈ Q := by
  have h1 : (n : 𝓞 k) ∈ Q'.under (𝓞 k) := by rw [Ideal.under_def, Ideal.mem_comap, map_natCast]; exact hn
  rw [← show Q.under (𝓞 k) = Q'.under (𝓞 k) from h, Ideal.under_def, Ideal.mem_comap, map_natCast] at h1
  exact h1

section key
variable {B : Base} {D : Datum B} (A : F0 D)

theorem nsame {Q : Ideal Zb} (hpQ : (B.p : Zb) ∉ Q) :
    ¬ LieOverSamePlace A.Gv Q A.Pv ∧ ¬ LieOverSamePlace A.Gv Q (A.c0 • A.Pv) := by
  have h1 : Over B.p A.Pv := ArtinGaloisProofs.F8E_8b.over_residuePrime_of_lies A.hPv
  have h2 : Over B.p (A.c0 • A.Pv) := ArtinGaloisProofs.F8E_8b.over_smul h1 _
  exact ⟨fun h => hpQ (nat_mem_of_same h h1.2), fun h => hpQ (nat_mem_of_same h h2.2)⟩

theorem a_one : A.a 1 = 0 := by
  have := A.isW.hom 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at this
  simpa using this

theorem a_pow {x : AbsGaloisRat} (hx : x ∈ Gal (D.kF ⊔ A.M)) (n : ℕ) : A.a (x ^ n) = n • A.a x := by
  induction n with
  | zero => simp [a_one]
  | succ n ih => rw [pow_succ, A.isW.hom _ (pow_mem hx n) _ hx, ih, succ_nsmul]

theorem key {Q : Ideal Zb} (hQ : Q.IsMaximal) (hpQ : (B.p : Zb) ∉ Q)
    (hK : Ine Q ≤ Gal D.K ∧ ∀ f, IsFrob ⊥ Q f → IsFrob D.K Q (f ^ RegularReciprocity.resDeg D.K Q) ∧
      ∀ N : ℕ, f ^ N ∈ Gal D.K ↔ RegularReciprocity.resDeg D.K Q ∣ N)
    (hkF : Ine Q ≤ Gal D.kF ∧ ∀ f, IsFrob ⊥ Q f → IsFrob D.kF Q (f ^ RegularReciprocity.resDeg D.kF Q) ∧
      ∀ N : ℕ, f ^ N ∈ Gal D.kF ↔ RegularReciprocity.resDeg D.kF Q ∣ N)
    (hL : Ine Q ≤ Gal (D.kF ⊔ A.M) ∧ ∀ f, IsFrob ⊥ Q f → IsFrob (D.kF ⊔ A.M) Q (f ^ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q) ∧
      ∀ N : ℕ, f ^ N ∈ Gal (D.kF ⊔ A.M) ↔ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q ∣ N)
    (fdK : FiniteDimensional ℚ D.K) (fdkF : FiniteDimensional ℚ D.kF)
    {g : AbsGaloisRat} (hg : IsFrob D.K Q g) (hω : A.ω g = -1) (hg2 : (g ^ 2)⁻¹ ∈ Gal (D.kF ⊔ A.M))
    (hgL : g ∉ Gal (D.kF ⊔ A.M)) :
    Odd (RegularReciprocity.resDeg D.K Q / RegularReciprocity.resDeg D.kF Q) ∧ ∃ φ, IsFrob (D.kF ⊔ A.M) Q φ ∧
      A.a ((g ^ 2)⁻¹) = -((RegularReciprocity.resDeg D.K Q / RegularReciprocity.resDeg D.kF Q) • A.a φ) := by
  have fdb : FiniteDimensional ℚ (⊥ : Fld) := inferInstance
  obtain ⟨φ0, hφ0⟩ : ∃ f, IsFrob ⊥ Q f := ((RegularReciprocity.fFrob ⊥ fdb).1 Q hQ).2.2.2.1
  have eK : qN D.K Q = qN ⊥ Q ^ RegularReciprocity.resDeg D.K Q := ((RegularReciprocity.fFrob D.K fdK).1 Q hQ).2.1
  have rk0 : 0 < RegularReciprocity.resDeg D.kF Q := ((RegularReciprocity.fFrob D.kF fdkF).1 Q hQ).2.2.1
  have dvdK : RegularReciprocity.resDeg D.kF Q ∣ RegularReciprocity.resDeg D.K Q :=
    (((RegularReciprocity.fFrob D.kF fdkF).1 Q hQ).2.2.2.2.1 D.K fdK (sup_le D.hEK D.hFK)).1
  obtain ⟨d, hd⟩ := dvdK
  have hdiv : RegularReciprocity.resDeg D.K Q / RegularReciprocity.resDeg D.kF Q = d := by rw [hd, Nat.mul_div_cancel_left _ rk0]
  rw [hdiv]
  have a0 : Act Q φ0 (qN ⊥ Q) := hφ0.2
  have aG : Act Q g (qN ⊥ Q ^ RegularReciprocity.resDeg D.K Q) := eK ▸ hg.2
  have aP : Act Q (φ0 ^ RegularReciprocity.resDeg D.K Q) (qN ⊥ Q ^ RegularReciprocity.resDeg D.K Q) := act_pow a0 _
  have hι : (φ0 ^ RegularReciprocity.resDeg D.K Q)⁻¹ * g ∈ Ine Q := inv_mul_mem_inertia_of_act aG aP
  have hφK : φ0 ^ RegularReciprocity.resDeg D.K Q ∈ Gal D.K := ((hK.2 φ0 hφ0).2 _).2 dvd_rfl
  have gF : g ∈ Gal D.F := gal_F_of_K hg.1
  have pF : φ0 ^ RegularReciprocity.resDeg D.K Q ∈ Gal D.F := gal_F_of_K hφK
  have ιF : (φ0 ^ RegularReciprocity.resDeg D.K Q)⁻¹ * g ∈ Gal D.F := mul_mem (inv_mem pF) gF
  have ωι := (omega_eq_one_and_cc_eq_zero_of_mem_inertia₂ A hQ hι ιF).1
  have hφk : φ0 ^ RegularReciprocity.resDeg D.kF Q ∈ Gal D.kF := ((hkF.2 φ0 hφ0).2 _).2 dvd_rfl
  have φkF : φ0 ^ RegularReciprocity.resDeg D.kF Q ∈ Gal D.F := ArtinGaloisProofs.F8E_8b.kF_F hφk
  have ge : g = φ0 ^ RegularReciprocity.resDeg D.K Q * ((φ0 ^ RegularReciprocity.resDeg D.K Q)⁻¹ * g) := by group
  have ωg : A.ω g = A.ω (φ0 ^ RegularReciprocity.resDeg D.kF Q) ^ d := by
    rw [ge, A.ωmul _ pF _ ιF, ωι, mul_one, hd, pow_mul, omega_pow₂ A φkF]
  rw [hω] at ωg
  have ωk : A.ω (φ0 ^ RegularReciprocity.resDeg D.kF Q) = -1 := by
    rcases A.ωpm (φ0 ^ RegularReciprocity.resDeg D.kF Q) with e | e
    · rw [e, one_pow] at ωg; norm_num at ωg
    · exact e
  have hodd : Odd d := by
    rw [ωk] at ωg
    exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num)).1 ωg.symm
  have sqL : φ0 ^ (RegularReciprocity.resDeg D.kF Q * 2) ∈ Gal (D.kF ⊔ A.M) := by
    rw [pow_mul, sq]
    refine (ArtinGaloisProofs.F8E_8b.mem_galoisGroup_dihedralCompositum_iff A).2 ⟨mul_mem hφk hφk, ?_⟩
    rw [A.cocyc _ φkF _ φkF, ωk]; push_cast; ring
  have dvd1 : RegularReciprocity.resDeg (D.kF ⊔ A.M) Q ∣ RegularReciprocity.resDeg D.kF Q * 2 := ((hL.2 φ0 hφ0).2 _).1 sqL
  have dvd2 : RegularReciprocity.resDeg D.kF Q ∣ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q :=
    ((hkF.2 φ0 hφ0).2 _).1 (mem_gal_kF_of_mem_gal_sup A (((hL.2 φ0 hφ0).2 _).2 dvd_rfl))
  have ne : RegularReciprocity.resDeg (D.kF ⊔ A.M) Q ≠ RegularReciprocity.resDeg D.kF Q := by
    intro e
    apply hgL
    have h1 : φ0 ^ RegularReciprocity.resDeg D.K Q ∈ Gal (D.kF ⊔ A.M) := ((hL.2 φ0 hφ0).2 _).2 (e ▸ ⟨d, hd⟩)
    rw [ge]; exact mul_mem h1 (hL.1 hι)
  have rL2 : RegularReciprocity.resDeg (D.kF ⊔ A.M) Q = RegularReciprocity.resDeg D.kF Q * 2 := by
    obtain ⟨j, hj⟩ := dvd2
    rw [hj] at dvd1 ne
    have hj2 : j ∣ 2 := (Nat.mul_dvd_mul_iff_left rk0).1 dvd1
    have hj1 : j ≠ 1 := fun h => ne (by rw [h, mul_one])
    rcases (Nat.dvd_prime Nat.prime_two).1 hj2 with h | h
    · exact absurd h hj1
    · rw [hj, h]
  refine ⟨hodd, φ0 ^ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q, (hL.2 φ0 hφ0).1, ?_⟩
  have aG2 : Act Q (g ^ 2) ((qN ⊥ Q ^ RegularReciprocity.resDeg D.K Q) ^ 2) := act_pow aG 2
  have aPd : Act Q ((φ0 ^ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q) ^ d) ((qN ⊥ Q ^ RegularReciprocity.resDeg D.K Q) ^ 2) := by
    have := act_pow a0 (RegularReciprocity.resDeg (D.kF ⊔ A.M) Q * d)
    rw [pow_mul] at this
    convert this using 1
    rw [← pow_mul, rL2, hd]; ring_nf
  have hι2 : (g ^ 2)⁻¹ * (φ0 ^ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q) ^ d ∈ Ine Q := inv_mul_mem_inertia_of_act aPd aG2
  have φL : φ0 ^ RegularReciprocity.resDeg (D.kF ⊔ A.M) Q ∈ Gal (D.kF ⊔ A.M) := ((hL.2 φ0 hφ0).2 _).2 dvd_rfl
  have φdL := pow_mem φL d
  have ns := nsame A hpQ
  have a0' := A.isW.ram Q hQ ns.1 ns.2 _ ⟨hι2, mul_mem hg2 φdL⟩
  rw [A.isW.hom _ hg2 _ φdL, a_pow A φL] at a0'
  exact eq_neg_of_add_eq_zero_left a0'

end key

theorem frobPow2 : FrobPow2 := by
  unfold FrobPow2
  intro B D A
  have fdK : FiniteDimensional ℚ D.K := inferInstance
  have fdkF : FiniteDimensional ℚ D.kF := ((RegularReciprocity.fGal.1 D.kF D.K).2.2.2 fdK (sup_le D.hEK D.hFK)).1
  have fdL : FiniteDimensional ℚ ↥(D.kF ⊔ A.M) := ArtinGaloisProofs.InertiaFiniteIndex.fd_G A
  filter_upwards [ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd D.K fdK),
    ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd D.kF fdkF), ArtinGaloisProofs.DescentsExistUnique.ev_lies (K := D.K) (eventually_frobenius_pow_mem_gal_iff_resDeg_dvd _ fdL),
    ArtinGaloisProofs.FrobeniusPowerValuation.eventually_natCast_notMem_asIdeal (K := D.K) B.p B.fp.out.ne_zero] with w hK hkF hL hp
  intro P f hP hf hω bl hinj
  have hPp : (B.p : Zb) ∉ P := fun h => hp (by rw [← hP.2, Ideal.under_def, Ideal.mem_comap, map_natCast]; exact h)
  have kk : ∀ k, Odd (RegularReciprocity.resDeg D.K P / RegularReciprocity.resDeg D.kF P) ∧ ∃ φ, IsFrob (D.kF ⊔ A.M) ((A.t (bl.x k))⁻¹ • P) φ ∧
      A.xi ((A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k)) = A.xi φ ^ (-((RegularReciprocity.resDeg D.K P / RegularReciprocity.resDeg D.kF P : ℕ) : ℤ)) := by
    intro k
    have tK : A.t (bl.x k) ∈ Gal D.K := t_K A _
    have mK := ((RegularReciprocity.fFrob D.K fdK).1 P hP.1).2.2.2.2.2.1 (A.t (bl.x k))⁻¹ D.K (moves_self (inv_mem tK))
    have mk := ((RegularReciprocity.fFrob D.kF fdkF).1 P hP.1).2.2.2.2.2.1 (A.t (bl.x k))⁻¹ D.kF
      (moves_self (inv_mem (ArtinGaloisProofs.F8E_8b.K_kF tK)))
    have hQ : ((A.t (bl.x k))⁻¹ • P).IsMaximal := mK.1
    have rKe : RegularReciprocity.resDeg D.K ((A.t (bl.x k))⁻¹ • P) = RegularReciprocity.resDeg D.K P := by unfold RegularReciprocity.resDeg; rw [mK.2.1, mK.2.2.1]
    have rke : RegularReciprocity.resDeg D.kF ((A.t (bl.x k))⁻¹ • P) = RegularReciprocity.resDeg D.kF P := by unfold RegularReciprocity.resDeg; rw [mk.2.1, mk.2.2.1]
    have hg : IsFrob D.K ((A.t (bl.x k))⁻¹ • P) ((A.t (bl.x k))⁻¹ * f * A.t (bl.x k)) := by simpa using mK.2.2.2.1 f hf
    have hωg : A.ω ((A.t (bl.x k))⁻¹ * f * A.t (bl.x k)) = -1 := by
      rw [omega_conj₂ A (gal_F_of_K tK) (gal_F_of_K hf.1), hω]
    have hg2 : (((A.t (bl.x k))⁻¹ * f * A.t (bl.x k)) ^ 2)⁻¹ ∈ Gal (D.kF ⊔ A.M) := by
      have := mul_mem (bl.hxy k) (bl.hyx k)
      convert this using 1; rw [sq]; group
    have hgL : (A.t (bl.x k))⁻¹ * f * A.t (bl.x k) ∉ Gal (D.kF ⊔ A.M) := by
      intro h
      have h2 := mul_mem h (bl.hxy k)
      have : (A.t (bl.x k))⁻¹ * A.t (bl.y k) ∈ Gal (D.kF ⊔ A.M) := by convert h2 using 1; group
      exact (hinj.2.2 k k).1 (t_inj A this)
    obtain ⟨hodd, φ, hφ, ha⟩ := key A hQ (ArtinGaloisProofs.FrobeniusPowerValuation.natCast_notMem_smul₂ hPp _) (hK P hP _) (hkF P hP _)
      (hL P hP _) fdK fdkF hg hωg hg2 hgL
    rw [rKe, rke] at hodd ha
    refine ⟨hodd, φ, hφ, ?_⟩
    have e : (A.t (bl.x k))⁻¹ * f ^ (-2 : ℤ) * A.t (bl.x k) = (((A.t (bl.x k))⁻¹ * f * A.t (bl.x k)) ^ 2)⁻¹ := by rw [sq]; group
    rw [e]
    unfold ArtinGalois.Fam.F0.xi
    rw [ha, ← ofAdd_zsmul, neg_smul, natCast_zsmul]
  have b0 : 0 < B.b := by have := B.h7; have := B.hp; omega
  exact ⟨_, (kk ⟨0, b0⟩).1, fun k => (kk k).2⟩

end ArtinGaloisProofs.FrobeniusPowerAction
