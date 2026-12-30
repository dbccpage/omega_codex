import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.RootsOfUnitySums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DworkSumClosedForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharactersOnTheLine
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentity
section
set_option linter.unusedSectionVars false
section
open Finset DworkFamily.M.RootsOfUnityCharSum DworkFamily.M.FiniteSubfieldCharSum CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.M
namespace TwistedFrobeniusCount
theorem exists_lab_ne_zero {M n u : ℕ} (hp : DworkFamily.Par₂ (M + 1) n u) :
    ∃ k : Fin (M + 1), DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) ≠ 0 := by
  obtain ⟨r, a, hnz, -, hr2, -, -⟩ := DworkFamily.M.TwistedCountIntegrality.exists_nonzero_labels_sum_eq_zero hp
  have h1 : a ⟨0, by omega⟩ ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem a (by simp)
  have hNZ' : (Finset.univ.val.map a) =
      ((Finset.univ : Finset (Fin (M + 1))).val.filter
        (fun k => DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) ≠ 0)).map
        (fun k => DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1))) := hnz
  rw [hNZ'] at h1
  obtain ⟨k, hk, -⟩ := Multiset.mem_map.1 h1
  exact ⟨k, (Multiset.mem_filter.1 hk).2⟩
end TwistedFrobeniusCount
open TwistedFrobeniusCount in
theorem sumB₂ : DworkFamily.M.SumB₂ := by
  intro N n u r a hPar hNZ
  have hN0 : N ≠ 0 := by have := hPar.three; omega
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have h3 := hPar.three
  set aL := DworkFamily.labelNat (M + 1) n u with haL
  set lb : Fin (M + 1) → ZMod (M + 1) := fun k => DworkFamily.lab (M + 1) n u (k.val : ZMod (M + 1)) with hlb
  have hha : ∀ j, aL j = 0 ∨ ¬ ((M + 1 : ℕ) : ℤ) ∣ aL j := fun j => by
    by_cases h : aL j = 0
    · exact Or.inl h
    · exact Or.inr (not_dvd_labelNat_of_ne_zero j h)
  have ha0 : aL 0 = 0 := by
    rw [haL, labelNat_eq_zero_iff]
    simp [DworkFamily.lab]
  obtain ⟨k0, hk0⟩ := exists_lab_ne_zero hPar
  have hk1 : ¬ ((M + 1 : ℕ) : ℤ) ∣ aL k0 :=
    not_dvd_labelNat_of_ne_zero _ (fun q => hk0 ((labelNat_eq_zero_iff _).1 q))
  have hlt : ∀ j, aL j < M + 1 := fun j => ZMod.val_lt _
  have hNZ' : (Finset.univ.val.map a) =
      ((Finset.univ : Finset (Fin (M + 1))).val.filter (fun k => lb k ≠ 0)).map lb := hNZ
  have hmem : ∀ i, ∃ k : Fin (M + 1), lb k ≠ 0 ∧ lb k = a i := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem a (mem_univ i)
    rw [hNZ'] at this
    obtain ⟨k, hk, hk2⟩ := Multiset.mem_map.1 this
    exact ⟨k, (Multiset.mem_filter.1 hk).2, hk2⟩
  choose e he1 he2 using hmem
  have hnd : (Finset.univ.val.map a).Nodup := by
    rw [hNZ']
    refine Multiset.Nodup.map_on ?_ (Multiset.Nodup.filter _ univ.nodup)
    intro x hx y hy hxy
    exact eq_of_label_eq_of_ne_zero (Multiset.mem_filter.1 hx).2 (Multiset.mem_filter.1 hy).2 hxy
  have ainj : Function.Injective a := fun i i' hi =>
    Multiset.inj_on_of_nodup_map hnd i (mem_univ i) i' (mem_univ i') hi
  have he : Function.Injective e := fun i i' hi => ainj (by rw [← he2, ← he2, hi])
  have hr : ∀ j, j ∉ T0 aL ↔ ∃ i, e i = j := fun j => by
    have hT : j ∉ T0 aL ↔ lb j ≠ 0 := by
      simp only [T0, mem_filter, mem_univ, true_and, haL]
      rw [labelNat_eq_zero_iff]
    rw [hT]
    constructor
    · intro hj
      have h1 : lb j ∈ Finset.univ.val.map a := by
        rw [hNZ']
        exact Multiset.mem_map_of_mem lb (Multiset.mem_filter.2 ⟨mem_univ j, hj⟩)
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.1 h1
      exact ⟨i, eq_of_label_eq_of_ne_zero (he1 i) hj ((he2 i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact he1 i
  refine ⟨(-1) ^ ((T0 aL).erase 0).card, 1, Or.inl rfl, fun P Q hS => ?_⟩
  obtain ⟨hmax, h2N, hQ, hmod, p, f, hp, hpP, hQp⟩ := hS
  have hNP : ((M + 1 : ℕ) : Zb) ∉ P := fun q => h2N (by
    rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ q)
  have hS' : DworkFamily.M.Std (M + 1) P Q := ⟨hmax, hNP, hQ, hmod.of_mul_left 2, p, f, hp, hpP, hQp⟩
  haveI := hmax
  letI := Ideal.Quotient.field P
  haveI : IsAlgClosed (Zb ⧸ P) := algClosed P
  have D := dat (m := M + 1) P (by omega) hS'
  have hNk : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := fun q => hNP (by
    rw [← Ideal.Quotient.eq_zero_iff_mem]; simpa using q)
  have main := sum_abs (k := Zb ⧸ P) (L := Qb) D hNk aL k0 ha0 hk1 hha e he hr hlt
  have hexp : (fun i => aL (e i)) = fun i => ((1 : ZMod (M + 1)) * a i).val := by
    funext i
    rw [one_mul, ← he2]
    rfl
  rw [hexp] at main
  have hFQ : FQx P Q = ↑(RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1)) := by
    ext x
    simp only [FQx, Set.mem_ofPred_eq, mem_coe, mem_rootsOfUnityFinset_sub_one_iff hQ]
    exact and_comm
  rw [hFQ, finsum_mem_coe_finset]
  have hε : ((((-1 : ℤˣ) ^ ((T0 aL).erase 0).card : ℤˣ) : ℤ) : Qb) = (-1) ^ ((T0 aL).erase 0).card := by
    push_cast; rfl
  rw [hε]
  exact main
end DworkFamily.M
end
end
section
open scoped Classical
open Polynomial Finset CharactersWithLocalConditions AutomorphyLiftingStatement NumberField DworkFamily.M DworkFamily.M.FiniteSubfieldCharSum
noncomputable section
namespace DworkFamily.M.RootsOfUnityCharSum
section
variable {P : Ideal Zb} [hP : P.IsMaximal]
attribute [local instance] Ideal.Quotient.field
theorem core₂ {M n u Q : ℕ} (hp : DworkFamily.Par₂ (M + 1) n u) (hs : Std (2 * (M + 1)) P Q) :
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * DworkFamily.cnt (M + 1) n u P (s ^ (Q - 2)) 1 Q =
      chr 2 P Q (-(((M + 1 : ℕ) : Zb ⧸ P))) * DworkFamily.fermatJacobiTwistedCount (2 * (M + 1)) (M + 1 + 1)
        (fun i : Fin (M + 1 + 1) => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1)))) P Q := by
  have hNpos : 0 < M + 1 := Nat.succ_pos M
  have D := dat P (m := 2 * (M + 1)) (by omega) hs
  have : IsAlgClosed (Zb ⧸ P) := algClosed P
  have hQ := D.hQ
  have hQ0 := D.Q0
  obtain ⟨g, R⟩ := rho_ex hNpos hs
  have hmP := hs.2.1
  have hNP := (not_mem_of_mul P hmP).1
  have hN : ((M + 1 : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hNP
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa using h
  have h2 : ((2 * (M + 1) : ℕ) : Zb ⧸ P) ≠ 0 := by
    intro h
    apply hmP
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact h
  have hne : NeZero (2 * (M + 1)) := ⟨by omega⟩
  set A : Fin (M + 1 + 1) → ZMod (2 * (M + 1)) := fun i => 1 * if i.val < M + 1 then
          2 * ((DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1)))
          else -((M + 1 : ℕ) : ZMod (2 * (M + 1))) with hAdef
  set r : Fin (M + 1 + 1) → ℕ := fun i => if i.val < M + 1 then
    2 * (DworkFamily.lab (M + 1) n u (i.val : ZMod (M + 1))).val + (M + 1) else M + 1 with hrdef
  have hA : ∀ i, A i = (r i : ZMod (2 * (M + 1))) := by
    intro i
    simp only [hAdef, hrdef, one_mul]
    by_cases c : i.val < M + 1
    · simp only [if_pos c]
      push_cast
      rfl
    · simp only [if_neg c]
      have : ((M + 1 : ℕ) : ZMod (2 * (M + 1))) + ((M + 1 : ℕ) : ZMod (2 * (M + 1))) = 0 := by
        rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
      exact (eq_neg_of_add_eq_zero_left this).symm
  have hodd : ∀ i, Odd (r i) := by
    intro i
    simp only [hrdef]
    split_ifs
    · exact (even_two_mul _).add_odd hp.odd
    · exact hp.odd
  have aval : ∀ i, (A i).val = r i % (2 * (M + 1)) := fun i => by rw [hA, ZMod.val_natCast]
  have apos : ∀ i, 0 < (A i).val := by
    intro i
    rw [aval]
    refine Nat.pos_of_ne_zero fun c => ?_
    have h1 : 2 ∣ r i := (Dvd.intro _ rfl : 2 ∣ 2 * (M + 1)).trans (Nat.dvd_of_mod_eq_zero c)
    exact (hodd i).not_two_dvd_nat h1
  have alt : ∀ i, (A i).val < 2 * (M + 1) := fun i => ZMod.val_lt _
  have hpv : ∀ (c : Qb), c ^ (2 * (M + 1)) = 1 → ∀ i, c ^ (A i).val = c ^ r i := by
    intro c hc i
    rw [aval]
    conv_rhs => rw [← Nat.div_add_mod (r i) (2 * (M + 1))]
    rw [pow_add, pow_mul, hc, one_pow, one_mul]
  have hr : ∀ y, y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1) → y ∈ rt (Zb ⧸ P) (Q - 1) := fun y hy => by
    rw [roots_eq_rootsOfUnityFinset hQ0]
    exact hy
  have hc1 : ∀ y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1),
      tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (2 * (M + 1)) = 1 :=
    fun y hy => D.chi_pow (hr y hy)
  have hinv : ∀ y ∈ RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1),
      (tch (2 * (M + 1)) P (y ^ ((Q - 1) / (2 * (M + 1)))) ^ (M + 1))⁻¹ = chr 2 P Q y := by
    intro y hy
    rw [← chr_eq hNpos hs hy]
    exact inv_eq_of_mul_eq_one_left (R.sq y hy)
  have main := dwork_jacobi_count_identity (M := M) (K := Zb ⧸ P) (E := Qb) R hQ D.add hN h2 hp.odd D.dvd
    (tch (2 * (M + 1)) P) (tch (M + 1) P) (DworkFamily.labelNat (M + 1) n u)
    (by simp only [DworkFamily.labelNat]; exact label_zero_val)
    (fun i => (A i).val)
    (fun i => by
      rw [← roots_eq_rootsOfUnityFinset (by omega)]
      exact D.sum_t (apos i) (alt i))
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      simp only [hrdef, Fin.val_last, lt_irrefl, if_false]
      exact hinv y hy)
    (fun y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r 0 = M + 1 := by
        simp only [hrdef, Fin.val_zero, hNpos, if_true, label_zero_val]
        omega
      rw [this]
      exact hinv y hy)
    (fun k y hy => by
      rw [hpv _ (hc1 y hy)]
      have : r k.succ.castSucc = 2 * DworkFamily.labelNat (M + 1) n u k.succ + (M + 1) := by
        have hlt : k.succ.castSucc.val < M + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        simp only [hrdef, if_pos hlt, DworkFamily.labelNat]
        rfl
      rw [this, teichmuller_pow_div_eq_sq hNpos hs hy, pow_add, pow_mul, mul_inv, hinv y hy, mul_comm])
  have hF : FQx P Q = ↑(RootsOfUnityFinset₂ (Zb ⧸ P) (Q - 1)) := by
    ext x
    simp only [FQx, Set.mem_ofPred_eq, Finset.mem_coe, mem_rootsOfUnityFinset_sub_one_iff hQ]
    exact and_comm
  rw [hF, finsum_mem_coe_finset]
  exact main
end
end DworkFamily.M.RootsOfUnityCharSum
namespace DworkFamily.M
theorem sumC₂ : SumC₂ := by
  intro N n u hp
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := hp.three; omega⟩
  refine ⟨1, -((M + 1 : ℕ) : ℤ), 1, Or.inl rfl, fun P Q hs => ?_⟩
  have : P.IsMaximal := hs.1
  have hc : (((-((M + 1 : ℕ) : ℤ) : ℤ)) : Zb ⧸ P) = -(((M + 1 : ℕ) : Zb ⧸ P)) := by
    push_cast
    rfl
  rw [hc]
  simp only [Units.val_one, Int.cast_one, one_mul]
  exact (RootsOfUnityCharSum.core₂ hp hs).trans (by simp only [one_mul])
end DworkFamily.M
end
end
end
section
set_option linter.unusedSectionVars false
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u : ℕ} {Pr : Ideal Zb → G → Prop}
variable {ψ : G → (kl p)ˣ} {w : ℕ} {a b : Fld}
theorem Rp_fermatTwistedCount (J : Jac p j) (hpar : Par₂ N n u) (hp : ¬ p ∣ 2 * N) (hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius N p P φ)
    (ε : ℤˣ) (c : ℤ) (w : ZMod (2 * N)) (hw : w = 1 ∨ w = -1)
    (hc : ∀ P φ, Pr P φ → c ≠ 0 → (c : Zb) ∉ P) :
    IsDifferenceOfCharacterSums (AutomorphyLiftingStatement.cyc N) Pr (fun P φ => rs p (j ((-1) ^ (N - 2) * (((ε : ℤ) : Qb) *
      chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) {N - 1} 1 := by
  have hN := hpar.odd
  have hN3 := hpar.three
  have h2N : 0 < 2 * N := by omega
  by_cases hc0 : c = 0
  · subst hc0
    refine ((isDifferenceOfCharacterSums_zero (W := {N - 1})).mono subset_rfl (Nat.zero_le 1)).congr fun P φ hh => ?_
    have hk := hPr P φ hh
    have hd := hk.dvd hN
    have hq := hk.qp.one_lt
    have hle := Nat.le_of_dvd (by
      have := hk.qp.one_lt
      by_contra hcon
      have : GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2 := by omega
      exact hk.two_notMem (by have := hk.q_mem; rw [‹GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2›] at this; simpa using this)) hd
    have e : chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (((0 : ℤ) : ℤ) : Zb ⧸ P) = 0 := by
      rw [Int.cast_zero]
      exact chr_zero hk.max (by omega) (Dvd.dvd.trans (Dvd.intro N rfl) hd) two_pos
    rw [e]
    simpa using (residueMap_embedding_zero (j := j))
  · have h2 : (0 : ℕ) < 2 := two_pos
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℤ) : Qb) h2
    have hle : AutomorphyLiftingStatement.cyc 2 ≤ AutomorphyLiftingStatement.cyc N := by
      rw [← cyc_two hN]; exact cyc_mono (Dvd.intro N rfl)
    have gk : Gd (AutomorphyLiftingStatement.cyc N) (kummerCharacter₃ j γ) := Gd.anti hle (smooth_kummerCharacter hc0 h2 hγ)
    have wk : Wt (AutomorphyLiftingStatement.cyc N) (kummerCharacter₃ j γ) 0 := Wt.anti hle (weight_kummerCharacter_zero hc0 h2 hγ)
    have : NeZero N := ⟨hN.pos.ne'⟩
    have hj : IsAdmissibleJacobiExponent p (2 * N) (N + 1) (vx N n u w) := ⟨h2N, hp, by omega, vx_ne_zero hpar hw, sum_vx_eq_zero hpar w⟩
    have hx := sign_mul_unit_mul_sign_eq_one_or_neg_one (N - 2) (N + 1) ε
    let y : Ideal Zb → G → Qb := fun P _ => chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
      ((-1) ^ (N + 1) * fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))
    refine (IsDifferenceOfCharacterSums.scale (j := j) (y := y) _ hx (isDifferenceOfCharacterSums_character (v := fun _ φ => ((kummerCharacter₃ j γ φ : (kl p)ˣ) : kl p) *
        ((thU J (2 * N) (N + 1) (vx N n u w) φ : (kl p)ˣ) : kl p)) (w := 0 + (N + 1 - 2))
      (gk.mul (gd2 hN (smooth_jacobiCharacter J hj))) (wk.mul (wt2 hN (wt_th J hj)))
      (by show 0 + (N + 1 - 2) = N - 1; omega) (fun _ _ _ => by simp)) ?_ ?_).congr ?_
    · intro P φ hh
      exact (in_chr _ _ _ _).mul ((in_one.neg.pow _).mul (jc2 J hN hj (hPr P φ hh)).1)
    · intro P φ hh
      have hk := hPr P φ hh
      have hd2 : 2 ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 1 := Dvd.dvd.trans (Dvd.intro N rfl) (hk.dvd hN)
      have h2P : ((2 : ℕ) : Zb) ∉ P := by simpa using hk.two_notMem
      beta_reduce
      simp only [y]
      rw [residueMap_embedding_mul (in_chr _ _ _ _) ((in_one.neg.pow _).mul (jc2 J hN hj hk).1), residueMap_signed_fermatTwistedCount J hN hj hk,
        chr_val hk.max h2P h2 hd2 hk.qp.one_lt (fun x => hk.fr.2 x) (hc P φ hh hc0) hc0 hγ]
    · intro P φ hh
      have hs2 : ((-1 : Qb) ^ (N + 1)) * (-1) ^ (N + 1) = 1 := by rw [← mul_pow]; simp
      beta_reduce
      simp only [y]
      congr 2
      linear_combination (-((-1 : Qb) ^ (N - 2) * ((ε : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) * hs2
end DworkFamily.M.TwistedCountIntegrality
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M
open TwistedCountIntegrality
attribute [local instance] Ideal.Quotient.field
namespace TwistedCountIntegrality
variable {p : ℕ} [Fact p.Prime] {N n u : ℕ}
theorem contra₂ (art : ART) (hpar : Par₂ N n u) (hp : ¬ p ∣ 2 * N) (norms_le_uniformBound : 8 * n + 8 < p) {r : ℕ}
    (hr : r + (n + 1) = N) {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0) (w0 : Wt (AutomorphyLiftingStatement.cyc N) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ)) (hc : Multiset.card Z1 + Multiset.card Z2 ≤ n * (1 + 1) + 1)
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc N) ψ ∧ ∃ w ∈ ({N - 2, N - 1} : Set ℕ), Wt (AutomorphyLiftingStatement.cyc N) ψ w) (B : Finset ℕ)
    (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hN0 : 0 < N := hpar.odd.pos
  have hfd := fd_cyc hN0
  have hrel := art p (AutomorphyLiftingStatement.cyc N) (ψ0 ::ₘ Z1) Z2 hfd (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) (by
      rw [Multiset.card_cons]; omega) ⟨B, hid⟩
  obtain ⟨y, ys, hy, -, rfl⟩ := Multiset.rel_cons_left.1 hrel
  obtain ⟨-, w, hw, wy⟩ := hz y (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _)))
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨g, hg, hgen⟩ := exists_gen (p := p) hN0 hpN
  have e1 := w0 c hc' g hg
  have e2 := wy c hc' g hg
  rw [hy g hg, hy _ (conj_gal hg)] at e1
  rw [e2] at e1
  have hnn : 2 ≤ n := hpar.np.two_le
  have hN3 := hpar.three
  have hwr : r < w ∧ w - r < p - 1 := by
    rcases hw with rfl | rfl <;> omega
  refine hgen (w - r) (by omega) hwr.2 ?_
  have e3 : omU p g ^ w = omU p g ^ r * omU p g ^ (w - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  exact mul_left_cancel (a := omU p g ^ r) (by rw [e1, mul_one])
end TwistedCountIntegrality
theorem kill₂ (sb : SumB₂) (sc : SumC₂) (sd : PowerResidueJacobiSumChar) (art : ART) : Kill₂ := by
  intro N n u p _ j J θ e b B hpar hp norms_le_uniformBound hθ H
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_nonzero_labels_sum_eq_zero hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := sb N n u r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := sc N n u hpar
  let Pr : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius N p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius N p P φ := fun _ _ h => h.1
  have gθ : ∀ i, Gd (AutomorphyLiftingStatement.cyc N) (iv (θ i)) := fun i => Gd.iv ⟨(hθ i).1, (hθ i).2.1⟩
  have wθ : ∀ i, Wt (AutomorphyLiftingStatement.cyc N) (iv (θ i)) (N - 2) := fun i => weight_inv_of_mul_conj_eq_one fun c' hc' g hg => by
    apply Units.ext
    have := (hθ i).2.2.2 c' hc' g hg
    rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_modCyclotomicCharacterUnit, Units.val_one]
    exact this
  have hα : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : N ∣ (e i).val := Nat.dvd_of_mul_dvd_mul_left two_pos h0
    have h2 : (e i).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
    exact (hθ i).2.2.1 ((ZMod.val_eq_zero _).1 h2)
  have hαN : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) + (N : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ := hN
    have : 2 * (e i).val + N = 2 * (N * x) := by rw [hx]; ring
    omega
  let W : Set ℕ := {N - 2, N - 1}
  have R1 := isDifferenceOfCharacterSums_sum (W := (· + (N - 2)) '' ({0, 1} : Set ℕ)) (k := 1 + 1) (M := AutomorphyLiftingStatement.cyc N) (Pr := Pr) (fun i : Fin n =>
    ((isDifferenceOfCharacterSums_jacobiSum sd J hN hp hPr _ (b i) (hα i)).add (isDifferenceOfCharacterSums_jacobiSum sd J hN hp hPr _ (b i) (hαN i)).neg).differenceOfCharacterSums_mul_character (gθ i) (wθ i))
  have R2 := Rp_fermatTwistedCount (n := n) (u := u) J hpar hp hPr ε2 c w2 hw2 fun P φ h => h.2.2
  have hW1 : (· + (N - 2)) '' ({0, 1} : Set ℕ) ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by show 1 + (N - 2) = N - 1; omega)
  have hW2 : ({N - 1} : Set ℕ) ⊆ W := fun x hx => Or.inr hx
  obtain ⟨X, Y, hc, hz, hv⟩ := (R1.mono hW1 le_rfl).add (R2.mono hW2 le_rfl)
  have hj : IsAdmissibleJacobiExponent p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0 := (smooth_modCyclotomicCharacter _).mul (smooth_jacobiCharacter J hj)
  have w0 : Wt (AutomorphyLiftingStatement.cyc N) ψ0 r := by
    have h1 := (weight_modCyclotomicCharacter_two (p := p) (AutomorphyLiftingStatement.cyc N) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul (wt_th J hj)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := sign_mul_unit_mul_sign_eq_one_or_neg_one (N - 2) r ε1
  have key : ∀ P φ, Pr P φ → rs p (j ((-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
      ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) =
        ev X φ - ev Y φ := fun P φ hh => by
    have hk := hh.1
    have hs := hk.std hN
    have hI := ident (j := j) (u := u) hN hpN hs hk.qp hk.q_mem e b (fun i => ((θ i φ⁻¹ : (kl p)ˣ) : kl p))
      (H P φ hk.max hh.2.1 hk.qp hk.fr)
    have e2 : ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)), chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) s *
        cnt N n u P (s ^ (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 2)) 1 (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) =
        ((ε2 : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
          fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w2) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := hY2 P _ hs
    rw [hY1 P _ hs, e2] at hI
    have h3 := hv P φ hh
    beta_reduce at h3
    have hs2 : ((-1 : Qb) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have e3 : (-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
        ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) =
        (-1) ^ (N - 2) * (((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
          fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := by
      linear_combination ((-1 : Qb) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
        fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) * hs2
    rw [e3, ← h3, sub_eq_iff_eq_add.1 hI]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg]; rfl
  have hval : ∀ P φ, Pr P φ →
      In j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) ∧
      rs p (j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)))) =
        ((ψ0 φ : (kl p)ˣ) : kl p) := fun P φ hh => by
    have hk := hh.1
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    have i3 : In j ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := (in_one.neg.pow r).mul i1
    refine ⟨(in_nat _).mul i3, ?_⟩
    have h3 : ((-1 : kl p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h4 : ((omU p φ : (kl p)ˣ) : kl p) = (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : kl p) := by
      rw [coe_modCyclotomicCharacterUnit, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residueMap_embedding_natCast]
    rw [residueMap_embedding_mul (in_nat _) i3, residueMap_embedding_natCast, residueMap_embedding_mul (in_one.neg.pow r) i1, residueMap_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
      ← h4]
    rfl
  let B' : Finset ℕ := B ∪ (2 * N).primeFactors ∪ p.primeFactors ∪ c.natAbs.primeFactors
  have hB : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B' P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → Pr P φ := fun P φ a1 a2 a3 a4 => by
    have hpr : P.IsPrime := a1.isPrime
    have hpp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine ⟨⟨a1, notMem_of_off (by omega) hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto),
      notMem_of_off hpp hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), a3, a4⟩,
      fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), fun hc0 => ?_⟩
    have h5 : ((c.natAbs : ℕ) : Zb) ∉ P := notMem_of_off (Int.natAbs_ne_zero.2 hc0) hpr fun q hq =>
      a2 q (by simp only [B', Finset.mem_union]; tauto)
    rcases Int.natAbs_eq c with h6 | h6
    · rw [h6]; simpa using h5
    · rw [h6]
      intro h7
      refine h5 ((P.neg_mem_iff).1 ?_)
      simpa using h7
  have hcons : ∀ (Z : Multiset (G → (kl p)ˣ)) (φ : G), ev (ψ0 ::ₘ Z) φ = ((ψ0 φ : (kl p)ˣ) : kl p) + ev Z φ :=
    fun Z φ => by simp [TwistedCountIntegrality.ev]
  rcases hsx with h1 | h1
  · refine contra₂ art hpar hp norms_le_uniformBound hr g0 w0 Y X (by omega) (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine contra₂ art hpar hp norms_le_uniformBound hr g0 w0 X Y hc hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residueMap_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k
end DworkFamily.M
end
end
end
section
set_option linter.unusedSectionVars false
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity
section
variable {N n u p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j} (F : Fam N n u p j J)
theorem memPowersMod_one₃ (hpar : Par₂ N n u) : MemPowersMod N n u 1 := ⟨0, hpar.np.pos, by simp⟩
theorem Om_one_of_mem_Gal_cyc₂ (hpar : Par₂ N n u) {σ : G} (hσ : σ ∈ Gal (cyc N)) : ActsOnRootsOfUnityByPow N σ 1 := fun z hz => by
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  rw [ZMod.val_one, pow_one]
  exact fix_root hσ hz
theorem inG0_of_isOverCyclotomicGalois (hpar : Par₂ N n u) {g : GK} (hg : IsOverCyclotomicGalois N g) : ScalesParameterByRootOfUnity N n u g := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := hg
  exact ⟨σ, 1, z, ho, memPowersMod_one₃ hpar, Om_one_of_mem_Gal_cyc₂ hpar hσ, hz, ht⟩
include F in
theorem rhob_one_eq_one (hpar : Par₂ N n u) : F.rhob 1 = 1 := by
  have := F.mul 1 1 (inG0_of_isOverCyclotomicGalois hpar (Gm_one N)) (inG0_of_isOverCyclotomicGalois hpar (Gm_one N))
  rw [mul_one] at this
  exact mul_eq_left.1 this.symm
theorem injective_io_primitiveRoot_pow (hpar : Par₂ N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) {ζ : Qb}
    (hζ : IsPrimitiveRoot ζ N) :
    Function.Injective fun i : Fin n => io j ζ ^ (e * (u : ZMod N) ^ i.val).val := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  intro a b hab
  have h1 := (isPrimitiveRoot_rootReduction j hN hp hζ).pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hab
  have h2 : e * (u : ZMod N) ^ a.val = e * (u : ZMod N) ^ b.val := ZMod.val_injective N h1
  have h3 := he.mul_left_cancel h2
  have h4 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [hpar.ord] at h4
  exact Fin.ext (h4 (by simp) (by simp) h3)
theorem Dgl_V₂ (hpar : Par₂ N n u) (hp : ¬ p ∣ N) {e : ZMod N} (he : IsUnit e) (hv : ∀ z : Qb, z ^ N = 1 →
    (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    {σ : G} (hσ : σ ∈ Gal (cyc N)) : IsDiagonalGL (rd (F.V0 σ 1)) := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  refine isDiagonalGL_of_commute_diagonal (injective_io_primitiveRoot_pow hpar hp he hζ) (reduced_root_of_unity_action_eq_diagonal F hN hv hζ.pow_eq_one) ?_
  rw [← map_mul, ← map_mul, ← V_split F hσ hζ.pow_eq_one, ← V_split' F hσ hζ.pow_eq_one]
structure TraceIdentityDatumRankTwo (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)) : Prop where
  par : Par₂ N n u
  hp : ¬ p ∣ 2 * N
  at0 : IsAdaptedBasisAtZero F p0 X0
  geo : ∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)
variable {F} {p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)} {X0 : GL (Fin n) (kl p)} (c : TraceIdentityDatumRankTwo F p0 X0)
include c
theorem TraceIdentityDatumRankTwo.pN : ¬ p ∣ N := fun h => c.hp (h.mul_left 2)
theorem TraceIdentityDatumRankTwo.N0 : 0 < N := by have := c.par.three; omega
theorem exists_over_rhob_conj_eq_fibre_zero {σ : G} (hσ : σ ∈ Gal (cyc N)) {z : Qb} (hz : z ^ N = 1) :
    ∃ g : GK, Over g σ ∧ g tt = kc z * tt ∧ IsOverCyclotomicGalois N g ∧ (∀ x ∈ p0.O, p0.π (g x) = σ (p0.π x)) ∧
      X0⁻¹ * F.rhob g * X0 = rd (F.V0 σ z) := by
  have hz0 : z ≠ 0 := fun h => by
    rw [h, zero_pow c.N0.ne'] at hz; exact zero_ne_one hz
  obtain ⟨g, ho, ht, hd, hπ⟩ := exists_decomposition_elt_scaling p0 σ z hz0 (by simp)
  have hg : IsOverCyclotomicGalois N g := ⟨σ, hσ, ho, z, hz, ht⟩
  refine ⟨g, ho, ht, hg, hπ, ?_⟩
  rw [c.at0 g σ z (inG0_of_isOverCyclotomicGalois c.par hg) hd ht]
  group
theorem Dgl_gm₂ {g : GK} (hg : IsOverCyclotomicGalois N g) : IsDiagonalGL (X0⁻¹ * F.rhob g * X0) := by
  obtain ⟨σ, hσ, ho, z, hz, ht⟩ := id hg
  obtain ⟨g', ho', ht', hg', -, hX⟩ := exists_over_rhob_conj_eq_fibre_zero c hσ hz
  have hgeo := geo_of ho' ho ht' ht
  have h1 : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  obtain ⟨e, he, hv⟩ := F.v0z
  rw [h1, F.mul _ _ (inG0_of_isOverCyclotomicGalois c.par hg') (inG0_of_isOverCyclotomicGalois c.par (Geo_gm hgeo)), conj_mul_generalLinear, hX, V_split F hσ hz, reductionGL_mul]
  exact Dgl_mul (Dgl_mul (Dgl_V₂ F c.par c.pN he hv hσ) (Dgl_V1 F c.N0 hv hz)) (c.geo _ hgeo)
theorem Lc_hl₂ (i : Fin n) : IsOpenMultiplicativeFunction N (Lc F X0 i) := by
  refine ⟨fun g h hg hh => ?_, ?_⟩
  · unfold Lc
    rw [F.mul _ _ (inG0_of_isOverCyclotomicGalois c.par hg) (inG0_of_isOverCyclotomicGalois c.par hh), conj_mul_generalLinear, diagonalEntryUnit_mul (Dgl_gm₂ c hg) (Dgl_gm₂ c hh)]
  · obtain ⟨S, hS⟩ := F.cont
    refine ⟨S, fun g hg hf => ?_⟩
    unfold Lc
    rw [hS g 1 (inG0_of_isOverCyclotomicGalois c.par hg) (inG0_of_isOverCyclotomicGalois c.par (Gm_one N)) hf, rhob_one_eq_one F c.par, mul_one, inv_mul_cancel,
      diagUnit_one]
theorem Lc_un₂ (i : Fin n) (a : Qb) (p : MoretBaillyTheory.PlaceOverPoint₂ a) (ha : a ^ N ≠ 1) (h : GK) (hh : Geo h)
    (hs : StabilisesValuationRing₂ p.O h) : Lc F X0 i h = 1 := by
  have hG0 := inG0_of_isOverCyclotomicGalois c.par (Geo_gm (N := N) hh)
  have hd : MoretBaillyTheory.DecOn p h Set.univ (1 : G) := ⟨hs, fun x _ => hh.1 x⟩
  have h1 : F.rhob h = 1 := by
    rcases eq_or_ne a 0 with rfl | ha0
    · obtain ⟨X, hX⟩ := F.spec0 p
      have hv : F.V0 1 1 = 1 := by
        have := F.v0mul 1 1 1 1 (one_mem _) (one_mem _) (one_pow _) (one_pow _)
        rw [mul_one (1 : G), map_one, mul_one] at this
        exact mul_eq_left.1 this.symm
      rw [hX h 1 1 hG0 hd (by rw [hh.2, constant_one₃, one_mul]), hv, reductionGL_one, mul_one, mul_inv_cancel]
    · obtain ⟨X, hX⟩ := F.spec a p ha0 ha
      have hfd := fd_K0 c.N0 n u
      have hfd2 : FiniteDimensional ℚ ℚ⟮(a ^ N)⁻¹⟯ :=
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
      have hrep := F.rep (K0 N n u ⊔ ℚ⟮(a ^ N)⁻¹⟯) (a ^ N)⁻¹ 1 inferInstance le_sup_left
        ((le_sup_right : ℚ⟮(a ^ N)⁻¹⟯ ≤ _) (mem_adjoin_simple_self ℚ _)) (one_mem _)
        (inv_ne_zero (pow_ne_zero _ ha0))
        (by rw [one_pow]; exact fun h => ha (inv_eq_one.1 h.symm))
      have h1 : F.R (a ^ N)⁻¹ 1 1 = 1 := by
        have := hrep.1 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at this
        exact mul_eq_left.1 this.symm
      have h2 : red (F.R (a ^ N)⁻¹ 1) 1 = 1 := by
        show Matrix.GeneralLinearGroup.map _ (F.R (a ^ N)⁻¹ 1 1) = 1
        rw [h1, map_one]
      rw [hX h 1 hG0 hd, h2, mul_one, mul_inv_cancel]
  unfold Lc
  rw [h1, mul_one, inv_mul_cancel, diagUnit_one]
theorem Lc_all₂ (kum : KummerCoversOfLine) {y : Kb} (hy : y ^ (2 * N) = 1 - tt ^ N) (hy0 : y ≠ 0) (hyO : y ∈ p0.O)
    (hπ : p0.π y = 1) {e : ZMod N} (hv : ∀ z : Qb, z ^ N = 1 →
      (gn (F.V0 1 z)).val = Matrix.diagonal fun i : Fin n => j z ^ (e * (u : ZMod N) ^ i.val).val)
    (he : IsUnit e) :
    ∃ b : Fin n → ℕ, ∀ (i : Fin n) (g : GK) (σ : G) (z c' : Qb), σ ∈ Gal (cyc N) → Over g σ → z ^ N = 1 →
      g tt = kc z * tt → g y = kc c' * y →
      Lc F X0 i g = Th F i σ * iu j z ^ (e * (u : ZMod N) ^ i.val).val * iu j c' ^ b i := by
  have hN0 := c.N0
  have hodd := c.par.odd
  have h2N : 0 < 2 * N := by omega
  have hex : ∀ i : Fin n, ∃ b : ℕ, ∀ h c', Geo h → h y = kc c' * y → Lc F X0 i h = iu j c' ^ b := fun i =>
    geo_char kum hodd (Lc_hl₂ c i) (iu j) (fun x y hx hy => rootReductionUnit_mul j h2N h2N hx hy)
      (fun ξ hξ c' hc => exists_eq_rootReductionUnit_pow j h2N c.hp hξ hc) (fun a p ha h hh hs => Lc_un₂ c i a p ha h hh hs) hy hy0
  choose b hb using hex
  refine ⟨b, fun i g σ z c' hσ ho hz ht hgy => ?_⟩
  obtain ⟨g', ho', ht', hg', hπ', hX⟩ := exists_over_rhob_conj_eq_fibre_zero c hσ hz
  have hgeo := geo_of ho' ho ht' ht
  have hg'y : g' y = y := by
    obtain ⟨h1, h2⟩ := kummerCocycle_spec₂ hN0 hy hy0 hg'
    have h3 := hπ' y hyO
    rw [h2, pi_mul p0 (constEmbed_mem_valuationRing p0 _) hyO, residue_constEmbed, hπ, mul_one, map_one] at h3
    rw [h2, h3, constant_one₃, one_mul]
  obtain ⟨h1, h2⟩ := kummerCocycle_spec₂ hN0 hy hy0 (Geo_gm hgeo)
  have hgg : g = g' * (g'⁻¹ * g) := (mul_inv_cancel_left _ _).symm
  have hc' : ky y (g'⁻¹ * g) = c' := by
    have h3 : g y = kc (ky y (g'⁻¹ * g)) * y := by
      conv_lhs => rw [hgg]
      show g' ((g'⁻¹ * g) y) = _
      rw [h2, map_mul, ho', hg'y, gal_cyclotomic_fix_of_pow_two_mul_eq_one hodd hσ h1]
    exact constant_inj₂ (mul_right_cancel₀ hy0 (h3.symm.trans hgy))
  rw [hc'] at h2
  rw [hgg, (Lc_hl₂ c i).mul _ _ hg' (Geo_gm hgeo), hb i _ c' hgeo h2]
  congr 1
  show diagonalEntryUnit (X0⁻¹ * F.rhob g' * X0) i = _
  obtain ⟨e', he', hv'⟩ := F.v0z
  rw [hX, V_split F hσ hz, reductionGL_mul, diagonalEntryUnit_mul (Dgl_V₂ F c.par c.pN he hv hσ) (Dgl_V1 F hN0 hv hz)]
  congr 1
  apply Units.ext
  rw [coe_diagonalEntryUnit (Dgl_V1 F hN0 hv hz), reduced_root_of_unity_action_eq_diagonal F hN0 hv hz, Matrix.diagonal_apply_eq, Units.val_pow_eq_pow_val,
    coe_rootReductionUnit j hN0 hz]
end
end DworkFamily.M.MonodromyTraceIdentity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity
section
variable {N n u : ℕ}
theorem u_pow_n₂ (hpar : Par₂ N n u) : (u : ZMod N) ^ n = 1 := by
  rw [← hpar.ord]; exact pow_orderOf_eq_one _
theorem u_unit₂ (hpar : Par₂ N n u) : IsUnit (u : ZMod N) :=
  IsUnit.of_pow_eq_one (u_pow_n₂ hpar) hpar.np.pos.ne'
theorem u_coprime₂ (hpar : Par₂ N n u) : Nat.Coprime u N := (ZMod.isUnit_iff_coprime u N).1 (u_unit₂ hpar)
theorem sum_u₂ (hpar : Par₂ N n u) : ∑ j ∈ Finset.range n, (u : ZMod N) ^ j = 0 := by
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [u_pow_n₂ hpar, sub_self] at h1
  have h2 := hpar.unit 1 one_pos hpar.np.one_lt
  rw [pow_one] at h2
  exact (h2.mul_right_eq_zero).1 h1
theorem sum_zmod₂ [NeZero N] (hpar : Par₂ N n u) : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = ∑ k : ZMod N, -k := (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  rw [Finset.sum_neg_distrib] at h1
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by linear_combination h1
  obtain ⟨m, hm⟩ := hpar.odd
  have h3 : (2 : ZMod N) * ((m + 1 : ℕ) : ZMod N) = 1 := by
    have : ((2 * m + 1 : ℕ) : ZMod N) = 0 := by rw [← hm]; exact ZMod.natCast_self N
    push_cast at this ⊢
    linear_combination this
  calc ∑ k : ZMod N, k = ((m + 1 : ℕ) : ZMod N) * ((2 : ZMod N) * ∑ k : ZMod N, k) := by
        rw [← mul_assoc, mul_comm ((m + 1 : ℕ) : ZMod N), h3, one_mul]
    _ = 0 := by rw [h2, mul_zero]
theorem sum_lab_eq_zero [NeZero N] (hpar : Par₂ N n u) : ∑ k : ZMod N, lab N n u k = 0 := by
  have h : ∀ k : ZMod N, lab N n u k = k - (if MemPowersMod N n u k then k else 0) := fun k => by
    unfold lab
    by_cases h0 : k = 0
    · simp [h0]
    · by_cases h1 : MemPowersMod N n u k <;> simp [h0, h1]
  have himg : (Finset.univ.filter (MemPowersMod N n u)) = (Finset.range n).image (fun j => (u : ZMod N) ^ j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range, MemPowersMod]
    exact ⟨fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩, fun ⟨j, hj, hk⟩ => ⟨j, hj, hk.symm⟩⟩
  have hinj : Set.InjOn (fun j => (u : ZMod N) ^ j) (Finset.range n : Set ℕ) := by
    have h4 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [hpar.ord] at h4
    intro a ha b hb hab
    exact h4 (by simpa using ha) (by simpa using hb) hab
  rw [Finset.sum_congr rfl fun k _ => h k, Finset.sum_sub_distrib, sum_zmod₂ hpar, ← Finset.sum_filter, himg,
    Finset.sum_image hinj, sum_u₂ hpar, sub_zero]
theorem ab_sum₂ (hpar : Par₂ N n u) (b : ZMod N) : ∑ i, ab N n u b i = 0 := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  have hbij : Function.Bijective fun i : Fin N => ((i.val : ℕ) : ZMod N) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a c hac => ?_, by simp [ZMod.card]⟩
    have := congrArg ZMod.val hac
    simp only [ZMod.val_natCast] at this
    exact Fin.ext (by rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt c.2] at this)
  have h1 := hbij.sum_comp (fun k => lab N n u k)
  simp only [ab, Finset.sum_add_distrib, h1, sum_lab_eq_zero hpar, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ZMod.natCast_self, zero_mul, add_zero]
theorem ab_ne₂ (hpar : Par₂ N n u) {b : ZMod N} (hb : MemPowersMod N n u (-b)) (i : Fin N) : ab N n u b i ≠ 0 := by
  intro h
  obtain ⟨r, hr, hbr⟩ := hb
  have hun : IsUnit ((u : ZMod N) ^ r) := (u_unit₂ hpar).pow r
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have h1 : lab N n u (i.val : ZMod N) = (u : ZMod N) ^ r := by
    rw [← hbr]; exact eq_neg_of_add_eq_zero_left h
  unfold lab at h1
  split_ifs at h1 with hc
  · exact hun.ne_zero h1.symm
  · exact hc (Or.inr ⟨r, hr, h1⟩)
end
end DworkFamily.M.MonodromyTraceIdentity
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial IntermediateField
noncomputable section
namespace DworkFamily.M.MonodromyTraceIdentity
section
variable {N n u : ℕ}
theorem mem_gal_K0_of_apply_eq_pow (hpar : Par₂ N n u) {τ : G} (hτ : ∀ z : Qb, z ^ N = 1 → τ z = z ^ u) : τ ∈ Gal (K0 N n u) := by
  have hN : 0 < N := by have := hpar.three; omega
  haveI : Fact (1 < N) := ⟨by have := hpar.three; omega⟩
  have := (forall_mem_adjoin_smul_eq_self_iff ℚ
    (S := {y | ∃ z : Qb, z ^ N = 1 ∧ y = ∑ j ∈ Finset.range n, z ^ (u ^ j)}) τ).2 (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hy
      show τ _ = _
      rw [map_sum]
      have h1 : ∀ j ∈ Finset.range n, τ (z ^ (u ^ j)) = z ^ (u ^ (j + 1)) := fun j _ => by
        rw [map_pow, hτ z hz, ← pow_mul, ← pow_succ']
      rw [Finset.sum_congr rfl h1]
      have h2 := Finset.sum_range_succ (fun j => z ^ (u ^ j)) n
      have h3 := Finset.sum_range_succ' (fun j => z ^ (u ^ j)) n
      have h4 : z ^ (u ^ n) = z := by
        rw [← pow_val hN hz, Nat.cast_pow, u_pow_n₂ hpar, ZMod.val_one, pow_one]
      rw [h4] at h2
      rw [h2] at h3
      simp only [pow_zero, pow_one] at h3
      exact (add_right_cancel h3).symm)
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 this
theorem sig_exists₂ (hpar : Par₂ N n u) : ∃ σ : Fin n → G, ∀ i, σ i ∈ Gal (K0 N n u) ∧
    ActsOnRootsOfUnityByPow N (σ i) ((u : ZMod N) ^ i.val) ∧ ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val) := by
  have hN : 0 < N := by have := hpar.three; omega
  obtain ⟨τ, hτ⟩ := exists_tau hN (u_coprime₂ hpar)
  refine ⟨fun i => τ ^ i.val, fun i => ⟨pow_mem (mem_gal_K0_of_apply_eq_pow hpar hτ) _, fun z hz => ?_, tau_pow hτ _⟩⟩
  rw [← Nat.cast_pow, pow_val hN hz]
  exact tau_pow hτ _ z hz
theorem off_diag₂ (hpar : Par₂ N n u) {σ : Fin n → G} (hσ : ∀ i, ∀ z : Qb, z ^ N = 1 → σ i z = z ^ (u ^ i.val))
    {g : G} (hg : g ∈ Gal (cyc N)) {i k : Fin n} (hik : i ≠ k) : (σ i)⁻¹ * g * σ k ∉ Gal (cyc N) := by
  intro hx
  have hN : 0 < N := by have := hpar.three; omega
  haveI : NeZero N := ⟨hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb N
  have h1 := fix_root hx hζ.pow_eq_one
  have h2 : (σ i)⁻¹ (g (σ k ζ)) = ζ := h1
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, hσ i ζ hζ.pow_eq_one, hσ k ζ hζ.pow_eq_one,
    fix_root hg (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]), ← pow_val hN hζ.pow_eq_one,
    ← pow_val hN hζ.pow_eq_one (u ^ i.val)] at h2
  have h3 := hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2
  have h4 := ZMod.val_injective N h3
  rw [Nat.cast_pow, Nat.cast_pow] at h4
  have h5 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [hpar.ord] at h5
  exact hik (Fin.ext (h5 (by simp) (by simp) h4)).symm
end
end DworkFamily.M.MonodromyTraceIdentity
end
end
end
