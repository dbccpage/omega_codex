import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianConstruction.Part01
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisHomomorphism.TwistPrimitiveElement

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerRootField

open PadicSections.G.ThetaVarieties PadicSections.G.JacobianThetaData PadicSections.G.JacobianGoodData PadicSections.G.JacobianAssembly PadicSections.G.JacobianThetaDegree

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

def FrobeniusRootField₄ (Ls : IntermediateField K Ω) (q : ℕ) (hq : q ≠ 0) (hadd : ∀ x y : Ω, (x + y) ^ q = x ^ q + y ^ q) :
    IntermediateField K Ω where
  carrier := {a | a ^ q ∈ Ls}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, mul_pow] at *; exact mul_mem ha hb
  one_mem' := by simp only [Set.mem_ofPred_eq, one_pow]; exact one_mem _
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, hadd] at *; exact add_mem ha hb
  zero_mem' := by simp only [Set.mem_ofPred_eq, zero_pow hq]; exact zero_mem _
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, ← map_pow]; exact Ls.algebraMap_mem _
  inv_mem' x hx := by
    simp only [Set.mem_ofPred_eq, inv_pow] at *; exact inv_mem hx

theorem mem_Lq {Ls : IntermediateField K Ω} {q : ℕ} {hq : q ≠ 0} {hadd} {a : Ω} :
    a ∈ FrobeniusRootField₄ Ls q hq hadd ↔ a ^ q ∈ Ls := Iff.rfl

end

theorem s12 : JacobianConstructionTwelfthClause := by
  intro p K k Ω _ _ _ _ _ _ _ C D h hL m hm X a ha
  obtain ⟨hC0, hCf, hGn, hPv, hAc, hGv, hFr, hPc, hJ0, hJ2, hJ4, hEv, hJL, hJ5, hJc, hJ6, hJ6c, hJR, hJ8,
    hJ8L, hJ7a, hJ7b, hJ9, hJ10, hMv0, hJ12, hJ13⟩ := hL
  have hp := h.hp
  have hmd := h.md.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP K p := h.hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have H5 := fun (Y Z : C.Dv) (hY : Y ∈ B.DegreeZeroDivisors Ω C.F) (hZ : Z ∈ B.DegreeZeroDivisors Ω C.F) (L : IntermediateField K Ω) =>
    hJ5 p K k Ω hp h.hU C hmd L Y Z hY hZ
  set vX := vv D X with hvX
  have hX0 : vX ∈ B.DegreeZeroDivisors Ω C.F := underlyingDivisor_mem_degreeZero D X
  set L₁ := C.fl (m • vX) with hL₁
  have hmX : m • vX ∈ B.DegreeZeroDivisors Ω C.F := nsmul_mem hX0 m
  rw [divisorClassField_eq_underlyingDivisor, vv_map_nsmul] at *
  have htr : Algebra.trdeg K L₁ < Cardinal.aleph0 :=
    lt_of_le_of_lt (H5 _ _ hmX hmX ⊥).2.2.2.2.1 Cardinal.natCast_lt_aleph0
  obtain ⟨L'', hL'', hle, halg⟩ := (hC0 p K k Ω hp h.hU).2.2.1 L₁ L₁ htr htr
  have hXL : C.fl vX ≤ L'' := hJ12 p K k Ω hp h.hU C hmd L'' m vX hL'' hm hX0 (le_sup_left.trans hle)
  have hsup : L₁ ⊔ L₁ = L₁ := sup_idem _
  have halg1 : ∀ b ∈ C.fl vX, IsAlgebraic L₁ b := fun b hb => by
    have := halg b (hXL hb); rw [hsup] at this; exact this
  let Ls : IntermediateField K Ω := (separableClosure L₁ Ω).restrictScalars K
  have mem_ultrafilterRelationLattice : ∀ b, b ∈ Ls ↔ IsSeparable L₁ b := fun b => Iff.rfl
  have hq : ∀ j : ℕ, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.ne_zero
  let Lj : ℕ → IntermediateField K Ω := fun j =>
    FrobeniusRootField₄ Ls (p ^ j) (hq j) fun x y => add_pow_char_pow x y p j
  have mem_Lj : ∀ j b, b ∈ Lj j ↔ IsSeparable L₁ (b ^ p ^ j) := fun j b => Iff.rfl
  have sep_pow : ∀ (b : Ω) (n : ℕ), IsSeparable L₁ b → IsSeparable L₁ (b ^ n) := fun b n hb => by
    rw [← mem_separableClosure_iff] at hb ⊢; exact pow_mem hb n
  obtain ⟨S, hS⟩ := (H5 _ _ hX0 hX0 ⊥).1
  have hex : ∃ e : ℕ, ∀ s ∈ S, s ∈ Lj e := by
    have : ∀ s ∈ S, ∃ n : ℕ, IsSeparable L₁ (s ^ p ^ n) := fun s hs =>
      PadicSections.G.SeparablePrimitiveElementExistence.sep_pow hp (halg1 s (hS ▸ IntermediateField.subset_adjoin K _ hs))
    choose! n hn using this
    refine ⟨∑ s ∈ S, n s, fun s hs => ?_⟩
    rw [mem_Lj]
    obtain ⟨r, hr⟩ : ∃ r, ∑ s ∈ S, n s = n s + r :=
      ⟨_, (Nat.add_sub_of_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hs)).symm⟩
    rw [hr, pow_add, pow_mul]
    exact sep_pow _ _ (hn s hs)
  obtain ⟨e, he⟩ := hex
  have hXe : C.fl vX ≤ Lj e := by
    rw [← hS, IntermediateField.adjoin_le_iff]; exact fun s hs => he s hs
  have step : ∀ i j : ℕ, C.fl vX ≤ Lj (j + i) → C.fl ((p ^ i) • vX) ≤ Lj j := by
    intro i
    induction i with
    | zero => intro j hj; simpa using hj
    | succ i ih =>
      intro j hj
      have h1 := ih (j + 1) (by rw [show j + 1 + i = j + (i + 1) by ring]; exact hj)
      have hY : (p ^ i) • vX ∈ B.DegreeZeroDivisors Ω C.F := nsmul_mem hX0 _
      have h2 := (H5 _ _ hY hY (Lj j)).2.2.2.2.2.2 fun b hb => by
        have := h1 hb
        rw [mem_Lj] at this ⊢
        rw [← pow_mul, ← pow_succ']; exact this
      rwa [smul_smul, ← pow_succ'] at h2
  have hpe : C.fl ((p ^ e) • vX) ≤ Ls := by
    have := step e 0 (by simpa using hXe)
    intro b hb
    have := this hb
    rw [mem_Lj, pow_zero, pow_one] at this
    exact this
  have hcop : Nat.Coprime m (p ^ e) :=
    Nat.Coprime.pow_right e (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hm))
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have fl0 : C.fl (0 : C.Dv) = ⊥ := ((H5 0 0 (zero_mem _) (zero_mem _) ⊥).2.1 0 (zero_mem _)).2
  have flz : ∀ (n : ℤ) (Y : C.Dv), Y ∈ B.DegreeZeroDivisors Ω C.F → C.fl (n • Y) ≤ C.fl Y := by
    intro n Y hY
    have hneg : C.fl (-Y) ≤ C.fl Y := by
      have := (H5 0 Y (zero_mem _) hY ⊥).2.2.2.2.2.1
      rw [zero_sub, fl0, bot_sup_eq] at this; exact this
    induction n using Int.induction_on with
    | zero => rw [zero_smul, fl0]; exact bot_le
    | succ n ih =>
      have := (H5 ((n : ℤ) • Y) (-Y) (zsmul_mem hY _) (neg_mem hY) ⊥).2.2.2.2.2.1
      rw [sub_neg_eq_add, ← add_one_zsmul] at this
      exact this.trans (sup_le ih hneg)
    | pred n ih =>
      have := (H5 (-(n : ℤ) • Y) Y (zsmul_mem hY _) hY ⊥).2.2.2.2.2.1
      rw [show -(n : ℤ) • Y - Y = (-(n : ℤ) - 1) • Y by rw [sub_smul, one_smul]] at this
      exact this.trans (sup_le ih le_rfl)
  have hA : (m : ℤ) • vX ∈ B.DegreeZeroDivisors Ω C.F := zsmul_mem hX0 _
  have hB : (-v) • ((p ^ e : ℕ) : ℤ) • vX ∈ B.DegreeZeroDivisors Ω C.F := zsmul_mem (zsmul_mem hX0 _) _
  have eX : vX = u • ((m : ℤ) • vX) - (-v) • (((p ^ e : ℕ) : ℤ) • vX) := by
    rw [smul_smul, smul_smul, neg_mul, neg_smul, sub_neg_eq_add, ← add_smul]
    push_cast at huv ⊢
    rw [huv, one_smul]
  have hfl : C.fl vX ≤ Ls := by
    have h1 := (H5 _ _ (zsmul_mem hA u) hB ⊥).2.2.2.2.2.1
    rw [← eX] at h1
    refine h1.trans (sup_le ?_ ?_)
    · refine (flz u _ hA).trans ?_
      rw [natCast_zsmul]
      intro b hb
      exact (mem_ultrafilterRelationLattice b).2 (isSeparable_algebraMap (F := L₁) (⟨b, hb⟩ : L₁))
    · refine (flz (-v) _ (zsmul_mem hX0 _)).trans ?_
      rw [natCast_zsmul]
      exact hpe
  exact (mem_ultrafilterRelationLattice a).1 (hfl ha)

end PadicSections.G.FrobeniusPowerRootField
