import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
abbrev wq (m n : ℕ) : SymplecticIndex₂ (m + n) → ℤ := wtL (maximalParabolicCocharacter m n)
theorem wq_eq_ite_rho (a : SymplecticIndex₂ (m + n)) : wq m n a = if (ρ _ a : ℕ) < m then 1 else if m + n + n ≤ (ρ _ a : ℕ) then -1 else 0 := by
  rcases a with a | a <;> have := a.2 <;> simp only [wq, wtL, maximalParabolicCocharacter, ρ_l, ρ_r, Sum.elim_inl, Sum.elim_inr] <;>
    split_ifs <;> omega
theorem wtL_neg (lam : Fin n → ℤ) (a) : wtL (-lam) a = -wtL lam a := by cases a <;> simp [wtL]
def ωf (m n : ℕ) (a : SymplecticIndex₂ (m + n)) : SymplecticIndex₂ (m + n) := (ρ _).symm ⟨if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a, by have := (ρ _ a).2; split_ifs <;> omega⟩
theorem ρ_ωf (a) : (ρ _ (ωf m n a) : ℕ) = if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a := by simp [ωf]
theorem ρ_ext {a b : SymplecticIndex₂ n} (h : (ρ n a : ℕ) = ρ n b) : a = b := (ρ n).injective (Fin.ext h)
theorem ωf_inv : Function.Involutive (ωf m n) := fun a => ρ_ext (by
  have := (ρ _ a).2; simp only [ρ_ωf]; split_ifs <;> omega)
def ω (m n : ℕ) : Equiv.Perm (SymplecticIndex₂ (m + n)) := (ωf_inv (m := m) (n := n)).toPerm _
theorem ρ_ω (a) : (ρ _ (ω m n a) : ℕ) = if (ρ _ a : ℕ) < m then ρ _ a + (m + n + n) else
  if m + n + n ≤ (ρ _ a : ℕ) then ρ _ a - (m + n + n) else ρ _ a := ρ_ωf a
theorem ω_ω (a) : ω m n (ω m n a) = a := ωf_inv a
theorem ω_swap (a) : ω m n a.swap = (ω m n a).swap := ρ_ext (by
  have := (ρ _ a).2; simp only [ρ_ω, ρ_swap, Fin.val_rev]; split_ifs <;> omega)
theorem wq_omega_eq_neg (a) : wq m n (ω m n a) = -wq m n a := by
  have := (ρ _ a).2; simp only [wq_eq_ite_rho, ρ_ω]; split_ifs <;> omega
theorem ω_le {a b} (h : wq m n a = wq m n b) : ρ _ (ω m n a) ≤ ρ _ (ω m n b) ↔ ρ _ a ≤ ρ _ b := by
  have := (ρ _ a).2; have := (ρ _ b).2; simp only [wq_eq_ite_rho, ρ_ω, Fin.le_def] at *; split_ifs at * <;> omega
theorem ω_cons {a b} (h : wq m n a = wq m n b) : cons (ω m n a) (ω m n b) ↔ cons a b := by
  have := (ρ _ a).2; have := (ρ _ b).2; simp only [wq_eq_ite_rho, ρ_ω, cons] at *; split_ifs at * <;> omega
theorem wq_antitone_rho {a b} (h : ρ _ a ≤ ρ _ b) : wq m n b ≤ wq m n a := by
  simp only [wq_eq_ite_rho, Fin.le_def] at *; split_ifs at * <;> omega
theorem et_ρ (a : SymplecticIndex₂ n) : et v a = (-1) ^ (n + 1 + ρ n a) := by
  rcases a with a | a
  · simp [et, LocalHarmonicAnalysis.GelfandKazhdan.dd, sg, ρ_l]
  · have := a.2
    rw [ρ_r, show n + 1 + (n + n - (a + 1)) = n + a + 2 * (n - a - 1) + 2 by omega]
    simp [et, LocalHarmonicAnalysis.GelfandKazhdan.dd, sg, pow_add, pow_mul]
def IsMonomialWithLongPerm (r : Sp (m + n) (Fv F v)) : Prop := ∀ a, Sg r a (ω m n a)
variable {r u : Sp (m + n) (Fv F v)}
theorem IsMonomialWithLongPerm.inv (h : IsMonomialWithLongPerm r) : IsMonomialWithLongPerm r⁻¹ := fun a => by simpa [ω_ω] using (h (ω m n a)).inv
theorem IsMonomialWithLongPerm.N (h : IsMonomialWithLongPerm r) (hu : u ∈ MaximalParabolicRadical₂ v m n) : r * u * r⁻¹ ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := mem_uSp.2 fun a b e =>
  mon_one h (mem_uSp.1 hu _ _ (by rw [wtL_neg, wtL_neg] at e; have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.N' (h : IsMonomialWithLongPerm r) (hu : u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n)) : r * u * r⁻¹ ∈ MaximalParabolicRadical₂ v m n := mem_uSp.2 fun a b e =>
  mon_one h (mem_uSp.1 hu _ _ (by rw [wtL_neg, wtL_neg]; have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.M (h : IsMonomialWithLongPerm r) (hu : u ∈ MaximalParabolicLevi v m n) : r * u * r⁻¹ ∈ MaximalParabolicLevi v m n := mem_leviSp.2 fun a b e =>
  (mon_ne h _ _ _).2 (mem_leviSp.1 hu _ _ (by have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega))
theorem IsMonomialWithLongPerm.U (h : IsMonomialWithLongPerm r) (hu : u ∈ BorelUnipotentSp _ v) (hm : u ∈ MaximalParabolicLevi v m n) : r * u * r⁻¹ ∈ BorelUnipotentSp _ v := mem_borelUnipotentSp.2 fun a b e => by
  by_cases c : wq m n b = wq m n a
  · exact mon_one h (mem_borelUnipotentSp.1 hu _ _ ((ω_le c).2 e))
  · rw [mem_leviSp.1 (h.M hm) a b (Ne.symm c), one_apply_ne (by rintro rfl; simp at c)]
theorem ex_r : ∃ r : Sp (m + n) (Fv F v), IsMonomialWithLongPerm r ∧ (∀ a, ‖r.val a (ω m n a)‖ = 1) ∧
    ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → genericCharacterArg 2⁻¹ (r * u * r⁻¹) = genericCharacterArg 2⁻¹ u := by
  let c : ℤ → Fv F v := fun z => if z = -1 then (-1) ^ m else 1
  have cc : ∀ z, c z * c z = 1 := fun z => by simp only [c]; split_ifs <;> simp [← mul_pow]
  obtain ⟨r, hr⟩ := exists_mon (v := v) (ω m n) ω_swap (fun a => LocalHarmonicAnalysis.GelfandKazhdan.dd v _ a * LocalHarmonicAnalysis.GelfandKazhdan.dd v _ (ω m n a) * c (wq m n a))
    fun a => by
      have e : et v (ω m n a) * (c (wq m n a) * c (wq m n a.swap)) = et v a := by
        have := (ρ _ a).2
        rw [et_ρ, et_ρ, show wq m n a.swap = -wq m n a from doubledWeight_swap _ a, ρ_ω, wq_eq_ite_rho]
        split_ifs with h1 h2
        · simp [c, pow_add, mul_assoc, ← mul_pow]
        · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
          simp [c, hk, pow_add, ← mul_pow]; ring_nf; rw [pow_mul' _ n 3, show (-1 : Fv F v) ^ 3 = -1 by ring]
        · simp [c]
      have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) a.swap
      rw [ω_swap]; unfold et at e; grind
  have h : IsMonomialWithLongPerm r := fun a => (hr a).1
  have sq : ∀ a, r.val a (ω m n a) * r.val a (ω m n a) = 1 := fun a => by
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) (ω m n a); have := cc (wq m n a)
    rw [(hr a).2]; grind
  refine ⟨r, h, fun a => by rcases mul_self_eq_one_iff.1 (sq a) with e | e <;> simp [e], fun u hu hm => ?_⟩
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul_genericArgument hu, two_mul_genericArgument (h.U hu hm), ← Equiv.sum_comp (ω m n) (fun a => ∑ b, if cons a b then _ * u.val a b else 0)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (ω m n) (fun b => if cons _ b then _ * u.val _ b else 0)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [monomial_conj_val h]
  by_cases e : wq m n a = wq m n b
  · simp only [ω_cons e]
    split_ifs
    · rw [inv_eq_of_mul_eq_one_left (sq b), (hr a).2, (hr b).2, e]
      have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) b; have := cc (wq m n b)
      grind
    · rfl
  · simp [mem_leviSp.1 hm (ω m n a) (ω m n b) (by have := wq_omega_eq_neg a; have := wq_omega_eq_neg b; simp only [wq] at *; omega)]
variable (v m n) in
def rs : Sp (m + n) (Fv F v) := (ex_r (v := v)).choose
theorem Mo_rs : IsMonomialWithLongPerm (rs v m n) := ex_r.choose_spec.1
theorem argN_rs_conj : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → genericCharacterArg 2⁻¹ (rs v m n * u * (rs v m n)⁻¹) = genericCharacterArg 2⁻¹ u := ex_r.choose_spec.2.2
theorem rs_mem_Kv : rs v m n ∈ Kv _ v := mem_integralSp_iff.2 fun a b => by
  by_cases e : b = ω m n a
  · exact e ▸ (ex_r.choose_spec.2.1 a).le
  · simp [Mo_rs a b e]
theorem longWeylElementProperties_rs_inv : LongWeylElementProperties v m n (rs v m n)⁻¹ := by
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu hm => ?_⟩ <;> rw [inv_inv]
  exacts [Mo_rs.N hu, Mo_rs.N' hu, ⟨Mo_rs.U hu hm, argN_rs_conj u hu hm⟩]
theorem explicit_longWeylElement_holds : LocalCoefficients.W0 := fun F _ _ v m n => Classical.epsilon_spec ⟨_, longWeylElementProperties_rs_inv⟩
theorem isClosed_NQ : IsClosed (MaximalParabolicRadical₂ v m n : Set (Sp (m + n) (Fv F v))) := uSp_closed _
instance : LocallyCompactSpace (MaximalParabolicRadical₂ v m n) := locallyCompactSpace_closed_subgroup isClosed_NQ
theorem explicit_unipotentHaarMeasure_holds : LocalCoefficients.UnipotentHaarMeasure := fun F _ _ v m n =>
  normalizedHaar_spec_of_isCompact_isOpen (B := {g : MaximalParabolicRadical₂ v m n | g.1 ∈ Kv _ v}) (isClosed_NQ.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv _ v)⟩
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ}
variable {x u w l : Sp (m + n) (Fv F v)}
theorem rtE_one_entry_ne_zero {k : ℕ} {a b : SymplecticIndex₂ k} (h : a ≠ b) : (rtE h (1 : Fv F v)).val a b ≠ 0 := by
  rw [rootElement_val₂, one_apply_ne h, if_pos ⟨rfl, rfl⟩]
  split_ifs with e
  · rw [e.1, LocalHarmonicAnalysis.GelfandKazhdan.symplecticSign_swap₂]; have := symplecticSign_mul_self₂ (v := v) b
    simp only [neg_mul, this]; norm_num
  · simp
theorem entry_eq_zero_of_col_weight_one {k : ℕ} {lam : Fin k → ℤ} (hl : ∀ a, wtL lam a ≤ 1) {x : Sp k (Fv F v)}
    (h : ∀ u ∈ localUnipotentRadicalSp v lam, x⁻¹ * u * x ∈ localUnipotentRadicalSp v lam) {a b} (hb : wtL lam b = 1) (ha : wtL lam a ≠ 1) : x.val a b = 0 := by
  have ne : b ≠ a := by rintro rfl; exact ha hb
  have l := hl a
  have hu : rtE ne (1 : Fv F v) ∈ localUnipotentRadicalSp v lam := mem_uSp.2 fun i j e => by
    rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero]
    · rintro ⟨rfl, rfl⟩; simp only [doubledWeight_swap] at e; omega
    · rintro ⟨rfl, rfl⟩; omega
  have e := congrArg (fun g : Sp k (Fv F v) => g.val b b) (show rtE ne 1 * x = x * (x⁻¹ * rtE ne 1 * x) by group)
  have e' : (x * (x⁻¹ * rtE ne 1 * x)).val b b = x.val b b := by
    rw [mul_val, mul_apply, Finset.sum_congr rfl (g := fun c => x.val b c * (1 : Matrix _ _ (Fv F v)) c b)
      (fun c _ => by rw [mem_uSp.1 (h _ hu) c b (hb ▸ hl c)]), ← mul_apply, Matrix.mul_one]
  beta_reduce at e
  rw [e', mul_val, mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨ne.symm, Finset.mem_univ a⟩),
    mem_uSp.1 hu b b le_rfl, one_apply_eq, one_mul, Finset.sum_eq_zero, add_zero, add_eq_left] at e
  · exact (mul_eq_zero.1 e).resolve_left (rtE_one_entry_ne_zero ne)
  · intro c hc
    simp only [Finset.mem_erase] at hc
    rw [rootElement_val₂, one_apply_ne hc.2.1.symm, if_neg (by simp [hc.1]), if_neg, add_zero, add_zero, zero_mul]
    rintro ⟨e1, rfl⟩; exact hc.1 (by rw [e1]; simp)
theorem entry_eq_zero_of_row_weight_neg_one {k : ℕ} {lam : Fin k → ℤ} (hl : ∀ a, wtL lam a ≤ 1) {x : Sp k (Fv F v)}
    (h : ∀ u ∈ localUnipotentRadicalSp v lam, x⁻¹ * u * x ∈ localUnipotentRadicalSp v lam) {a b} (ha : wtL lam a = -1) (hb : wtL lam b ≠ -1) : x.val a b = 0 := by
  have t : BlockTriangular x.val fun a => if wtL lam a = 1 then (0 : ℕ) else 1 := fun i j e => by
    refine entry_eq_zero_of_col_weight_one hl h ?_ ?_ <;> (dsimp only at e; split_ifs at e <;> simp_all)
  have i : x.val * (x⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel x)
  let _ := invertibleOfRightInverse _ _ i
  have t' := blockTriangular_inv_of_blockTriangular t
  rw [inv_eq_right_inv i] at t'
  have := t' (i := b.swap) (j := a.swap) (by simp only [doubledWeight_swap]; rw [if_pos (by omega), if_neg (by omega)]; simp)
  by_contra c
  exact inv_ne.2 (by simpa using c) this
theorem neg_one_le_wq_and_wq_le_one (a) : -1 ≤ wq m n a ∧ wq m n a ≤ 1 := by rw [wq_eq_ite_rho]; split_ifs <;> simp
theorem LongWeylElementProperties.lev (h : LongWeylElementProperties v m n w) : rs v m n * w ∈ MaximalParabolicLevi v m n := by
  have h1 : ∀ u ∈ localUnipotentRadicalSp v (maximalParabolicCocharacter m n), (rs v m n * w)⁻¹ * u * (rs v m n * w) ∈ localUnipotentRadicalSp v (maximalParabolicCocharacter m n) := fun u hu => by
    simpa [mul_assoc] using h.2.1 _ (Mo_rs.inv.N hu)
  have h2 : ∀ u ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n), (rs v m n * w)⁻¹ * u * (rs v m n * w) ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := fun u hu => by
    simpa [mul_assoc] using h.1 _ (Mo_rs.inv.N' hu)
  have l1 : ∀ a, wtL (maximalParabolicCocharacter m n) a ≤ 1 := fun a => (neg_one_le_wq_and_wq_le_one a).2
  have l2 : ∀ a, wtL (-maximalParabolicCocharacter m n) a ≤ 1 := fun a => by have := (neg_one_le_wq_and_wq_le_one a).1; rw [wtL_neg]; simp only [wq] at this; omega
  refine mem_leviSp.2 fun a b e => ?_
  have := neg_one_le_wq_and_wq_le_one a; have := neg_one_le_wq_and_wq_le_one b
  simp only [wq] at *
  by_cases c : wtL (maximalParabolicCocharacter m n) b = 1
  · exact entry_eq_zero_of_col_weight_one l1 h1 c (by omega)
  by_cases c : wtL (maximalParabolicCocharacter m n) b = -1
  · exact entry_eq_zero_of_col_weight_one l2 h2 (by rw [wtL_neg]; omega) (by rw [wtL_neg]; omega)
  by_cases c : wtL (maximalParabolicCocharacter m n) a = -1
  · exact entry_eq_zero_of_row_weight_neg_one l1 h1 c (by omega)
  · exact entry_eq_zero_of_row_weight_neg_one l2 h2 (by rw [wtL_neg]; omega) (by rw [wtL_neg]; omega)
theorem localUnipotentRadicalSp_lB_eq_NS {k : ℕ} : localUnipotentRadicalSp v (lB k) = BorelUnipotentSp k v := by rw [BorelUnipotentSp, ← weight_borelCocharacter]
theorem B_conj {k : ℕ} {p u : Sp k (Fv F v)} (hp : p ∈ parabolicSp v (lB k)) (hu : u ∈ BorelUnipotentSp k v) : p * u * p⁻¹ ∈ BorelUnipotentSp k v := by
  rw [← localUnipotentRadicalSp_lB_eq_NS] at *; exact u_conj hp hu
theorem rtE_mem_MQ {a b : SymplecticIndex₂ (m + n)} (h : a ≠ b) (e : wq m n a = wq m n b) (c : Fv F v) : rtE h c ∈ MaximalParabolicLevi v m n :=
  mem_leviSp.2 fun i j d => by
    rw [rootElement_val₂, if_neg, if_neg, add_zero, add_zero, one_apply_ne (by rintro rfl; simp at d)]
    · rintro ⟨rfl, rfl⟩; simp only [doubledWeight_swap, wq] at *; omega
    · rintro ⟨rfl, rfl⟩; exact d e
theorem borel (hx : x ∈ MaximalParabolicLevi v m n) (h : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → x⁻¹ * u * x ∈ BorelUnipotentSp _ v) : x ∈ parabolicSp v (lB _) := by
  obtain ⟨s, hs, p, hp, q, hq, e⟩ := exists_bruhat_decomposition_leviSp _ (lB _) (lB _) ⟨x, hx⟩
  obtain ⟨π, ε, sp⟩ := SPerm.sp hs
  have e : x = p.1 * s.1 * q.1 := congrArg Subtype.val e
  have hp : p.1 ∈ parabolicSp v (lB _) := hp
  have hq : q.1 ∈ parabolicSp v (lB _) := hq
  have h' : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → s.1⁻¹ * u * s.1 ∈ BorelUnipotentSp _ v := fun u hu hm => by
    have := B_conj hq (h _ (B_conj hp hu) (mul_mem (mul_mem p.2 hm) (inv_mem p.2)))
    simpa [e, mul_assoc] using this
  have bl : ∀ a, wq m n a = wq m n (π a) := fun a => by_contra fun c =>
    sp.ne a (by simpa [sp.2] using mem_leviSp.1 s.2 a (π a) c)
  have mo : StrictMono fun i => ρ _ (π ((ρ _).symm i)) := fun i j lt => by
    obtain ⟨a, rfl⟩ := (ρ _).surjective i
    obtain ⟨b, rfl⟩ := (ρ _).surjective j
    have ne : a ≠ b := by rintro rfl; simp at lt
    simp only [Equiv.symm_apply_apply]
    refine lt_of_le_of_ne ?_ (by simpa using ne)
    by_cases c : wq m n a = wq m n b
    · refine rank_le_of_mem_borelUnipotentSp (h' _ (rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 lt) 1) (rtE_mem_MQ ne c 1)) fun z => rtE_one_entry_ne_zero (v := v) ne ?_
      have := sp.conj (s.1⁻¹ * rtE ne 1 * s.1) a b
      rw [z] at this; simpa [mul_assoc] using this
    · by_contra d
      have := wq_antitone_rho (not_le.1 d).le; have := wq_antitone_rho lt.le; have := bl a; have := bl b; omega
  have id : ∀ a, π a = a := fun a => by simpa using strict_id mo (ρ _ a)
  refine e ▸ mul_mem (mul_mem hp (mem_parabolicSp.2 fun a b d => ?_)) hq
  rw [sp.2, id, if_neg (by rintro rfl; simp at d)]
theorem LongWeylElementProperties.dec (h : LongWeylElementProperties v m n w) : ∃ z ∈ MaximalParabolicLevi v m n, (∀ l ∈ MaximalParabolicLevi v m n, z * l = l * z) ∧
    ∃ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n ∧ w = (rs v m n)⁻¹ * z * u := by
  have hx := LongWeylElementProperties.lev h
  set x := rs v m n * w with ex
  have k : ∀ u ∈ BorelUnipotentSp _ v, u ∈ MaximalParabolicLevi v m n → x⁻¹ * u * x ∈ BorelUnipotentSp _ v ∧ genericCharacterArg 2⁻¹ (x⁻¹ * u * x) = genericCharacterArg 2⁻¹ u := fun u hu hm => by
    have a := Mo_rs.inv.U hu hm
    have b := Mo_rs.inv.M hm
    have c := argN_rs_conj _ a b
    have := h.2.2 _ a b
    rw [← c] at this
    simpa [ex, mul_assoc] using this
  have hb := borel hx fun u a b => (k u a b).1
  have hz := leviProjection_mem_leviSp hb
  have hu := pj_inv_mul_mem_uSp hb
  rw [localUnipotentRadicalSp_lB_eq_NS] at hu
  set z := pj (lB _) x
  have dz : ∀ a b, a ≠ b → z.val a b = 0 := fun a b e => mem_leviSp.1 hz a b (by rw [weight_borelCocharacter]; exact borelWeight_injective.ne e)
  have sz : ∀ a, Sg z a ((Equiv.refl _) a) := fun a b e => dz a b e.symm
  have zM : z ∈ MaximalParabolicLevi v m n := mem_leviSp.2 fun a b e => dz a b (by rintro rfl; simp at e)
  have st : ∀ a b, cons a b → wq m n a = wq m n b → z.val a a = z.val b b := fun a b c e => by
    have lt := (cons_iff.1 c).1
    have ne : a ≠ b := by rintro rfl; simp at lt
    have i : ∀ a, z.val a.swap a.swap = (z.val a a)⁻¹ := fun a => by
      have := (sz a).one
      rw [symplectic_inv_apply, Equiv.refl_apply, WhittakerFunctionals.symplecticSign_mul_self₂, one_mul] at this
      exact eq_inv_of_mul_eq_one_right this
    have cj : z * rtE ne 1 * z⁻¹ = rtE ne (z.val a a * (z.val b b)⁻¹) := Subtype.ext (Matrix.ext fun s t => by
      have : z.val t t ≠ 0 := (sz t).ne
      rw [monomial_conj_val sz, Equiv.refl_apply, Equiv.refl_apply, rootElement_val₂, rootElement_val₂]
      simp only [mul_add, add_mul]
      congr 1
      · congr 1
        · by_cases d : s = t
          · subst d; simp [this]
          · simp [one_apply_ne d]
        · split_ifs with d
          · rw [d.1, d.2, mul_one]
          · simp
      · split_ifs with d
        · rw [d.1, d.2, i, i, inv_inv]; ring
        · simp)
    have r1 := rootElement_mem_unipotentRadicalSp ne (ρ_lt.1 lt) (1 : Fv F v)
    have := (k _ (B_conj (leviSp_le _ hz) r1) (mul_mem (mul_mem zM (rtE_mem_MQ ne e 1)) (inv_mem zM))).2
    rw [show x⁻¹ * (z * rtE ne 1 * z⁻¹) * x = (z⁻¹ * x)⁻¹ * rtE ne 1 * (z⁻¹ * x) by group,
      genericCharacterArg_mul _ (mul_mem (inv_mem hu) r1) hu, genericCharacterArg_mul _ (inv_mem hu) r1, genericCharacterArg_inv _ hu, cj, genericArgument_rootElement ne lt,
      genericArgument_rootElement ne lt, if_pos (show (ρ _ b : ℕ) = _ from c)] at this
    have := diagonalSign_mul_self (v := v) a; have := diagonalSign_mul_self (v := v) b; have : z.val b b ≠ 0 := (sz b).ne
    have : z.val a a * (z.val b b)⁻¹ = 1 := by grind
    exact (mul_inv_eq_one₀ ‹_›).1 this
  have ch : ∀ (j : ℕ) a b, (ρ _ b : ℕ) = ρ _ a + j → wq m n a = wq m n b → z.val a a = z.val b b := fun j => by
    induction j with
    | zero => intro a b e _; rw [ρ_ext e]
    | succ j ih =>
      intro a b e d
      let c := (ρ (m + n)).symm ⟨ρ _ a + 1, by have := (ρ (m + n) b).2; omega⟩
      have rc : (ρ _ c : ℕ) = ρ _ a + 1 := by simp [c]
      have := wq_antitone_rho (a := a) (b := c) (by rw [Fin.le_def]; omega)
      have := wq_antitone_rho (a := c) (b := b) (by rw [Fin.le_def]; omega)
      exact (st a c rc (by omega)).trans (ih c b (by omega) (by omega))
  refine ⟨z, zM, fun l hl => Subtype.ext (Matrix.ext fun a b => ?_), _, hu, mul_mem (inv_mem zM) hx, by simp [ex, mul_assoc]⟩
  rw [(sz a).row, mul_val, mul_apply, Finset.sum_eq_single b (fun c _ e => by rw [dz c b e, mul_zero]) (by simp),
    Equiv.refl_apply, mul_comm]
  by_cases e : wq m n a = wq m n b
  · rcases le_total (ρ _ a : ℕ) (ρ _ b) with d | d <;> obtain ⟨j, d⟩ := Nat.exists_eq_add_of_le d
    · rw [ch j a b d e]
    · rw [ch j b a d e.symm]
  · simp [mem_leviSp.1 hl a b e]
theorem w0u : LocalCoefficients.W0u := fun F _ _ v m n w w' h h' => by
  obtain ⟨z, a, b, u, c, d, rfl⟩ := LongWeylElementProperties.dec h
  obtain ⟨z', a', b', u', c', d', rfl⟩ := LongWeylElementProperties.dec h'
  have e : ∀ l ∈ MaximalParabolicLevi v m n, z⁻¹ * z' * l = l * (z⁻¹ * z') := fun l hl => by
    have := b l hl
    rw [mul_assoc, b' l hl, ← mul_assoc, ← mul_assoc, show z⁻¹ * l = l * z⁻¹ by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, this]; simp]
  refine ⟨_, mul_mem (inv_mem a) a', e, _, mul_mem (inv_mem c) c', mul_mem (inv_mem d) d', ?_⟩
  rw [mul_assoc _ u, ← e u d]; group
theorem LongWeylElementProperties.M (h : LongWeylElementProperties v m n w) : l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n := by
  have hx := LongWeylElementProperties.lev h
  rw [show w⁻¹ * l * w = (rs v m n * w)⁻¹ * (rs v m n * l * (rs v m n)⁻¹) * (rs v m n * w) by group,
    Subgroup.mul_mem_cancel_right _ hx, Subgroup.mul_mem_cancel_left _ (inv_mem hx)]
  exact ⟨Mo_rs.M, fun a => by simpa [mul_assoc] using Mo_rs.inv.M a⟩
theorem LongWeylElementProperties.M' (h : LongWeylElementProperties v m n w) (hl : l ∈ MaximalParabolicLevi v m n) : w * l * w⁻¹ ∈ MaximalParabolicLevi v m n := (LongWeylElementProperties.M h).2 (by simpa [mul_assoc] using hl)
theorem LongWeylElementProperties.U (h : LongWeylElementProperties v m n w) (hm : l ∈ MaximalParabolicLevi v m n) (hu : w⁻¹ * l * w ∈ BorelUnipotentSp _ v) : l ∈ BorelUnipotentSp _ v := by
  have hm' := (LongWeylElementProperties.M h).1 hm
  obtain ⟨z, a, b, u, c, d, rfl⟩ := LongWeylElementProperties.dec h
  have k := mul_mem (mul_mem d hm') (inv_mem d)
  have := Mo_rs.inv.U (mul_mem (mul_mem c hu) (inv_mem c)) k
  have e := b _ k
  rw [← mul_inv_eq_iff_eq_mul] at e
  rw [← e] at this
  simpa [mul_assoc] using this
theorem LongWeylElementProperties.N (h : LongWeylElementProperties v m n w) (hu : u ∈ MaximalParabolicRadical₂ v m n) : w * u * w⁻¹ ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter m n) := by
  have := Mo_rs.inv.N (u_conj (leviSp_le _ (LongWeylElementProperties.lev h)) hu)
  simpa [mul_assoc] using this
end LocalCoefficients.SymplecticLocalCoefficient
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
abbrev SymplecticParabolicBlock (v : Pl F) (m n : ℕ) := parabolicSp v (maximalParabolicCocharacter m n)
abbrev SymplecticGroupBlockSum (v : Pl F) (m n : ℕ) := Sp (m + n) (Fv F v)
structure LongWeylNormalisesLevi (w : SymplecticGroupBlockSum v m n) : Prop where
  p : LongWeylElementProperties v m n w
  mM : ∀ l, l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n
  mU : ∀ u ∈ MaximalParabolicLevi v m n, w⁻¹ * u * w ∈ BorelUnipotentSp (m + n) v → u ∈ BorelUnipotentSp (m + n) v
theorem wt_mono (a b : SymplecticIndex₂ (m + n)) (h : wtB (m + n) a ≤ wtB (m + n) b) : wtL (maximalParabolicCocharacter m n) a ≤ wtL (maximalParabolicCocharacter m n) b := by
  rcases a with a | a <;> rcases b with b | b <;> have := a.2 <;> have := b.2 <;>
    simp only [wtB, wtL, maximalParabolicCocharacter, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> split_ifs <;> omega
theorem N_le : MaximalParabolicRadical₂ v m n ≤ BorelUnipotentSp (m + n) v := fun g h => mem_unipotentRadicalSp.2 fun a b e => mem_uSp.1 h a b (wt_mono a b e)
theorem V_le : BorelUnipotentSp (m + n) v ≤ SymplecticParabolicBlock v m n := fun g h => mem_parabolicSp.2 fun a b e => by
  have : ¬ wtB (m + n) b ≤ wtB (m + n) a := fun c => (wt_mono b a c).not_gt e
  rw [mem_unipotentRadicalSp.1 h a b (by omega), one_apply_ne (by rintro rfl; omega)]
theorem opp {k} {lam : Fin k → ℤ} {g : Sp k (Fv F v)} (h : g ∈ localUnipotentRadicalSp v (-lam)) (h' : g ∈ parabolicSp v lam) : g = 1 :=
  Subtype.ext (Matrix.ext fun a b => by
    by_cases e : wtL lam a < wtL lam b
    · rw [mem_parabolicSp.1 h' a b e]; exact (one_apply_ne (by rintro rfl; omega)).symm
    · exact mem_uSp.1 h a b (by rw [doubledWeight_neg, doubledWeight_neg]; omega))
theorem pj_lamQ_mem_NS {u} (h : u ∈ BorelUnipotentSp (m + n) v) : pj (maximalParabolicCocharacter m n) u ∈ BorelUnipotentSp (m + n) v := by
  have := pj_mem_uSp_of_mem_uSp (lam' := lB (m + n)) (V_le h) (by rwa [localUnipotentRadicalSp, weight_borelCocharacter])
  rwa [localUnipotentRadicalSp, weight_borelCocharacter] at this
def ee (ψ : AddChar (Fv F v) Circle) {k} (g : Sp k (Fv F v)) : ℂ := ψ (genericCharacterArg 2⁻¹ g)
theorem ee_mul_of_mem_NS {k} {a b : Sp k (Fv F v)} (ha : a ∈ BorelUnipotentSp k v) (hb : b ∈ BorelUnipotentSp k v) : ee ψ (a * b) = ee ψ a * ee ψ b := by
  rw [ee, genericCharacterArg_mul _ ha hb, AddChar.map_add_eq_mul, Circle.coe_mul]; rfl
theorem ee_ne_zero₃ {k} (a : Sp k (Fv F v)) : ee ψ a ≠ 0 := Circle.coe_ne_zero _
theorem unipotentCharacter_one₂ {k} : ee ψ (1 : Sp k (Fv F v)) = 1 := by simp [ee]
theorem ee_conj_of_mem_NS {k} {a b : Sp k (Fv F v)} (ha : a ∈ BorelUnipotentSp k v) (hb : b ∈ BorelUnipotentSp k v) : ee ψ (a⁻¹ * b * a) = ee ψ b := by
  have := ee_mul_of_mem_NS (ψ := ψ) (inv_mem ha) ha
  rw [inv_mul_cancel, unipotentCharacter_one₂] at this
  rw [ee_mul_of_mem_NS (mul_mem (inv_mem ha) hb) ha, ee_mul_of_mem_NS (inv_mem ha) hb, mul_right_comm, ← this, one_mul]
theorem isLocallyConstant_ee₂ (hc : Continuous ψ) {k} : IsLocallyConstant (ee ψ : Sp k (Fv F v) → ℂ) :=
  (char_lc hc).comp_continuous (continuous_genericCharacterArg 2⁻¹)
theorem exV (k) (C : Set (Sp k (Fv F v))) (hC : IsCompact C) (h : C ⊆ BorelUnipotentSp k v) :
    ∃ J : Subgroup (Sp k (Fv F v)), J ≤ BorelUnipotentSp k v ∧ IsCompact (J : Set (Sp k (Fv F v))) ∧ C ⊆ J := by
  have ex := exh (φ := MonoidHom.id (Sp k (Fv F v))) IsClosedEmbedding.id (lB k)
  rw [show (localUnipotentRadicalSp v (lB k)).comap (MonoidHom.id _) = BorelUnipotentSp k v by rw [BorelUnipotentSp, ← weight_borelCocharacter]; rfl] at ex
  exact ex C hC h
theorem big_NS (k) : GeometricLemmaDoubleCoset.Big (BorelUnipotentSp k v) := big_of (unipotentRadicalSp_closed _) (exV k)
instance dN_haar : (dN v m n).IsHaarMeasure :=
  (normalizedHaar_spec_of_isCompact_isOpen (H := MaximalParabolicRadical₂ v m n) ((unipotentRadicalSp_closed (wtL (maximalParabolicCocharacter m n))).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv (m + n) v)⟩).1
def cN {u} (h : u ∈ BorelUnipotentSp (m + n) v) : MaximalParabolicRadical₂ v m n ≃ₜ* MaximalParabolicRadical₂ v m n :=
  cA _ u (fun x hx => by simpa using u_conj (inv_mem (V_le h)) hx) fun x hx => u_conj (V_le h) hx
theorem dN_map_conj {u} (h : u ∈ BorelUnipotentSp (m + n) v) : (dN v m n).map (cN h) = dN v m n := by
  have := (cN h).isHaarMeasure_map (dN v m n)
  have e := Measure.isMulLeftInvariant_eq_smul ((dN v m n).map (cN h)) (dN v m n)
  obtain ⟨J, ⟨a, b, U, hU, c⟩, d⟩ := big_NS _ {u} isCompact_singleton (Set.singleton_subset_iff.2 h)
  have d : u ∈ J := d rfl
  let K : Set (MaximalParabolicRadical₂ v m n) := {y | y.1 ∈ J}
  have k1 : IsCompact K := (unipotentRadicalSp_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage b
  have k2 : K ∈ 𝓝 1 := mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (x := (1 : MaximalParabolicRadical₂ v m n)) hU)
    fun y hy => c _ hy (N_le y.2)
  have k := congrArg (· K) e
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at k
  rw [Measure.map_apply (show Measurable (cN h) from (cN h).continuous.measurable) k1.measurableSet, show cN h ⁻¹' K = K from Set.ext fun y => by
    show u⁻¹ * y.1 * u ∈ J ↔ y.1 ∈ J
    rw [J.mul_mem_cancel_right d, J.mul_mem_cancel_left (inv_mem d)]] at k
  rw [e, show Measure.haarScalarFactor _ _ = 1 from ENNReal.coe_inj.1 ((ENNReal.mul_left_inj
    (Measure.measure_pos_of_mem_nhds _ k2).ne' k1.measure_lt_top.ne).1 (k.symm.trans (by simp))), one_smul]
theorem int_conj {u} (h : u ∈ BorelUnipotentSp (m + n) v) (y0 : MaximalParabolicRadical₂ v m n) (φ : MaximalParabolicRadical₂ v m n → ℂ) :
    ∫ y, φ (y0 * cN h y) ∂dN v m n = ∫ y, φ y ∂dN v m n := by
  rw [← integral_mul_left_eq_self φ y0]
  exact (show MeasurePreserving (cN h).toHomeomorph.toMeasurableEquiv _ _ from
    ⟨(cN h).continuous.measurable, dN_map_conj h⟩).integral_comp' fun y => φ (y0 * y)
def SupportedInBigCell (f : SymplecticGroupBlockSum v m n → ℂ) : Prop := ∃ C : Set (MaximalParabolicRadical₂ v m n), IsCompact C ∧ ∀ g, f g ≠ 0 →
  ∃ p ∈ SymplecticParabolicBlock v m n, ∃ u ∈ C, g = p * (w0 v m n)⁻¹ * u.1
variable (ψ) in
def JacquetIntegral₂ (f : SymplecticGroupBlockSum v m n → ℂ) : ℂ := ∫ u, f ((w0 v m n)⁻¹ * u.1) * ee ψ u.1 ∂dN v m n
theorem cell_inj {w : SymplecticGroupBlockSum v m n} (h : LongWeylNormalisesLevi w) {p} (hp : p ∈ SymplecticParabolicBlock v m n) {y c : MaximalParabolicRadical₂ v m n}
    (e : w⁻¹ * y.1 = p * w⁻¹ * c.1) : y = c := by
  have : w⁻¹ * (y * c⁻¹).1 * w = p := by
    rw [Subgroup.coe_mul, ← mul_assoc, e]; simp
  have k := opp (h.p.1 _ (y * c⁻¹).2) (this ▸ hp)
  refine mul_inv_eq_one.1 (Subtype.ext ?_)
  rw [show (y * c⁻¹).1 = w * (w⁻¹ * (y * c⁻¹).1 * w) * w⁻¹ by group, k]; simp
theorem SupportedInBigCell.int (hc : Continuous ψ) (h : LongWeylNormalisesLevi (w0 v m n)) {f : SymplecticGroupBlockSum v m n → ℂ} (s : FSmooth f) (c : SupportedInBigCell f) :
    Integrable (fun u : MaximalParabolicRadical₂ v m n => f ((w0 v m n)⁻¹ * u.1) * ee ψ u.1) (dN v m n) := by
  obtain ⟨C, a, b⟩ := c
  refine Continuous.integrable_of_hasCompactSupport ((s.isLocallyConstant.continuous.comp (by fun_prop)).mul
    ((isLocallyConstant_ee₂ hc).continuous.comp continuous_subtype_val)) (HasCompactSupport.intro a fun y hy => ?_)
  by_contra z
  obtain ⟨p, hp, u, hu, e⟩ := b _ (left_ne_zero_of_mul z)
  exact hy (cell_inj h hp e ▸ hu)
theorem SupportedInBigCell.rt (h : LongWeylNormalisesLevi (w0 v m n)) {f : SymplecticGroupBlockSum v m n → ℂ} (c : SupportedInBigCell f) {u} (hu : u ∈ BorelUnipotentSp (m + n) v) : SupportedInBigCell (rt u f) := by
  obtain ⟨C, a, b⟩ := c
  have hu' := inv_mem hu
  refine ⟨(fun y => ⟨_, pj_inv_mul_mem_uSp (V_le hu')⟩ * cN hu' y) '' C, a.image (by fun_prop), fun g hg => ?_⟩
  obtain ⟨p, hp, y, hy, e⟩ := b _ hg
  refine ⟨p * ((w0 v m n)⁻¹ * pj (maximalParabolicCocharacter m n) u⁻¹ * w0 v m n), mul_mem hp (leviSp_le _ ((h.mM _).1 (leviProjection_mem_leviSp (V_le hu')))),
    _, ⟨y, hy, rfl⟩, ?_⟩
  rw [eq_mul_inv_of_mul_eq e]
  show _ = _ * ((pj (maximalParabolicCocharacter m n) u⁻¹)⁻¹ * u⁻¹ * (u⁻¹⁻¹ * y.1 * u⁻¹))
  group
variable (ψ) in
structure Adm (I : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ)) : Prop where
  ri : IsRightInvariantSpace I
  sm : ∀ f ∈ I, FSmooth f
  eq : ∀ f ∈ I, ∀ l ∈ BorelUnipotentSp (m + n) v, l ∈ MaximalParabolicLevi v m n → ∀ g, ee ψ l * f ((w0 v m n)⁻¹ * l * w0 v m n * g) = f g
theorem ee_mul_JJ_rt {I : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ)} (A : Adm ψ I) {f} (hf : f ∈ I) {u} (hu : u ∈ BorelUnipotentSp (m + n) v) :
    ee ψ u * JacquetIntegral₂ ψ (rt u f) = JacquetIntegral₂ ψ f := by
  rw [JacquetIntegral₂, JacquetIntegral₂, ← int_conj hu ⟨_, pj_inv_mul_mem_uSp (V_le hu)⟩ (fun u => f (_ * u.1) * _), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have a := pj_lamQ_mem_NS hu
  have b := mul_mem (inv_mem a) hu
  have hy := N_le y.2
  show ee ψ u * (f (_ * u) * _) = f (_ * ((pj (maximalParabolicCocharacter m n) u)⁻¹ * u * (u⁻¹ * y.1 * u))) *
    ee ψ ((pj (maximalParabolicCocharacter m n) u)⁻¹ * u * (u⁻¹ * y.1 * u))
  rw [ee_mul_of_mem_NS b (mul_mem (mul_mem (inv_mem hu) hy) hu), ee_conj_of_mem_NS hu hy, ← A.eq f hf _ a (leviProjection_mem_leviSp (V_le hu)) (_ * (_ * _ * _))]
  nth_rewrite 1 [← mul_inv_cancel_left (pj (maximalParabolicCocharacter m n) u) u]
  rw [ee_mul_of_mem_NS a b, show (w0 v m n)⁻¹ * pj (maximalParabolicCocharacter m n) u * w0 v m n * ((w0 v m n)⁻¹ * ((pj (maximalParabolicCocharacter m n) u)⁻¹ * u *
    (u⁻¹ * y.1 * u))) = (w0 v m n)⁻¹ * y.1 * u by group]
  ring
def BigCellSupportedSubmodule (I : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ)) : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ) where
  carrier := {f | f ∈ I ∧ SupportedInBigCell f}
  zero_mem' := ⟨zero_mem _, ∅, isCompact_empty, by simp⟩
  add_mem' := by
    rintro f g ⟨a, C, b, c⟩ ⟨a', C', b', c'⟩
    refine ⟨add_mem a a', C ∪ C', b.union b', fun x hx => ?_⟩
    by_cases e : f x = 0
    · obtain ⟨p, hp, u, hu, k⟩ := c' x (by simpa [e] using hx); exact ⟨p, hp, u, .inr hu, k⟩
    · obtain ⟨p, hp, u, hu, k⟩ := c x e; exact ⟨p, hp, u, .inl hu, k⟩
  smul_mem' := by
    rintro z f ⟨a, C, b, c⟩
    exact ⟨I.smul_mem z a, C, b, fun x hx => c x (right_ne_zero_of_mul hx)⟩
theorem isWF_iff {I : Set (SymplecticGroupBlockSum v m n → ℂ)} {Λ} : IsWF ψ I Λ ↔ ∀ f ∈ I,
    (∀ u ∈ BorelUnipotentSp (m + n) v, ee ψ u * Λ (rt u f) = Λ f) ∧ (SupportedInBigCell f → Λ f = JacquetIntegral₂ ψ f) :=
  forall₂_congr fun f _ => and_congr_left' (forall₂_congr fun u _ => eq_inv_mul_iff_mul_eq₀ (ee_ne_zero₃ u))
theorem ext_sub {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {V : Subgroup G}
    (cV : IsClosed (V : Set G)) (ex : ∀ C : Set G, IsCompact C → C ⊆ V →
      ∃ J : Subgroup G, J ≤ V ∧ IsCompact (J : Set G) ∧ C ⊆ J) {κ : G → ℂ} (hκ : Chr V κ)
    {I I' : Submodule ℂ (G → ℂ)} (ri : IsRightInvariantSpace I) (sm : ∀ f ∈ I, FSmooth f) (le : I' ≤ I)
    (st : ∀ u ∈ V, ∀ f ∈ I', rt u f ∈ I') (l : I' →ₗ[ℂ] ℂ)
    (hl : ∀ u (hu : u ∈ V) (f : I'), κ u * l ⟨_, st u hu _ f.2⟩ = l f) :
    ∃ L : (G → ℂ) →ₗ[ℂ] ℂ, (∀ u ∈ V, ∀ f ∈ I, κ u * L (rt u f) = L f) ∧ ∀ f : I', L f = l f := by
  have := locallyCompactSpace_closed_subgroup cV
  let π : Representation ℂ V I' :=
    { toFun := fun u => (rtL u.1).restrict (st _ u.2)
      map_one' := by ext f g; exact congrFun (rightTranslate_one₃ f.1) g
      map_mul' := fun a b => by ext f g; exact congrFun (rightTranslate_mul₂ a.1 b.1 f.1) g }
  have sσ := smooth_comp (rep_smooth ri sm) V.subtype continuous_subtype_val
  let T : I' →ₗ[ℂ] I := Submodule.inclusion le
  have inj : Function.Injective T := Submodule.inclusion_injective _
  obtain ⟨Λ, a, b⟩ := exists_twisted_functional_extension (N := ⊤) (π := π) (κ := fun u => κ u.1) (l := l) (fun S _ => by
      obtain ⟨J, a, b, c⟩ := ex _ (S.finite_toSet.isCompact.image continuous_subtype_val) (by
        rintro _ ⟨x, -, rfl⟩; exact x.2)
      exact ⟨J.subgroupOf _, le_top, cV.isClosedEmbedding_subtypeVal.isCompact_preimage b,
        fun x hx => c ⟨x, hx, rfl⟩⟩)
    ⟨(hκ.lc.comp_continuous continuous_subtype_val : IsLocallyConstant (κ ∘ Subtype.val)), fun a _ b _ => hκ.mul _ a.2 _ b.2, hκ.one⟩
    (smooth_iff.2 fun f => (smooth_iff.1 sσ (T f)).mono fun g e => inj e) sσ T inj (fun _ _ => rfl)
    fun u _ f => hl u.1 u.2 f
  obtain ⟨L, rfl⟩ := LinearMap.exists_extend Λ
  exact ⟨L, fun u hu f hf => a ⟨u, hu⟩ trivial ⟨f, hf⟩, b⟩
theorem exists_whittakerFunctional (hc : Continuous ψ) (h : LongWeylNormalisesLevi (w0 v m n)) {I : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ)} (A : Adm ψ I) :
    ∃ Λ, IsWF ψ (I : Set (SymplecticGroupBlockSum v m n → ℂ)) Λ := by
  let l : BigCellSupportedSubmodule I →ₗ[ℂ] ℂ :=
    { toFun := fun f => JacquetIntegral₂ ψ f.1
      map_add' := fun f g => by
        rw [JacquetIntegral₂, JacquetIntegral₂, JacquetIntegral₂, ← integral_add (f.2.2.int hc h (A.sm _ f.2.1)) (g.2.2.int hc h (A.sm _ g.2.1))]
        simp [add_mul]
      map_smul' := fun z f => by
        rw [JacquetIntegral₂, JacquetIntegral₂, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; simp [mul_assoc] }
  obtain ⟨L, a, b⟩ := ext_sub (unipotentRadicalSp_closed _) (exV _) ⟨isLocallyConstant_ee₂ hc, fun a x b y => ee_mul_of_mem_NS x y, unipotentCharacter_one₂⟩ A.ri A.sm
    (I' := BigCellSupportedSubmodule I) (fun f hf => hf.1) (fun u hu f hf => ⟨A.ri _ _ hf.1, hf.2.rt h hu⟩) l fun u hu f => ee_mul_JJ_rt A f.2.1 hu
  exact ⟨L, isWF_iff.2 fun f hf => ⟨fun u hu => a u hu f hf, fun c => b ⟨f, hf, c⟩⟩⟩
theorem whittakerFunctionalSpans_of (hc : Continuous ψ) (h : LongWeylNormalisesLevi (w0 v m n)) {I : Submodule ℂ (SymplecticGroupBlockSum v m n → ℂ)} (A : Adm ψ I)
    (t : ∃ f ∈ I, SupportedInBigCell f ∧ JacquetIntegral₂ ψ f ≠ 0) (Λ0 : (SymplecticGroupBlockSum v m n → ℂ) → ℂ) (U : ∀ Λ : (SymplecticGroupBlockSum v m n → ℂ) →ₗ[ℂ] ℂ,
      (∀ f ∈ I, ∀ u ∈ BorelUnipotentSp (m + n) v, ee ψ u * Λ (rt u f) = Λ f) → ∃ c : ℂ, ∀ f ∈ I, Λ f = c * Λ0 f) :
    WhittakerFunctionalSpans ψ (I : Set (SymplecticGroupBlockSum v m n → ℂ)) := by
  obtain ⟨f0, a, b, c⟩ := t
  refine ⟨exists_whittakerFunctional hc h A, fun Λ hΛ => ?_⟩
  have k := isWF_iff.1 hΛ
  have n0 : Λ f0 ≠ 0 := by rwa [(k _ a).2 b]
  have M : ∀ Λ' : (SymplecticGroupBlockSum v m n → ℂ) →ₗ[ℂ] ℂ, (∀ f ∈ I, ∀ u ∈ BorelUnipotentSp (m + n) v, ee ψ u * Λ' (rt u f) = Λ' f) →
      ∃ c : ℂ, ∀ f ∈ I, Λ' f = c * Λ f := fun Λ' h' => by
    obtain ⟨x, hx⟩ := U Λ fun f hf => (k f hf).1
    obtain ⟨y, hy⟩ := U Λ' h'
    have : x ≠ 0 := fun z => n0 (by rw [hx _ a, z, zero_mul])
    exact ⟨y / x, fun f hf => by rw [hx f hf, hy f hf]; field_simp⟩
  refine ⟨⟨f0, a, n0⟩, fun Λ' h' f hf => ?_, fun Λ' h' => M Λ' fun f hf u hu =>
    (eq_inv_mul_iff_mul_eq₀ (ee_ne_zero₃ u)).1 (h' f hf u hu)⟩
  have k' := isWF_iff.1 h'
  obtain ⟨x, hx⟩ := M Λ' fun f hf => (k' f hf).1
  have := hx _ a
  rw [(k' _ a).2 b, ← (k _ a).2 b] at this
  rw [hx f hf, mul_right_cancel₀ n0 (this.symm.trans (one_mul _).symm), one_mul]
end LocalCoefficients.InducedWhittakerFunctional
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y]
theorem mem_MQ_of_conj_mem_PQ {w : SymplecticGroupBlockSum v m n} (h : LongWeylNormalisesLevi w) {r} (hr : r ∈ BorelUnipotentSp (m + n) v) (hp : w⁻¹ * r * w ∈ SymplecticParabolicBlock v m n) : r ∈ MaximalParabolicLevi v m n := by
  have a := leviProjection_mem_leviSp (V_le hr)
  have b := opp (h.p.1 _ (pj_inv_mul_mem_uSp (V_le hr))) (by
    rw [show w⁻¹ * ((pj (maximalParabolicCocharacter m n) r)⁻¹ * r) * w = (w⁻¹ * pj (maximalParabolicCocharacter m n) r * w)⁻¹ * (w⁻¹ * r * w) by group]
    exact mul_mem (inv_mem (leviSp_le _ ((h.mM _).1 a))) hp)
  rw [show r = pj (maximalParabolicCocharacter m n) r * (w * (w⁻¹ * ((pj (maximalParabolicCocharacter m n) r)⁻¹ * r) * w) * w⁻¹) by group, b]
  simpa using a
theorem opp_conj {w : SymplecticGroupBlockSum v m n} (h : LongWeylNormalisesLevi w) {p} (hp : p ∈ parabolicSp v (-maximalParabolicCocharacter m n)) : w⁻¹ * p * w ∈ SymplecticParabolicBlock v m n := by
  have a : pj (-maximalParabolicCocharacter m n) p ∈ MaximalParabolicLevi v m n := mem_leviSp.2 fun a b e =>
    mem_leviSp.1 (leviProjection_mem_leviSp hp) a b (by rw [doubledWeight_neg, doubledWeight_neg]; omega)
  rw [show w⁻¹ * p * w = (w⁻¹ * pj (-maximalParabolicCocharacter m n) p * w) * (w⁻¹ * ((pj (-maximalParabolicCocharacter m n) p)⁻¹ * p) * w) by group]
  exact mul_mem (leviSp_le _ ((h.mM _).1 a)) (uSp_le _ (h.p.2.1 _ (pj_inv_mul_mem_uSp hp)))
variable (ψ) in
def TM (E : Representation ℂ (SymplecticParabolicBlock v m n) Y) (ℓ : Y →ₗ[ℂ] ℂ) : Prop := ∀ l ∈ BorelUnipotentSp (m + n) v, l ∈ MaximalParabolicLevi v m n →
  ∀ p : SymplecticParabolicBlock v m n, p.1 = (w0 v m n)⁻¹ * l * w0 v m n → ∀ y, ee ψ l * ℓ (E p y) = ℓ y
theorem whittakerFunctional_unique_on_compactInduction (hc : Continuous ψ) (h1 : ψ ≠ 1) (h : LongWeylNormalisesLevi (w0 v m n)) {E : Representation ℂ (SymplecticParabolicBlock v m n) Y}
    (hE : Smooth E) (hU : ∀ p : SymplecticParabolicBlock v m n, p.1 ∈ MaximalParabolicRadical₂ v m n → E p = 1) {ev : Y →ₗ[ℂ] ℂ} (tw : TM ψ E ev) (h0 : ev ≠ 0)
    (uq : ∀ ℓ, TM ψ E ℓ → ∃ c : ℂ, ℓ = c • ev) : ∃ Λ0 : (SymplecticGroupBlockSum v m n → Y) →ₗ[ℂ] ℂ, ∀ Λ : (SymplecticGroupBlockSum v m n → Y) →ₗ[ℂ] ℂ,
      (∀ u ∈ BorelUnipotentSp (m + n) v, ∀ f ∈ compactInductionSubmodule E Set.univ, ee ψ u * Λ (rt u f) = Λ f) →
      ∃ c : ℂ, ∀ f ∈ compactInductionSubmodule E Set.univ, Λ f = c * Λ0 f := by
  have hμ := doubledWeight_swap (maximalParabolicCocharacter m n)
  have cV : IsClosed (BorelUnipotentSp (m + n) v : Set (SymplecticGroupBlockSum v m n)) := unipotentRadicalSp_closed _
  have hBig := big_NS (v := v) (m + n)
  obtain ⟨κ, hκ, eκ⟩ : ∃ κ, Ch (BorelUnipotentSp (m + n) v) κ ∧ ∀ a ∈ BorelUnipotentSp (m + n) v, κ a = ee ψ a := by
    obtain ⟨k, hm⟩ := exists_Kvc ((isLocallyConstant_ee₂ hc).eventually_eq (1 : SymplecticGroupBlockSum v m n))
    exact exists_smoothCharacter_extension _ (fun a ha b hb => ee_mul_of_mem_NS ha hb) _ (Kvc_open k) fun a _ ha => (hm _ ha).trans unipotentCharacter_one₂
  obtain ⟨s, ω, hw, mo, -⟩ := RodierWhittakerHeredity.exists_w (v := v) hμ fun a b l => wt_mono _ _ (not_lt.1 fun c => l.not_gt (ρ_lt.2 c))
  obtain ⟨N, x, C, mw⟩ := exists_cells_parabolicSp (v := v) (maximalParabolicCocharacter m n)
  obtain ⟨j0, e0⟩ := C.cov (w0 v m n)⁻¹
  have cW : IsClosed ((BorelUnipotentSp (m + n) v ⊓ Pw (SymplecticParabolicBlock v m n) (w0 v m n)⁻¹ : Subgroup _) : Set (SymplecticGroupBlockSum v m n)) :=
    cV.inter ((parabolicSp_closed _).preimage (f := fun x => (w0 v m n)⁻¹ * x * (w0 v m n)⁻¹⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hBig
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (hBig.sub cW inf_le_left)
  have S : Setup (SymplecticParabolicBlock v m n) (BorelUnipotentSp (m + n) v) ν ν₁ κ (Function.update x j0 (w0 v m n)⁻¹) j0 :=
    ⟨hBig, hν, by rw [Function.update_self]; exact hν₁, hκ, parabolicSp_closed _, cV, C.congr fun j => by
      by_cases e : j = j0
      · subst e; rw [Function.update_self]; exact e0
      · rw [Function.update_of_ne e]; exact self_mem_doubleCoset₂ _⟩
  have g0 : x j0 * s⁻¹ ∈ SymplecticParabolicBlock v m n := by
    rcases good_bad h1 hμ hw mo (mw j0) with a | ⟨r, hr, a, b⟩
    · exact mem_parabolicSp.2 a
    obtain ⟨p, hp, q, hq, e⟩ := mem_Z.1 e0
    have k : (w0 v m n)⁻¹ * (q⁻¹ * r * q) * w0 v m n ∈ MaximalParabolicRadical₂ v m n := by
      rw [← inv_inv (w0 v m n), inv_inv (w0 v m n)⁻¹, e,
        show p * x j0 * q * (q⁻¹ * r * q) * (p * x j0 * q)⁻¹ = p * (x j0 * r * (x j0)⁻¹) * p⁻¹ by group]
      exact u_conj hp (mem_uSp.2 a)
    have k1 := (h.mM _).1 (mem_MQ_of_conj_mem_PQ h (mul_mem (mul_mem (inv_mem hq) hr) hq) (uSp_le _ k))
    have k2 := (pj_eq_self_of_mem_leviSp k1).symm.trans (pj_eq_one_of_mem_uSp k)
    refine (b ?_).elim
    rw [show r = q * (w0 v m n * ((w0 v m n)⁻¹ * (q⁻¹ * r * q) * w0 v m n) * (w0 v m n)⁻¹) * q⁻¹ by group, k2]
    simp
  have hb : ∀ j ≠ j0, Bad (BorelUnipotentSp (m + n) v) κ E (Function.update x j0 (w0 v m n)⁻¹ j) := fun j hj => by
    rw [Function.update_of_ne hj]
    rcases good_bad h1 hμ hw mo (mw j) with a | ⟨r, hr, a, b⟩
    · exact (C.ne j j0 hj (mem_Z.2 ⟨_, mul_mem (mem_parabolicSp.2 a) (inv_mem g0), 1, one_mem _, by group⟩)).elim
    · exact ⟨r, hr, uSp_le _ (mem_uSp.2 a), hU _ (mem_uSp.2 a), by
        rw [eκ r hr]; simpa [ee, Circle.coe_eq_one] using b⟩
  have T : ∀ ℓ, TW (BorelUnipotentSp (m + n) v) κ E (Function.update x j0 (w0 v m n)⁻¹ j0) ℓ ↔ TM ψ E ℓ := fun ℓ => by
    rw [Function.update_self]
    refine ⟨fun k l a b p e y => ?_, fun k r a b y => ?_⟩
    · have e' : (w0 v m n)⁻¹ * l * (w0 v m n)⁻¹⁻¹ = p.1 := by rw [e, inv_inv]
      rw [← eκ l a, ← k l a (e' ▸ p.2) y]; congr 4; exact Subtype.ext e'.symm
    · rw [eκ r a]; exact k r a (mem_MQ_of_conj_mem_PQ h a (by rwa [inv_inv] at b)) _ (by simp only [inv_inv]) y
  obtain ⟨Λ, hΛ⟩ := exists_Lam (P := SymplecticParabolicBlock v m n) (ν₁ := ν₁) hBig hν hκ (Function.update x j0 (w0 v m n)⁻¹ j0) ev
  exact ⟨Λ, fun L a => (S.main hb hE small_symplectic ((T _).2 tw) h0 (fun ℓ z => uq ℓ ((T _).1 z)) hΛ).2.2 L
    fun u hu f hf => by rw [eκ u hu]; exact a u hu f hf⟩
theorem iwJ {k} (lam : Fin k → ℤ) {s : Set (Sp k (Fv F v))} (hs : s ∈ 𝓝 1) : ∃ J : Subgroup (Sp k (Fv F v)),
    IsOpen (J : Set (Sp k (Fv F v))) ∧ IsCompact (J : Set (Sp k (Fv F v))) ∧ (∀ j ∈ J, j ∈ s) ∧
    ∀ j ∈ J, ∃ u ∈ localUnipotentRadicalSp v lam, u ∈ J ∧ ∃ q ∈ parabolicSp v (-lam), j = u * q := by
  let D := spD v k
  obtain ⟨r, k0, hk⟩ := D.exists_J hs
  refine ⟨D.J r, D.J_open r, D.J_cpt r, hk, fun j hj => ?_⟩
  obtain ⟨u, ⟨a, b⟩, q, ⟨c, -⟩, d⟩ := D.iwahori (μ := wtL lam) k0 (doubledWeight_swap _) hj
  exact ⟨u, mem_uSp.2 (mem_unipotentRadicalGL.1 a), b, q, mem_parabolicSp.2 fun i j l => c i j (by simpa [doubledWeight_neg] using l), d⟩
theorem exists_compactInduction_JJ_eq_pos_mul (hc : Continuous ψ) (h : LongWeylNormalisesLevi (w0 v m n)) {E : Representation ℂ (SymplecticParabolicBlock v m n) Y}
    (hE : Smooth E) (ev : Y →ₗ[ℂ] ℂ) (y : Y) : ∃ f ∈ compactInductionSubmodule E Set.univ, SupportedInBigCell (fun g => ev (f g)) ∧ ∃ c : ℝ, 0 < c ∧
      JacquetIntegral₂ ψ (fun g => ev (f g)) = c * ev y := by
  obtain ⟨U, hU, e⟩ := (mem_nhds_induced _ _ _).1 (smooth_iff.1 hE y)
  have t2 : Tendsto (fun j : SymplecticGroupBlockSum v m n => (w0 v m n)⁻¹ * j * w0 v m n) (𝓝 1) (𝓝 1) :=
    ((continuous_const_mul _).mul continuous_const).tendsto' _ _ (by simp)
  have t3 : ∀ᶠ j in 𝓝 (1 : SymplecticGroupBlockSum v m n), (w0 v m n)⁻¹ * j * w0 v m n ∈ U ∧ ee ψ j = ee ψ (1 : SymplecticGroupBlockSum v m n) :=
    (t2.eventually hU).and ((isLocallyConstant_ee₂ hc).eventually_eq (1 : SymplecticGroupBlockSum v m n))
  obtain ⟨J, o1, o2, hk, iw⟩ := iwJ (maximalParabolicCocharacter m n) t3
  obtain ⟨f, hf, f1, f0⟩ := exists_sec (E := E) (w0 v m n)⁻¹ y J o1 o2 fun p hp =>
    e (show p.1 ∈ U by simpa [mul_assoc] using (hk _ hp).1)
  let K : Set (MaximalParabolicRadical₂ v m n) := {y | y.1 ∈ J}
  have k1 : IsCompact K := (unipotentRadicalSp_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage o2
  have k2 : IsOpen K := o1.preimage continuous_subtype_val
  have sup : ∀ g, ev (f g) ≠ 0 → ∃ p ∈ SymplecticParabolicBlock v m n, ∃ u ∈ K, g = p * (w0 v m n)⁻¹ * u.1 := fun g hg => by
    obtain ⟨p, hp⟩ := not_not.1 fun c => hg (by rw [f0 g c, map_zero])
    obtain ⟨u, a, b, q, c, d⟩ := iw _ (J.inv_mem hp)
    refine ⟨p * ((w0 v m n)⁻¹ * q⁻¹ * w0 v m n), mul_mem p.2 (opp_conj h (inv_mem c)),
      ⟨u⁻¹, (MaximalParabolicRadical₂ v m n).inv_mem a⟩, (J.inv_mem b : u⁻¹ ∈ J), ?_⟩
    show g = p.1 * ((w0 v m n)⁻¹ * q⁻¹ * w0 v m n) * (w0 v m n)⁻¹ * u⁻¹
    generalize p.1 = p, w0 v m n = w at d
    calc g = p * w⁻¹ * (w⁻¹⁻¹ * p⁻¹ * g)⁻¹⁻¹ := by group
      _ = _ := by rw [d]; group
  refine ⟨f, hf, ⟨K, k1, sup⟩, (dN v m n).real K, ENNReal.toReal_pos (k2.measure_ne_zero _ ⟨1, one_mem J⟩)
    k1.measure_lt_top.ne, ?_⟩
  rw [JacquetIntegral₂, show (fun u : MaximalParabolicRadical₂ v m n => ev (f ((w0 v m n)⁻¹ * u.1)) * ee ψ u.1) = K.indicator fun _ => ev y from
    funext fun u => by
      by_cases a : u ∈ K
      · have := f1 1 _ a
        rw [Set.indicator_of_mem a, (hk _ a).2, unipotentCharacter_one₂, mul_one]
        simpa using congrArg ev this
      · rw [Set.indicator_of_notMem a, mul_eq_zero]
        refine .inl (not_not.1 fun z => ?_)
        obtain ⟨p, hp, c, hc, e⟩ := sup _ z
        exact a (cell_inj h hp e ▸ hc), integral_indicator_const _ k2.measurableSet, Complex.real_smul]
theorem whittakerFunctionalSpans_compactInduction (hc : Continuous ψ) (h1 : ψ ≠ 1) (h : LongWeylNormalisesLevi (w0 v m n)) {E : Representation ℂ (SymplecticParabolicBlock v m n) Y}
    (hE : Smooth E) (hU : ∀ p : SymplecticParabolicBlock v m n, p.1 ∈ MaximalParabolicRadical₂ v m n → E p = 1) {ev : Y →ₗ[ℂ] ℂ} (tw : TM ψ E ev) (h0 : ev ≠ 0)
    (uq : ∀ ℓ, TM ψ E ℓ → ∃ c : ℂ, ℓ = c • ev) {I : Set (SymplecticGroupBlockSum v m n → ℂ)}
    (hI : ∀ f, f ∈ I ↔ ∃ f' ∈ compactInductionSubmodule E Set.univ, (fun g => ev (f' g)) = f) : WhittakerFunctionalSpans ψ I := by
  classical
  obtain rfl : I = ((compactInductionSubmodule E Set.univ).map (ev.compLeft (SymplecticGroupBlockSum v m n)) : Set _) := Set.ext hI
  obtain ⟨Λ0, H⟩ := whittakerFunctional_unique_on_compactInduction hc h1 h hE hU tw h0 uq
  obtain ⟨y, hy⟩ : ∃ y, ev y ≠ 0 := by by_contra! c; exact h0 (LinearMap.ext c)
  obtain ⟨f, a, b, c, d, e⟩ := exists_compactInduction_JJ_eq_pos_mul hc h hE ev y
  refine whittakerFunctionalSpans_of hc h ⟨?_, ?_, ?_⟩ ⟨_, ⟨f, a, rfl⟩, b, e ▸ mul_ne_zero (by exact_mod_cast d.ne') hy⟩
    (fun f => if k : f ∈ (compactInductionSubmodule E Set.univ).map (ev.compLeft (SymplecticGroupBlockSum v m n)) then Λ0 k.choose else 0) fun Λ k => ?_
  · rintro g _ ⟨f, hf, rfl⟩; exact ⟨_, rt_mem_compactInductionSubmodule (q := g) hf fun _ _ => trivial, rfl⟩
  · rintro _ ⟨f, hf, rfl⟩; exact hf.1.comp ev
  · rintro _ ⟨f, hf, rfl⟩ l a b g
    have := hf.2.1 ⟨_, leviSp_le _ ((h.mM _).1 b)⟩ g
    exact (congrArg (fun z => _ * ev z) this).trans (tw l a b _ rfl _)
  · obtain ⟨c, hc⟩ := H (Λ ∘ₗ ev.compLeft _) fun u hu f hf => k _ ⟨f, hf, rfl⟩ u hu
    refine ⟨c, fun f hf => ?_⟩
    rw [dif_pos hf, ← hc _ hf.choose_spec.1, LinearMap.comp_apply, hf.choose_spec.2]
end LocalCoefficients.InducedWhittakerFunctional
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
open AutomorphicComparison (Rp GLv)
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
def e1 (m n : ℕ) : Fin m → SymplecticIndex₂ (m + n) := fun i => .inl (i.castAdd n)
def e0 (m n : ℕ) : SymplecticIndex₂ n → SymplecticIndex₂ (m + n) := Sum.map (Fin.natAdd m) (Fin.natAdd m)
theorem w1 (i) : wtL (maximalParabolicCocharacter m n) (e1 m n i) = 1 := by simp [e1, wtL, maximalParabolicCocharacter]
theorem w0' (i) : wtL (maximalParabolicCocharacter m n) (e0 m n i) = 0 := by cases i <;> simp [e0, wtL, maximalParabolicCocharacter]
theorem wm (i : Fin m) : wtL (maximalParabolicCocharacter m n) (.inr (i.castAdd n)) = -1 := by simp [wtL, maximalParabolicCocharacter]
theorem lev_lamQ_one_e1 : G4.Lev (maximalParabolicCocharacter m n) 1 (e1 m n) := ⟨fun a b e => by simpa [e1] using e, fun a => ⟨fun h => by
  rcases a with a | a <;> simp only [wtL, maximalParabolicCocharacter, Sum.elim_inl, Sum.elim_inr] at h <;> split_ifs at h with c <;>
    first | omega | exact ⟨⟨a, c⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact w1 i⟩⟩
theorem lev_lamQ_zero_e0 : G4.Lev (maximalParabolicCocharacter m n) 0 (e0 m n) := ⟨Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩,
  fun a => ⟨fun h => by
    rcases a with a | a <;> induction a using Fin.addCases with
    | left a => simp [wtL, maximalParabolicCocharacter] at h
    | right a => first | exact ⟨.inl a, rfl⟩ | exact ⟨.inr a, rfl⟩, by rintro ⟨i, rfl⟩; exact w0' i⟩⟩
def aH : SymplecticParabolicBlock v m n →* GLv (Fin m) v := MonoidHom.mk' (fun p => ⟨p.1.val.submatrix (e1 m n) (e1 m n),
  (p.1⁻¹).val.submatrix (e1 m n) (e1 m n), lev_lamQ_one_e1.inv p.2, by simpa using lev_lamQ_one_e1.inv (inv_mem p.2)⟩)
  fun p q => Units.ext (lev_lamQ_one_e1.mul p.2 q.2)
def hH : SymplecticParabolicBlock v m n →* Sp n (Fv F v) where
  toFun p := ⟨p.1.val.submatrix (e0 m n) (e0 m n), SymplecticGroup.mem_iff.2 (by
    have h := lev_lamQ_zero_e0.inv p.2
    rw [show (p.1⁻¹).val.submatrix (e0 m n) (e0 m n) =
        -(J _ _ * (p.1.val.submatrix (e0 m n) (e0 m n))ᵀ * J _ _) from Matrix.ext fun a b => by
      rw [submatrix_apply, symplectic_inv_apply]
      rcases a with a | a <;> rcases b with b | b <;> simp [e0, Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]] at h
    simpa [Matrix.mul_assoc, J_squared] using congrArg (· * J (Fin n) (Fv F v)) h)⟩
  map_one' := Subtype.ext (submatrix_one _ lev_lamQ_zero_e0.1)
  map_mul' p q := Subtype.ext (lev_lamQ_zero_e0.mul p.2 q.2)
def pr : SymplecticParabolicBlock v m n →* GLv (Fin m) v × Sp n (Fv F v) := aH.prod hH
theorem continuous_pr_parabolic : Continuous (pr : SymplecticParabolicBlock v m n → _) :=
  (cont_gl (fun i j => (continuous_symplectic_entry _ _).comp continuous_subtype_val)
    fun i j => (continuous_symplectic_entry (e1 m n i) (e1 m n j)).comp (continuous_inv.comp continuous_subtype_val)).prodMk
  (continuous_symplectic_of_entries fun i j => (continuous_symplectic_entry (e0 m n i) (e0 m n j)).comp continuous_subtype_val)
theorem lev_iff {a h} {l : SymplecticParabolicBlock v m n} : AutomorphicRepresentationsGL.Sp.Lev a h l.1 ↔ l.1 ∈ MaximalParabolicLevi v m n ∧ pr l = (a, h) :=
  and_congr_right' ⟨fun k => Prod.ext (Units.ext (Matrix.ext k.1)) (Subtype.ext (Matrix.ext k.2)), fun k => by
    cases k; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩
theorem arg_lev {l : SymplecticParabolicBlock v m n} (h : l.1 ∈ MaximalParabolicLevi v m n) : genericCharacterArg 2⁻¹ l.1 = supA (pr l).1.val + genericCharacterArg 2⁻¹ (pr l).2 := by
  have z := mem_leviSp.1 h
  have a : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inl (Fin.natAdd m j)) = 0 := fun i j =>
    z (e1 m n i) (e0 m n (.inl j)) (by rw [w1, w0']; omega)
  have b : ∀ i j, l.1.val (.inl (Fin.natAdd m j)) (.inl (Fin.castAdd n i)) = 0 := fun i j =>
    z (e0 m n (.inl j)) (e1 m n i) (by rw [w1, w0']; omega)
  have c : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inr (Fin.natAdd m j)) = 0 := fun i j =>
    z (e1 m n i) (e0 m n (.inr j)) (by rw [w1, w0']; omega)
  have d : ∀ i j, l.1.val (.inl (Fin.castAdd n i)) (.inr (Fin.castAdd n j)) = 0 := fun i j =>
    z (e1 m n i) _ (by rw [w1, wm]; omega)
  have e : ∀ i j, l.1.val (.inl (Fin.natAdd m i)) (.inr (Fin.castAdd n j)) = 0 := fun i j =>
    z (e0 m n (.inl i)) _ (by rw [w0', wm]; omega)
  rw [GelfandKazhdan.genericArgument_eq_sum, GelfandKazhdan.genericArgument_eq_sum, superdiagonalSum_fin, ← add_assoc]
  simp only [Fin.sum_univ_add, a, b, c, d, e, ite_self, Finset.sum_const_zero, add_zero, zero_add, Fin.val_castAdd,
    Fin.val_natAdd, add_assoc m, add_right_inj]
  rfl
theorem pr_unipotent_of_mem_NS {l : SymplecticParabolicBlock v m n} (h : l.1 ∈ BorelUnipotentSp (m + n) v) : UniT (pr l).1 ∧ (pr l).2 ∈ BorelUnipotentSp n v := by
  have k := mem_unipotentRadicalSp.1 h
  refine ⟨fun i j e => (k (e1 m n i) (e1 m n j) ?_).trans (by simp [one_apply, lev_lamQ_one_e1.1.eq_iff]),
    mem_unipotentRadicalSp.2 fun i j e => (k (e0 m n i) (e0 m n j) ?_).trans (by simp [one_apply, lev_lamQ_zero_e0.1.eq_iff])⟩
  · simp only [e1, wtB, Sum.elim_inl, Fin.val_castAdd]; omega
  · rcases i with i | i <;> rcases j with j | j <;>
      simp only [e0, wtB, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd] at e ⊢ <;>
      have := i.2 <;> have := j.2 <;> push_cast <;> omega
def mA (n : ℕ) (a : GLv (Fin m) v) : SymplecticGroupBlockSum v m n := mS (Units.map (AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n)) a)
theorem ext_nat (x : Matrix (Fin m) (Fin m) (Fv F v)) (i j) :
    AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n) x (Fin.natAdd m i) j = (1 : Matrix _ _ (Fv F v)) (Fin.natAdd m i) j :=
  AutomorphicRepresentationsGL.Lt.ext_l _ _ (by rintro ⟨k, e⟩; have := congrArg Fin.val e; have := k.2; simp at *; omega) _
theorem ext_nat' (x : Matrix (Fin m) (Fin m) (Fv F v)) (i j) :
    AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n) x j (Fin.natAdd m i) = (1 : Matrix _ _ (Fv F v)) j (Fin.natAdd m i) :=
  AutomorphicRepresentationsGL.Lt.ext_r _ _ _ (by rintro ⟨k, e⟩; have := congrArg Fin.val e; have := k.2; simp at *; omega)
theorem ext_c (x : Matrix (Fin m) (Fin m) (Fv F v)) (i j) :
    AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n) x (i.castAdd n) (j.castAdd n) = x i j := AutomorphicRepresentationsGL.Lt.blockExtension_apply_embedding (Fin.castAddEmb n) x i j
theorem cn_ne (i : Fin m) (j : Fin n) : i.castAdd n ≠ Fin.natAdd m j := fun e => by
  have := congrArg Fin.val e; have := i.2; simp at *; omega
theorem levi_mA (a : GLv (Fin m) v) : AutomorphicRepresentationsGL.Sp.Lev a 1 (mA n a) := by
  refine ⟨mem_leviSp.2 fun i j e => ?_, fun i j => ext_c _ i j, fun i j => ?_⟩
  · rcases i with i | i <;> rcases j with j | j <;> try rfl
    all_goals
      induction i using Fin.addCases <;> induction j using Fin.addCases <;> try (simp [wtL, maximalParabolicCocharacter] at e; done)
      all_goals
        simp only [mA, mS, ← map_inv, fromBlocks_apply₁₁, fromBlocks_apply₂₂, transpose_apply, Units.coe_map, ext_nat,
          ext_nat', one_apply, cn_ne, (cn_ne _ _).symm, if_false]
  · rcases i with i | i <;> rcases j with j | j <;>
      simp only [mA, mS, ← map_inv, Sum.map_inl, Sum.map_inr, fromBlocks_apply₁₁, fromBlocks_apply₂₂, transpose_apply,
        Units.coe_map, ext_nat, fromBlocks_apply₁₂, fromBlocks_apply₂₁] <;> simp [one_apply, eq_comm]
theorem mA_mem_NS {a : GLv (Fin m) v} (h : UniT a) : mA n a ∈ BorelUnipotentSp (m + n) v := mem_borelRadical_iff_levi_mul_unipotent.2 ⟨Units.map (AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n)) a, 0, fun i j e => by
  show AutomorphicRepresentationsGL.Lt.ext (Fin.castAddEmb n) a.val i j = _
  induction i using Fin.addCases with
  | right i => exact ext_nat _ _ _
  | left i =>
    induction j using Fin.addCases with
    | right j => exact ext_nat' _ _ _
    | left j => rw [ext_c, h i j e]; simp [one_apply], by rw [show nS 0 = 1 from Subtype.ext (by simp [nS]), mul_one]; rfl⟩
theorem lev_symplecticBlockEmbedding (h : Sp n (Fv F v)) : AutomorphicRepresentationsGL.Sp.Lev 1 h (symplecticBlockEmbedding (Fin.natAddOrderEmb m) h) :=
  ⟨mem_leviSp.2 (jSp_zero (r := fun a b => wtL (maximalParabolicCocharacter m n) a ≠ wtL (maximalParabolicCocharacter m n) b) (by simp) fun i j k =>
    (k ((w0' i).trans (w0' j).symm)).elim), fun i j => (jSp_out _ (by rintro ⟨k, e⟩; exact cn_ne _ _ e.symm) _).trans
      (by simp [one_apply]), fun i j => AutomorphicRepresentationsGL.Lt.blockExtension_apply_embedding (AutomorphicRepresentationsGL.Sp.ee (Fin.natAddOrderEmb m)) _ i j⟩
theorem exists_levi_pr_eq (q : GLv (Fin m) v × Sp n (Fv F v)) : ∃ l : SymplecticParabolicBlock v m n, l.1 ∈ MaximalParabolicLevi v m n ∧ pr l = q ∧
    (UniT q.1 → q.2 ∈ BorelUnipotentSp n v → l.1 ∈ BorelUnipotentSp (m + n) v) := by
  have a := levi_mA (n := n) q.1
  have b := lev_symplecticBlockEmbedding (m := m) q.2
  refine ⟨⟨_, leviSp_le _ a.1⟩ * ⟨_, leviSp_le _ b.1⟩, mul_mem a.1 b.1, ?_, fun c d => mul_mem (mA_mem_NS c) (RodierWhittakerHeredity.jSp_N _ d)⟩
  rw [map_mul, (lev_iff.1 a).2, (lev_iff.1 b).2]; simp
structure NormalisesLeviFixesChar (w : SymplecticGroupBlockSum v m n) : Prop where
  mM : ∀ l, l ∈ MaximalParabolicLevi v m n ↔ w⁻¹ * l * w ∈ MaximalParabolicLevi v m n
  mU : ∀ u ∈ MaximalParabolicLevi v m n, u ∈ BorelUnipotentSp (m + n) v ↔ w⁻¹ * u * w ∈ BorelUnipotentSp (m + n) v
  arg : ∀ u ∈ MaximalParabolicLevi v m n, u ∈ BorelUnipotentSp (m + n) v → genericCharacterArg 2⁻¹ (w⁻¹ * u * w) = genericCharacterArg 2⁻¹ u
theorem NormalisesLeviFixesChar.one : NormalisesLeviFixesChar (1 : SymplecticGroupBlockSum v m n) := ⟨by simp, by simp, by simp⟩
theorem LongWeylNormalisesLevi.nm {w : SymplecticGroupBlockSum v m n} (h : LongWeylNormalisesLevi w) : NormalisesLeviFixesChar w :=
  ⟨h.mM, fun u a => ⟨fun b => (h.p.2.2 u b a).1, h.mU u a⟩, fun u a b => (h.p.2.2 u b a).2⟩
theorem NormalisesLeviFixesChar.mul {w w' : SymplecticGroupBlockSum v m n} (h : NormalisesLeviFixesChar w) (h' : NormalisesLeviFixesChar w') : NormalisesLeviFixesChar (w * w') := by
  have e : ∀ l, (w * w')⁻¹ * l * (w * w') = w'⁻¹ * (w⁻¹ * l * w) * w' := fun l => by group
  refine ⟨fun l => by rw [e, ← h'.mM, ← h.mM], fun l a => by rw [e, ← h'.mU _ ((h.mM l).1 a), ← h.mU l a], fun l a b => ?_⟩
  rw [e, h'.arg _ ((h.mM l).1 a) ((h.mU l a).1 b), h.arg l a b]
theorem nw0 : LongWeylNormalisesLevi (w0 v m n) :=
  have h := SymplecticLocalCoefficient.explicit_longWeylElement_holds F v m n
  ⟨h, fun _ => SymplecticLocalCoefficient.LongWeylElementProperties.M h, fun _ a b => SymplecticLocalCoefficient.LongWeylElementProperties.U h a b⟩
def NormalisesLeviFixesChar.cw {w : SymplecticGroupBlockSum v m n} (h : NormalisesLeviFixesChar w) : SymplecticParabolicBlock v m n →* SymplecticParabolicBlock v m n := MonoidHom.mk'
  (fun p => ⟨w⁻¹ * pj (maximalParabolicCocharacter m n) p.1 * w, leviSp_le _ ((h.mM _).1 (leviProjection_mem_leviSp p.2))⟩) fun p q => Subtype.ext (by
    show w⁻¹ * pj _ (p.1 * q.1) * w = (w⁻¹ * _ * w) * (w⁻¹ * _ * w)
    rw [leviProjection_mul p.2 q.2]; group)
theorem NormalisesLeviFixesChar.cw_coe_eq_conj {w : SymplecticGroupBlockSum v m n} (h : NormalisesLeviFixesChar w) (p) : (h.cw p).1 = w⁻¹ * pj (maximalParabolicCocharacter m n) p.1 * w := rfl
theorem NormalisesLeviFixesChar.continuous_cw₂ {w : SymplecticGroupBlockSum v m n} (h : NormalisesLeviFixesChar w) : Continuous h.cw :=
  (((continuous_const_mul _).comp (continuousOn_iff_continuous_domRestrict.1 continuousOn_leviProjection)).mul continuous_const).subtype_mk _
end LocalCoefficients.InducedWhittakerFunctional
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.InducedWhittakerFunctional
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset AdelicSymplecticBasics WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.FourierJacobiUniqueness AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m n : ℕ} {ψ : AddChar (Fv F v) Circle}
open AutomorphicComparison (Rp GLv)
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
abbrev LeviGLTimesSp (v : Pl F) (m n : ℕ) := GLv (Fin m) v × Sp n (Fv F v)
variable {ρ : Rp (GLv (Fin m) v)} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)}
variable (ψ ρ 𝒲) in
def Y0 : Submodule ℂ (LeviGLTimesSp v m n → ℂ) := Submodule.span ℂ
  {W | ∃ W₁ ∈ AutomorphicRepresentationsGL.Wh ρ ψ⁻¹, ∃ W₂ ∈ 𝒲, W = fun p => W₁ p.1 * W₂ p.2}
theorem rightInvariant_Y0 (D : LcDat ψ ρ 𝒲) : IsRightInvariantSpace (Y0 ψ ρ 𝒲) := isRightInvariantSpace_span (by
  rintro q _ ⟨_, ⟨Λ, a, y, rfl⟩, W, b, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨Λ, a, ρ.π q.1 y, rfl⟩, _, D.wm.1.1 q.2 _ b, funext fun p => by simp [rt]⟩)
theorem smooth_of_mem_Y0 (D : LcDat ψ ρ 𝒲) : ∀ W ∈ Y0 ψ ρ 𝒲, FSmooth W := fun W => smooth_of_mem_span (by
  rintro _ ⟨_, ⟨Λ, a, y, rfl⟩, W, b, rfl⟩
  have k : ∀ᶠ g in 𝓝 (1 : Sp n (Fv F v)), rt g W = W := (D.wm.1.2.2.1 _ b).mem_nhds (by ext; simp [rt])
  refine smooth_of_eventually_rightTranslate_eq (((smooth_iff.1 D.good.1 y).prod_nhds k).mono fun q h => funext fun p => ?_)
  have := congrFun h.2 p.2
  simp only [rt] at this
  simp [rt, h.1, this])
theorem coe_inv (x) : (ψ⁻¹ x : ℂ) = (ψ x : ℂ)⁻¹ := by rw [AddChar.inv_apply', Circle.coe_inv]
variable (ψ) in
def ch2 (q : LeviGLTimesSp v m n) : ℂ := ψ (supA q.1.val) * ee ψ q.2
theorem ch2_mul_apply_eq_of_mem_Y0 (D : LcDat ψ ρ 𝒲) {W} (hW : W ∈ Y0 ψ ρ 𝒲) {q : LeviGLTimesSp v m n} (a : UniT q.1) (b : q.2 ∈ BorelUnipotentSp n v) :
    ch2 ψ q * W q = W 1 := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨Λ, c, y, rfl⟩, W, d, rfl⟩ := hx
    have := D.wm.2 W d _ b 1
    have n1 := Circle.coe_ne_zero (ψ (supA q.1.val))
    have n2 := Circle.coe_ne_zero (ψ (genericCharacterArg 2⁻¹ q.2))
    rw [mul_one] at this
    simp only [ch2, ee, c _ a, coe_inv, this, Prod.fst_one, Prod.snd_one, map_one, Module.End.one_apply]
    field_simp
  | zero => simp
  | add x y _ _ a b => simp [mul_add, a, b]
  | smul c x _ a => simp [← a, mul_left_comm]
theorem W_ne (D : LcDat ψ ρ 𝒲) : ∃ W ∈ 𝒲, W 1 ≠ 0 := by
  obtain ⟨W, a, b⟩ := (Submodule.ne_bot_iff _).1 D.wm.1.2.1
  obtain ⟨g, c⟩ := Function.ne_iff.1 b
  exact ⟨_, D.wm.1.1 g _ a, by simpa [rt] using c⟩
theorem L_ne (D : LcDat ψ ρ 𝒲) : ∃ Λ, MirabolicRankinSelberg.IsWhittakerFunctionalGL ρ.π ψ⁻¹ Λ ∧ ∃ y, Λ y ≠ 0 := by
  obtain ⟨_, ⟨Λ, a, y, rfl⟩, b⟩ := D.gen
  obtain ⟨g, c⟩ := Function.ne_iff.1 b
  exact ⟨Λ, a, _, c⟩
variable (ψ ρ 𝒲) in
def evY : Y0 ψ ρ 𝒲 →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ Submodule.subtype _
theorem evY_ne_zero (D : LcDat ψ ρ 𝒲) : evY ψ ρ 𝒲 ≠ 0 := fun z => by
  obtain ⟨W, a, b⟩ := W_ne D
  obtain ⟨Λ, c, y, d⟩ := L_ne D
  have := LinearMap.congr_fun z ⟨_, Submodule.subset_span ⟨_, ⟨Λ, c, y, rfl⟩, W, a, rfl⟩⟩
  simp [evY, b, d] at this
theorem whittakerFunctional_Y0_unique (D : LcDat ψ ρ 𝒲) {ℓ : Y0 ψ ρ 𝒲 →ₗ[ℂ] ℂ} (hℓ : ∀ q : LeviGLTimesSp v m n, UniT q.1 → q.2 ∈ BorelUnipotentSp n v → ∀ y,
    ch2 ψ q * ℓ ((rightInvariant_Y0 D).rep q y) = ℓ y) : ∃ c : ℂ, ℓ = c • evY ψ ρ 𝒲 := by
  obtain ⟨W0, a0, b0⟩ := W_ne D
  obtain ⟨Λ, hΛ, y0, d⟩ := L_ne D
  have L0 : Λ ≠ 0 := fun z => d (by rw [z]; rfl)
  have U : ∀ l, MirabolicRankinSelberg.IsWhittakerFunctionalGL ρ.π ψ⁻¹ l → ∃ c : ℂ, l = c • Λ := fun l hl =>
    MirabolicRankinSelberg.whittaker_functional_unique (ψ := ψ⁻¹) (D.cont.comp continuous_neg) (inv_ne_one.2 D.ne) D.good.1 D.good.2 hΛ hl L0
  let B : ρ.Y →ₗ[ℂ] 𝒲 →ₗ[ℂ] Y0 ψ ρ 𝒲 := LinearMap.mk₂ ℂ (fun y W => ⟨fun p => Λ (ρ.π p.1 y) * W.1 p.2,
      Submodule.subset_span ⟨_, ⟨Λ, hΛ, y, rfl⟩, W.1, W.2, rfl⟩⟩)
    (fun _ _ _ => Subtype.ext (funext fun p => by simp [add_mul]))
    (fun _ _ _ => Subtype.ext (funext fun p => by simp [mul_assoc]))
    (fun _ _ _ => Subtype.ext (funext fun p => by simp [mul_add]))
    (fun _ _ _ => Subtype.ext (funext fun p => by simp [mul_left_comm]))
  have ri := D.wm.1.1
  have hB : ∀ q : LeviGLTimesSp v m n, ∀ y W, (rightInvariant_Y0 D).rep q (B y W) = B (ρ.π q.1 y) (ri.rep q.2 W) := fun q y W =>
    Subtype.ext (funext fun p => by simp [B, rt])
  obtain ⟨c, hc⟩ := whittaker_functional_unique_Sp D.cont D.ne (rep_smooth ri D.wm.1.2.2.1) (rep_irr ri D.wm.1.2.1 D.wm.1.2.2.2.1)
    (l := LinearMap.proj 1 ∘ₗ 𝒲.subtype) (l' := ℓ ∘ₗ B y0)
    (fun u hu W => by simpa [rt, kS] using D.wm.2 _ W.2 u hu 1) (fun u hu W => by
      have := hℓ (1, u) (fun _ _ _ => rfl) hu (B y0 W)
      rw [hB] at this
      refine (eq_inv_mul_iff_mul_eq₀ (ee_ne_zero₃ u)).2 ?_
      simpa [ch2] using this) fun z => b0 (LinearMap.congr_fun z ⟨W0, a0⟩)
  have key : ∀ y W, ℓ (B y W) = c / Λ y0 * (Λ y * W.1 1) := fun y W => by
    obtain ⟨e, he⟩ := U (ℓ ∘ₗ B.flip W) fun u hu y => by
      have := hℓ (u, 1) hu (one_mem _) (B y W)
      rw [hB] at this
      rw [coe_inv]
      refine (eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _)).2 ?_
      simpa [ch2, unipotentCharacter_one₂] using this
    have k1 : ℓ (B y W) = e * Λ y := LinearMap.congr_fun he y
    have k2 : ℓ (B y0 W) = e * Λ y0 := LinearMap.congr_fun he y0
    have k3 : ℓ (B y0 W) = c * W.1 1 := LinearMap.congr_fun hc W
    rw [k1, show e = c * W.1 1 / Λ y0 by rw [← k3, k2, mul_div_cancel_right₀ _ d]]; ring
  obtain ⟨L, hL⟩ := LinearMap.exists_extend ℓ
  refine ⟨c / Λ y0, LinearMap.ext fun W => ?_⟩
  rw [← hL]
  refine LinearMap.eqOn_span (f := L) (g := (c / Λ y0) • LinearMap.proj 1) ?_ W.2
  rintro _ ⟨_, ⟨l, hl, y, rfl⟩, W, hW, rfl⟩
  obtain ⟨e, rfl⟩ := U l hl
  have := key (e • y) ⟨W, hW⟩
  rw [← hL] at this
  refine (congrArg L (show _ = (B (e • y) ⟨W, hW⟩).1 from funext fun p => by simp [B, mul_assoc])).trans (this.trans ?_)
  simp
def chi (z : ℂ) (g : SymplecticGroupBlockSum v m n) : ℂ := ((‖(g.val.submatrix (e1 m n) (e1 m n)).det‖ : ℝ) : ℂ) ^ z
theorem chi_eq (z : ℂ) (l : SymplecticParabolicBlock v m n) : chi z l.1 = (‖(pr l).1.val.det‖ : ℂ) ^ z := rfl
theorem isCh_chi (z : ℂ) : IsCh (v := v) (maximalParabolicCocharacter m n) (chi z) := lev_lamQ_one_e1.ch z
variable {w : SymplecticGroupBlockSum v m n}
def ConjugatedInducingRep (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z : ℂ) : Representation ℂ (SymplecticParabolicBlock v m n) (Y0 ψ ρ 𝒲) where
  toFun p := chi z (h.cw p).1 • (rightInvariant_Y0 D).rep (pr (h.cw p))
  map_one' := by rw [map_one, map_one, map_one, (isCh_chi z).2 _ (1 : SymplecticParabolicBlock v m n).2 (one_mem _), one_smul]
  map_mul' p q := by
    rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, (isCh_chi z).1 _ (h.cw p).2 _ (h.cw q).2, smul_mul_smul_comm]
theorem conjugatedInducingRep_apply (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z p) :
    ConjugatedInducingRep D h z p = chi z (h.cw p).1 • (rightInvariant_Y0 D).rep (pr (h.cw p)) := rfl
theorem smooth_EE (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z) : Smooth (ConjugatedInducingRep D h z) := smooth_iff.2 fun y => by
  have k : ∀ᶠ p in 𝓝 (1 : SymplecticParabolicBlock v m n), (h.cw p).1 ∈ Kv (m + n) v :=
    ((continuous_subtype_val.comp h.continuous_cw₂).tendsto' 1 1 (by simp)).eventually (isOpen_Kv.mem_nhds (one_mem _))
  filter_upwards [k, smooth_iff.1 (smooth_comp (rep_smooth (rightInvariant_Y0 D) (smooth_of_mem_Y0 D)) (pr.comp h.cw)
    (continuous_pr_parabolic.comp h.continuous_cw₂)) y] with p a b
  rw [conjugatedInducingRep_apply, (isCh_chi z).2 _ (h.cw p).2 a, one_smul]; exact b
theorem EE_eq_one_of_mem_NQ (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z) (p : SymplecticParabolicBlock v m n) (hp : p.1 ∈ MaximalParabolicRadical₂ v m n) : ConjugatedInducingRep D h z p = 1 := by
  have : h.cw p = h.cw 1 := Subtype.ext (by rw [h.cw_coe_eq_conj, h.cw_coe_eq_conj, pj_eq_one_of_mem_uSp hp]; exact congrArg (_ * · * _) leviProjection_one.symm)
  rw [conjugatedInducingRep_apply, this, ← conjugatedInducingRep_apply D, map_one]
theorem TM_EE_iff_ch2_equivariant (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z) {ℓ} : TM ψ (ConjugatedInducingRep D h z) ℓ ↔ ∀ q : LeviGLTimesSp v m n, UniT q.1 → q.2 ∈ BorelUnipotentSp n v →
    ∀ y, ch2 ψ q * ℓ ((rightInvariant_Y0 D).rep q y) = ℓ y := by
  have h0 := (nw0 (v := v) (m := m) (n := n)).nm
  have h2 := h0.mul h
  have K : ∀ l ∈ BorelUnipotentSp (m + n) v, l ∈ MaximalParabolicLevi v m n → ∀ p : SymplecticParabolicBlock v m n, p.1 = (w0 v m n)⁻¹ * l * w0 v m n →
      (h.cw p).1 = (w0 v m n * w)⁻¹ * l * (w0 v m n * w) ∧ (h.cw p).1 ∈ BorelUnipotentSp (m + n) v ∧
      ∀ y, ee ψ l * ℓ (ConjugatedInducingRep D h z p y) = ch2 ψ (pr (h.cw p)) * ℓ ((rightInvariant_Y0 D).rep (pr (h.cw p)) y) := fun l a b p e => by
    have e1 : (h.cw p).1 = (w0 v m n * w)⁻¹ * l * (w0 v m n * w) := by
      rw [h.cw_coe_eq_conj, e, pj_eq_self_of_mem_leviSp ((h0.mM l).1 b)]; group
    have e2 : (h.cw p).1 ∈ BorelUnipotentSp (m + n) v := e1 ▸ (h2.mU l b).1 a
    refine ⟨e1, e2, fun y => ?_⟩
    rw [conjugatedInducingRep_apply, (isCh_chi z).u (lam' := lB (m + n)) (h.cw p).2 (by rwa [localUnipotentRadicalSp, weight_borelCocharacter]), one_smul, ee, ← h2.arg l b a, ← e1,
      arg_lev (e1 ▸ (h2.mM l).1 b), AddChar.map_add_eq_mul, Circle.coe_mul]; rfl
  refine ⟨fun H q a b y => ?_, fun H l a b p e y => ?_⟩
  · obtain ⟨l, c, rfl, d⟩ := exists_levi_pr_eq q
    have e : (w0 v m n * w)⁻¹ * (w0 v m n * w * l.1 * (w0 v m n * w)⁻¹) * (w0 v m n * w) = l.1 := by group
    have m1 := (h2.mM _).2 (e.symm ▸ c)
    have m2 := (h2.mU _ m1).2 (e.symm ▸ d a b)
    obtain ⟨k1, -, k2⟩ := K _ m2 m1 ⟨_, leviSp_le _ ((h0.mM _).1 m1)⟩ rfl
    rw [show h.cw _ = l from Subtype.ext (k1.trans e)] at k2
    rw [← k2]; exact H _ m2 m1 _ rfl y
  · obtain ⟨-, k1, k2⟩ := K l a b p e
    rw [k2]; exact H _ (pr_unipotent_of_mem_NS k1).1 (pr_unipotent_of_mem_NS k1).2 y
theorem sec_iff (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z) (f) : f ∈ Sec ψ ρ 𝒲 w z ↔
    ∃ f' ∈ compactInductionSubmodule (ConjugatedInducingRep D h z) Set.univ, (fun g => evY ψ ρ 𝒲 (f' g)) = f := by
  have cw : ∀ l (a : l ∈ MaximalParabolicLevi v m n), ∃ b : w * l * w⁻¹ ∈ MaximalParabolicLevi v m n, h.cw ⟨_, leviSp_le _ b⟩ = ⟨l, leviSp_le _ a⟩ :=
    fun l a => ⟨(h.mM _).2 (by simpa [mul_assoc] using a), Subtype.ext (by
      rw [h.cw_coe_eq_conj, pj_eq_self_of_mem_leviSp ((h.mM _).2 (by simpa [mul_assoc] using a))]; group)⟩
  have cm : ∀ p, (h.cw p).1 ∈ MaximalParabolicLevi v m n := fun p => (h.mM _).1 (leviProjection_mem_leviSp p.2)
  constructor
  · rintro ⟨sm, hN, H⟩
    choose W hW eW using H
    have E : ∀ g (l : SymplecticParabolicBlock v m n), l.1 ∈ MaximalParabolicLevi v m n → f (w * l.1 * w⁻¹ * g) = chi z l.1 * W g (pr l) :=
      fun g l a => by rw [chi_eq]; exact eW g (pr l).1 (pr l).2 l.1 (lev_iff.2 ⟨a, rfl⟩)
    have X : ∀ g (W' : LeviGLTimesSp v m n → ℂ), (∀ l : SymplecticParabolicBlock v m n, l.1 ∈ MaximalParabolicLevi v m n → f (w * l.1 * w⁻¹ * g) = chi z l.1 * W' (pr l)) →
        W g = W' := fun g W' k => funext fun q => by
      obtain ⟨l, a, rfl, -⟩ := exists_levi_pr_eq q
      exact mul_left_cancel₀ ((isCh_chi z).ne l.2) ((E g l a).symm.trans (k l a))
    refine ⟨fun g => ⟨W g, hW g⟩, ⟨?_, fun p g => Subtype.ext (X _ _ fun l a => ?_), ⟨Kv (m + n) v, isCompact_integralSp (n := m + n), fun g _ => by
      obtain ⟨p, a, k, b, rfl⟩ := iwasawa_decomposition_parabolicSp₂ (maximalParabolicCocharacter m n) g
      exact Set.mul_mem_mul a b⟩, fun _ _ => trivial⟩, funext fun g => ?_⟩
    · obtain ⟨J, a, b⟩ := smooth_iff_exists_open_subgroup.1 sm
      refine smooth_iff_exists_open_subgroup.2 ⟨J, a, fun j hj => funext fun g => Subtype.ext (X _ _ fun l c => ?_)⟩
      rw [← E g l c, ← mul_assoc]; exact congrFun (b j hj) _
    · obtain ⟨b, -⟩ := cw _ a
      have := E g (l * h.cw p) (mul_mem a (cm p))
      rw [Subgroup.coe_mul, (isCh_chi z).1 _ l.2 _ (h.cw p).2, map_mul, mul_assoc (chi z l.1)] at this
      refine Eq.trans ?_ this
      rw [← hN _ (u_conj (leviSp_le _ b) (mul_leviProjection_inv_mem_radical p.2)) (w * (_ * _) * w⁻¹ * g), h.cw_coe_eq_conj]
      congr 1; group
    · have := E g 1 (one_mem _)
      rw [(isCh_chi z).2 _ (1 : SymplecticParabolicBlock v m n).2 (one_mem _), map_one] at this
      simpa [evY] using this.symm
  · rintro ⟨f, hf, rfl⟩
    refine ⟨hf.1.comp _, fun u hu g => ?_, fun g => ⟨(f g).1, (f g).2, fun a b l k => ?_⟩⟩
    · have := hf.2.1 ⟨u, uSp_le _ hu⟩ g
      rw [EE_eq_one_of_mem_NQ D h z _ hu] at this
      exact congrArg _ this
    · obtain ⟨c, d⟩ := cw l k.1
      have := hf.2.1 ⟨_, leviSp_le _ c⟩ g
      have e := (lev_iff (l := ⟨l, leviSp_le _ k.1⟩)).1 k
      rw [conjugatedInducingRep_apply, d, e.2] at this
      refine (congrArg (evY ψ ρ 𝒲) this).trans ?_
      rw [chi_eq z ⟨l, leviSp_le _ k.1⟩, e.2]
      simp only [evY, rt, LinearMap.smul_apply, map_smul, LinearMap.comp_apply, Submodule.subtype_apply,
        LinearMap.proj_apply, IsRightInvariantSpace.rep_val, one_mul, smul_eq_mul]
theorem whittakerFunctionalSpans_sec (D : LcDat ψ ρ 𝒲) (h : NormalisesLeviFixesChar w) (z) : WhittakerFunctionalSpans ψ (Sec ψ ρ 𝒲 w z) :=
  whittakerFunctionalSpans_compactInduction D.cont D.ne nw0 (smooth_EE D h z) (EE_eq_one_of_mem_NQ D h z) ((TM_EE_iff_ch2_equivariant D h z).2 fun q a b y => by
    simpa [evY, rt] using ch2_mul_apply_eq_of_mem_Y0 D y.2 a b) (evY_ne_zero D) (fun ℓ k => whittakerFunctional_Y0_unique D ((TM_EE_iff_ch2_equivariant D h z).1 k)) (sec_iff D h z)
end LocalCoefficients.InducedWhittakerFunctional
end
end
section
namespace LocalCoefficients
theorem induced_whittaker_functional_unique : InducedWhittakerUnique := fun _ _ _ _ _ _ _ _ _ D z => ⟨InducedWhittakerFunctional.whittakerFunctionalSpans_sec D InducedWhittakerFunctional.NormalisesLeviFixesChar.one z, InducedWhittakerFunctional.whittakerFunctionalSpans_sec D InducedWhittakerFunctional.nw0.nm z⟩
end LocalCoefficients
end
