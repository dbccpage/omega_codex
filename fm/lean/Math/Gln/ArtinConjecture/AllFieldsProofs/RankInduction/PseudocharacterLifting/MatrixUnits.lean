import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PseudocharacterLifting.PartialFrobeniusSum
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.NyssenRouquierDualNumbers
open ArtinAllFields.EF.RankInduction₂ Matrix

section
variable {k : Type} [Field k]


theorem unit_of_fst (x : (DualNumber k)) (h : x.fst = 1) : IsUnit x :=
  TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (h ▸ isUnit_one)

theorem fst_inv_of (u : (DualNumber k) ˣ) (h : (u : (DualNumber k)).fst = 1) : ((↑u⁻¹ : (DualNumber k))).fst = 1 := by
  have := congrArg TrivSqZeroExt.fst (Units.inv_mul u)
  rw [TrivSqZeroExt.fst_mul, h, mul_one] at this
  simpa using this

variable {B : Type} [Ring B] [Algebra (DualNumber k) B] (D : B →ₗ[(DualNumber k)] (DualNumber k))

theorem exists_units (hD : ∀ x y, D (x * y) = D (y * x)) (m : ℕ)
    (hW : ∀ v : Fin (m + 1) → B, W D (m + 1) v = 0)
    (ρ : B →+* Matrix (Fin (m + 1)) (Fin (m + 1)) k) (hρs : Function.Surjective ρ)
    (hρa : ∀ r : (DualNumber k), ρ (algebraMap (DualNumber k) B r) = algebraMap k _ r.fst)
    (htr : ∀ b, (ρ b).trace = (D b).fst)
    (v : Fin m → B) (hv : Orth v) (hρv : ∀ i, ρ (v i) = single i.succ i.succ 1)
    (hD1 : D 1 = ((m + 1 : ℕ) : (DualNumber k))) :
    ∃ E : Fin (m + 1) → Fin (m + 1) → B,
      (∀ b c : B, (Matrix.of fun j l => D (b * c * E l j)) =
        (Matrix.of fun j l => D (b * E l j)) * Matrix.of fun j l => D (c * E l j)) ∧
      (Matrix.of fun j l => D (E l j)) = 1 ∧
      (∀ b, ∑ j, D (b * E j j) = D b) ∧
      ∀ b j l, (D (b * E l j)).fst = ρ b j l := by
  classical
  have hρsmul : ∀ (r : (DualNumber k)) (x : B), ρ (r • x) = r.fst • ρ x := by
    intro r x; rw [Algebra.smul_def, map_mul, hρa, Algebra.smul_def]
  have hfstD : ∀ x : B, ρ x = 1 → False ∨ True := fun _ _ => Or.inr trivial
  clear hfstD
  have hdv : ∀ i, (D (v i)).fst = 1 := fun i => by rw [← htr, hρv, trace_single_eq_same]
  have hu : IsUnit (∏ i, D (v i)) := by
    refine unit_of_fst _ ?_
    rw [show (∏ i, D (v i)).fst = TrivSqZeroExt.fstHom k k k (∏ i, D (v i)) from rfl, map_prod]
    exact Finset.prod_eq_one fun i _ => hdv i
  set e := 1 - ∑ i, v i with he
  have sv : ∀ i, (∑ j, v j) * v i = v i := by
    intro i
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hj => hv.1 j i hj) (by simp), hv.2]
  have vs : ∀ i, v i * (∑ j, v j) = v i := by
    intro i
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => hv.1 i j (Ne.symm hj)) (by simp), hv.2]
  have ev : ∀ i, e * v i = 0 := fun i => by rw [he, sub_mul, one_mul, sv, sub_self]
  have ve : ∀ i, v i * e = 0 := fun i => by rw [he, mul_sub, mul_one, vs, sub_self]
  have ee : e * e = e := by
    rw [he, mul_sub, mul_one, sub_mul, one_mul, Finset.sum_mul]
    simp only [vs]; abel
  have hρe : ρ e = single 0 0 1 := by
    have h1 : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) k) = single 0 0 1 + ∑ i : Fin m, single i.succ i.succ 1 := by
      rw [← Fin.sum_univ_succ (f := fun i => single i i (1 : k)), Matrix.sum_single_one]
    rw [he, map_sub, map_one, map_sum]
    simp only [hρv]
    rw [h1, add_sub_cancel_right]
  have hcor : ∀ z, e * z * e = D (e * z * e) • e := corner D hD m hW v hv hu
  have hDe : D e = 1 := D_corner_one D hD m hW v hv hu (unit_of_fst _ (by rw [← htr, hρe, trace_single_eq_same]))
  choose bb hbb using fun i : Fin m => hρs (single 0 i.succ (1 : k))
  choose cc hcc using fun i : Fin m => hρs (single i.succ 0 (1 : k))
  set f : Fin m → B := fun i => e * bb i * v i with hf
  set g' : Fin m → B := fun i => v i * cc i * e with hg'
  have hfg' : ∀ i, f i * g' i = D (f i * g' i) • e := by
    intro i
    have : f i * g' i = e * (bb i * v i * (v i * cc i)) * e := by simp only [hf, hg']; noncomm_ring
    rw [this]; exact hcor _
  have hρf : ∀ i, ρ (f i) = single 0 i.succ 1 := by
    intro i; simp only [hf, map_mul, hρe, hbb, hρv, single_mul_single_same, mul_one]
  have hρg' : ∀ i, ρ (g' i) = single i.succ 0 1 := by
    intro i; simp only [hg', map_mul, hρe, hcc, hρv, single_mul_single_same, mul_one]
  have hκ : ∀ i, (D (f i * g' i)).fst = 1 := by
    intro i; rw [← htr, map_mul, hρf, hρg', single_mul_single_same, mul_one, trace_single_eq_same]
  have hκu : ∀ i, IsUnit (D (f i * g' i)) := fun i => unit_of_fst _ (hκ i)
  choose uu huu using hκu
  set g : Fin m → B := fun i => ((↑(uu i)⁻¹ : (DualNumber k))) • g' i with hg
  have hfg : ∀ i, f i * g i = e := by
    intro i
    simp only [hg, mul_smul_comm]
    rw [hfg', ← huu, smul_smul, Units.inv_mul, one_smul]
  have hρg : ∀ i, ρ (g i) = single i.succ 0 1 := by
    intro i; rw [hg, hρsmul, hρg', fst_inv_of _ (by rw [huu]; exact hκ i), one_smul]
  set F : Fin (m + 1) → B := Fin.cons e f with hF
  set G : Fin (m + 1) → B := Fin.cons e g with hG
  have eF : ∀ j, e * F j = F j := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simp [hF, ee]
    · simp only [hF, Fin.cons_succ, hf, ← mul_assoc, ee]
  have Ge : ∀ j, G j * e = G j := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simp [hG, ee]
    · simp only [hG, Fin.cons_succ, hg, hg', smul_mul_assoc, mul_assoc, ee]
  have FG : ∀ j l, F j * G l = if j = l then e else 0 := by
    intro j l
    refine Fin.cases (Fin.cases ?_ (fun l => ?_) l) (fun j => Fin.cases ?_ (fun l => ?_) l) j
    · simp [hF, hG, ee]
    · simp only [hF, hG, Fin.cons_zero, Fin.cons_succ, hg, hg', mul_smul_comm, ← mul_assoc, ev, zero_mul,
        smul_zero, if_neg (Fin.succ_ne_zero l).symm]
    · simp only [hF, hG, Fin.cons_zero, Fin.cons_succ, hf, mul_assoc, ve, mul_zero, if_neg (Fin.succ_ne_zero j)]
    · by_cases h : j = l
      · subst h; simp only [hF, hG, Fin.cons_succ, hfg, if_true]
      · rw [if_neg (fun e => h (Fin.succ_injective _ e))]
        simp only [hF, hG, Fin.cons_succ, hf, hg, hg', mul_smul_comm]
        have : e * bb j * v j * (v l * cc l * e) = e * bb j * (v j * v l) * cc l * e := by noncomm_ring
        rw [this, hv.1 j l h, mul_zero, zero_mul, zero_mul, smul_zero]
  have hρF : ∀ j, ρ (F j) = single 0 j 1 := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simp [hF, hρe]
    · simp [hF, hρf]
  have hρG : ∀ j, ρ (G j) = single j 0 1 := by
    intro j; refine Fin.cases ?_ (fun i => ?_) j
    · simp [hG, hρe]
    · simp [hG, hρg]
  set E : Fin (m + 1) → Fin (m + 1) → B := fun j l => G j * F l with hE
  have EE : ∀ j l l' r, E j l * E l' r = if l = l' then E j r else 0 := by
    intro j l l' r
    simp only [hE]
    rw [show G j * F l * (G l' * F r) = G j * (F l * G l') * F r by noncomm_ring, FG]
    split_ifs
    · rw [mul_assoc, eF]
    · simp
  have DE : ∀ j l, D (E j l) = if l = j then 1 else 0 := by
    intro j l
    simp only [hE]
    rw [hD, FG]
    split_ifs
    · exact hDe
    · simp
  have hρE : ∀ j l, ρ (E j l) = single j l 1 := by
    intro j l; simp only [hE, map_mul, hρF, hρG, single_mul_single_same, mul_one]
  have hsum : ∑ j, E j j = 1 := by
    set h := 1 - ∑ j, E j j with hh
    have vE : Orth fun i : Fin m => E i.succ i.succ := by
      refine ⟨fun i i' hii' => ?_, fun i => ?_⟩
      · rw [EE, if_neg (fun e => hii' (Fin.succ_injective _ e))]
      · rw [EE, if_pos rfl]
    have sE : ∀ l, (∑ j, E j j) * E l l = E l l := by
      intro l
      rw [Finset.sum_mul, Finset.sum_eq_single l (fun j _ hj => by rw [EE, if_neg hj]) (by simp), EE, if_pos rfl]
    have Es : ∀ l, E l l * (∑ j, E j j) = E l l := by
      intro l
      rw [Finset.mul_sum, Finset.sum_eq_single l (fun j _ hj => by rw [EE, if_neg (Ne.symm hj)]) (by simp), EE, if_pos rfl]
    have hd : D h = 0 := by
      rw [hh, map_sub, map_sum, hD1]
      simp only [DE, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      simp
    have hu1 : IsUnit (∏ i : Fin m, D (E i.succ i.succ)) := by
      simp only [DE, if_true, Finset.prod_const_one]; exact isUnit_one
    have := eq_zero_of_orth D hD m hW (fun i : Fin m => E i.succ i.succ) vE hu1 h
      (fun i => by rw [hh, sub_mul, one_mul, sE, sub_self])
      (fun i => by rw [hh, mul_sub, mul_one, Es, sub_self]) hd
    rw [hh, sub_eq_zero] at this
    exact this.symm
  have hFxG : ∀ x j l, F j * x * G l = D (x * E l j) • e := by
    intro x j l
    have h0 : F j * x * G l = e * (F j * x * G l) * e := by
      rw [show e * (F j * x * G l) * e = (e * F j) * x * (G l * e) by noncomm_ring, eF, Ge]
    rw [h0, hcor, ← h0]
    congr 1
    rw [hD (F j * x) (G l), ← mul_assoc, hD (G l * F j) x]
  have hexp : ∀ x : B, x = ∑ j, ∑ l, D (x * E l j) • E j l := by
    intro x
    have h1 : x = ∑ j, ∑ l, E j j * x * E l l := by
      conv_lhs => rw [← one_mul x, ← mul_one (1 * x), ← hsum]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have h2 : E j j * x * E l l = G j * (F j * x * G l) * F l := by simp only [hE]; noncomm_ring
    rw [h2, hFxG, mul_smul_comm, smul_mul_assoc, Ge]
  refine ⟨E, fun b c => ?_, ?_, fun b => ?_, fun b j l => ?_⟩
  · refine Matrix.ext fun j l => ?_
    rw [Matrix.mul_apply]
    simp only [of_apply]
    calc D (b * c * E l j) = D (b * (∑ p, ∑ q, D (c * E q p) • E p q) * E l j) := by rw [← hexp c]
      _ = ∑ p, ∑ q, D (c * E q p) * D (b * (E p q * E l j)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
          mul_assoc]
      _ = ∑ p, D (c * E l p) * D (b * E p j) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [EE]
        rw [Finset.sum_eq_single l (fun q _ hq => by rw [if_neg hq, mul_zero, map_zero, mul_zero]) (by simp),
          if_pos rfl]
      _ = ∑ p, D (b * E p j) * D (c * E l p) := Finset.sum_congr rfl fun p _ => mul_comm _ _
  · refine Matrix.ext fun j l => ?_
    simp only [of_apply, DE, one_apply]
  · rw [← map_sum, ← Finset.mul_sum, hsum, mul_one]
  · rw [← htr, map_mul, hρE, trace_mul_single]
    simp
end

end ArtinAllFieldsProofs.NyssenRouquierDualNumbers
