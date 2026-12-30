import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.BlockScalars
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise Matrix
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (IsPair chP chM)
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev)
open ArtinGaloisProofs.GenEigenPartAdditive (lv ev')

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

def sg (hi : i ≤ n) : Fin i ⊕ Fin (n - i) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))

theorem sg_inl_val (hi : i ≤ n) (k : Fin i) : (sg hi (.inl k)).val = k.val := by simp [sg]

theorem blockIndex_inr_val₃ (hi : i ≤ n) (k : Fin (n - i)) : (sg hi (.inr k)).val = i + k.val := by simp [sg]

theorem side_sg (hi : i ≤ n) : Side (sg hi) i := fun p q => by
  rcases p with p | p <;> rcases q with q | q <;> simp [sg_inl_val, blockIndex_inr_val₃]

theorem side_sumComm_trans_sg (hi : i ≤ n) : Side ((Equiv.sumComm (Fin (n - i)) (Fin i)).trans (sg hi)) i := fun p q => by
  rcases p with p | p <;> rcases q with q | q <;> simp [sg_inl_val, blockIndex_inr_val₃]

theorem lv_inl (hi : i ≤ n) (k : Fin i) :
    (lv (n := n) ϖ (.inl k)).1 = emb (sg hi) (ArtinGalois.CyclicBaseChangeInputs.lp (k.val + 1) ϖ) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨p, rfl⟩ := (sg hi).surjective a
  obtain ⟨q, rfl⟩ := (sg hi).surjective b
  rw [emb_apply]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [lv, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, Matrix.diagonal_apply, Matrix.one_apply, sg_inl_val, blockIndex_inr_val₃] <;>
    (intros; first | omega | (split_ifs <;> simp_all <;> omega))

theorem lv_inr (hi : i ≤ n) (k : Fin (n - i)) :
    (lv (n := n) ϖ (.inr k)).1 =
      emb ((Equiv.sumComm (Fin (n - i)) (Fin i)).trans (sg hi)) (ArtinGalois.CyclicBaseChangeInputs.lp (k.val + 1) ϖ) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  obtain ⟨p, rfl⟩ := ((Equiv.sumComm (Fin (n - i)) (Fin i)).trans (sg hi)).surjective a
  obtain ⟨q, rfl⟩ := ((Equiv.sumComm (Fin (n - i)) (Fin i)).trans (sg hi)).surjective b
  rw [emb_apply]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [lv, ArtinGalois.CyclicBaseChangeInputs.lm, ArtinGalois.CyclicBaseChangeInputs.lp, diagonalGL₂, Matrix.diagonal_apply, Matrix.one_apply, sg_inl_val, blockIndex_inr_val₃] <;>
    (intros; first | omega | (split_ifs <;> simp_all <;> omega))

theorem sqc (x : LocalCorrespondence.LF) : (Real.sqrt (x.q : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast lt_trans zero_lt_one (one_lt_q x)))

theorem rpow_half (x : LocalCorrespondence.LF) (a : ℕ) : SymplecticTransfer.qv x.v ^ ((a : ℝ) / 2) = Real.sqrt (SymplecticTransfer.qv x.v) ^ a := by
  have q0 : 0 ≤ SymplecticTransfer.qv x.v := (SymplecticTransfer.residueCard_pos₃ x.v).le
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul q0]
  congr 1; ring

theorem esymm_ext {α β : Multiset ℂ} {m : ℕ} (ha : α.card = m) (hb : β.card = m)
    (h : ∀ r, 1 ≤ r → r ≤ m → α.esymm r = β.esymm r) : α = β := by
  have key : (α.map fun a => Polynomial.X - Polynomial.C a).prod = (β.map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, ha, hb]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    rcases Nat.eq_zero_or_pos r with rfl | h0
    · simp [Multiset.esymm]
    · rw [h r h0 (by omega)]
  rw [← Polynomial.roots_multiset_prod_X_sub_C α, key, Polynomial.roots_multiset_prod_X_sub_C]

theorem map_perm {κ β : Type} [Fintype κ] {f g : κ → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ π : κ ≃ κ, ∀ k, f k = g (π k) := by
  have hc : ∀ b, Fintype.card {k // f k = b} = Fintype.card {k // g k = b} := fun b => by
    have := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [eq_comm (a := b)] at this
    exact this
  refine ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hc b), fun k => ?_⟩
  exact (Equiv.ofFiberEquiv_map _ k).symm

theorem agree_of (hu : RamanujanSelberg.Unif x.v ϖ) (A : x.K →*₀ ℂ) (χ0 : x.Kˣ →* ℂˣ)
    (h1 : ∀ u : x.K, Valued.v u = 1 → A u = cK χ0 u) (h2 : A ϖ = cK χ0 (ϖ : x.K)) : Agree A χ0 := fun z => by
  rw [← characterOnField_coe, cK_eq_uniformizer_zpow_mul_unitPart hu χ0 z.ne_zero, ← h1 _ (valuation_unitPart hu z.ne_zero), ← h2, ← map_zpow₀, ← map_mul,
    ← Units.val_zpow_eq_zpow_val, uniformizer_pow_order_mul_unitPart]

variable {A : Fin i → x.K →*₀ ℂ} {B : Fin (n - i) → x.K →*₀ ℂ}

theorem nu_iff (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hi : i ≤ n) {w : Shuffle₂ n i} (hadm : Adm C χ w) :
    (∀ j, nu C χ w (lv ϖ j) = ev' ϖ A B j) ↔
      (Finset.univ.val.map fun k => par C ϖ w (sg hi (.inl k))) = (Finset.univ.val.map fun k => A k ϖ) ∧
      (Finset.univ.val.map fun k => par C ϖ w (sg hi (.inr k))) = (Finset.univ.val.map fun k => B k ϖ) := by
  have e1 : ∀ k : Fin i, nu C χ w (lv ϖ (.inl k)) = (Real.sqrt (x.q : ℝ) : ℂ) ^ ((k.val + 1) * (i - (k.val + 1))) /
      (Real.sqrt (x.q : ℝ) : ℂ) ^ ((k.val + 1) * (n - i)) *
      (Finset.univ.val.map fun k => par C ϖ w (sg hi (.inl k))).esymm (k.val + 1) := fun k => by
    haveI : NeZero i := ⟨by have := k.isLt; omega⟩
    rw [nu_blk h hχ hc hadm (side_sg hi) (s := 0) (fun k => by rw [sg_inl_val, zero_add]) (r := k.val + 1) k.isLt _ (lv_inl hi k), residueCard_eq_qv]
    congr 1
    rw [show -(((n : ℝ) - i) / 2 - ((0 : ℕ) : ℝ)) * ((k.val + 1 : ℕ) : ℝ) = -((((k.val + 1) * (n - i) : ℕ) : ℝ) / 2) by
      rw [Nat.cast_mul, Nat.cast_sub hi]; push_cast; ring, Real.rpow_neg (SymplecticTransfer.residueCard_pos₃ x.v).le, rpow_half]
    push_cast; ring
  have e2 : ∀ k : Fin (n - i), nu C χ w (lv ϖ (.inr k)) = (Real.sqrt (x.q : ℝ) : ℂ) ^ ((k.val + 1) * (n - i - (k.val + 1))) *
      (Real.sqrt (x.q : ℝ) : ℂ) ^ ((k.val + 1) * i) *
      (Finset.univ.val.map fun k => par C ϖ w (sg hi (.inr k))).esymm (k.val + 1) := fun k => by
    haveI : NeZero (n - i) := ⟨by have := k.isLt; omega⟩
    rw [nu_blk h hχ hc hadm (side_sumComm_trans_sg hi) (s := i) (fun k => by simp [blockIndex_inr_val₃]) (r := k.val + 1) k.isLt _ (lv_inr hi k), residueCard_eq_qv]
    congr 1
    rw [show -(((n : ℝ) - (n - i : ℕ)) / 2 - (i : ℝ)) * ((k.val + 1 : ℕ) : ℝ) = (((k.val + 1) * i : ℕ) : ℝ) / 2 by
      rw [Nat.cast_sub hi]; push_cast; ring, rpow_half]
    push_cast; ring
  constructor
  · intro H
    refine ⟨esymm_ext (m := i) (by simp) (by simp) fun r h1 h2 => ?_, esymm_ext (m := n - i) (by simp) (by simp) fun r h1 h2 => ?_⟩
    · have := H (.inl ⟨r - 1, by omega⟩)
      rw [e1] at this
      simp only [ev', Sum.elim_inl, chP, show r - 1 + 1 = r by omega] at this
      exact mul_left_cancel₀ (div_ne_zero (pow_ne_zero _ (sqc x)) (pow_ne_zero _ (sqc x))) this
    · have := H (.inr ⟨r - 1, by omega⟩)
      rw [e2] at this
      simp only [ev', Sum.elim_inr, chM, show r - 1 + 1 = r by omega] at this
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ (sqc x)) (pow_ne_zero _ (sqc x))) this
  · rintro ⟨H1, H2⟩ (k | k)
    · rw [e1, H1]; rfl
    · rw [e2, H2]; rfl

theorem card_shuffles_eq_shuffleCount (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) (hi : i ≤ n) (hP : IsPair χ i A B) :
    Nat.card {w : Shuffle₂ n i // Adm C χ w ∧ ∀ j, nu C χ w (lv ϖ j) = ev' ϖ A B j} = ShuffleCount C A B := by
  have img : ∀ (w : Shuffle₂ n i), ∀ r, r ∈ Finset.univ.image (fun k => w.1 (sg hi (.inl k))) ↔ ∃ a : Fin n, a.val < i ∧ w.1 a = r := by
    intro w r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨_, by rw [sg_inl_val]; exact k.isLt, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a.val, ha⟩, congrArg w.1 (Fin.ext (sg_inl_val hi _))⟩
  have fwd : ∀ w : Shuffle₂ n i, Adm C χ w ∧ (∀ j, nu C χ w (lv ϖ j) = ev' ϖ A B j) →
      ∃ e, IsConcatenationAlong C A B e ∧ Finset.univ.image (fun k => w.1 (sg hi (.inl k))) = Finset.univ.image fun k => e (.inl k) := by
    rintro w ⟨hadm, hnu⟩
    obtain ⟨H1, H2⟩ := (nu_iff h hχ hc hi hadm).1 hnu
    obtain ⟨p, hp⟩ := map_perm H1.symm
    obtain ⟨q, hq⟩ := map_perm H2.symm
    refine ⟨(Equiv.sumCongr p q).trans ((sg hi).trans w.1), ⟨fun k => agree_of hχ.1 _ _ (fun u hu => ?_) (hp k),
      fun k => agree_of hχ.1 _ _ (fun u hu => ?_) (hq k)⟩, ?_⟩
    · rw [hP.1 k u hu]
      show 1 = cK (C (w.1 (sg hi (.inl (p k))))) u
      rw [hadm _ u hu, if_pos (by rw [sg_inl_val]; exact (p k).isLt)]
    · rw [hP.2 k u hu]
      show _ = cK (C (w.1 (sg hi (.inr (q k))))) u
      rw [hadm _ u hu, if_neg (by rw [blockIndex_inr_val₃]; omega)]
    · ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨k, hk⟩ => ⟨p.symm k, by simpa using hk⟩, fun ⟨k, hk⟩ => ⟨p k, by simpa using hk⟩⟩
  refine Nat.card_congr (Equiv.ofBijective (fun w => ⟨Finset.univ.image (fun k => w.1.1 (sg hi (.inl k))), fwd w.1 w.2⟩) ⟨?_, ?_⟩)
  · intro w w' hh
    have hS := congrArg Subtype.val hh
    exact Subtype.ext (sh_bij fun r => by rw [← img w.1, ← img w'.1]; exact Iff.of_eq (congrArg (r ∈ ·) hS))
  · rintro ⟨S, e, ⟨hA, hB⟩, rfl⟩
    obtain ⟨w, s, hs, hσ⟩ := sh_split i ((sg hi).symm.trans e)
    have he : ∀ p, e p = w.1 (s (sg hi p)) := fun p => by
      have := congrArg (fun σ : Perm (Fin n) => σ (sg hi p)) hσ
      simpa using this
    have hl : ∀ k : Fin i, ∃ k', s (sg hi (.inl k)) = sg hi (.inl k') := fun k =>
      ⟨⟨_, (hs _).2 (by rw [sg_inl_val]; exact k.isLt)⟩, Fin.ext (sg_inl_val hi ⟨_, (hs _).2 (by rw [sg_inl_val]; exact k.isLt)⟩).symm⟩
    have hr : ∀ k : Fin (n - i), ∃ k', s (sg hi (.inr k)) = sg hi (.inr k') := fun k => by
      obtain ⟨p, hp⟩ := (sg hi).surjective (s (sg hi (.inr k)))
      rcases p with p | p
      · have := (hs (sg hi (.inr k))).1 (by rw [← hp, sg_inl_val]; exact p.isLt)
        rw [blockIndex_inr_val₃] at this; omega
      · exact ⟨p, hp.symm⟩
    choose p hp using hl
    choose q hq using hr
    have bp : Function.Bijective p := Finite.injective_iff_bijective.1 fun a b e' =>
      Sum.inl_injective ((sg hi).injective (s.injective (by rw [hp, hp, e'])))
    have bq : Function.Bijective q := Finite.injective_iff_bijective.1 fun a b e' =>
      Sum.inr_injective ((sg hi).injective (s.injective (by rw [hq, hq, e'])))
    have hadm : Adm C χ w := fun a u hu => by
      obtain ⟨r, rfl⟩ := (sg hi).surjective a
      have u0 : u ≠ 0 := fun e0 => by rw [e0, map_zero] at hu; exact zero_ne_one hu
      rcases r with r | r
      · obtain ⟨k, rfl⟩ := bp.2 r
        rw [if_pos (by rw [sg_inl_val]; exact (p k).isLt), ← hp, ← he, ← hP.1 k u hu]
        exact ((hA k (Units.mk0 u u0)).trans (characterOnField_coe _ _).symm).symm
      · obtain ⟨k, rfl⟩ := bq.2 r
        rw [if_neg (by rw [blockIndex_inr_val₃]; omega), ← hq, ← he, ← hP.2 k u hu]
        exact ((hB k (Units.mk0 u u0)).trans (characterOnField_coe _ _).symm).symm
    refine ⟨⟨w, hadm, (nu_iff h hχ hc hi hadm).2 ⟨?_, ?_⟩⟩, Subtype.ext ?_⟩
    · conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective p bp), Multiset.map_map]
      refine Multiset.map_congr rfl fun k _ => ?_
      show cK (C (w.1 (sg hi (.inl (p k))))) _ = _
      rw [← hp, ← he, hA k ϖ, characterOnField_coe]
    · conv_lhs => rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective q bq), Multiset.map_map]
      refine Multiset.map_congr rfl fun k _ => ?_
      show cK (C (w.1 (sg hi (.inr (q k))))) _ = _
      rw [← hq, ← he, hB k ϖ, characterOnField_coe]
    · ext r
      simp only [Finset.mem_image, Finset.mem_univ, true_and, he, hp]
      exact ⟨fun ⟨k, hk⟩ => by obtain ⟨k', rfl⟩ := bp.2 k; exact ⟨k', hk⟩, fun ⟨k, hk⟩ => ⟨p k, hk⟩⟩

end ArtinGaloisProofs.ShuffleOrbitFiltration
