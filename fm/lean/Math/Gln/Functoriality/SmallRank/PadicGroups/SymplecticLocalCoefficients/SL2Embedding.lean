import Gln.Functoriality.SmallRank.AutomorphicForms.GenericTransfer.BorelFunctionals
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.WhittakerFunctional
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.Recursion
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
abbrev GG (v : Pl F) (n : ℕ) := Sp (1 + n) (Fv F v)
def tp (n : ℕ) : SymplecticIndex₂ (1 + n) := .inl (Fin.castAdd n 0)
def bt (n : ℕ) : SymplecticIndex₂ (1 + n) := .inr (Fin.castAdd n 0)
def em : SymplecticIndex₂ n → SymplecticIndex₂ (1 + n) := Sum.map (Fin.natAdd 1) (Fin.natAdd 1)
def eq (n : ℕ) : SymplecticIndex₂ 1 ⊕ SymplecticIndex₂ n ≃ SymplecticIndex₂ (1 + n) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
theorem eq_inl_inl_zero : eq n (.inl (.inl 0)) = tp n := rfl
theorem eq_inl_inr_zero : eq n (.inl (.inr 0)) = bt n := rfl
theorem eq_em (c) : eq n (.inr c) = em c := by cases c <;> rfl
theorem index_eq_top_or_bot_or_embed (i : SymplecticIndex₂ (1 + n)) : i = tp n ∨ i = bt n ∨ ∃ c, i = em c := by
  obtain ⟨(x | x) | c, rfl⟩ := (eq n).surjective i
  · exact .inl (by rw [Subsingleton.elim x 0]; rfl)
  · exact .inr (.inl (by rw [Subsingleton.elim x 0]; rfl))
  · exact .inr (.inr ⟨c, eq_em c⟩)
theorem em_inj {c d : SymplecticIndex₂ n} : em c = em d ↔ c = d := by rw [← eq_em, ← eq_em, (eq n).apply_eq_iff_eq, Sum.inr.injEq]
theorem ne3 : tp n ≠ bt n ∧ bt n ≠ tp n ∧ (∀ c, em c ≠ tp n) ∧ (∀ c, tp n ≠ em c) ∧ (∀ c, em c ≠ bt n) ∧ ∀ c, bt n ≠ em c := by
  simp only [← eq_em, ← eq_inl_inl_zero, ← eq_inl_inr_zero, Ne, (eq n).apply_eq_iff_eq]; simp
theorem tp_swap_eq_bt : (tp n).swap = bt n := rfl
theorem bt_swap_eq_tp : (bt n).swap = tp n := rfl
theorem em_swap (c : SymplecticIndex₂ n) : (em c).swap = em c.swap := by cases c <;> rfl
theorem sg_em_eq (c : SymplecticIndex₂ n) : sg (Fv F v) (em c) = sg _ c := by cases c <;> rfl
theorem pp_tp_eq_zero : pp (tp n) = 0 := by simp [pp, tp, ρ_l]
theorem pp_bt_eq : pp (bt n) = -1 - 2 * n := by have := indexPosition_swap (tp n); rw [tp_swap_eq_bt, pp_tp_eq_zero] at this; push_cast at this; omega
theorem pp_em_eq_sub_one (c : SymplecticIndex₂ n) : pp (em c) = pp c - 1 := by
  rcases c with c | c <;> have := c.2 <;> simp only [pp, em, Sum.map_inl, Sum.map_inr, ρ_l, ρ_r, Fin.val_natAdd] <;> omega
theorem wq3 : wtL (maximalParabolicCocharacter 1 n) (tp n) = 1 ∧ wtL (maximalParabolicCocharacter 1 n) (bt n) = -1 ∧ ∀ c, wtL (maximalParabolicCocharacter 1 n) (em c) = 0 :=
  ⟨rfl, rfl, fun c => by cases c <;> simp only [wtL, maximalParabolicCocharacter, em, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Fin.val_natAdd] <;>
    rw [if_neg (by omega)] <;> rfl⟩
theorem wtB_em (c : SymplecticIndex₂ n) : wtB (1 + n) (em c) = wtB n c := by cases c <;> simp [wtB, em]
theorem prod_IX_one_add {A : Type} [CommMonoid A] (f : SymplecticIndex₂ (1 + n) → A) : ∏ i, f i = f (tp n) * f (bt n) * ∏ c, f (em c) := by
  rw [← (eq n).prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]; simp [eq_em, eq_inl_inl_zero, eq_inl_inr_zero]
def bm {k : Type} [Field k] (A : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k) (h : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k) : Matrix (SymplecticIndex₂ (1 + n)) (SymplecticIndex₂ (1 + n)) k :=
  reindex (eq n) (eq n) (fromBlocks A 0 0 h)
section
variable {k : Type} [Field k] {A A' : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k} {h h' : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k}
theorem bm_apply_eq_fromBlocks₂ (x y) : bm A h (eq n x) (eq n y) = fromBlocks A 0 0 h x y := by simp [bm]
theorem blockMatrix_mul₅ : bm A h * bm A' h' = bm (A * A') (h * h') := by
  simp [bm, submatrix_mul_equiv, fromBlocks_multiply]
theorem bm_transpose : (bm A h)ᵀ = bm Aᵀ hᵀ := by simp [bm, fromBlocks_transpose]
theorem blockMatrix_inj₂ (e : bm A h = bm A' h') : A = A' ∧ h = h' := by
  have := fromBlocks_inj.1 ((reindex (eq n) (eq n)).injective e); exact ⟨this.1, this.2.2.2⟩
theorem J_eq_bm_J_J : Matrix.J (Fin (1 + n)) k = bm (Matrix.J _ k) (Matrix.J _ k) := Matrix.ext fun i j => by
  obtain ⟨i, rfl⟩ := (eq n).surjective i; obtain ⟨j, rfl⟩ := (eq n).surjective j
  rw [bm_apply_eq_fromBlocks₂]
  rcases i with (i | i) | (i | i) <;> rcases j with (j | j) | (j | j) <;>
    simp [eq, Matrix.J, one_apply, Fin.ext_iff] <;> omega
theorem blockMatrix_one₄ : bm (1 : Matrix (SymplecticIndex₂ 1) (SymplecticIndex₂ 1) k) (1 : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) k) = 1 := by simp [bm]
theorem bm9 : bm A h (tp n) (tp n) = A (.inl 0) (.inl 0) ∧ bm A h (tp n) (bt n) = A (.inl 0) (.inr 0) ∧
    bm A h (bt n) (tp n) = A (.inr 0) (.inl 0) ∧ bm A h (bt n) (bt n) = A (.inr 0) (.inr 0) ∧
    (∀ c, bm A h (tp n) (em c) = 0) ∧ (∀ c, bm A h (bt n) (em c) = 0) ∧ (∀ c, bm A h (em c) (tp n) = 0) ∧
    (∀ c, bm A h (em c) (bt n) = 0) ∧ ∀ c d, bm A h (em c) (em d) = h c d := by
  simp only [← eq_em, ← eq_inl_inl_zero, ← eq_inl_inr_zero, bm_apply_eq_fromBlocks₂]; simp
end
def blk : Sp 1 (Fv F v) × Sp n (Fv F v) →* GG v n where
  toFun p := ⟨bm p.1.val p.2.val, by
    rw [SymplecticGroup.mem_iff, J_eq_bm_J_J, bm_transpose, blockMatrix_mul₅, blockMatrix_mul₅, SymplecticGroup.mem_iff.1 p.1.2, SymplecticGroup.mem_iff.1 p.2.2]⟩
  map_one' := Subtype.ext blockMatrix_one₄
  map_mul' _ _ := Subtype.ext blockMatrix_mul₅.symm
def io : Sp n (Fv F v) →* GG v n := blk.comp (MonoidHom.inr _ _)
def d1 : (Fv F v)ˣ →* Sp 1 (Fv F v) := MonoidHom.mk' (fun a => mS (dg fun _ => a)) fun a b => by
  rw [← siegelLevi_mul]; congr 1; exact Units.ext (by simp [dg])
def DD : (Fv F v)ˣ →* GG v n := blk.comp ((MonoidHom.inl _ _).comp d1)
variable (v n) in
def w1 : GG v n := blk (SymplecticGroup.symJ _ _, 1)
variable {g k l u : GG v n} {h : Sp n (Fv F v)} {a : (Fv F v)ˣ}
theorem io_val_eq_blockMatrix : (io h : GG v n).val = bm 1 h.val := rfl
theorem Dio_val : (DD a * io h : GG v n).val = bm (d1 a).val h.val := by
  show bm _ _ * bm _ _ = _; rw [blockMatrix_mul₅]; simp
theorem d1v : (d1 a).val (.inl 0) (.inl 0) = a ∧ (d1 a).val (.inl 0) (.inr 0) = 0 ∧ (d1 a).val (.inr 0) (.inl 0) = 0 ∧
    (d1 a).val (.inr 0) (.inr 0) = (a : Fv F v)⁻¹ := by
  simp [d1, mS, dg]
theorem w1_val : (w1 v n).val = bm (Matrix.J _ _) 1 := rfl
theorem DD_mul_io_comm : (DD a : GG v n) * io h = io h * DD a := by simp [DD, io, ← map_mul]
theorem w1_mul_io_comm : w1 v n * io h = io h * w1 v n := by simp [w1, io, ← map_mul]
theorem w1_D : w1 v n * DD a = DD a⁻¹ * w1 v n := by
  simp only [w1, DD, MonoidHom.comp_apply, ← map_mul]; congr 1
  refine Prod.ext (Subtype.ext (Matrix.ext ?_)) rfl
  rintro (i | i) (j | j) <;> simp [d1, mS, dg, mul_apply, Matrix.J, Subsingleton.elim i 0, Subsingleton.elim j 0]
theorem IX_one_add_pair_induction {M M' : Matrix (SymplecticIndex₂ (1 + n)) (SymplecticIndex₂ (1 + n)) (Fv F v)} {p : SymplecticIndex₂ (1 + n) → SymplecticIndex₂ (1 + n) → Prop}
    (h : p (tp n) (tp n) ∧ p (tp n) (bt n) ∧ p (bt n) (tp n) ∧ p (bt n) (bt n) ∧ (∀ c, p (tp n) (em c)) ∧
      (∀ c, p (bt n) (em c)) ∧ (∀ c, p (em c) (tp n)) ∧ (∀ c, p (em c) (bt n)) ∧ ∀ c d, p (em c) (em d)) (i j) : p i j := by
  rcases index_eq_top_or_bot_or_embed i with rfl | rfl | ⟨c, rfl⟩ <;> rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩ <;> simp [h]
theorem forall_IX_one_add_pair_iff {p : SymplecticIndex₂ (1 + n) → SymplecticIndex₂ (1 + n) → Prop} : (∀ i j, p i j) ↔
    p (tp n) (tp n) ∧ p (tp n) (bt n) ∧ p (bt n) (tp n) ∧ p (bt n) (bt n) ∧ (∀ c, p (tp n) (em c)) ∧
      (∀ c, p (bt n) (em c)) ∧ (∀ c, p (em c) (tp n)) ∧ (∀ c, p (em c) (bt n)) ∧ ∀ c d, p (em c) (em d) :=
  ⟨fun h => by simp [h], fun h i j => by
    rcases index_eq_top_or_bot_or_embed i with rfl | rfl | ⟨c, rfl⟩ <;> rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩ <;> simp [h]⟩
theorem Dio_M : DD a * io h ∈ MaximalParabolicLevi v 1 n := mem_leviSp.2 (forall_IX_one_add_pair_iff.2 (by rw [Dio_val]; simp [bm9, wq3, d1v]))
theorem M_dec (hl : l ∈ MaximalParabolicLevi v 1 n) : ∃ a h, l = DD a * io h := by
  have z := forall_IX_one_add_pair_iff.1 (mem_leviSp.1 hl)
  simp only [wq3] at z
  norm_num at z
  have e : l.val = bm (l.val.submatrix (eq n ∘ .inl) (eq n ∘ .inl)) (l.val.submatrix em em) :=
    Matrix.ext (forall_IX_one_add_pair_iff.2 (by simp [bm9, z, eq_inl_inl_zero, eq_inl_inr_zero]))
  have s := SymplecticGroup.mem_iff.1 l.2
  rw [e, J_eq_bm_J_J, bm_transpose, blockMatrix_mul₅, blockMatrix_mul₅] at s
  have s1 := congrFun₂ (blockMatrix_inj₂ s).1 (.inr 0) (.inl 0)
  simp [mul_apply, Matrix.J, eq_inl_inl_zero, eq_inl_inr_zero, z] at s1
  refine ⟨Units.mk0 (l.val (tp n) (tp n)) (right_ne_zero_of_mul_eq_one s1), ⟨_, SymplecticGroup.mem_iff.2 (blockMatrix_inj₂ s).2⟩,
    Subtype.ext (Matrix.ext (forall_IX_one_add_pair_iff.2 ?_))⟩
  rw [Dio_val]; simp [bm9, d1v, z, eq_inv_of_mul_eq_one_left s1]
theorem exists_iwasawa_decomposition_sl2Sp (g : GG v n) : ∃ u ∈ MaximalParabolicRadical₂ v 1 n, ∃ a h, ∃ k ∈ Kv (1 + n) v, g = u * (DD a * io h) * k := by
  obtain ⟨p, hp, k, hk, rfl⟩ := SymplecticTransfer.G4.iwasawa_decomposition_parabolicSp₂ (maximalParabolicCocharacter 1 n) g
  obtain ⟨a, h, e⟩ := M_dec (leviProjection_mem_leviSp hp)
  exact ⟨_, mul_leviProjection_inv_mem_radical hp, a, h, k, hk, by rw [← e, inv_mul_cancel_right]⟩
theorem pj_unipotent_mul_levi (hu : u ∈ MaximalParabolicRadical₂ v 1 n) (hl : l ∈ MaximalParabolicLevi v 1 n) : pj (maximalParabolicCocharacter 1 n) (u * l) = l := by
  rw [leviProjection_mul (uSp_le _ hu) (leviSp_le _ hl), pj_eq_one_of_mem_uSp hu, pj_eq_self_of_mem_leviSp hl, one_mul]
theorem K_dec (hu : u ∈ MaximalParabolicRadical₂ v 1 n) (hk : u * (DD a * io h) ∈ Kv (1 + n) v) : ‖a.val‖ = 1 ∧ h ∈ Kv n v := by
  have p := mul_mem (uSp_le _ hu) (leviSp_le _ (Dio_M (a := a) (h := h)))
  have : ∀ i j, ‖(DD a * io h : GG v n).val i j‖ ≤ 1 := fun i j => by
    rw [← pj_unipotent_mul_levi hu Dio_M, leviProjection_apply p]; split_ifs; exact mem_integralSp_iff.1 hk i j; simp
  simp only [forall_IX_one_add_pair_iff, Dio_val, bm9, d1v, norm_inv] at this
  exact ⟨this.1.antisymm ((inv_le_one₀ (by simp)).1 this.2.2.2.1), mem_integralSp_iff.2 this.2.2.2.2.2.2.2.2⟩
theorem io_mem_Kv (hk : h ∈ Kv n v) : io h ∈ Kv (1 + n) v := mem_integralSp_iff.2 (forall_IX_one_add_pair_iff.2 (by simp [io_val_eq_blockMatrix, bm9, mem_integralSp_iff.1 hk _ _]))
theorem w1_K : w1 v n ∈ Kv (1 + n) v := mem_integralSp_iff.2 (forall_IX_one_add_pair_iff.2 (by
  simp [w1_val, bm9, Matrix.J, one_apply, apply_ite norm]; intros; split_ifs <;> simp))
theorem continuous_io₂ : Continuous (io : Sp n (Fv F v) → GG v n) := continuous_induced_rng.2 (continuous_matrix (forall_IX_one_add_pair_iff.2 (by
  simp only [Function.comp, io_val_eq_blockMatrix, bm9]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c d => continuous_subtype_val.matrix_elem c d⟩ <;> intros <;> fun_prop)))
theorem io_mem_iwahori [NeZero n] (hk : h ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v n) : io h ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) := mem_I.2 ⟨mem_integralSp_iff.1 (io_mem_Kv (I_le hk)), forall_IX_one_add_pair_iff.2 (by
  have := (inv_pos.2 (residueCard_pos₃ v)).le
  simp [io_val_eq_blockMatrix, bm9, this, pp_em_eq_sub_one]; exact (mem_I.1 hk).2)⟩
theorem em_ne {a b : SymplecticIndex₂ n} (e : a ≠ b) : em a ≠ em b := em_inj.not.2 e
theorem io_Xr {a b : SymplecticIndex₂ n} (e : a ≠ b) (c : Fv F v) : io (SymplecticRootElement e c) = SymplecticRootElement (em_ne e) c :=
  Subtype.ext (Matrix.ext (forall_IX_one_add_pair_iff.2 (by simp [io_val_eq_blockMatrix, bm9, rootElement_Xr_val_apply, ne3, em_swap, em_inj, sg_em_eq, one_apply])))
theorem io_Sw {a b : SymplecticIndex₂ n} (e : a ≠ b) (c : Fv F v) : io (Sw e c) = Sw (em_ne e) c := by simp only [Sw, map_mul, io_Xr]
theorem root_em_of_root [NeZero n] {a b : SymplecticIndex₂ n} (r : IsSimpleAffineRoot a b 0) : IsSimpleAffineRoot (em a) (em b) 0 := .inl ⟨rfl, by have := r.eq; simp only [pp_em_eq_sub_one]; omega⟩
theorem exists_NQ_mul_io_of_mem_NB (hu : u ∈ BorelUnipotentRadicalSp v (1 + n)) : ∃ u' ∈ MaximalParabolicRadical₂ v 1 n, ∃ h ∈ BorelUnipotentRadicalSp v n, u = u' * io h := by
  have b := forall_IX_one_add_pair_iff.1 (mem_unipotentRadicalSp.1 hu)
  have hp : u ∈ parabolicSp v (maximalParabolicCocharacter 1 n) := mem_parabolicSp.2 fun i j e => by
    have := SymplecticLocalCoefficient.wq_antitone_rho (m := 1) (a := j) (b := i)
    have := SymplecticLocalCoefficient.wq_antitone_rho (m := 1) (a := i) (b := j)
    have l : wtB _ i < wtB _ j := ρ_lt.1 (not_le.1 fun x => (this x).not_gt e)
    rw [mem_unipotentRadicalSp.1 hu i j l.le, one_apply_ne (by rintro rfl; omega)]
  obtain ⟨a, h, e⟩ := M_dec (leviProjection_mem_leviSp hp)
  have e' := forall_IX_one_add_pair_iff.1 fun i j => (congrFun₂ (congrArg Subtype.val e) i j).symm.trans (leviProjection_apply hp i j)
  simp only [Dio_val, bm9, d1v, wq3, if_true] at e'
  obtain rfl : a = 1 := Units.ext (by simp [e'.1, b.1])
  refine ⟨_, mul_leviProjection_inv_mem_radical hp, h, mem_unipotentRadicalSp.2 fun i j l => ?_, by rw [e]; simp⟩
  rw [e'.2.2.2.2.2.2.2.2, b.2.2.2.2.2.2.2.2 i j (by simpa [wtB_em] using l)]; simp [one_apply, em_inj]
theorem io_conj_mem_NQ (hu : u ∈ MaximalParabolicRadical₂ v 1 n) : io h * u * (io h)⁻¹ ∈ MaximalParabolicRadical₂ v 1 n :=
  u_conj (leviSp_le _ (by simpa using Dio_M (a := 1) (h := h))) hu
def m0 (μ : Fin (1 + n) → ℤ) : ℤ := μ (Fin.castAdd n 0)
def m1 (μ : Fin (1 + n) → ℤ) : Fin n → ℤ := fun i => μ (Fin.natAdd 1 i)
theorem T_dec [NeZero n] (μ : Fin (1 + n) → ℤ) : T v μ = DD (unif v ^ m0 μ) * io (T v (m1 μ)) :=
  Subtype.ext (Matrix.ext (forall_IX_one_add_pair_iff.2 (by
    have : ∀ c, wtL μ (em c) = wtL (m1 μ) c := fun c => by cases c <;> rfl
    simp only [Dio_val, bm9, d1v]; simp [T_val, ne3, diagonal_apply, em_inj, this]; simp [tp, bt, wtL, ϖ, m0])))
theorem hρ_dec (μ : Fin (1 + n) → ℤ) : hρ μ = (1 + n) * m0 μ + hρ (m1 μ) := by
  simp [hρ, Fin.sum_univ_add, m0, m1]
theorem w1_W : LongWeylElementProperties v 1 n (w1 v n)⁻¹ := by
  have ω1 : SymplecticLocalCoefficient.ω 1 n (tp n) = bt n ∧ SymplecticLocalCoefficient.ω 1 n (bt n) = tp n ∧ ∀ c, SymplecticLocalCoefficient.ω 1 n (em c) = em c := by
    have := pp_tp_eq_zero (n := n); have := pp_bt_eq (n := n)
    refine ⟨SymplecticLocalCoefficient.ρ_ext ?_, SymplecticLocalCoefficient.ρ_ext ?_, fun c => SymplecticLocalCoefficient.ρ_ext ?_⟩ <;> rw [SymplecticLocalCoefficient.ρ_ω]
    rotate_left 2
    have := pp_em_eq_sub_one c; have := (ρ n c).2
    all_goals simp only [pp] at *; split_ifs <;> omega
  have m : SymplecticLocalCoefficient.IsMonomialWithLongPerm (m := 1) (w1 v n) := forall_IX_one_add_pair_iff.2 (by simp [ω1, w1_val, bm9, Matrix.J, one_apply, em_inj]; tauto)
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu hm => ?_⟩ <;> rw [inv_inv]
  exacts [m.N hu, m.N' hu, by
    obtain ⟨u', x, h, -, rfl⟩ := exists_NQ_mul_io_of_mem_NB hu
    have := pj_unipotent_mul_levi x (by simpa using Dio_M (a := 1) (h := h))
    rw [pj_eq_self_of_mem_leviSp hm] at this
    rw [this, w1_mul_io_comm, mul_inv_cancel_right]; exact ⟨this ▸ hu, rfl⟩]
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
variable {g k p u : GG v n} {z : ℤ} {a b : SymplecticIndex₂ (1 + n)} {μ : Fin (1 + n) → ℤ}
def Mx (g : GG v n) : ℝ := ‖fun c => g.val (bt n) c‖
theorem norm_bottom_row_le_Mx (g : GG v n) (c) : ‖g.val (bt n) c‖ ≤ Mx g := norm_le_pi_norm (fun c => g.val (bt n) c) c
theorem Mx_le_of_forall_norm_le {r : ℝ} (h : ∀ c, ‖g.val (bt n) c‖ ≤ r) : Mx g ≤ r :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h (bt n)))).2 h
theorem exists_norm_eq_Mx (g : GG v n) : ∃ c, ‖g.val (bt n) c‖ = Mx g := by
  obtain ⟨c, -, h⟩ := Finset.exists_max_image Finset.univ (fun c => ‖g.val (bt n) c‖) ⟨bt n, Finset.mem_univ _⟩
  exact ⟨c, (norm_bottom_row_le_Mx g c).antisymm (Mx_le_of_forall_norm_le fun d => h d (Finset.mem_univ _))⟩
theorem Mx_mul_Kv_le (hk : k ∈ Kv (1 + n) v) : Mx (g * k) ≤ Mx g := Mx_le_of_forall_norm_le fun c => by
  rw [mul_val, mul_apply]
  exact norm_sum_le_of_le_local _ _ (norm_nonneg _) fun i _ => by
    rw [norm_mul]; exact ml1 (norm_bottom_row_le_Mx g i) (mem_integralSp_iff.1 hk i c) (norm_nonneg _)
theorem Mx_mul_Kv_eq (hk : k ∈ Kv (1 + n) v) : Mx (g * k) = Mx g :=
  (Mx_mul_Kv_le hk).antisymm (by simpa using Mx_mul_Kv_le (g := g * k) (inv_mem hk))
theorem zero_lt_Mx (g : GG v n) : 0 < Mx g := by_contra fun h => by
  have e : (g * g⁻¹).val (bt n) (bt n) = 1 := by rw [mul_inv_cancel]; exact one_apply_eq _
  rw [mul_val, mul_apply, Finset.sum_eq_zero fun i _ => by
    rw [norm_le_zero_iff.1 ((norm_bottom_row_le_Mx g i).trans (not_lt.1 h)), zero_mul]] at e
  exact zero_ne_one e
def HasMaximalRowEntryAbove (z : ℤ) (g : GG v n) : Prop := ∃ c, z ≤ pp c ∧ Mx g ≤ ‖g.val (bt n) c‖
theorem CC_of_CC_mul (hk : k ∈ Kv (1 + n) v) (H : ∀ i j, pp i < z → z ≤ pp j → ‖k.val i j‖ < 1) (h : HasMaximalRowEntryAbove z (g * k)) : HasMaximalRowEntryAbove z g := by
  by_contra c
  obtain ⟨j, x, y⟩ := h
  obtain ⟨i, -, m⟩ := Finset.exists_max_image Finset.univ (fun i => ‖g.val (bt n) i * k.val i j‖) ⟨bt n, Finset.mem_univ _⟩
  rw [Mx_mul_Kv_eq hk, mul_val, mul_apply] at y
  refine (y.trans (norm_sum_le_of_le_local _ _ (norm_nonneg _) m)).not_gt ?_
  rw [norm_mul]
  by_cases e : z ≤ pp i
  · exact (mul_le_of_le_one_right (norm_nonneg _) (mem_integralSp_iff.1 hk i j)).trans_lt (not_le.1 fun l => c ⟨i, e, l⟩)
  · exact (mul_le_mul_of_nonneg_right (norm_bottom_row_le_Mx g i) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (zero_lt_Mx g) (H i j (not_le.1 e) x))
theorem CC_I (hk : k ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n)) : HasMaximalRowEntryAbove z (g * k) ↔ HasMaximalRowEntryAbove z g :=
  have A : ∀ g k : GG v n, k ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) → HasMaximalRowEntryAbove z (g * k) → HasMaximalRowEntryAbove z g := fun g k hk =>
    CC_of_CC_mul (I_le hk) fun i j x y => ((mem_I.1 hk).2 i j (by omega)).trans_lt qInv_lt
  ⟨A g k hk, fun h => A _ _ (inv_mem hk) (by simpa using h)⟩
theorem Sw_mul_Sw_mem_iwahori (r : IsSimpleAffineRoot a b 0) : Sw r.ne (1 : Fv F v) * Sw r.ne 1 ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) := by
  simpa [IsSimpleAffineRoot.R, ϖ_zero] using (r.R v).ss
theorem CC_S (r : IsSimpleAffineRoot a b 0) (h : z ≠ pp a) (h' : z ≠ pp b.swap) : HasMaximalRowEntryAbove z (g * Sw r.ne 1) ↔ HasMaximalRowEntryAbove z g := by
  have A : ∀ g : GG v n, HasMaximalRowEntryAbove z (g * Sw r.ne 1) → HasMaximalRowEntryAbove z g := fun g => CC_of_CC_mul (S_K _) fun i j x y => by
    rw [(monomial_rootReflectionElement r.ne).1, if_neg]; exact one_pos
    rintro rfl
    have t : pp (τ r.ne i) = pp i - ε a b i := by simpa [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Pg] using congrFun r.alcovePoint_simpleReflection i
    have := r.eq
    simp only [ε, eq_iff_indexPosition_eq (i := i), indexPosition_swap] at *
    split_ifs at t <;> omega
  exact ⟨A g, fun h => A _ (by rw [mul_assoc, CC_I (Sw_mul_Sw_mem_iwahori r)]; exact h)⟩
theorem P_row (hp : p ∈ parabolicSp v (maximalParabolicCocharacter 1 n)) (c) : (p * g).val (bt n) c = p.val (bt n) (bt n) * g.val (bt n) c :=
  Sg.row (fun j e => mem_parabolicSp.1 hp _ _ (by
    rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩ <;> simp [wq3] at e ⊢)) _ _
theorem CC_P (hp : p ∈ parabolicSp v (maximalParabolicCocharacter 1 n)) : HasMaximalRowEntryAbove z (p * g) ↔ HasMaximalRowEntryAbove z g :=
  have A : ∀ p ∈ parabolicSp v (maximalParabolicCocharacter 1 n), ∀ g : GG v n, HasMaximalRowEntryAbove z g → HasMaximalRowEntryAbove z (p * g) := fun p hp g ⟨c, x, y⟩ =>
    ⟨c, x, Mx_le_of_forall_norm_le fun d => by
      rw [P_row hp, P_row hp, norm_mul, norm_mul]; exact mul_le_mul_of_nonneg_left ((norm_bottom_row_le_Mx g d).trans y) (norm_nonneg _)⟩
  ⟨fun h => by simpa using A _ (inv_mem hp) _ h, A p hp g⟩
theorem CC_T (d : Dom μ) (h : HasMaximalRowEntryAbove z (g * T v μ)) : HasMaximalRowEntryAbove z g := by
  by_contra c
  obtain ⟨j, x, y⟩ := h
  obtain ⟨i, e⟩ := exists_norm_eq_Mx g
  have l : pp i < z := not_le.1 fun l => c ⟨i, l, e.ge⟩
  have := (norm_bottom_row_le_Mx _ i).trans y
  simp only [mul_val, T_val, mul_diagonal, norm_mul, nϖ, e] at this
  refine this.not_gt (mul_lt_mul (not_le.1 fun l => c ⟨j, x, l⟩) ?_ (zpow_pos (residueCard_pos₃ v) _) (zero_lt_Mx g).le)
  exact zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (neg_le_neg (d i j (by omega)))
theorem CC_all (h : z ≤ -1 - 2 * n) (g : GG v n) : HasMaximalRowEntryAbove z g :=
  let ⟨c, e⟩ := exists_norm_eq_Mx g; ⟨c, by have := indexPosition_bounds c; push_cast at this; omega, e.ge⟩
theorem CC_one : ¬ HasMaximalRowEntryAbove 1 g := fun ⟨c, x, _⟩ => by have := indexPosition_bounds c; omega
theorem CC_id : ¬ HasMaximalRowEntryAbove (-2 * n) (1 : GG v n) := fun ⟨c, x, y⟩ => by
  have := (norm_bottom_row_le_Mx _ (bt n)).trans y
  rw [show (1 : GG v n).val (bt n) c = 0 from one_apply_ne (by rintro rfl; rw [pp_bt_eq] at x; omega),
    show (1 : GG v n).val (bt n) (bt n) = 1 from one_apply_eq _] at this
  norm_num at this
theorem CC_step (h : pp a = z) : HasMaximalRowEntryAbove z g ↔ HasMaximalRowEntryAbove (z + 1) g ∨ Mx g ≤ ‖g.val (bt n) a‖ :=
  ⟨fun ⟨c, x, y⟩ => x.eq_or_lt.elim (fun e => .inr (eq_iff_indexPosition_eq.2 (h.trans e) ▸ y)) fun l => .inl ⟨c, l, y⟩,
    fun H => H.elim (fun ⟨c, x, y⟩ => ⟨c, by omega, y⟩) fun y => ⟨a, h.ge, y⟩⟩
open Classical in
def ind (z : ℤ) (g : GG v n) : ℂ := if HasMaximalRowEntryAbove z g then 1 else 0
theorem S_col (h : a ≠ b) (g : GG v n) (i) : ‖(g * Sw h 1).val i a‖ = ‖g.val i b‖ := by
  rw [mul_val, mul_apply, Finset.sum_eq_single b (fun c _ e => by
    rw [show (Sw h (1 : Fv F v)).val c a = 0 from
      norm_eq_zero.1 (((monomial_rootReflectionElement h).1 c a).trans (if_neg fun x => e (by rw [← τ_τ h c, ← x, τ_a]))), mul_zero]) (by simp),
    norm_mul, (monomial_rootReflectionElement h).1, if_pos (τ_b h).symm]; simp
theorem count (r : IsSimpleAffineRoot a b 0) (g : GG v n) : ResidueFieldSum (fun u => ind (pp a) (g * SymplecticRootElement r.ne u * Sw r.ne 1)) =
    ind (pp a + 1) g - ind (pp a) g + qc v * ind (pp a - 1) g := by
  classical
  have e := r.eq
  have XI : ∀ u, ‖u‖ ≤ 1 → SymplecticRootElement r.ne u ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) := fun u l => by simpa [ϖ_zero] using r.xI l
  let f : Fv F v → ℂ := fun u => if HasMaximalRowEntryAbove (pp a + 1) g ∨ Mx g ≤ ‖g.val (bt n) b + g.val (bt n) a * u‖ then 1 else 0
  rw [residueSum_congr (g := f) fun u l => by
    refine if_congr ?_ rfl rfl
    rw [CC_step rfl, CC_S r (by omega) (by rw [indexPosition_swap]; omega), CC_I (XI u l), S_col, Mx_mul_Kv_eq (S_K _), Mx_mul_Kv_eq (I_le (XI u l)), X_col]]
  have s1 : HasMaximalRowEntryAbove (pp a - 1) g ↔ HasMaximalRowEntryAbove (pp a) g ∨ Mx g ≤ ‖g.val (bt n) b‖ := by
    rw [CC_step (a := b) (by omega), sub_add_cancel]
  simp only [ind, s1, CC_step (a := a) rfl, f]
  have p := zero_lt_Mx g
  have la := norm_bottom_row_le_Mx g a; have lb := norm_bottom_row_le_Mx g b
  generalize g.val (bt n) a = x at *; generalize g.val (bt n) b = y at *; generalize Mx g = M at *
  by_cases c : HasMaximalRowEntryAbove (pp a + 1) g
  · simp [c, Sm_const_eq_smul]
  simp only [c, false_or, if_false]
  have key : ∀ s t : Fv F v, ‖t‖ < M → (M ≤ ‖s + t‖ ↔ M ≤ ‖s‖) := fun s t h =>
    ⟨fun l => by_contra fun m => l.not_gt ((IsUltrametricDist.norm_add_le_max s t).trans_lt (max_lt (not_le.1 m) h)),
      fun l => by rwa [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_le l).ne', max_eq_left (h.le.trans l)]⟩
  by_cases d : M ≤ ‖x‖
  · have x0 : x ≠ 0 := norm_pos_iff.1 (p.trans_le d)
    have cl : Cl fun u : Fv F v => if M ≤ ‖y + x * u‖ then (1 : ℂ) else 0 := fun u u' _ _ l => by
      simp only; rw [show y + x * u = y + x * u' + x * (u - u') by ring]
      simp only [key _ _ (show ‖x * (u - u')‖ < M by
        rw [norm_mul, la.antisymm d]; exact mul_lt_of_lt_one_right p l)]
    rw [← Sm_add_left_invariant cl (c := -(y / x)) (by rw [norm_neg, norm_div]; exact div_le_one_of_le₀ (lb.trans d) (norm_nonneg _))]
    simp only [show ∀ u, y + x * (-(y / x) + u) = x * u from fun u => by field_simp; ring, norm_mul, la.antisymm d]
    rw [Sm_eq_sub_add_of_eq_on_units (A := 0) (B := 1) (g := fun _ => 1) (fun u l => if_neg (mul_lt_of_lt_one_right p l).not_ge)
      (fun _ _ => rfl) fun u l => by simp [l], Sm_const_eq_smul]
    simp
  · rw [residueSum_congr (g := fun _ => if M ≤ ‖y‖ then 1 else 0) fun u l => by
      simp only [key y (x * u) (by rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) l).trans_lt (not_le.1 d))],
      Sm_const_eq_smul]
    simp [d]
theorem Sw_eq_iwahori_mul_Sw_swap (r : IsSimpleAffineRoot a b 0) (r' : IsSimpleAffineRoot b.swap a.swap 0) : ∃ h ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n), Sw r.ne 1 = h * Sw r'.ne 1 := by
  refine ⟨_, ?_, (inv_mul_cancel_right _ _).symm⟩
  have M := (monomial_rootReflectionElement (v := v) r.ne).mul (mon_S' r'.ne 0)
  rw [ϖ_zero, show τ r'.ne * τ r.ne = 1 from Equiv.ext fun i => by
    rw [Equiv.Perm.mul_apply, show ∀ j, τ r'.ne j = τ r.ne j from fun j => by
      have := nl a; have := nl b; have := r.ne; have := r'.ne; have := @swap_eq _ a b; have := @swap_eq _ b a
      simp only [τ_apply, τf, Sum.swap_swap]; grind, τ_τ]; rfl] at M
  exact M.bd0 (by simp) _
theorem X_col' (h : a ≠ b) (g : GG v n) (c) (i j) (e : j ≠ b) (e' : j ≠ a.swap) : (g * SymplecticRootElement h c).val i j = g.val i j := by
  simp only [mul_val, mul_apply, rootElement_Xr_val_apply, mul_add, Finset.sum_add_distrib, e, e', and_false, if_false, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [← mul_apply, Matrix.mul_one]
theorem X_N (h : tp n ≠ b) (c : Fv F v) : SymplecticRootElement h c ∈ MaximalParabolicRadical₂ v 1 n := mem_uSp.2 fun i j e => by
  have := SymplecticLocalCoefficient.neg_one_le_wq_and_wq_le_one (m := 1) (n := n) b
  have : wtL (maximalParabolicCocharacter 1 n) b ≠ 1 := by rcases index_eq_top_or_bot_or_embed b with rfl | rfl | ⟨d, rfl⟩ <;> simp [wq3] at h ⊢
  rw [rootElement_Xr_val_apply, if_neg, if_neg, add_zero]
  · rintro ⟨rfl, rfl⟩; simp only [doubledWeight_swap, wq3, SymplecticLocalCoefficient.wq] at *; omega
  · rintro ⟨rfl, rfl⟩; simp only [wq3, SymplecticLocalCoefficient.wq] at *; omega
theorem CC_zero : HasMaximalRowEntryAbove 0 g ↔ Mx g ≤ ‖g.val (bt n) (tp n)‖ := by rw [CC_step pp_tp_eq_zero, zero_add]; simp [CC_one]
theorem clear (h : HasMaximalRowEntryAbove 0 g) : ∃ u ∈ MaximalParabolicRadical₂ v 1 n, u ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) ∧ ∀ j ≠ tp n, (g * u).val (bt n) j = 0 := by
  classical
  have st : ∀ (g : GG v n) j (e : tp n ≠ j), HasMaximalRowEntryAbove 0 g → ∃ c, SymplecticRootElement e c ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) ∧ (g * SymplecticRootElement e c).val (bt n) j = 0 :=
    fun g j e h => by
      have x := CC_zero.1 h
      have x0 := norm_pos_iff.1 ((zero_lt_Mx g).trans_le x)
      refine ⟨-(g.val (bt n) j / g.val (bt n) (tp n)), bd_X (m := 0) _ indexPosition_swap ?_ ?_, by rw [X_col]; field_simp; ring⟩
      · rw [norm_neg, norm_div, zpow_zero]; exact div_le_one_of_le₀ ((norm_bottom_row_le_Mx g j).trans x) (norm_nonneg _)
      · have := indexPosition_bounds j; rw [pp_tp_eq_zero]; omega
  have : ∀ S : Finset (SymplecticIndex₂ n), ∃ u ∈ MaximalParabolicRadical₂ v 1 n, u ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) ∧ ∀ j ∈ S, (g * u).val (bt n) (em j) = 0 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_mem _, one_mem _, by simp⟩
    | insert j S hj ih =>
      obtain ⟨u, x, y, e⟩ := ih
      obtain ⟨c, p, q⟩ := st (g * u) _ (ne3.2.2.2.1 j) ((CC_I y).2 h)
      refine ⟨_, mul_mem x (X_N _ c), mul_mem y p, fun i hi => ?_⟩
      rw [← mul_assoc]
      rcases Finset.mem_insert.1 hi with rfl | hi
      · exact q
      · rw [X_col' (a := tp n) _ _ _ _ _ (em_ne fun x : i = j => hj (x ▸ hi)) (ne3.2.2.2.2.1 i), e i hi]
  obtain ⟨u, x, y, e⟩ := this Finset.univ
  obtain ⟨c, p, q⟩ := st (g * u) _ ne3.1 ((CC_I y).2 h)
  refine ⟨_, mul_mem x (X_N _ c), mul_mem y p, fun j hj => ?_⟩
  rw [← mul_assoc]
  rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩
  · exact absurd rfl hj
  · exact q
  · rw [X_col' (a := tp n) _ _ _ _ _ (ne3.2.2.2.2.1 d) (ne3.2.2.2.2.1 d), e d (Finset.mem_univ _)]
theorem mem_P (h : ∀ j ≠ bt n, g.val (bt n) j = 0) : g ∈ parabolicSp v (maximalParabolicCocharacter 1 n) := by
  have s : Sg g (bt n) (bt n) := h
  have := s.inv
  refine mem_parabolicSp.2 (forall_IX_one_add_pair_iff.2 ?_)
  have k : ∀ c, g.val (em c) (tp n) = 0 := fun c => by
    have := this (em c).swap (by simp [em_swap, ne3]); rw [← norm_eq_zero, norm_inv_val] at this; simpa [bt_swap_eq_tp] using this
  simp [wq3, k, h, ne3]
theorem open_cell (h : HasMaximalRowEntryAbove 0 g) : ∃ p ∈ parabolicSp v (maximalParabolicCocharacter 1 n), ∃ u ∈ MaximalParabolicRadical₂ v 1 n, u ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n) ∧ g = p * w1 v n * u := by
  obtain ⟨u, x, y, e⟩ := clear h
  refine ⟨g * u * (w1 v n)⁻¹, mem_P fun j hj => ?_, _, inv_mem x, inv_mem y, by group⟩
  rw [Sg.row (b := tp n) e, symplectic_inv_apply, w1_val]
  rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩ <;> simp [bm9, tp_swap_eq_bt, em_swap, Matrix.J] at hj ⊢
theorem w1_row (g : GG v n) (c) : (w1 v n * g).val (bt n) c = g.val (tp n) c := by
  rw [Sg.row (b := tp n) fun j e => by rcases index_eq_top_or_bot_or_embed j with rfl | rfl | ⟨d, rfl⟩ <;> simp [w1_val, bm9, Matrix.J] at e ⊢]
  simp [w1_val, bm9, Matrix.J]
theorem CC_w (hu : u ∈ MaximalParabolicRadical₂ v 1 n) : HasMaximalRowEntryAbove 0 (w1 v n * u) ↔ u ∈ Kv (1 + n) v := by
  have one : ∀ u ∈ MaximalParabolicRadical₂ v 1 n, u.val (tp n) (tp n) = 1 := fun u hu => (mem_uSp.1 hu _ _ le_rfl).trans (one_apply_eq _)
  refine ⟨fun h => ?_, fun h => CC_zero.2 (Mx_le_of_forall_norm_le fun c => by rw [w1_row, w1_row, one u hu, norm_one]; exact mem_integralSp_iff.1 h _ _)⟩
  obtain ⟨p, hp, u', x, y, e⟩ := open_cell h
  have h1 := w1_W.1 _ (mul_mem hu (inv_mem x))
  rw [inv_inv, show w1 v n * (u * u'⁻¹) * (w1 v n)⁻¹ = p by rw [← mul_assoc, e]; group] at h1
  obtain rfl : p = 1 := Subtype.ext (Matrix.ext fun a b => by
    by_cases e : wtL (maximalParabolicCocharacter 1 n) a < wtL (maximalParabolicCocharacter 1 n) b
    · rw [mem_parabolicSp.1 hp a b e]; exact (one_apply_ne (by rintro rfl; omega)).symm
    · exact mem_uSp.1 h1 a b (by rw [SymplecticLocalCoefficient.wtL_neg, SymplecticLocalCoefficient.wtL_neg]; omega))
  rw [one_mul, mul_right_inj] at e
  exact e ▸ I_le y
theorem CC_mul_io_iff {h : Sp n (Fv F v)} (hk : h ∈ Kv n v) : HasMaximalRowEntryAbove 0 (g * io h) ↔ HasMaximalRowEntryAbove 0 g := by
  rw [CC_zero, CC_zero, Mx_mul_Kv_eq (io_mem_Kv hk), mul_val, mul_apply, Finset.sum_eq_single (tp n) (fun c _ e => by
    rcases index_eq_top_or_bot_or_embed c with rfl | rfl | ⟨d, rfl⟩ <;> simp [io_val_eq_blockMatrix, bm9] at e ⊢) (by simp)]
  simp [io_val_eq_blockMatrix, bm9]
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
variable {g k p u : GG v n} {z : ℤ} {μ : Fin (1 + n) → ℤ} {ψ : AddChar (Fv F v) Circle}
  {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ} {κ : (Fv F v)ˣ →* ℂˣ}
def SU (κ : (Fv F v)ˣ →* ℂˣ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Submodule ℂ (GG v n → ℂ) where
  carrier := {f | FSmooth f ∧ (∀ u ∈ MaximalParabolicRadical₂ v 1 n, ∀ g, f (u * g) = f g) ∧ (∀ a g, f (DD a * g) = κ a * f g) ∧
    ∀ g, (fun h => f (io h * g)) ∈ 𝒲}
  zero_mem' := ⟨FSmooth.zero, fun _ _ _ => rfl, fun _ _ => (mul_zero _).symm, fun _ => 𝒲.zero_mem⟩
  add_mem' a b := ⟨a.1.add b.1, fun u h g => by simp [a.2.1 u h, b.2.1 u h], fun x g => by simp [a.2.2.1, b.2.2.1, mul_add],
    fun g => 𝒲.add_mem (a.2.2.2 g) (b.2.2.2 g)⟩
  smul_mem' c _ a := ⟨a.1.smul c, fun u h g => by simp [a.2.1 u h], fun x g => by simp [a.2.2.1, mul_left_comm],
    fun g => 𝒲.smul_mem c (a.2.2.2 g)⟩
theorem RInv_SU : IsRightInvariantSpace (SU κ 𝒲) := fun x f a => ⟨a.1.rt x, fun u h g => by simp only [rt, mul_assoc, a.2.1 u h],
  fun y g => by simp only [rt, mul_assoc, a.2.2.1], fun g => by simpa only [rt, mul_assoc] using a.2.2.2 (g * x)⟩
def πS (κ : (Fv F v)ˣ →* ℂˣ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) : Representation ℂ (GG v n) (SU κ 𝒲) := RInv_SU.rep
theorem πS_val (x : GG v n) (f : SU κ 𝒲) (g) : (πS κ 𝒲 x f).1 g = f.1 (g * x) := rfl
theorem smooth_piS : Smooth (πS κ 𝒲) := rep_smooth RInv_SU fun _ h => h.1
theorem SU_apply_parabolic_mul (f : SU κ 𝒲) (hu : u ∈ MaximalParabolicRadical₂ v 1 n) (a h g) : f.1 (u * (DD a * io h) * g) = κ a * f.1 (io h * g) := by
  rw [mul_assoc, f.2.2.1 u hu, mul_assoc, f.2.2.2.1]
def res : SU κ 𝒲 →ₗ[ℂ] 𝒲 where
  toFun f := ⟨fun h => f.1 (io h), by simpa using f.2.2.2.2 1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem res_val (f : SU κ 𝒲) (h) : (res f).1 h = f.1 (io h) := rfl
theorem res_zero {f : SU κ 𝒲} (h : ∀ k ∈ Kv (1 + n) v, res (πS κ 𝒲 k f) = 0) : f = 0 := Subtype.ext (funext fun g => by
  obtain ⟨u, x, a, y, k, hk, rfl⟩ := exists_iwasawa_decomposition_sl2Sp g
  rw [SU_apply_parabolic_mul f x, show f.1 (io y * k) = 0 from congrFun (congrArg Subtype.val (h k hk)) y, mul_zero]; rfl)
theorem finiteDimensional_iwahoriFixedVectors_piS (h : IsWhittakerModel₂ ψ 𝒲) : FiniteDimensional ℂ (IwahoriFixedVectors (πS κ 𝒲)) := by
  obtain ⟨U, a, b⟩ := h.1.2.2.2.2 ((Kvc (1 + n) v 1).comap io) ((Kvc_open 1).preimage continuous_io₂)
  have := isCompact_iff_compactSpace.1 (isCompact_integralSp (n := 1 + n) (v := v))
  have := Subgroup.quotient_finite_of_isOpen ((LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n)).subgroupOf (Kv _ v)) (I_open.preimage continuous_subtype_val)
  obtain ⟨Φ, p1, p2⟩ : ∃ Φ : GG v n → IwahoriFixedVectors (πS κ 𝒲) →ₗ[ℂ] (Sp n (Fv F v) → ℂ), (∀ c y, Φ c y ∈ 𝒲) ∧
      ∀ c y x, Φ c y x = y.1.1 (io x * c) := ⟨fun c => 𝒲.subtype ∘ₗ res ∘ₗ πS κ 𝒲 c ∘ₗ (IwahoriFixedVectors _).subtype,
    fun c y => (res (πS κ 𝒲 c y.1)).2, fun _ _ _ => rfl⟩
  have fx : ∀ (y : IwahoriFixedVectors (πS κ 𝒲)), ∀ j ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n), ∀ g, y.1.1 (g * j) = y.1.1 g := fun y j hj g =>
    congrFun (congrArg Subtype.val (y.2 j hj)) g
  have m : ∀ c ∈ Kv (1 + n) v, ∀ y, Φ c y ∈ U := fun c hc y => b _ (p1 c y) fun j hj => funext fun x => by
    rw [rt, p2, p2, ← fx y _ (J_le (Kvc_conj (inv_mem hc) hj)) (io x * c), map_mul]; congr 1; group
  refine FiniteDimensional.of_injective (LinearMap.pi fun c : Kv _ v ⧸ (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n)).subgroupOf (Kv _ v) =>
    LinearMap.codRestrict U (Φ c.out.1) (m _ c.out.2)) ((injective_iff_map_eq_zero _).2 fun z e =>
      Subtype.ext (res_zero fun k hk => Subtype.ext (funext fun x => ?_)))
  obtain ⟨j, hj⟩ := QuotientGroup.mk_out_eq_mul ((LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n)).subgroupOf (Kv _ v)) ⟨k, hk⟩
  have : Φ _ z x = 0 := congrFun (congrArg Subtype.val (congrFun e (QuotientGroup.mk ⟨k, hk⟩))) x
  rw [hj, p2, Subgroup.coe_mul, ← mul_assoc, fx z j.1.1 j.2] at this
  exact this
structure Dat (ψ : AddChar (Fv F v) Circle) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (W : Sp n (Fv F v) → ℂ) : Prop where
  odd : OddUnram v ψ
  wm : IsWhittakerModel₂ ψ 𝒲
  mem : W ∈ 𝒲
  sph : IsNormalizedSphericalSp W
def IsUnramifiedLocalCharacter₂ (κ : (Fv F v)ˣ →* ℂˣ) : Prop := ∀ a, ‖a.val‖ = 1 → κ a = 1
theorem Dat.one (D : Dat ψ 𝒲 W) {Y} (hY : Y ∈ 𝒲) (h : ∀ k ∈ Kv n v, rt k Y = Y) : Y = Y 1 • W := by_contra fun e =>
  sphOneSp v n ψ D.odd 𝒲 D.wm _ (sub_mem hY (𝒲.smul_mem _ D.mem)) (sub_ne_zero.2 e) (fun k hk => by
    funext x; simp only [rt, Pi.sub_apply, Pi.smul_apply]
    rw [show Y (x * k) = Y x from congrFun (h k hk) x, show W (x * k) = W x from congrFun (D.sph.2 k hk) x]) (by simp [D.sph.1])
theorem ex_fs (D : Dat ψ 𝒲 W) (U : IsUnramifiedLocalCharacter₂ κ) : ∃ f : SU κ 𝒲, f ∈ fx (πS κ 𝒲) (Kv _ v) ∧ f.1 1 = 1 := by
  choose u hu a h k hk e using exists_iwasawa_decomposition_sl2Sp (v := v) (n := n)
  let f : GG v n → ℂ := fun g => κ (a g) * W (h g)
  have P : ∀ x ∈ MaximalParabolicRadical₂ v 1 n, ∀ b y, ∀ l ∈ Kv (1 + n) v, f (x * (DD b * io y) * l) = κ b * W y := fun x hx b y l hl => by
    generalize hg : x * (DD b * io y) * l = g
    have m := u_conj (inv_mem (leviSp_le _ (Dio_M (a := b) (h := y)))) (mul_mem (inv_mem hx) (hu g))
    have := K_dec (a := b⁻¹ * a g) (h := y⁻¹ * h g) m (by
      have e2 : u g * (DD (a g) * io (h g)) = x * (DD b * io y) * l * (k g)⁻¹ := by rw [hg, eq_mul_inv_iff_mul_eq, ← e]
      have e3 : (DD (b⁻¹ * a g) * io (y⁻¹ * h g) : GG v n) = (DD b * io y)⁻¹⁻¹⁻¹ * (DD (a g) * io (h g)) := by
        rw [inv_inv, DD_mul_io_comm (a := b), _root_.mul_inv_rev, map_mul, map_mul, map_inv, map_inv, mul_assoc, mul_assoc,
          ← mul_assoc (DD (a g)), ← map_inv io, DD_mul_io_comm, mul_assoc]
      rw [e3, mul_assoc, mul_inv_cancel_left, mul_assoc, mul_assoc, e2]
      simpa [mul_assoc] using mul_mem hl (inv_mem (hk g)))
    have e1 := U _ this.1
    rw [map_mul, map_inv, inv_mul_eq_one] at e1
    have e2 := congrFun (D.sph.2 _ this.2) y
    simp only [rt, mul_inv_cancel_left] at e2
    simp only [f, e1, e2]
  have K : ∀ l ∈ Kv (1 + n) v, rt l f = f := fun l hl => funext fun g => by
    rw [rt, e g, mul_assoc, P _ (hu g) _ _ _ (mul_mem (hk g) hl), P _ (hu g) _ _ _ (hk g)]
  refine ⟨⟨f, smooth_iff_exists_open_subgroup.2 ⟨_, isOpen_Kv, K⟩, fun x hx g => ?_, fun b g => ?_, fun g => ?_⟩, fun l hl => Subtype.ext (K l hl), ?_⟩
  · rw [e g, ← mul_assoc, ← mul_assoc x, P _ (mul_mem hx (hu g)) _ _ _ (hk g), P _ (hu g) _ _ _ (hk g)]
  · have m := u_conj (leviSp_le _ (Dio_M (a := b) (h := 1))) (hu g)
    rw [map_one, mul_one] at m
    have := P _ m (b * a g) (h g) _ (hk g)
    rw [map_mul, map_mul, Units.val_mul, mul_assoc (κ b : ℂ)] at this
    refine Eq.trans (congrArg f ?_) this
    conv_lhs => rw [e g]
    group
  · convert 𝒲.smul_mem (κ (a g)) (D.wm.1.1 (h g) _ D.mem) using 1
    funext y
    refine Eq.trans (congrArg f ?_) (P _ (io_conj_mem_NQ (h := y) (hu g)) (a g) (y * h g) _ (hk g))
    conv_lhs => rw [e g]
    rw [map_mul, ← mul_assoc (DD _) (io y), DD_mul_io_comm (h := y)]; group
  · simpa [D.sph.1] using P 1 (one_mem _) 1 1 1 (one_mem _)
theorem res_piS_io (h) (f : SU κ 𝒲) : (res (πS κ 𝒲 (io h) f)).1 = rt h (res f).1 := funext fun x => by
  simp [res_val, πS_val, rt]
theorem res_fix (D : Dat ψ 𝒲 W) {f : SU κ 𝒲} (hf : ∀ h ∈ Kv n v, πS κ 𝒲 (io h) f = f) (g) (c : ∀ h, io h * g = g * io h) (h) :
    f.1 (io h * g) = f.1 g * W h := by
  have := D.one (f.2.2.2.2 g) fun k hk => funext fun x => by
    have := congrFun (congrArg Subtype.val (hf k hk)) (io x * g)
    rw [πS_val, mul_assoc, ← c, ← mul_assoc, ← map_mul] at this; exact this
  simpa using congrFun this h
theorem K_one (D : Dat ψ 𝒲 W) {f : SU κ 𝒲} (hf : f ∈ fx (πS κ 𝒲) (Kv _ v)) (e : f.1 1 = 0) : f = 0 :=
  res_zero fun k hk => Subtype.ext (funext fun h => by
    have := res_fix D (fun h x => hf _ (io_mem_Kv x)) 1 (by simp) h
    rw [hf k hk, res_val]; simpa [e] using this)
theorem P_dec (hp : p ∈ parabolicSp v (maximalParabolicCocharacter 1 n)) : ∃ u ∈ MaximalParabolicRadical₂ v 1 n, ∃ a h, p = u * (DD a * io h) :=
  let ⟨a, h, e⟩ := M_dec (leviProjection_mem_leviSp hp); ⟨_, mul_leviProjection_inv_mem_radical hp, a, h, by rw [← e, inv_mul_cancel_right]⟩
theorem io_mem_parabolicSp {h : Sp n (Fv F v)} : io h ∈ parabolicSp v (maximalParabolicCocharacter 1 n) := leviSp_le _ (by simpa using Dio_M (a := 1) (h := h))
theorem D_P {a : (Fv F v)ˣ} : DD a ∈ parabolicSp v (maximalParabolicCocharacter 1 n) := leviSp_le _ (by simpa using Dio_M (a := a) (h := 1))
theorem ind_eq {g' : GG v n} (h : HasMaximalRowEntryAbove z g ↔ HasMaximalRowEntryAbove z g') : ind z g = ind z g' := by rw [ind, ind, propext h]
theorem ind_P (hp : p ∈ parabolicSp v (maximalParabolicCocharacter 1 n)) : ind z (p * g) = ind z g := ind_eq (CC_P hp)
def cut (z : ℤ) (f : SU κ 𝒲) (hf : f ∈ fx (πS κ 𝒲) (Kv _ v)) : IwahoriFixedVectors (πS κ 𝒲) :=
  have K : ∀ l ∈ LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (1 + n), rt l (fun g => ind z g * f.1 g) = fun g => ind z g * f.1 g := fun l hl => funext fun g => by
    have := congrFun (congrArg Subtype.val (hf l (I_le hl))) g
    rw [rt, ind_eq (CC_I hl), ← this]; rfl
  ⟨⟨fun g => ind z g * f.1 g, smooth_iff_exists_open_subgroup.2 ⟨_, I_open, K⟩,
    fun u h g => by simp only [ind_P (uSp_le _ h), f.2.2.1 u h],
    fun a g => by simp only [ind_P D_P, f.2.2.2.1, mul_left_comm],
    fun g => by simp only [ind_P io_mem_parabolicSp]; exact 𝒲.smul_mem (ind z g) (f.2.2.2.2 g)⟩, fun l hl => Subtype.ext (K l hl)⟩
variable {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)} {a b : SymplecticIndex₂ (1 + n)}
theorem cut_val (g) : (cut z f hf).1.1 g = ind z g * f.1 g := rfl
theorem fK (hf : f ∈ fx (πS κ 𝒲) (Kv _ v)) (hk : k ∈ Kv _ v) (g) : f.1 (g * k) = f.1 g :=
  congrFun (congrArg Subtype.val (hf k hk)) g
theorem cut_one : cut 1 f hf = 0 := Subtype.ext (Subtype.ext (funext fun g => by simp [cut_val, ind, CC_one]))
theorem cut_all (h : z ≤ -1 - 2 * n) : (cut z f hf).1 = f := Subtype.ext (funext fun g => by simp [cut_val, ind, CC_all h])
theorem cut_S (r : IsSimpleAffineRoot a b 0) (h : z ≠ pp a) (h' : z ≠ pp b.swap) : TT smooth_piS r.ne (cut z f hf) = qc v • cut z f hf :=
  TT_fix _ _ (Subtype.ext (funext fun g => by rw [πS_val, cut_val, cut_val, ind_eq (CC_S r h h'), fK hf (S_K _)]))
theorem cut_T (r : IsSimpleAffineRoot a b 0) : TT smooth_piS r.ne (cut (pp a) f hf) =
    cut (pp a + 1) f hf - cut (pp a) f hf + qc v • cut (pp a - 1) f hf := Subtype.ext (Subtype.ext (funext fun g => by
  have := map_residueSum (LinearMap.proj g ∘ₗ (SU κ 𝒲).subtype) fun u => πS κ 𝒲 (SymplecticRootElement r.ne u) (πS κ 𝒲 (Sw r.ne 1) (cut (pp a) f hf).1)
  rw [← TT_sum smooth_piS r] at this
  refine this.trans ((residueSum_congr (g := fun u => ind (pp a) (g * SymplecticRootElement r.ne u * Sw r.ne 1) * f.1 g) fun u l => ?_).trans ?_)
  · show ind _ _ * f.1 _ = _
    rw [fK hf (S_K _), fK hf (I_le (by simpa [ϖ_zero] using r.xI l))]
  · rw [ResidueFieldSum, ← Finset.sum_mul, ← ResidueFieldSum, count r]
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, cut_val,
      smul_eq_mul]; ring))
theorem Rt_swap₂ (r : IsSimpleAffineRoot a b 0) : IsSimpleAffineRoot b.swap a.swap 0 := .inl ⟨rfl, by have := r.eq; simp only [indexPosition_swap]; omega⟩
theorem cut_T' (r : IsSimpleAffineRoot a b 0) : TT smooth_piS r.ne (cut (pp b.swap) f hf) =
    cut (pp b.swap + 1) f hf - cut (pp b.swap) f hf + qc v • cut (pp b.swap - 1) f hf := by
  refine Eq.trans ?_ (cut_T (Rt_swap₂ r))
  obtain ⟨h, x, e⟩ := Sw_eq_iwahori_mul_Sw_swap (v := v) r (Rt_swap₂ r)
  exact Subtype.ext (by rw [TT_val, TT_val, e, pi_mul, ej_apply_translate _ _ x])
def Sup (κ : (Fv F v)ˣ →* ℂˣ) (𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)) (z : ℤ) : Submodule ℂ (SU κ 𝒲) where
  carrier := {f | ∀ g, ¬ HasMaximalRowEntryAbove z g → f.1 g = 0}
  zero_mem' _ _ := rfl
  add_mem' a b g h := by simp [a g h, b g h]
  smul_mem' c _ a g h := by simp [a g h]
theorem CC_mono {z'} (h : z' ≤ z) : HasMaximalRowEntryAbove z g → HasMaximalRowEntryAbove z' g := fun ⟨c, x, y⟩ => ⟨c, h.trans x, y⟩
theorem cut_sup {z'} (h : z' ≤ z) : (cut z f hf).1 ∈ Sup κ 𝒲 z' := fun g e => by
  rw [cut_val, ind, if_neg (mt (CC_mono h) e), zero_mul]
theorem UU_mem_Sup (d : Dom μ) {y : IwahoriFixedVectors (πS κ 𝒲)} (h : y.1 ∈ Sup κ 𝒲 z) : (IwahoriTorusOperator smooth_piS μ y).1 ∈ Sup κ 𝒲 z := by
  rw [iwahoriTorusOperator_val]
  exact Submodule.smul_mem _ _ (ej_mem_of_invariant (A := Sup κ 𝒲 z) _ _ (fun j hj x hx g e => hx _ (mt (CC_I hj).1 e)) fun g e => h _ (mt (CC_T d) e))
theorem open_one (D : Dat ψ 𝒲 W) {y : SU κ 𝒲} (hy : y ∈ IwahoriFixedVectors (πS κ 𝒲)) (h : y ∈ Sup κ 𝒲 0)
    (hs : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), πS κ 𝒲 (Sw (em_ne r.ne) 1) y = y) (e : y.1 (w1 v n) = 0) : y = 0 := by
  let Γ : Subgroup (Sp n (Fv F v)) := ⟨⟨⟨{g | πS κ 𝒲 (io g) y = y}, fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq, map_mul io, pi_mul] at *; rw [hb, ha]⟩, by simp⟩, fun {a} ha => by
        have := pi_inv (π := πS κ 𝒲) (io a) y; rwa [show πS κ 𝒲 (io a) y = y from ha, ← map_inv] at this⟩
  have k : Kv n v ≤ Γ := K_gen (fun g x => hy _ (io_mem_iwahori x)) fun a b r => by
    show πS κ 𝒲 (io _) y = y; rw [io_Sw]; exact hs a b r
  refine Subtype.ext (funext fun g => by_contra fun c => c ?_)
  obtain ⟨p, hp, u, -, x, rfl⟩ := open_cell (by_contra fun m => c (h g m))
  obtain ⟨u', x', a, b, rfl⟩ := P_dec hp
  rw [show y.1 (_ * u) = y.1 _ from congrFun (congrArg Subtype.val (hy u x)) _, SU_apply_parabolic_mul y x',
    res_fix D k _ (fun _ => w1_mul_io_comm.symm), e]; simp
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
theorem chain {M : Type} [AddCommGroup M] [Module ℂ M] {N : ℕ} {Θ S : ℕ → Module.End ℂ M} {G : ℕ → M} {y q : ℂ} (q0 : q ≠ 0)
    (b : ∀ k, k + 1 < 2 * N → ∀ z, S k (Θ k z) = Θ (k + 1) (S k z) + (q - 1) • Θ k z + if k + 1 = N then (q - 1) • z else 0)
    (t1 : ∀ k, k + 1 < 2 * N → S k (G (k + 1)) = G k - G (k + 1) + q • G (k + 2))
    (t2 : ∀ k j, k + 1 < 2 * N → j ≠ k + 1 → j + k + 1 ≠ 2 * N → S k (G j) = q • G j)
    (t3 : ∀ k j, j + k + 2 = 2 * N → S k (G (j + 1)) = G j - G (j + 1) + q • G (j + 2))
    (G0 : G 0 = 0) (e0 : Θ 0 (G 1) = y • G 1) (hN : 0 < N) : ∀ k < 2 * N,
    y • G (k + 1) - Θ k (G (k + 1)) = y • G k - q⁻¹ • Θ k (G k) +
      if N ≤ k then ((q - 1) * q⁻¹ ^ (k + 1 - N)) • (G (2 * N - k) - q⁻¹ • G (2 * N - 1 - k)) else 0 := fun k => by
  induction k with
  | zero => intro _; simp [G0, e0, hN.not_ge]
  | succ k ih =>
    intro h
    have ih := ih (by omega)
    have e1 := congrArg (S k) ih
    have e2 := congrArg (Θ (k + 1)) (t1 k h)
    have e3 := b k h (G (k + 1))
    have e4 := b k h (G k)
    have e5 := t2 k k h (by omega) (by omega)
    have e6 := t1 k h
    rw [e5] at e4
    refine smul_right_injective M q0 ?_
    rcases lt_trichotomy (k + 1) N with l | l | l
    · simp only [if_neg l.ne, if_neg l.not_ge, if_neg (show ¬ N ≤ k by omega), map_add, map_sub, map_smul, map_zero, e5, e6] at *
      linear_combination (norm := skip) e1 + e2 + e3 - q⁻¹ • e4 - (q - 1) • ih
      match_scalars <;> field_simp <;> ring
    · subst l
      simp only [if_true, le_refl, if_neg (show ¬ k + 1 ≤ k by omega), map_add, map_sub, map_smul, map_zero, e5, e6,
        show 2 * (k + 1) - (k + 1) = k + 1 by omega, show 2 * (k + 1) - 1 - (k + 1) = k by omega,
        show k + 1 + 1 - (k + 1) = 1 by omega] at *
      linear_combination (norm := skip) e1 + e2 + e3 - q⁻¹ • e4 - (q - 1) • ih
      match_scalars <;> field_simp <;> ring
    · obtain ⟨j, hj⟩ : ∃ j, j + k + 2 = 2 * N := ⟨2 * N - k - 2, by omega⟩
      have e7 := t3 k j hj
      have e8 := t2 k (j + 2) h (by omega) (by omega)
      simp only [if_neg l.ne', if_pos l.le, if_pos (show N ≤ k by omega), map_add, map_sub, map_smul, e5, e6,
        show 2 * N - k = j + 2 by omega, show 2 * N - 1 - k = j + 1 by omega, show 2 * N - (k + 1) = j + 1 by omega,
        show 2 * N - 1 - (k + 1) = j by omega, show k + 1 + 1 - N = k + 1 - N + 1 by omega, pow_succ, e7, e8] at e1 e2 e3 e4 ih ⊢
      generalize q⁻¹ ^ (k + 1 - N) = c at *
      linear_combination (norm := skip) e1 + e2 + e3 - q⁻¹ • e4 - (q - 1) • ih
      match_scalars <;> field_simp <;> ring
section gen
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (Sp n (Fv F v)) V} (hs : Smooth π)
  [FiniteDimensional ℂ (IwahoriFixedVectors π)] {a b : SymplecticIndex₂ n}
def act : LA n →ₐ[ℂ] Module.End ℂ (IwahoriFixedVectors π) := AddMonoidAlgebra.lift ℂ _ _ (exθ hs).choose
theorem act_dom {μ} (d : Dom μ) : act hs (xx μ) = IwahoriTorusOperator hs μ := (lift_laurentMonomial _ _).trans ((exθ hs).choose_spec μ d)
theorem act_ad (μ ν y) : act hs (xx (μ + ν)) y = act hs (xx μ) (act hs (xx ν) y) := by rw [monomial_xx_map_add, map_mul]; rfl
theorem act_z (y) : act hs (xx 0) y = y := by rw [laurentMonomial_zero₃, map_one]; rfl
theorem exists_dominant_add_dominant (μ : Fin n → ℤ) : ∃ ν, Dom ν ∧ Dom (ν + μ) :=
  let ⟨k, x, y'⟩ := ((eventually_dominant_add_smul μ 0).and (eventually_dominant_add_smul (n := n) 0 0)).exists
  ⟨k • lB n, by simpa only [add_zero, Dom] using y', by simpa only [add_zero, Dom] using x⟩
theorem borelFunctional_act {t L} (h : AutomorphicRepresentationsGL.BorelFunctionalSatake.IsBorelFunctional π t L) (x) (y : IwahoriFixedVectors π) : L (act hs x y) = laurentEval t x * L y := by
  have q0 := qc_ne (v := v)
  have d : ∀ μ, Dom μ → ∀ y : IwahoriFixedVectors π, L (act hs (xx μ) y) = χ t (.ofAdd μ) * L y := fun μ d y => by
    rw [act_dom hs d, iwahoriTorusOperator_val, map_smul, d.low hs y.2 fun u hu _ z => h.1 u hu z, h.2, δ_eq, smul_eq_mul, _root_.zpow_neg]
    have := zpow_ne_zero (hρ μ) q0
    simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    field_simp
  revert x y
  refine laurentRing_induction_on_monomial (fun μ y => ?_) (fun x y p q z => by simp [p, q, add_mul]) fun c x p z => by simp [p, mul_assoc]
  obtain ⟨ν, x, y'⟩ := exists_dominant_add_dominant μ
  have e := d _ y' y
  rw [act_ad, d _ x, ofAdd_add, map_mul, Units.val_mul, mul_assoc] at e
  rw [eva_monomial_eq_character, ← mul_left_cancel₀ (Units.ne_zero _) e]
theorem act_sub (A : Submodule ℂ (IwahoriFixedVectors π)) (h : ∀ μ, Dom μ → ∀ y ∈ A, IwahoriTorusOperator hs μ y ∈ A) (x) : ∀ y ∈ A, act hs x y ∈ A := by
  revert x
  refine laurentRing_induction_on_monomial (fun μ y hy => ?_) (fun x y p q z m => by rw [map_add]; exact add_mem (p z m) (q z m))
    fun c x p z m => by rw [map_smul]; exact A.smul_mem c (p z m)
  obtain ⟨ν, x, y'⟩ := exists_dominant_add_dominant μ
  have inj : Function.Injective (act hs (xx ν)) := Function.LeftInverse.injective (g := act hs (xx (-ν))) fun z => by
    rw [← act_ad, neg_add_cancel, act_z]
  obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective ((act hs (xx ν)).restrict
    (p := A) (q := A) (act_dom hs x ▸ h ν x)) from fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)))
    ⟨act hs (xx (ν + μ)) y, act_dom hs y' ▸ h _ y' y hy⟩
  rw [← inj ((congrArg Subtype.val e).trans (act_ad hs _ _ _))]; exact z.2
theorem act_b (r : IsSimpleAffineRoot a b 0) (y) : TT hs r.ne (act hs (xx (ev a)) y) = act hs (xx (ev b)) (TT hs r.ne y) +
    (qc v - 1) • act hs (xx (ev a)) y + if b = a.swap then (qc v - 1) • y else 0 :=
  (bern hs (θ := fun μ => act hs (xx μ)) (act_ad hs) (act_z hs) (fun _ => act_dom hs) r).2 y
theorem act_comm (r : IsSimpleAffineRoot a b 0) {x} (h : rA r.ne x = x) (y) : TT hs r.ne (act hs x y) = act hs x (TT hs r.ne y) := by
  let A : LA n →ₐ[ℂ] Module.End ℂ (IwahoriFixedVectors π × IwahoriFixedVectors π) := (LinearMap.prodMapAlgHom ℂ _ _).comp ((act hs).prod (act hs))
  have := (exists_rankOne_antisymmetry_relation r.ne A 0 (TT hs r.ne).graph (fun z e y hy => ?_) fun y hy => ⟨?_, by simp⟩).1 x h (y, TT hs r.ne y) rfl
  · exact this.symm
  · show act hs _ y.2 = TT hs r.ne (act hs _ y.1)
    rw [show y.2 = _ from hy]
    exact ((bern hs (θ := fun μ => act hs (xx μ)) (act_ad hs) (act_z hs) (fun _ => act_dom hs) r).1 z e _).symm
  · show act hs _ y.2 + act hs _ y.2 = TT hs r.ne (act hs _ y.1 + act hs _ y.1)
    rw [show y.2 = _ from hy]
    generalize y.1 = y
    have e1 := act_b hs r y
    have e2 := congrArg (TT hs r.ne) e1
    have e3 := congrArg (TT hs r.ne) (act_b hs r (TT hs r.ne y))
    refine smul_right_injective _ (qc_ne (v := v)) ?_
    have q4 := quad hs r y
    have q1 := quad hs r (act hs (xx (ev a)) y)
    have q2 := quad hs r (act hs (xx (ev a)) (TT hs r.ne y))
    have q3 := congrArg (fun z => TT hs r.ne (act hs (xx (ev b)) z)) q4
    split_ifs at e1 e2 e3 <;> simp only [map_add, map_smul, map_zero] at e2 e3 q3 ⊢
    · linear_combination (norm := module) q3 + e3 - q2 - (qc v - 1) • e2 - qc v • e1 + (qc v - 1) • q1 + (qc v - 1) • q4
    · linear_combination (norm := module) q3 + e3 - q2 - (qc v - 1) • e2 - qc v • e1 + (qc v - 1) • q1
theorem act_S {ψ Λ} (hW : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ) (r : IsSimpleAffineRoot a b 0) : (∀ x, rA r.ne x = x → ∀ y ∈ ReflectionFixedSubmodule π r.ne,
    act hs x y ∈ ReflectionFixedSubmodule π r.ne) ∧ ∀ y ∈ ReflectionFixedSubmodule π r.ne, Λ (act hs (xx (ev b)) y) + (if b = a.swap then Λ y else 0) = 0 :=
  have H := hecke hs hW hψ (θ := fun μ => act hs (xx μ)) (act_ad hs) (act_z hs) (fun _ => act_dom hs) r
  ⟨(exists_rankOne_antisymmetry_relation r.ne (act hs) 0 (ReflectionFixedSubmodule π r.ne) H.1 fun y hy => ⟨(H.2 y hy).1, by simp⟩).1, fun y hy => (H.2 y hy).2⟩
def lin (y w : ℂ) (c : SymplecticIndex₂ n) : LA n := algebraMap ℂ _ y - algebraMap ℂ _ w * xx (ev c)
theorem rA_prod_lin_of_stable (h : a ≠ b) (y w : ℂ) (S : Finset (SymplecticIndex₂ n)) (hS : ∀ c, c ∈ S ↔ τ h c ∈ S) :
    rA h (∏ c ∈ S, lin y w c) = ∏ c ∈ S, lin y w c := by
  rw [map_prod]
  exact Finset.prod_equiv (τ h) hS fun c _ => by simp only [lin, map_sub, map_mul, AlgHom.commutes, rA_monomial_eq_monomial_rf, rootReflection_basisVector]
theorem eval_lin₂ (t y w) (c : SymplecticIndex₂ n) : laurentEval t (lin y w c) = y - w * so t c := by
  simp only [lin, map_sub, map_mul, AlgHom.commutes, eva_monomial_eq_character, χ_ev]; rfl
theorem act_lin (y w c z) : act hs (lin y w c) z = y • z - w • act hs (xx (ev c)) z := by
  simp only [lin, map_sub, map_mul, AlgHom.commutes]; rfl
theorem peel {ψ Λ} (hW : IsWhittakerFunctionalSp π ψ Λ) (hψ : OddUnram v ψ) {f : IwahoriFixedVectors π} (hf : f.1 ∈ fx π (Kv n v)) (y : ℂ) :
    Λ (act hs (∏ c with pp c < 0, lin y 1 c) f) = y ^ (2 * n - 2) * (y + 1) * Λ f := by
  have N := NeZero.pos n
  suffices H : ∀ j : ℕ, j < 2 * n → Λ (act hs (∏ c with pp c < 1 - 2 * n + j, lin y 1 c) f) =
      (if j < n then y ^ j else y ^ (j - 1) * (y + 1)) * Λ f by
    have := H (2 * n - 1) (by omega)
    rwa [if_neg (by omega), show (1 - 2 * n + (2 * n - 1 : ℕ) : ℤ) = 0 by omega] at this
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.filter_false_of_mem fun c _ => by have := indexPosition_bounds c; omega]; simp [N]
  | succ j ih =>
    intro l
    obtain ⟨a, ha⟩ := exists_indexPosition_eq (n := n) (z := 2 - 2 * n + j) (by omega) (by omega)
    obtain ⟨b, hb⟩ := exists_indexPosition_eq (n := n) (z := 1 - 2 * n + j) (by omega) (by omega)
    have r : IsSimpleAffineRoot a b 0 := .inl ⟨rfl, by omega⟩
    have A := act_S hs hW hψ r
    have := A.2 _ (A.1 _ (rA_prod_lin_of_stable r.ne y 1 {c | pp c < 1 - 2 * n + j} fun c => by
      have t : pp (τ r.ne c) = pp c - ε a b c := by simpa [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.Pg] using congrFun r.alcovePoint_simpleReflection c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, t, ε, eq_iff_indexPosition_eq (i := c), indexPosition_swap]
      split_ifs <;> omega) f (mem_iff_isIwahoriReflectionFixed.2 ⟨f.2, hf _ (S_K _)⟩))
    rw [show Finset.univ.filter (fun c : SymplecticIndex₂ n => pp c < 1 - 2 * n + (j + 1 : ℕ)) =
        insert b (Finset.univ.filter fun c => pp c < 1 - 2 * n + j) from
      Finset.ext fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, eq_iff_indexPosition_eq (i := c)]; omega,
      Finset.prod_insert (by simp [hb]), map_mul, Module.End.mul_apply, act_lin]
    simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul, ih (by omega), eq_iff_indexPosition_eq (i := b), indexPosition_swap] at this ⊢
    split_ifs at this ⊢ <;> try omega
    · linear_combination -this
    · rw [Nat.add_sub_cancel]; linear_combination -this
    · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at *
      linear_combination -this
def ck (n k : ℕ) [NeZero n] : SymplecticIndex₂ n := if h : k < n + n then (ρ n).symm ⟨k, h⟩ else .inl 0
theorem pp_ck_eq_neg {k : ℕ} (h : k < 2 * n) : pp (ck n k) = -k := by rw [ck, dif_pos (by omega)]; simp [pp]
theorem Rt_ck_succ {k : ℕ} (h : k + 1 < 2 * n) : IsSimpleAffineRoot (ck n k) (ck n (k + 1)) 0 :=
  .inl ⟨rfl, by rw [pp_ck_eq_neg h, pp_ck_eq_neg (by omega)]; omega⟩
end gen
theorem prod_Ico_ck_eq_prod_em {A : Type} [CommMonoid A] (g : SymplecticIndex₂ (1 + n) → A) :
    ∏ i ∈ Finset.Ico 1 (2 * (1 + n) - 1), g (ck _ i) = ∏ c, g (em c) := by
  rw [Finset.prod_Ico_eq_prod_range, show 2 * (1 + n) - 1 - 1 = n + n by omega, Finset.prod_range, ← (ρ n).prod_comp]
  refine Finset.prod_congr rfl fun c _ => congrArg g (eq_iff_indexPosition_eq.2 ?_)
  have := (ρ n c).2
  rw [pp_ck_eq_neg (by omega), pp_em_eq_sub_one, pp]; omega
theorem ck_last_eq_bt : ck (1 + n) (2 * (1 + n) - 1) = bt n := eq_iff_indexPosition_eq.2 (by rw [pp_ck_eq_neg (by omega), pp_bt_eq]; omega)
theorem ck_zero_eq_tp : ck (1 + n) 0 = tp n := eq_iff_indexPosition_eq.2 (by rw [pp_ck_eq_neg (by omega), pp_tp_eq_zero]; rfl)
end LocalCoefficients.SymplecticLocalCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
attribute [-simp] Sum.forall
open SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 AdelicSymplecticBasics WhittakerFunctionals SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic AutomorphicRepresentationsGL.Sp
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ} [NeZero n]
open AutomorphicRepresentationsGL.BorelFunctionalSatake
variable {ψ : AddChar (Fv F v) Circle} {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {W : Sp n (Fv F v) → ℂ}
  {κ : (Fv F v)ˣ →* ℂˣ} {t t' : Fin n → ℂˣ} {x : ℂˣ}
def app (x : ℂˣ) (t : Fin n → ℂˣ) : Fin (1 + n) → ℂˣ := Fin.append (fun _ : Fin 1 => x) t
theorem so_app : so (app x t) (tp n) = x ∧ so (app x t) (bt n) = x⁻¹ ∧ ∀ c, so (app x t) (em c) = so t c :=
  ⟨by simp [so, app, tp], by simp [so, app, bt], fun c => by cases c <;> simp [so, app, em]⟩
def xk (n : ℕ) (κ : (Fv F v)ˣ →* ℂˣ) : ℂˣ := κ (unif v) * Units.mk0 (qc v) qc_ne ^ (1 + n)
theorem exL (D : Dat ψ 𝒲 W) (s : SubFn (unramifiedPrincipalSeries v t) 𝒲) : ∃ t' L, IsBorelFunctional D.wm.1.1.rep t' L ∧ L ⟨W, D.mem⟩ ≠ 0 ∧
    ∀ φ : ℂ → ℂ, ∏ c, φ (so t' c) = ∏ c, φ (so t c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have h := D.wm
  have hs := rep_smooth h.1.1 h.1.2.2.1
  have hi := rep_irr h.1.1 h.1.2.1 h.1.2.2.2.1
  have pv : ∀ g (y : 𝒲), (h.1.1.rep g y).1 = rt g y.1 := fun _ _ => rfl
  generalize h.1.1.rep = π at hs hi pv
  have : FiniteDimensional ℂ (fx π (LocalHarmonicAnalysis.CasselmanShalikaSymplectic.IwahoriSubgroupSp v (m + 1))) := by
    obtain ⟨U, a, b⟩ := h.1.2.2.2.2 _ I_open
    exact FiniteDimensional.of_injective (LinearMap.codRestrict U (𝒲.subtype ∘ₗ (fx π _).subtype)
      fun y => b _ y.1.2 fun j hj => (pv _ _).symm.trans (congrArg Subtype.val (y.2 j hj)))
      fun x y e => Subtype.ext (Subtype.ext (congrArg (fun z : U => z.1) e))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : 𝒲 →ₗ[ℂ] ℂ, ∀ y, Λ y = y.1 1 := ⟨LinearMap.proj 1 ∘ₗ 𝒲.subtype, fun _ => rfl⟩
  have WK : (⟨W, D.mem⟩ : 𝒲) ∈ fx π (Kv _ v) := fun k hk => Subtype.ext ((pv _ _).trans (D.sph.2 k hk))
  obtain ⟨t', L, l0, L2, L3, -⟩ := core hs (Λ := Λ)
    (fun u hu z => by rw [hΛ, hΛ, pv, ← h.2 _ z.2 u hu, rt, one_mul, mul_one]) D.odd WK ((hΛ _).trans D.sph.1) fun y hy e =>
      Subtype.ext (by_contra fun z => sphOneSp v _ ψ D.odd 𝒲 h _ y.2 z
        (fun k hk => (pv _ _).symm.trans (congrArg Subtype.val (hy k hk))) ((hΛ _).symm.trans e))
  have B : IsBorelFunctional π t' L := ⟨L2, fun μ z => by simpa [χ] using L3 μ z⟩
  have w0 : (⟨W, D.mem⟩ : 𝒲) ≠ 0 := fun e => by simpa [D.sph.1] using congrFun (congrArg Subtype.val e) 1
  refine ⟨t', L, B, fun e => w0 (irr_zero hi l0 (B.van WK e)), fun φ => ?_⟩
  have := sat_eq D.odd hs hi (U := 𝒲.subtype) Subtype.val_injective Subtype.range_coe pv WK w0 s B l0
  have k : ∀ t : Fin (m + 1) → ℂˣ, Finset.univ.val.map (soEig t) = 1 ::ₘ Finset.univ.val.map fun c => (so t c : ℂ) := fun t => by
    rw [← AutomorphicComparison.sum_sing, ← AutomorphicComparison.sum_sing, Fintype.sum_option, ← Multiset.singleton_add]
    congr 2; funext c; cases c <;> rfl
  rw [k, k, Multiset.cons_inj_right] at this
  have := congrArg (fun m => (m.map φ).prod) this.symm
  simp only [Multiset.map_map] at this; exact this
theorem borelFunctional_comp_res (R : IsRightInvariantSpace 𝒲) {L} (h : IsBorelFunctional R.rep t L) : IsBorelFunctional (πS κ 𝒲) (app (xk n κ) t) (L ∘ₗ res) := by
  refine ⟨fun u hu f => ?_, fun μ f => ?_⟩
  · obtain ⟨u', x, y, z, rfl⟩ := exists_NQ_mul_io_of_mem_NB hu
    rw [LinearMap.comp_apply, show res (πS κ 𝒲 (u' * io y) f) = R.rep y (res f) from Subtype.ext (funext fun g => by
      have := f.2.2.1 _ (io_conj_mem_NQ (h := g) x) (io (g * y))
      simpa [res_val, πS_val, rt, mul_assoc] using this), h.1 y z]; rfl
  · rw [LinearMap.comp_apply, show res (πS κ 𝒲 (T v μ) f) = (κ (unif v ^ m0 μ) : ℂ) • R.rep (T v (m1 μ)) (res f) from
      Subtype.ext (funext fun g => by
        have := f.2.2.2.1 (unif v ^ m0 μ) (io (g * T v (m1 μ)))
        rw [map_mul, ← mul_assoc, DD_mul_io_comm, mul_assoc, ← T_dec] at this
        simpa [res_val, πS_val, rt] using this), map_smul, h.2, δ_eq, δ_eq, hρ_dec, Fin.prod_univ_add]
    have := qc_ne (v := v)
    simp only [app, Fin.append_left, Fin.append_right, Fin.prod_univ_one, xk, m0, m1, smul_eq_mul, LinearMap.comp_apply,
      map_zpow, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, mul_zpow, neg_add,
      zpow_add₀ this, _root_.zpow_neg, _root_.zpow_mul, ← zpow_natCast]
    push_cast
    simp only [zpow_add₀ this, mul_zpow, zpow_one]
    field_simp
theorem τ_em {a b : SymplecticIndex₂ n} (h : a ≠ b) : τ (em_ne h) (tp n) = tp n ∧ τ (em_ne h) (bt n) = bt n := by
  simp [τ_apply, τf, em_swap, ne3]
section abs
variable {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG v n) V} {hs : Smooth π}
  [FiniteDimensional ℂ (IwahoriFixedVectors π)] {G : ℤ → IwahoriFixedVectors π}
structure Cuts (hs : Smooth π) (G : ℤ → IwahoriFixedVectors π) : Prop where
  one : G 1 = 0
  S : ∀ {a b z} (r : IsSimpleAffineRoot a b 0), z ≠ pp a → z ≠ pp b.swap → TT hs r.ne (G z) = qc v • G z
  T : ∀ {a b} (r : IsSimpleAffineRoot a b 0), TT hs r.ne (G (pp a)) = G (pp a + 1) - G (pp a) + qc v • G (pp a - 1)
  T' : ∀ {a b} (r : IsSimpleAffineRoot a b 0), TT hs r.ne (G (pp b.swap)) = G (pp b.swap + 1) - G (pp b.swap) + qc v • G (pp b.swap - 1)
  scal : ∀ {x}, (∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), rA (em_ne r.ne) x = x) → ∃ c : ℂ, act hs x (G 0) = c • G 0
variable (C : Cuts hs G)
include C
theorem TT_apply_G_recurrence {k : ℕ} (h : k + 1 < 2 * (1 + n)) : TT hs (Rt_ck_succ h).ne (G (1 - (k + 1 : ℕ))) =
    G (1 - k) - G (1 - (k + 1 : ℕ)) + qc v • G (1 - (k + 2 : ℕ)) := by
  have := C.T (Rt_ck_succ h)
  rw [pp_ck_eq_neg (by omega)] at this
  convert this using 4 <;> omega
theorem rels {y : ℂ} (e : act hs (xx (ev (tp n))) (G 0) = y • G 0) : ∀ k < 2 * (1 + n),
    act hs (lin y 1 (ck _ k)) (G (1 - (k + 1 : ℕ))) = act hs (lin y (qc v)⁻¹ (ck _ k)) (G (1 - k)) +
      if 1 + n ≤ k then ((qc v - 1) * (qc v)⁻¹ ^ (k + 1 - (1 + n))) • (G (1 - (2 * (1 + n) - k : ℕ)) -
        (qc v)⁻¹ • G (1 - (2 * (1 + n) - 1 - k : ℕ))) else 0 := by
  simp only [act_lin, one_smul]
  refine chain (Θ := fun k => act hs (xx (ev (ck _ k)))) (G := fun k => G (1 - k))
    (S := fun k => if h : k + 1 < 2 * (1 + n) then TT hs (Rt_ck_succ h).ne else 0) qc_ne (fun k h z => ?_) (fun k h => ?_)
    (fun k j h a b => ?_) (fun k j h => ?_) C.one (by rw [ck_zero_eq_tp]; exact e) (by omega)
  · simp only [dif_pos h, act_b hs (Rt_ck_succ h), eq_iff_indexPosition_eq, indexPosition_swap, pp_ck_eq_neg h, pp_ck_eq_neg (Nat.lt_of_succ_lt h)]
    congr 2; exact propext (by omega)
  · rw [dif_pos h]; exact TT_apply_G_recurrence C h
  · rw [dif_pos h]; exact C.S (Rt_ck_succ h) (by rw [pp_ck_eq_neg (by omega)]; omega) (by rw [indexPosition_swap, pp_ck_eq_neg h]; omega)
  · have l : k + 1 < 2 * (1 + n) := by omega
    rw [dif_pos l]
    have := C.T' (Rt_ck_succ l)
    rw [indexPosition_swap, pp_ck_eq_neg l, show 1 - 2 * ((1 + n : ℕ) : ℤ) - -((k + 1 : ℕ) : ℤ) = 1 - (j + 1 : ℕ) by omega] at this
    convert this using 4 <;> omega
theorem central {x : LA (1 + n)} (h : ∀ (a b : SymplecticIndex₂ (1 + n)) (r : IsSimpleAffineRoot a b 0), rA r.ne x = x) {c : ℂ}
    (e : act hs x (G 0) = c • G 0) (k : ℕ) (l : k < 2 * (1 + n)) :
    act hs x (G (1 - k)) = c • G (1 - k) ∧
      act hs x (G (1 - (k + 1 : ℕ))) = c • G (1 - (k + 1 : ℕ)) := by
  induction k with
  | zero => exact ⟨by simp [C.one], e⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    refine ⟨b, smul_right_injective _ (qc_ne (v := v)) ?_⟩
    have := act_comm hs (Rt_ck_succ l) (h _ _ (Rt_ck_succ l)) (G (1 - (k + 1 : ℕ)))
    rw [b, map_smul, TT_apply_G_recurrence C l, map_add, map_sub, map_smul, a, b] at this
    linear_combination (norm := module) -this
omit C in
theorem act_fix (hs : Smooth π) (hψ : OddUnram v ψ) {a b} (r : IsSimpleAffineRoot a b 0) {x} (h : rA r.ne x = x) (y : IwahoriFixedVectors π)
    (e : π (Sw r.ne 1) y = y) : π (Sw r.ne 1) (act hs x y) = act hs x y :=
  (mem_iff_isIwahoriReflectionFixed.1 ((act_S hs (Λ := 0) (fun _ _ _ => by simp) hψ r).1 x h y (mem_iff_isIwahoriReflectionFixed.2 ⟨y.2, e⟩))).2
omit C in
theorem p0_eq (y w : ℂ) : ∏ c with pp c < 0, lin y w c = lin y w (bt n) * ∏ c, lin y w (em c : SymplecticIndex₂ (1 + n)) := by
  rw [Finset.prod_filter, prod_IX_one_add, if_neg (by rw [pp_tp_eq_zero]; omega), if_pos (by rw [pp_bt_eq]; omega), one_mul]
  exact congrArg _ (Finset.prod_congr rfl fun c _ => if_pos (by have := indexPosition_bounds c; rw [pp_em_eq_sub_one]; omega))
theorem key0 {l : V →ₗ[ℂ] ℂ} (B : IsBorelFunctional π (app x t') l) (pr : ∀ φ : ℂ → ℂ, ∏ c, φ (so t' c) = ∏ c, φ (so t c))
    {f : IwahoriFixedVectors π} (last : G (1 - (2 * (1 + n) - 1 + 1 : ℕ)) = f) (lf : l f ≠ 0)
    (lz : ∀ z x, -2 * (n : ℤ) ≤ z → l (act hs x (G z)) = 0) {y : ℂ} (hy : y = (x : ℂ)⁻¹)
    (h2 : qc v * y ^ 2 - 1 ≠ 0) : y • act hs (∏ c with pp c < 0, lin y 1 c) f =
      ((qc v)⁻¹ * ((qc v * y - 1) * (y + 1)) * ∏ c, (y - (qc v)⁻¹ * so t c)) • G 0 := by
  have q0 := qc_ne (v := v)
  have lz' : ∀ z, -2 * (n : ℤ) ≤ z → l (G z) = 0 := fun z h => by simpa using lz z 1 h
  obtain ⟨c, hc⟩ := C.scal (x := xx (ev (tp n))) fun a b r => by rw [rA_monomial_eq_monomial_rf, rootReflection_basisVector, (τ_em r.ne).1]
  obtain rfl : c = y := by
    have := congrArg (fun z : IwahoriFixedVectors (π) => l z) (rels C hc (2 * (1 + n) - 1) (by omega))
    simp only [if_pos (show 1 + n ≤ 2 * (1 + n) - 1 by omega), Submodule.coe_add, map_add, Submodule.coe_smul,
      Submodule.coe_sub, map_smul, map_sub] at this
    rw [borelFunctional_act _ B, last, lz _ _ (by omega), lz' _ (by omega), lz' _ (by omega), smul_zero, sub_zero, smul_zero, add_zero, eval_lin₂, ck_last_eq_bt, so_app.2.1, mul_eq_zero_iff_right lf] at this
    rw [hy]; simpa [sub_eq_zero] using this
  have c0 : c ≠ 0 := hy ▸ inv_ne_zero (Units.ne_zero _)
  obtain ⟨m, hm⟩ := C.scal (x := ∏ i, lin c (qc v)⁻¹ (em i)) fun a b r => by
    rw [map_prod]
    exact Fintype.prod_equiv (τ r.ne) _ _ fun i => by
      simp only [lin, map_sub, map_mul, AlgHom.commutes, rA_monomial_eq_monomial_rf, rootReflection_basisVector]
      congr 4; simp only [τ_apply, τf, em_swap, em_inj]; split_ifs <;> rfl
  have hb : act hs (xx (ev (bt n))) (G 0) = c⁻¹ • G 0 := by
    rw [eq_inv_smul_iff₀ c0, ← map_smul, ← hc, ← act_ad, ← tp_swap_eq_bt, ev_swap, neg_add_cancel, act_z]
  obtain rfl : m = ∏ i, (c - (qc v)⁻¹ * so t i) := by
    have := (central C (x := ∏ i, lin c (qc v)⁻¹ i) (fun a b r => rA_prod_lin_of_stable _ _ _ _ (by simp))
      (c := (c - (qc v)⁻¹ * c) * (c - (qc v)⁻¹ * c⁻¹) * m) (by
        rw [prod_IX_one_add, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hm]
        simp only [act_lin, map_smul, map_sub, hb, hc]; module) (2 * (1 + n) - 1) (by omega)).2
    have := congrArg (fun z : IwahoriFixedVectors (π) => l z) this
    simp only [Submodule.coe_smul, map_smul, smul_eq_mul] at this
    rw [borelFunctional_act _ B, last, mul_left_inj' lf, map_prod, prod_IX_one_add] at this
    simp only [eval_lin₂, so_app, pr fun z => c - (qc v)⁻¹ * z, Units.val_inv_eq_inv_val, ← hy] at this
    rw [show (x : ℂ) = c⁻¹ by rw [hy, inv_inv], mul_comm (c - _)] at this
    refine (mul_left_cancel₀ (mul_ne_zero ?_ fun e => h2 ?_) this).symm
    · have : qc v ≠ 1 := by rw [qc]; exact_mod_cast (one_lt_residueCard₇ v).ne'
      intro e; field_simp at e; exact this (mul_left_cancel₀ c0 (by linear_combination e))
    · field_simp at e; linear_combination e
  let _ : Module (LA (1 + n)) (IwahoriFixedVectors (π)) := Module.compHom _ (act hs).toRingHom
  have sm : ∀ (x : LA (1 + n)) (z : IwahoriFixedVectors (π)), x • z = act hs x z := fun _ _ => rfl
  have al : ∀ (a : ℂ) (z : IwahoriFixedVectors (π)), act hs (algebraMap ℂ _ a) z = a • z := fun a z => by rw [AlgHom.commutes]; rfl
  have R := rels C hc
  have := recur (R := LA (1 + n)) (y := algebraMap ℂ _ c) (q := algebraMap ℂ _ (qc v)) (w := algebraMap ℂ _ (qc v)⁻¹)
    (θ := fun k => xx (ev (ck _ k))) (F := fun k => G (1 - k)) (N := 1 + n) (by rw [← map_mul, mul_inv_cancel₀ q0, map_one])
    (by omega) (fun k l => by
      rw [← monomial_xx_map_add, show ck (1 + n) (2 * (1 + n) - 1 - k) = (ck _ k).swap from eq_iff_indexPosition_eq.2 (by
        rw [indexPosition_swap, pp_ck_eq_neg l, pp_ck_eq_neg (by omega)]; omega), ev_swap, add_neg_cancel, laurentMonomial_zero₃]) C.one
    (by rw [sm, sm, al, ck_zero_eq_tp]; exact hc)
    (fun k l => by simpa only [sm, if_neg l.not_ge, add_zero, lin, map_one, one_mul] using R k (by omega)) fun m a b => by
      have := R (1 + n - 1 + m) (by omega)
      rw [if_pos (by omega), show 1 + n - 1 + m + 1 = 1 + n + m by omega, show 1 + n + m - (1 + n) = m by omega,
        show 2 * (1 + n) - (1 + n - 1 + m) = 1 + n - m + 1 by omega, show 2 * (1 + n) - 1 - (1 + n - 1 + m) = 1 + n - m by omega,
        ← al, ← al (qc v)⁻¹] at this
      simp only [lin, map_one, one_mul, map_mul (algebraMap ℂ _), map_sub (algebraMap ℂ _), map_pow (algebraMap ℂ _)] at this
      exact this
  rw [← Nat.sub_add_cancel (show 1 ≤ 2 * (1 + n) by omega), Finset.prod_Ico_succ_top (by omega), Nat.add_sub_cancel,
    prod_Ico_ck_eq_prod_em fun i => algebraMap ℂ _ c - xx (ev i), prod_Ico_ck_eq_prod_em fun i => algebraMap ℂ _ c - algebraMap ℂ _ (qc v)⁻¹ * xx (ev i),
    ck_last_eq_bt, last] at this
  refine smul_right_injective _ h2 ?_
  simp only [← map_pow, ← map_mul, ← map_one (algebraMap ℂ (LA (1 + n))), ← map_sub, ← map_add, mul_smul] at this
  simp only [sm, al] at this
  rw [show (1 - (1 : ℕ) : ℤ) = 0 from rfl, show act hs (∏ i, (algebraMap ℂ _ c - algebraMap ℂ _ (qc v)⁻¹ * xx (ev (em i))))
    (G 0) = _ from hm] at this
  simp only [p0_eq, mul_comm (lin _ _ _), map_mul, Module.End.mul_apply, mul_smul]
  simpa only [lin, map_one, one_mul, mul_smul] using this
end abs
variable [FiniteDimensional ℂ (IwahoriFixedVectors (πS κ 𝒲))] {f : SU κ 𝒲} {hf : f ∈ fx (πS κ 𝒲) (Kv _ v)}
theorem act_sup {z} (x) {y : IwahoriFixedVectors (πS κ 𝒲)} (h : y.1 ∈ Sup κ 𝒲 z) : (act smooth_piS x y).1 ∈ Sup κ 𝒲 z :=
  act_sub smooth_piS ((Sup κ 𝒲 z).comap (IwahoriFixedVectors _).subtype) (fun _ d _ => UU_mem_Sup d) x y h
theorem cut_w (f1 : f.1 1 = 1) : (cut 0 f hf).1.1 (w1 v n) = 1 := by
  have := fK hf w1_K 1
  rw [one_mul] at this
  rw [cut_val, ind, if_pos (by simpa using (CC_w (one_mem _)).2 (one_mem _)), this, f1, one_mul]
theorem scal (D : Dat ψ 𝒲 W) (f1 : f.1 1 = 1) {x} (h : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), rA (em_ne r.ne) x = x) :
    ∃ c : ℂ, act smooth_piS x (cut 0 f hf) = c • cut 0 f hf := by
  have S : ∀ (a b : SymplecticIndex₂ n) (r : IsSimpleAffineRoot a b 0), πS κ 𝒲 (Sw (em_ne r.ne) 1) (cut 0 f hf).1 = (cut 0 f hf).1 := fun a b r =>
    Subtype.ext (funext fun g => by
      have := indexPosition_bounds a; have := indexPosition_bounds b.swap
      rw [πS_val, cut_val, cut_val, ind_eq (CC_S (root_em_of_root r) (z := 0) (by rw [pp_em_eq_sub_one]; omega) (by rw [em_swap, pp_em_eq_sub_one]; omega)),
        fK hf (S_K _)])
  have S' := fun a b r => act_fix smooth_piS D.odd (root_em_of_root r) (h a b r) _ (S a b r)
  have a1 : (act smooth_piS x (cut 0 f hf)).1 ∈ Sup κ 𝒲 0 := act_sup _ (cut_sup le_rfl)
  have a2 : (cut 0 f hf).1 ∈ Sup κ 𝒲 0 := cut_sup le_rfl
  have a3 := cut_w (hf := hf) f1
  generalize act smooth_piS x (cut 0 f hf) = Y at *
  generalize cut 0 f hf = Z at *
  obtain ⟨Y, y⟩ := Y
  obtain ⟨Z, z⟩ := Z
  have : Y - Y.1 (w1 v n) • Z = 0 := open_one D (sub_mem y (Submodule.smul_mem _ _ z)) (sub_mem a1 (Submodule.smul_mem _ _ a2))
    (fun a b r => ((πS κ 𝒲 _).map_sub _ _).trans (congrArg₂ (· - ·) (S' a b r)
      (((πS κ 𝒲 _).map_smul _ _).trans (congrArg _ (S a b r))))) (by
        show Y.1 _ - Y.1 _ * Z.1 _ = 0
        rw [show Z.1 _ = 1 from a3, mul_one, sub_self])
  exact ⟨_, Subtype.ext (sub_eq_zero.1 this)⟩
theorem key (D : Dat ψ 𝒲 W) (s : SubFn (unramifiedPrincipalSeries v t) 𝒲) (f1 : f.1 1 = 1) {y : ℂ} (hy : y = (xk n κ : ℂ)⁻¹)
    (h2 : qc v * y ^ 2 - 1 ≠ 0) : y • act smooth_piS (∏ c with pp c < 0, lin y 1 c) ⟨f, fun k hk => hf k (I_le hk)⟩ =
      ((qc v)⁻¹ * ((qc v * y - 1) * (y + 1)) * ∏ c, (y - (qc v)⁻¹ * so t c)) • cut 0 f hf := by
  obtain ⟨t', L, B, l0, pr⟩ := exL D s
  have lz : ∀ z ∈ Sup κ 𝒲 (-2 * n), (L ∘ₗ res) z = 0 := fun z hz => by
    rw [LinearMap.comp_apply, show res z = 0 from Subtype.ext (funext fun h => hz _ (by
      rw [← mul_one (io h), CC_P io_mem_parabolicSp]; exact CC_id)), map_zero]
  refine key0 (G := fun z => cut z f hf) ⟨cut_one, cut_S, cut_T, cut_T', scal D f1⟩ (borelFunctional_comp_res (κ := κ) _ B) pr
    (Subtype.ext (cut_all (by omega))) ?_ (fun z x h => lz _ (act_sup _ (cut_sup h))) hy h2
  rwa [LinearMap.comp_apply, show res f = ⟨W, D.mem⟩ from Subtype.ext (funext fun h => by
    simpa [f1, res_val] using res_fix D (fun h x => hf _ (io_mem_Kv x)) 1 (by simp) h)]
end LocalCoefficients.SymplecticLocalCoefficients
end
end
