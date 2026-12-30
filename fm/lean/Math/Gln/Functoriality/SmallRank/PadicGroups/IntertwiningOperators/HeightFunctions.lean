import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.LeviProjection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {lam : Fin n → ℤ} {g h : Sp n (Fv F v)} {𝔣 : Fam n v} {l l' : 𝔣.Ch}
theorem residueCard_cpow_zpow (s : ℂ) (k : ℤ) : (((qv v : ℝ) : ℂ) ^ s) ^ k = ((qv v : ℝ) : ℂ) ^ (k * s) :=
  (Complex.cpow_int_mul _ _ _).symm
theorem q_cprod {ι : Type} (s : Finset ι) (f : ι → ℂ) :
    ∏ i ∈ s, ((qv v : ℝ) : ℂ) ^ f i = ((qv v : ℝ) : ℂ) ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, Complex.cpow_add _ _ LA.ofReal_residueCard_ne_zero]
theorem mono_eq {r : ℕ} (e : Fin r → ℤ) (z) : LA.mono v e z = ((qv v : ℝ) : ℂ) ^ ∑ i, e i * z i := by
  simp only [LA.mono, LocalFactorsTheory.powerPoint, residueCard_cpow_zpow, q_cprod]
theorem exists_unramifiedCharacter_extension (lam : Fin n → ℤ) (d : Fin n → ℂ) (h1 : ∀ x y, lam x = lam y → d x = d y)
    (h2 : ∀ x y, lam x = -lam y → d x = -d y) : ∃ χ, IsCh (v := v) lam χ ∧
      ∀ μ, χ (tt v μ) = ((qv v : ℝ) : ℂ) ^ (-∑ x, μ x * d x) := by
  classical
  obtain ⟨o, o1, o2⟩ : ∃ o : ℤ → ℂ, (∀ x, o (lam x) = d x) ∧ ∀ x, o (-lam x) = -d x := by
    refine ⟨fun m => if h : ∃ c, lam c = m then d h.choose else if h : ∃ c, lam c = -m then -d h.choose else 0,
      fun x => ?_, fun x => ?_⟩
    · have : ∃ c, lam c = lam x := ⟨x, rfl⟩
      simp only [dif_pos this]; exact h1 _ _ this.choose_spec
    · have : ∃ c, lam c = - -lam x := ⟨x, by simp⟩
      beta_reduce
      split_ifs with c
      · exact h2 _ _ c.choose_spec
      · rw [h1 _ x (by simpa using this.choose_spec)]
  have L : ∀ c, Lev lam c (Subtype.val : {a // wtL lam a = c} → _) := fun c =>
    ⟨Subtype.val_injective, by simp⟩
  refine ⟨_, IsCh.prod (Finset.univ.image (wtL lam)) fun c _ => (L c).ch (o c / 2), fun μ => ?_⟩
  simp only [det_tt Subtype.val_injective, residueCard_cpow_zpow, q_cprod]
  congr 1
  have : ∀ c, ((-∑ a : {a // wtL lam a = c}, wtL μ a.1 : ℤ) : ℂ) * (o c / 2) =
      ∑ a ∈ Finset.univ.filter fun a => wtL lam a = c, -(wtL μ a * (o (wtL lam a) / 2)) := fun c => by
    rw [Finset.sum_subtype (p := fun a => wtL lam a = c) _ (by simp)]
    push_cast
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [a.2]
  simp only [this]
  rw [Finset.sum_fiberwise_of_maps_to (fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a)),
    Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [wtL, Sum.elim_inl, Sum.elim_inr, o1, o2]; push_cast; ring
variable (𝔣) in
def ch (z : 𝔣.Z) (g : Sp n (Fv F v)) : ℂ :=
  ∏ i, ((‖(g.val.submatrix (eB 𝔣 i) (eB 𝔣 i)).det‖ : ℝ) : ℂ) ^ z i
theorem isCh_ch_of_reg (hl : 𝔣.Reg l) (z) : IsCh (𝔣.up l) (ch 𝔣 z) := IsCh.prod _ fun i _ => (lev_blockEmbedding hl i).ch _
theorem ch_eq_prod_norm_det_bl_cpow (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) (z) :
    ch 𝔣 z g = ∏ i, ((‖(bl 𝔣 g i).val.det‖ : ℝ) : ℂ) ^ z i := by simp only [ch, leviBlock_val_eq_submatrix hl hg]
theorem blockCharacter_torusElement (z μ) : ch 𝔣 z (tt v μ) = ((qv v : ℝ) : ℂ) ^ (-∑ x, μ x * z (𝔣.β.blk x)) := by
  have : ∀ i, Function.Injective (eB 𝔣 i) := fun i a b h => Subtype.ext (Sum.inl_injective h)
  simp only [ch, det_tt (this _), residueCard_cpow_zpow, q_cprod]
  congr 1
  rw [← Finset.sum_fiberwise (s := Finset.univ) 𝔣.β.blk, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_subtype (p := fun a => 𝔣.β.blk a = i) _ (by simp)]
  push_cast
  rw [neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by rw [a.2]; rfl
theorem exists_blockCharacter_eq_monomial (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) : ∃ e, ∀ z, ch 𝔣 z g = LA.mono v e z := by
  choose e he using fun i => exists_norm_zpow (bl 𝔣 g i).det_ne_zero
  exact ⟨e, fun z => by simp only [ch_eq_prod_norm_det_bl_cpow hl hg, he, LA.zpow_cpow]; rfl⟩
theorem blockCharacter_add (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) (z z') :
    ch 𝔣 (z + z') g = ch 𝔣 z g * ch 𝔣 z' g := by
  obtain ⟨e, he⟩ := exists_blockCharacter_eq_monomial hl hg
  simp only [he, mono_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.cpow_add _ _ LA.ofReal_residueCard_ne_zero]
theorem blockCharacter_zero : ch 𝔣 0 g = 1 := by simp [ch]
variable (𝔣) in
def ht (l : 𝔣.Ch) (z : 𝔣.Z) (g : Sp n (Fv F v)) : ℂ := ch 𝔣 z (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g).choose
theorem ht_eq (hl : 𝔣.Reg l) (z) {p k} (hp : p ∈ parabolicSp v (𝔣.up l)) (hk : k ∈ Kv n v) :
    ht 𝔣 l z (p * k) = ch 𝔣 z p := by
  obtain ⟨h1, k', hk', e⟩ := (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) (p * k)).choose_spec
  unfold ht
  generalize (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) (p * k)).choose = p' at *
  have : p' = p * (k * k'⁻¹) := by rw [← mul_assoc, e]; group
  have c : k * k'⁻¹ ∈ parabolicSp v (𝔣.up l) := (Subgroup.mul_mem_cancel_left _ hp).1 (this ▸ h1)
  rw [this, (isCh_ch_of_reg hl z).1 _ hp _ c, (isCh_ch_of_reg hl z).2 _ c (mul_mem hk (inv_mem hk')), mul_one]
theorem ht_P (hl : 𝔣.Reg l) (z) {p} (hp : p ∈ parabolicSp v (𝔣.up l)) (g) :
    ht 𝔣 l z (p * g) = ch 𝔣 z p * ht 𝔣 l z g := by
  obtain ⟨p', h1, k, hk, rfl⟩ := iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g
  rw [← mul_assoc, ht_eq hl z (mul_mem hp h1) hk, ht_eq hl z h1 hk, (isCh_ch_of_reg hl z).1 _ hp _ h1]
theorem ht_K (hl : 𝔣.Reg l) (z g) {k} (hk : k ∈ Kv n v) : ht 𝔣 l z (g * k) = ht 𝔣 l z g := by
  obtain ⟨p', h1, k', hk', rfl⟩ := iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g
  rw [mul_assoc, ht_eq hl z h1 hk', ht_eq hl z h1 (mul_mem hk' hk)]
theorem ht_one (hl : 𝔣.Reg l) (z) {k} (hk : k ∈ Kv n v) : ht 𝔣 l z k = 1 := by
  rw [← one_mul k, ht_eq hl z (one_mem _) hk, (isCh_ch_of_reg hl z).2 _ (one_mem _) (one_mem _)]
theorem ht_mono (hl : 𝔣.Reg l) (g) : ∃ e, ∀ z, ht 𝔣 l z g = LA.mono v e z :=
  exists_blockCharacter_eq_monomial hl (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g).choose_spec.1
theorem ht_add (hl : 𝔣.Reg l) (g z z') : ht 𝔣 l (z + z') g = ht 𝔣 l z g * ht 𝔣 l z' g :=
  blockCharacter_add hl (iwasawa_decomposition_parabolicSp₂ (𝔣.up l) g).choose_spec.1 z z'
theorem ht_laurent (hl : 𝔣.Reg l) (g z₀) : LocalFactorsTheory.Laurent (qv v) fun z => ht 𝔣 l (z - z₀) g := by
  obtain ⟨e, he⟩ := ht_mono hl g
  simp only [sub_eq_add_neg, ht_add hl]
  simp only [he]
  exact (LA.mono_laurent e).mul (LocalFactorsTheory.Laurent.const _)
end SymplecticTransfer.G4
