import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.MajorantBound
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
abbrev SymmetricEntrySpace (v : Pl F) (T : Finset (Sym2 (Fin n))) := T → Fv F v
abbrev mu (v : Pl F) (T : Finset (Sym2 (Fin n))) : Measure (SymmetricEntrySpace v T) := Measure.pi fun _ => localFieldHaar v
variable {T T' : Finset (Sym2 (Fin n))}
def ex (f : SymmetricEntrySpace v T) : Sym n (Fv F v) := symmetricCoordEquiv n _ fun p => if h : p ∈ T then f ⟨p, h⟩ else 0
def rs (T : Finset (Sym2 (Fin n))) (b : Sym n (Fv F v)) : SymmetricEntrySpace v T := fun p => (symmetricCoordEquiv n _).symm b p
theorem ex_val (f : SymmetricEntrySpace v T) (i j) : (ex f).1 i j = if h : s(i, j) ∈ T then f ⟨_, h⟩ else 0 := rfl
theorem symEquiv_symm_apply (b : Sym n (Fv F v)) (i j) : (symmetricCoordEquiv n _).symm b s(i, j) = b.1 i j := by
  rw [← symmetricCoordEquiv_apply ((symmetricCoordEquiv n _).symm b), AddEquiv.apply_symm_apply]
theorem ex_add (f g : SymmetricEntrySpace v T) : ex (f + g) = ex f + ex g := by
  rw [ex, ex, ex, ← map_add]; congr 1; funext p; by_cases h : p ∈ T <;> simp [h]
theorem ex_cont : Continuous (ex : SymmetricEntrySpace v T → _) := continuous_symmetricCoordEquiv.comp (continuous_pi fun p => by
  by_cases h : p ∈ T <;> simp only [h, dite_true, dite_false] <;> fun_prop)
theorem continuous_restrictEntries : Continuous (rs T : Sym n (Fv F v) → _) :=
  continuous_pi fun p => (continuous_apply p.1).comp continuous_symmetricCoordEquiv_symm
theorem restrictEntries_extendEntries (f : SymmetricEntrySpace v T) : rs T (ex f) = f := funext fun p => by simp [rs, ex]
theorem ex_pre {r : ℝ} (hr : 0 ≤ r) (f : SymmetricEntrySpace v T) : (∀ i j, ‖(ex f).1 i j‖ ≤ r) ↔ ∀ p, ‖f p‖ ≤ r :=
  ⟨fun h ⟨p, hp⟩ => by
    induction p using Sym2.ind with | _ i j => simpa [ex_val, hp] using h i j,
  fun h i j => by rw [ex_val]; split_ifs; exacts [h _, by simpa using hr]⟩
theorem mu_ball (m : ℕ) : mu v T (ex ⁻¹' ball n v m) ≤
    ENNReal.ofReal ((qv v ^ Fintype.card (Sym2 (Fin n))) ^ m) := by
  have : (ex ⁻¹' ball n v m : Set (SymmetricEntrySpace v T)) = {x | ∀ i, ‖x i‖ ≤ qv v ^ (m : ℤ)} :=
    Set.ext fun f => ex_pre (zpow_pos (residueCard_pos₃ v) _).le f
  rw [this, pi_box fun _ => (m : ℤ)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← pow_mul, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_mul, zpow_natCast]
  exact pow_le_pow_right₀ (one_lt_residueCard₇ v).le (Nat.mul_le_mul_right _ (by simpa using T.card_le_univ))
theorem mu_int : mu v T {x | ∀ i, ‖x i‖ ≤ 1} = 1 := by simpa using pi_box (v := v) fun _ : T => (0 : ℤ)
def HasSymmetricSupport (du : Bool) (S : Subgroup (Sp n (Fv F v))) (T : Finset (Sym2 (Fin n))) : Prop :=
  ∀ g, g ∈ S ↔ ∃ b, ι du b = g ∧ ∀ i j, s(i, j) ∉ T → b.1 i j = 0
instance SLC (l l' : 𝔣.Ch) : LocallyCompactSpace (𝔣.S l l') :=
  locallyCompactSpace_closed_subgroup ((unipotentRadicalSp_closed _).inter (unipotentRadicalSp_closed _))
theorem trans1 {du} {S : Subgroup (Sp n (Fv F v))} [LocallyCompactSpace S] (h : HasSymmetricSupport du S T) (φ : _ → ℂ) :
    (Integrable (fun u : S => φ u.1) (normalizedHaar S {u | u.1 ∈ Kv n v}) ↔ Integrable (fun b => φ (ι du (ex b))) (mu v T)) ∧
    ∫ u : S, φ u.1 ∂normalizedHaar S {u | u.1 ∈ Kv n v} = ∫ b, φ (ι du (ex b)) ∂mu v T := by
  refine transport (mu v T) ((ι_emb du).comp (Function.LeftInverse.isEmbedding restrictEntries_extendEntries continuous_restrictEntries ex_cont))
    (fun a b => by simp [ex_add, ι_add]) (fun g => (h g).trans ⟨?_, ?_⟩) _ ?_ φ
  · rintro ⟨b, rfl, hb⟩
    refine ⟨rs T b, congrArg (ι du) (Subtype.ext (Matrix.ext fun i j => ?_))⟩
    rw [ex_val]; split_ifs with e; exacts [symEquiv_symm_apply b i j, (hb i j e).symm]
  · rintro ⟨f, rfl⟩; exact ⟨_, rfl, fun i j e => by rw [ex_val, dif_neg e]⟩
  · rw [← mu_int (v := v) (T := T)]; congr 1; ext f; exact ι_K.trans (ex_pre zero_le_one f)
theorem trans2 {du} {S : Subgroup (Sp n (Fv F v))} [LocallyCompactSpace S] (h : HasSymmetricSupport du S (T ∪ T'))
    (hd : Disjoint T T') (φ : _ → ℂ) :
    (Integrable (fun u : S => φ u.1) (normalizedHaar S {u | u.1 ∈ Kv n v}) ↔
      Integrable (fun b : _ × _ => φ (ι du (ex b.1 + ex b.2))) ((mu v T).prod (mu v T'))) ∧
    ∫ u : S, φ u.1 ∂normalizedHaar S {u | u.1 ∈ Kv n v} = ∫ b, φ (ι du (ex b.1 + ex b.2)) ∂(mu v T).prod (mu v T') := by
  have d1 : ∀ p ∈ T, p ∉ T' := fun p hp => Finset.disjoint_left.1 hd hp
  have d2 : ∀ p ∈ T', p ∉ T := fun p hp => Finset.disjoint_right.1 hd hp
  have li : Function.LeftInverse (fun b => (rs T b, rs T' b)) fun b : SymmetricEntrySpace v T × SymmetricEntrySpace v T' => ex b.1 + ex b.2 :=
    fun b => Prod.ext (funext fun p => by simp [rs, ex, d1 _ p.2]) (funext fun p => by simp [rs, ex, d2 _ p.2])
  have : ((mu v T).prod (mu v T')).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine transport ((mu v T).prod (mu v T')) ((ι_emb du).comp (li.isEmbedding (continuous_restrictEntries.prodMk continuous_restrictEntries)
    ((ex_cont.comp continuous_fst).add (ex_cont.comp continuous_snd))))
    (fun a b => by simp only [Function.comp, Prod.fst_add, Prod.snd_add, ex_add, ← ι_add, add_add_add_comm])
    (fun g => (h g).trans ⟨?_, ?_⟩) _ ?_ φ
  · rintro ⟨b, rfl, hb⟩
    refine ⟨(rs T b, rs T' b), congrArg (ι du) (Subtype.ext (Matrix.ext fun i j => ?_))⟩
    change (ex _).1 i j + (ex _).1 i j = _
    rw [ex_val, ex_val]; split_ifs with e e' e'
    exacts [absurd e' (d1 _ e), by simp [rs, symEquiv_symm_apply], by simp [rs, symEquiv_symm_apply], by simp [hb i j (by simp [e, e'])]]
  · rintro ⟨f, rfl⟩
    refine ⟨_, rfl, fun i j e => ?_⟩
    change (ex _).1 i j + (ex _).1 i j = _
    rw [Finset.mem_union, not_or] at e
    rw [ex_val, ex_val, dif_neg e.1, dif_neg e.2, add_zero]
  · have : {b : SymmetricEntrySpace v T × SymmetricEntrySpace v T' | ι du (ex b.1 + ex b.2) ∈ Kv n v} =
        {x | ∀ i, ‖x i‖ ≤ 1} ×ˢ {x | ∀ i, ‖x i‖ ≤ 1} := by
      ext f
      refine ι_K.trans ⟨fun e => ?_, fun e => IsIntegralMatrix₃.add ((ex_pre zero_le_one _).2 e.1) ((ex_pre zero_le_one _).2 e.2)⟩
      have k : ∀ p, ‖(symmetricCoordEquiv n _).symm (ex f.1 + ex f.2) p‖ ≤ 1 := fun p => by
        induction p using Sym2.ind with | _ i j => rw [symEquiv_symm_apply]; exact e i j
      exact ⟨fun p => (congrFun (congrArg Prod.fst (li f)) p) ▸ k p, fun p => (congrFun (congrArg Prod.snd (li f)) p) ▸ k p⟩
    exact (congrArg _ this).trans (by rw [Measure.prod_prod, mu_int, mu_int, one_mul])
theorem isIntertwiningIntegral_iff_symmetricEntries (hL : StLift M) {du} {l l' : 𝔣.Ch} (h : HasSymmetricSupport du (𝔣.S l l') T) {D f g} :
    IsIntertwiningIntegral M 𝔣 l l' D f g ↔ ∀ x y, Integrable (fun b => 𝔣.cof y (f (nn M du (ex b) * x))) (mu v T) ∧
      D * ∫ b, 𝔣.cof y (f (nn M du (ex b) * x)) ∂mu v T = 𝔣.cof y (g x) := by
  refine forall₂_congr fun x y => ?_
  have := trans1 h fun u => 𝔣.cof y (f (can M u * x))
  simp only [can_ι hL] at this
  rw [this.1, this.2]
theorem step (hL : StLift M) {du} {l₀ l₁ l₂ : 𝔣.Ch} (h₁ : HasSymmetricSupport du (𝔣.S l₀ l₁) T) (h₂ : HasSymmetricSupport du (𝔣.S l₁ l₂) T')
    (h : HasSymmetricSupport du (𝔣.S l₀ l₂) (T ∪ T')) (hd : Disjoint T T') {D D' f₀ f₁ f₂}
    (a : IsIntertwiningIntegral M 𝔣 l₀ l₁ D f₀ f₁) (b : IsIntertwiningIntegral M 𝔣 l₁ l₂ D' f₁ f₂)
    (i : ∀ x y, Integrable (fun b => 𝔣.cof y (f₀ (nn M du (ex b) * x))) (mu v (T ∪ T'))) :
    IsIntertwiningIntegral M 𝔣 l₀ l₂ (D * D') f₀ f₂ := fun x y => by
  have t1 := trans1 h fun u => 𝔣.cof y (f₀ (can M u * x))
  have t2 := trans2 h hd fun u => 𝔣.cof y (f₀ (can M u * x))
  simp only [can_ι hL] at t1 t2
  refine ⟨t1.1.2 (i x y), ?_⟩
  rw [t2.2, integral_prod_symm _ (t2.1.1 (t1.1.2 (i x y))), ← ((isIntertwiningIntegral_iff_symmetricEntries hL h₂).1 b x y).2, mul_comm D, mul_assoc,
    ← integral_const_mul]
  simp only [nn_add hL, mul_assoc, ((isIntertwiningIntegral_iff_symmetricEntries hL h₁).1 a _ y).2]
def sg (du : Bool) : ℤ := if du then 1 else -1
def rv (du : Bool) (i : Fin n) : Fin n := if du then i else i.rev
def cond (du : Bool) (L L' : Fin n → ℤ) (i j : Fin n) : Prop :=
  sg du * (L (rv du i) + L (rv du j)) < 0 ∧ 0 < sg du * (L' (rv du i) + L' (rv du j))
open Classical in
def TT (du : Bool) (L L' : Fin n → ℤ) : Finset (Sym2 (Fin n)) :=
  Finset.univ.filter fun p => ∃ i j, p = s(i, j) ∧ cond du L L' i j
theorem mem_TT {du} {L L' : Fin n → ℤ} {i j} : s(i, j) ∈ TT du L L' ↔ cond du L L' i j := by
  simp only [TT, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨a, b, e, h⟩ => ?_, fun h => ⟨i, j, rfl, h⟩⟩
  rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · simpa only [cond, add_comm] using h
theorem hasT (du) {L L' : Fin n → ℤ} (h : Antitone L) (h' : Antitone L')
    (hm : ∀ i j, sg du * (L i + L j) ≤ 0 ∨ 0 ≤ sg du * (L' i + L' j)) :
    HasSymmetricSupport du (localUnipotentRadicalSp v L' ⊓ localUnipotentRadicalSp v (-L)) (TT du L L') := fun g => by
  have o : ∀ i j, L' i ≤ L' j ∨ L j ≤ L i := fun i j => (le_total j i).imp (h' ·) (h ·)
  have : g ∈ localUnipotentRadicalSp v L' ⊓ localUnipotentRadicalSp v (-L) ↔ ∀ a b, wtL L' a ≤ wtL L' b ∨ wtL (-L) a ≤ wtL (-L) b →
      g.val a b = (1 : Matrix _ _ _) a b := by
    simp only [Subgroup.mem_inf, mem_unipotentRadicalSp, Rad, or_imp, forall_and]
  rw [this]; simp only [mem_TT]
  refine ⟨fun H => ?_, ?_⟩
  · have e1 : g.val.toBlocks₁₁ = 1 := Matrix.ext fun i j => (H (.inl i) (.inl j)
      (by simpa [wtL] using o i j)).trans (by simp [Matrix.one_apply])
    have e2 : g.val.toBlocks₂₂ = 1 := Matrix.ext fun i j => (H (.inr i) (.inr j)
      (by simpa [wtL] using o j i)).trans (by simp [Matrix.one_apply])
    have sp := SymplecticGroup.mem_iff.1 g.2
    have eb := (fromBlocks_toBlocks g.val).symm
    cases du
    · have e3 : g.val.toBlocks₁₂ = 0 := Matrix.ext fun i j => (H (.inl i) (.inr j)
        (by have := hm i j; simp [wtL, sg] at *; omega)).trans (by simp)
      rw [e1, e2, e3] at eb
      rw [eb] at sp
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply] at sp
      refine ⟨⟨-g.val.toBlocks₂₁.submatrix Fin.rev Fin.rev, IsSymm.neg (IsSymm.submatrix ?_ _)⟩,
        Subtype.ext ?_, fun i j e => ?_⟩
      · exact add_neg_eq_zero.1 sp
      · rw [ι_val_f]; conv_rhs => rw [eb]
        congr 1; ext i j; simp
      · simpa [toBlocks₂₁] using H (.inr i.rev) (.inl j.rev) (by simp [wtL, sg, cond, rv] at *; omega)
    · have e3 : g.val.toBlocks₂₁ = 0 := Matrix.ext fun i j => (H (.inr i) (.inl j)
        (by have := hm i j; simp [wtL, sg] at *; omega)).trans (by simp)
      rw [e1, e2, e3] at eb
      rw [eb] at sp
      simp [Matrix.J, fromBlocks_transpose, fromBlocks_multiply] at sp
      refine ⟨⟨g.val.toBlocks₁₂, ?_⟩, Subtype.ext eb.symm, fun i j e => ?_⟩
      · exact (add_neg_eq_zero.1 sp).symm
      · simpa [toBlocks₁₂] using H (.inl i) (.inr j) (by simp [wtL, sg, cond, rv] at *; omega)
  · rintro ⟨b, rfl, hb⟩
    cases du
    · rw [ι_val_f]
      rintro (i | i) (j | j) e <;> simp [Matrix.one_apply]
      exact hb _ _ (by simp [wtL, sg, cond, rv] at *; omega)
    · rw [ι_val_t]
      rintro (i | i) (j | j) e <;> simp [Matrix.one_apply]
      exact hb _ _ (by simp [wtL, sg, cond, rv] at *; omega)
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
theorem l0_anti (du) : StrictAnti (𝔣.l0 du) := fun i j h => by
  have : (i : ℕ) < j := h
  cases du <;> simp [Fam.l0] <;> omega
theorem l0_neg (du i) : sg du * 𝔣.l0 du i < 0 := by
  have := i.2
  cases du <;> simp [Fam.l0, sg] <;> omega
theorem l0_pos (du i) : 0 < sg du * 𝔣.l0 (!du) i := by
  have := l0_neg (𝔣 := 𝔣) (!du) i
  cases du <;> simpa [sg] using this
theorem up_anti {l : 𝔣.Ch} (h : StrictAnti l) : Antitone (𝔣.up l) := h.antitone.comp_monotone 𝔣.β.mono
theorem inductionInStages_unipotent_mul (hL : StLift M) (hA : InAdm 𝔣) (du) : ∃ c : ℂ, c ≠ 0 ∧ (du = false → c = 1) ∧
    ∀ z f, IsInducedSection M 𝔣 du z f → ∀ b x, toG M 𝔣 du f (nn M du b * x) =
      c • f ((w0 M)⁻¹ * M.nt b * (if du then x else w0 M * x)) 1 := by
  cases du
  · exact ⟨1, one_ne_zero, fun _ => rfl, fun z f _ b x => by simp [toG, nn, mul_assoc]⟩
  · obtain ⟨c, h, e⟩ := w0_sq hL hA
    exact ⟨c, fun h' => by simp [h'] at h, by simp, fun z f hf b x => by simp [toG, nn, mul_assoc, e _ _ _ hf]⟩
theorem stFact (hn : 1 ≤ n) (hL : StLift M) (hS : StStage M 𝔣) (hA : InAdm 𝔣) : StFact M 𝔣 := fun du => by
  obtain ⟨N, l, e, h0, hN, ha, hs⟩ := gallery 𝔣.β.r (sg du) (by cases du <;> simp [sg]) (𝔣.l0 du) (𝔣.l0 (!du))
    (l0_anti _) (l0_anti _) (l0_neg du) (l0_pos du)
  let τ : _ → _ → Fin N := fun a b => e.symm ⟨(min a b, max a b), min_le_max⟩
  have hτ : ∀ k ≤ N, ∀ a b, (k ≤ τ a b → sg du * (l k a + l k b) < 0) ∧
      ((τ a b : ℕ) < k → 0 < sg du * (l k a + l k b)) := fun k hk a b => by
    have := hs k hk (τ a b)
    simp only [τ, Equiv.apply_symm_apply] at this
    rcases le_total a b with h | h
    · simpa only [min_eq_left h, max_eq_right h, τ] using this
    · simpa only [min_eq_right h, max_eq_left h, add_comm, τ] using this
  have reg : ∀ k ≤ N, 𝔣.Reg (l k) := fun k hk a b =>
    ⟨fun h => by have := hτ k hk a b; rw [h] at this; omega, fun h h' => h ((ha k hk).injective h')⟩
  refine ⟨N, l, e, h0, hN, fun k => ⟨reg _ k.2.le, reg _ k.2, fun a b =>
    (ha _ k.2.le).lt_iff_gt.trans (ha _ k.2).lt_iff_gt.symm, ?_, fun a b h => ?_⟩, ?_⟩
  · have h1 := (hs _ k.2.le k).1 le_rfl
    have h2 := (hs _ k.2 k).2 (by omega)
    cases du <;> simp only [sg] at h1 h2 <;> simp at h1 h2 <;> omega
  · have : (τ a b : ℕ) ≠ k := fun t => h (by
      rw [← Fin.ext t]; simp only [τ, Equiv.apply_symm_apply]
      rcases le_total a b with h | h <;> simp [h])
    have h1 := hτ _ k.2.le a b
    have h2 := hτ (k + 1) k.2 a b
    cases du <;> simp only [sg, Bool.false_eq_true, if_false, if_true] at h1 h2 <;> omega
  obtain ⟨X, hX⟩ := k2_cof 𝔣 (Fintype.card (Sym2 (Fin n)) + 1)
  obtain ⟨c, _, _, hc⟩ := inductionInStages_unipotent_mul hL hA du
  refine ⟨2 * X, fun z hz D f hf hJ => ?_⟩
  have hz' : ∀ i, X ≤ (if du then -1 else 1) * (z i).re := fun i => by
    have a := l0_neg (𝔣 := 𝔣) du i
    have b := l0_pos (𝔣 := 𝔣) du i
    rw [h0, hN] at hz
    cases du
    · have := hz (.inl i) (.inr i) (by simp [wtL, sg] at *; omega) (by simp [wtL, sg] at *; omega)
      simp [wtL] at this ⊢; linarith
    · have := hz (.inr i) (.inl i) (by simp [wtL, sg] at *; omega) (by simp [wtL, sg] at *; omega)
      simp [wtL] at this ⊢; linarith
  obtain ⟨g, ⟨hg, eg⟩, -⟩ := ((hS.2 du).1 z).2 (f 0) (h0 ▸ hf 0 (Nat.zero_le _))
  have hT : ∀ k k', k ≤ k' → k' ≤ N → HasSymmetricSupport du (𝔣.S (l k) (l k')) (TT du (𝔣.up (l k)) (𝔣.up (l k'))) :=
    fun k k' h h' => hasT du (up_anti (ha k (h.trans h'))) (up_anti (ha k' h')) fun i j => by
      have h1 := hτ k (h.trans h') (𝔣.β.blk i) (𝔣.β.blk j)
      have h2 := hτ k' h' (𝔣.β.blk i) (𝔣.β.blk j)
      simp only [Fam.up]; omega
  have hm : ∀ k k', k ≤ N → k' ≤ N → ∀ i j, s(i, j) ∈ TT du (𝔣.up (l k)) (𝔣.up (l k')) ↔
      k ≤ τ (𝔣.β.blk (rv du i)) (𝔣.β.blk (rv du j)) ∧ (τ (𝔣.β.blk (rv du i)) (𝔣.β.blk (rv du j)) : ℕ) < k' :=
    fun k k' h h' i j => by
      have h1 := hτ k h (𝔣.β.blk (rv du i)) (𝔣.β.blk (rv du j))
      have h2 := hτ k' h' (𝔣.β.blk (rv du i)) (𝔣.β.blk (rv du j))
      simp only [mem_TT, cond, Fam.up]; omega
  have main : ∀ k, 1 ≤ k → k ≤ N → IsIntertwiningIntegral M 𝔣 (l 0) (l k) (∏ j ∈ Finset.range k, D j) (f 0) (f k) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact fun h => by simpa using hJ 0 h
    | succ k hk ih =>
      intro h
      rw [Finset.prod_range_succ]
      refine step hL (hT 0 k (by omega) (by omega)) (hT k (k + 1) (by omega) h) ?_ ?_ (ih (by omega)) (hJ k h)
        fun x y => ?_
      · convert hT 0 (k + 1) (by omega) h using 1
        ext p; induction p using Sym2.ind with | _ i j => ?_
        rw [Finset.mem_union, hm _ _ (by omega) (by omega), hm _ _ (by omega) h, hm _ _ (by omega) h]; omega
      · refine Finset.disjoint_left.2 fun p => ?_
        induction p using Sym2.ind with | _ i j => ?_
        rw [hm _ _ (by omega) (by omega), hm _ _ (by omega) h]; omega
      · simp only [← eg, hc z g hg, map_smul]
        exact (intg hL (vSec_rt_of_vSec M hg _) (hX du z hz' y) _ ex_cont mu_ball).smul c
  exact main N (e.symm ⟨(𝔣.β.blk ⟨0, hn⟩, 𝔣.β.blk ⟨0, hn⟩), le_rfl⟩).pos le_rfl
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
theorem poly_le (D : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → (1 + s) ^ D ≤ C * qv v ^ (2 * s) := by
  refine ⟨D.factorial * Real.exp 1, by positivity, fun s hs => ?_⟩
  have h := Real.pow_div_factorial_le_exp (1 + s) (by positivity) D
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h
  have : Real.exp s ≤ qv v ^ (2 * s) := by
    rw [Real.rpow_mul (residueCard_pos₃ v).le, ← Real.exp_one_rpow]
    refine Real.rpow_le_rpow (by positivity) ?_ hs
    have := Real.exp_one_lt_three; have := two_le_residueCard₃ v
    rw [Real.rpow_two]; nlinarith
  calc _ ≤ _ := h
    _ = D.factorial * Real.exp 1 * Real.exp s := by ring
    _ ≤ _ := by gcongr
theorem whittaker_majorant_of_jacquet (hA : InAdm 𝔣) (hE : InExpGL 𝔣) (h22 : WhittakerBoundGL 𝔣 ψ) {Λ} (hΛ : 𝔣.Jac ψ Λ) (Y : ℕ) (du) (z : 𝔣.Z)
    (hz : ∀ i, (Y + n + 2 : ℝ) < (if du then -1 else 1) * (z i).re) (a₀) :
    K2 𝔣 (Λ z ∘ₗ rtL a₀) du z Y := fun ξ hξ => by
  have q := residueCard_pos₃ v
  have q1 := one_lt_residueCard₇ v
  obtain ⟨a₁, e₁⟩ : ∃ a₁, signedDualTwist du a₁ = a₀ := by
    cases du
    · exact ⟨a₀, rfl⟩
    · exact ⟨starGL ((dSign n _)⁻¹ * a₀), by simp [signedDualTwist]⟩
  set Z := ∑ i, |(z i).re|
  have hZ : ∀ i, |(z i).re| ≤ Z := fun i =>
    Finset.single_le_sum (f := fun i => |(z i).re|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨C, c, D, h⟩ := h22 hA hE Λ hΛ du _ (flat_ext hξ (one_mem _)) Z
  replace h := fun μ k hk => (h z hZ μ k hk).2
  simp only [sub_self, mono_zero', one_smul] at h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ∑ j, ‖a₁.val i j‖) q1
  have hm' : ∀ i j, ‖a₁.val i j‖ ≤ qv v ^ m := fun i j =>
    ((Finset.single_le_sum (f := fun j => ‖a₁.val i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖a₁.val i j‖) (fun _ _ => by positivity) (Finset.mem_univ i))).trans hm.le
  obtain ⟨C', C0, hC'⟩ := poly_le (v := v) D
  refine ⟨|C| * (1 + n * m) ^ D * C' * qv v ^ (n * m * (n + Z) : ℝ) * ‖a₁.val.det‖ ^ Y, fun a ha => ?_⟩
  obtain ⟨u, μ, k, hk, hu, e⟩ := iwasawa_GL (a₁ * a)
  obtain ⟨π, hb⟩ := h μ k hk
  have hμ : ∀ i, 0 ≤ (μ i : ℝ) + m := fun i => by
    have := norm_mul_entry_le_nonarchimedean (by positivity) zero_le_one hm' (ha.mul (mem_integralGLSubgroup.1 hk).2) i i
    rw [← Units.val_mul, ← Units.val_mul, ← mul_assoc, e, mul_inv_cancel_right] at this
    simp only [tμ, Units.val_mul, diagonalGL_val, mul_diagonal, hu i i le_rfl, one_apply_eq, one_mul, mul_one,
      norm_unif_zpow] at this
    rw [← zpow_natCast, zpow_le_zpow_iff_right₀ q1] at this
    exact_mod_cast (by omega : 0 ≤ μ i + m)
  have hd : ‖a₁.val.det‖ * ‖a.val.det‖ = qv v ^ (-∑ i, (μ i : ℝ)) := by
    rw [← norm_mul, ← det_mul, ← Units.val_mul, e, Units.val_mul, Units.val_mul, det_mul, det_mul, hu.det,
      one_mul, norm_mul, norm_det_integralGLSubgroup hk, mul_one, norm_det_tμ, ← Real.rpow_intCast]; push_cast; rfl
  rw [LinearMap.comp_apply, rightTranslateLinear_apply, rightTranslate_rightTranslate, ← e₁, ← LA.signedDualTwist_mul₂, e, mul_assoc u, functional_rt_twd_uniT_mul hΛ du hξ hu, norm_mul,
    Circle.norm_coe, one_mul]
  refine hb.trans ?_
  set s := ∑ i, ((μ i : ℝ) + m) with hs
  have s0 : 0 ≤ s := Finset.sum_nonneg fun i _ => hμ i
  have hs' : ∑ i, (μ i : ℝ) = s - n * m := by simp [hs, Finset.sum_add_distrib]
  have p1 : (1 + ∑ i, |(μ i : ℝ)|) ^ D ≤ (1 + n * m) ^ D * (C' * qv v ^ (2 * s)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hC' s s0) (by positivity))
    rw [← mul_pow]
    have : ∑ i, |(μ i : ℝ)| ≤ s + n * m := by
      refine (Finset.sum_le_sum (g := fun i => (μ i : ℝ) + m + m) fun i _ => abs_le.2 ⟨by linarith [hμ i], ?_⟩).trans
        (by simp [hs, Finset.sum_add_distrib])
      have : (0 : ℝ) ≤ m := by positivity
      linarith
    have : 0 ≤ (n : ℝ) * m * s := by positivity
    gcongr; nlinarith
  have p2 : δnh v μ * qv v ^ (-∑ i, μ i * (sgn 𝔣 du z (𝔣.β.blk (π i))).re) * qv v ^ (2 * s) ≤
      qv v ^ (n * m * (n + Z) : ℝ) * (‖a₁.val.det‖ * ‖a.val.det‖) ^ Y := by
    rw [hd, LC.δnh_eq, ← Real.rpow_mul_natCast q.le, ← Real.rpow_add q, ← Real.rpow_add q, ← Real.rpow_add q]
    refine Real.rpow_le_rpow_of_exponent_le q1.le ?_
    have t : ∀ i : Fin n, -(((n : ℝ) - 1) / 2 - i) * μ i - μ i * (sgn 𝔣 du z (𝔣.β.blk (π i))).re ≤
        -(Y + 2) * ((μ i : ℝ) + m) + m * (n + Z) := fun i => by
      have h1 : (Y + n + 2 : ℝ) < (sgn 𝔣 du z (𝔣.β.blk (π i))).re := by
        have := hz (𝔣.β.blk (π i)); cases du <;> simpa [sgn] using this
      have h2 : (sgn 𝔣 du z (𝔣.β.blk (π i))).re ≤ Z := by
        have := abs_le.1 (hZ (𝔣.β.blk (π i))); cases du <;> simp [sgn] <;> linarith
      have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have h4 : (0 : ℝ) ≤ i := by positivity
      have h5 : (0 : ℝ) ≤ m := by positivity
      have a1 := mul_nonneg (hμ i) (show 0 ≤ (sgn 𝔣 du z (𝔣.β.blk (π i))).re + (((n : ℝ) - 1) / 2 - i) - (Y + 2) by linarith)
      have a2 := mul_nonneg h5 (show 0 ≤ n + Z - ((sgn 𝔣 du z (𝔣.β.blk (π i))).re + (((n : ℝ) - 1) / 2 - i)) by linarith)
      nlinarith
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => t i
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← hs] at this
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have : (0 : ℝ) ≤ n * m * Y := by positivity
    rw [hs']; nlinarith
  have d0 : 0 ≤ δnh v μ := by rw [LC.δnh_eq]; positivity
  calc _ ≤ |C| * δnh v μ * qv v ^ (-∑ i, μ i * (sgn 𝔣 du z (𝔣.β.blk (π i))).re) *
        ((1 + n * m) ^ D * (C' * qv v ^ (2 * s))) := by gcongr; exact le_abs_self C
    _ = |C| * (1 + n * m) ^ D * C' * (δnh v μ * qv v ^ (-∑ i, μ i * (sgn 𝔣 du z (𝔣.β.blk (π i))).re) *
        qv v ^ (2 * s)) := by ring
    _ ≤ |C| * (1 + n * m) ^ D * C' * (qv v ^ (n * m * (n + Z) : ℝ) * (‖a₁.val.det‖ * ‖a.val.det‖) ^ Y) := by gcongr
    _ = _ := by ring
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.IntertwiningOperatorMajorants
open AdelicSymplecticBasics
open LA
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v}
theorem mem_radical_inf_opposite_iff_symmetric (du) (g) : g ∈ 𝔣.S (𝔣.l0 du) (𝔣.l0 (!du)) ↔ ∃ b, ι du b = g := by
  have a := l0_neg (𝔣 := 𝔣) du
  have b := l0_pos (𝔣 := 𝔣) du
  refine (hasT du (up_anti (l0_anti du)) (up_anti (l0_anti (!du))) (fun i j => .inl ?_) g).trans
    (exists_congr fun _ => and_iff_left fun i j h => (h (mem_TT.2 ⟨?_, ?_⟩)).elim)
  all_goals simp only [Fam.up, mul_add]
  exacts [(add_neg (a _) (a _)).le, add_neg (a _) (a _), add_pos (b _) (b _)]
theorem ball_mono : Monotone (ball n v) := fun a b h x hx i j =>
  (hx i j).trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le (by exact_mod_cast h))
theorem ball_K {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) {m} {b : Sym n (Fv F v)} (h : b ∈ ball n v m) :
    symCongruence κ.val b ∈ ball n v m := fun i j => by
  have q := (zpow_pos (residueCard_pos₃ v) (m : ℤ)).le
  have k := (mem_integralGLSubgroup.1 hκ).1
  simpa using norm_mul_entry_le_nonarchimedean (by positivity) zero_le_one (norm_mul_entry_le_nonarchimedean zero_le_one q k h) k.transpose i j
theorem ball_cpt (m) : IsCompact (ball n v m) := by
  have : IsCompact {g : Matrix (Fin n) (Fin n) (Fv F v) | ∀ i j, ‖g i j‖ ≤ qv v ^ (m : ℤ)} := by
    exact (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_closedBall (0 : Fv F v) (qv v ^ (m : ℤ))).of_isClosed_subset
      (by simp only [Set.ofPred_forall]; exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (continuous_id.matrix_elem i j).norm continuous_const)
      fun g h i _ j _ => mem_closedBall_zero_iff.2 (h i j)
  exact sym_closedEmb.isCompact_preimage this
theorem measurePreserving_symCongruenceHomeomorph {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) : MeasurePreserving (symCongruenceHomeomorph κ) (volU n v) (volU n v) :=
  ⟨(symCongruenceHomeomorph κ).measurable, (addHaar_map_symmetricCongruence _ κ).trans (by simp [norm_det_integralGLSubgroup hκ])⟩
theorem setIntegral_ball_symCongruence {κ} (hκ : κ ∈ IntegralGLSubgroup v (Fin n)) (m) (G : Sym n (Fv F v) → ℂ) :
    ∫ b in ball n v m, G (symCongruence κ.val b) ∂volU n v = ∫ b in ball n v m, G b ∂volU n v := by
  rw [← (measurePreserving_symCongruenceHomeomorph hκ).setIntegral_preimage_emb (symCongruenceHomeomorph κ).measurableEmbedding G]
  have : symCongruenceHomeomorph κ ⁻¹' ball n v m = ball n v m := Set.ext fun b => ⟨fun h => by
    simpa [symCongruenceHomeomorph, symCongruence_symCongruence] using ball_K (inv_mem hκ) h, ball_K hκ⟩
  rw [this]; rfl
theorem lim_ball {G : Sym n (Fv F v) → ℂ} (h : Integrable G (volU n v)) :
    Tendsto (fun m => ∫ b in ball n v m, G b ∂volU n v) atTop (𝓝 (∫ b, G b ∂volU n v)) := by
  have := tendsto_setIntegral_of_monotone (μ := volU n v) (fun m => (ball_closed m).measurableSet) ball_mono
    h.integrableOn
  rwa [Set.iUnion_eq_univ_iff.2 ball_ex, Measure.restrict_univ] at this
theorem tw_not (du) (h : GL (Fin n) (Fv F v)) : tw du (tw du h) = h := LB.tw_tw du h
theorem comm (hL : StLift M) (hS : StStage M 𝔣) (hA : InAdm 𝔣) {du z f g} (hf : IsInducedSection M 𝔣 du z f)
    (hg : IsInducedSection M 𝔣 (!du) z g) {D c : ℂ}
    (H : ∀ x y, Integrable (fun b => evalCoefficient y 1 (f ((w0 M)⁻¹ * M.nt b * x))) (volU n v) ∧
      D * ∫ b, evalCoefficient y 1 (f ((w0 M)⁻¹ * M.nt b * x)) ∂volU n v = c * evalCoefficient y 1 (g x))
    (φ : 𝔣.Fn →ₗ[ℂ] ℂ) (hφ : Integrable (fun b => φ (f ((w0 M)⁻¹ * M.nt b))) (volU n v)) :
    D * ∫ b, φ (f ((w0 M)⁻¹ * M.nt b)) ∂volU n v = c * φ (g 1) := by
  have H' : ∀ y, ∀ h ∈ IntegralGLSubgroup v (Fin n), Integrable (fun b => evalCoefficient y h (f ((w0 M)⁻¹ * M.nt b))) (volU n v) ∧
      D * ∫ b, evalCoefficient y h (f ((w0 M)⁻¹ * M.nt b)) ∂volU n v = c * evalCoefficient y h (g 1) := fun y h hh => by
    have hκ := tw_K (!du) hh
    obtain ⟨a, b⟩ := H (M.mt (tw (!du) h) * 1) y
    have e : ∀ ξ : 𝔣.Fn, evalCoefficient y 1 (rt h ξ) = evalCoefficient y h ξ := fun ξ => by simp [evalCoefficient]
    simp only [vectorSection_bigCell_mul_leviLift hL hf hκ, section_apply_mt_mul hL hg, tw_not, map_smul, e, norm_det_integralGLSubgroup hκ, Complex.ofReal_one,
      Complex.one_cpow, smul_eq_mul, integral_const_mul] at a b
    simp only [mul_one] at a b
    have mp := measurePreserving_symCongruenceHomeomorph (inv_mem hκ)
    have γ := γ_ne M (tw (!du) h)
    refine ⟨(mp.integrable_comp_emb (symCongruenceHomeomorph _).measurableEmbedding).1
      ((integrable_const_mul_iff (IsUnit.mk0 _ γ) _).1 a), mul_left_cancel₀ γ ?_⟩
    rw [← mp.integral_comp (symCongruenceHomeomorph _).measurableEmbedding]
    exact (mul_left_comm _ _ _).trans (b.trans (mul_left_comm _ _ _))
  obtain ⟨m₁, h₁⟩ := exists_vectorSection_mul_congruenceLeviLift hL hf
  obtain ⟨m, hm, h₂⟩ := exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace (hg.1 1)) (m₁ + 1)
  choose I hI eI using fun N => vec_int (volU n v) (ball_cpt N) (isLocallyConstant_apply_mul_nt hL hf.2.2.2 (w0 M)⁻¹) (𝔣.InducedFamilySpace z)
    fun _ => hf.1 _
  have fix : ∀ N, ∀ h ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt h (I N) = I N := fun N h hh => by
    have hκ := tw_c (!du) (principalCongruenceSubgroupGL_anti (show m₁ ≤ m by omega) hh)
    refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => ?_)
    rw [map_sub, sub_eq_zero, eI N φ, show φ (rt h (I N)) = _ from eI N (φ ∘ₗ rtL h),
      ← setIntegral_ball_symCongruence (inv_mem (principalCongruenceSubgroupGL_le₄ _ hκ))]
    refine congrArg _ (funext fun b => congrArg φ ?_)
    have := vectorSection_bigCell_mul_leviLift hL hf (principalCongruenceSubgroupGL_le₄ _ hκ) b 1
    rw [mul_one, mul_one, h₁ _ hκ, tw_not] at this
    exact (smul_right_injective _ (γ_ne M _) this).symm
  have := LB.Pi_adm hA z (show 0 < m by omega)
  let T : LB.fx (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m) →ₗ[ℂ] 𝔣.Fn := (𝔣.InducedFamilySpace z).subtype ∘ₗ Submodule.subtype _
  let d : ℕ → LB.fx (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m) := fun N =>
    ⟨⟨D • I N - c • g 1, sub_mem (Submodule.smul_mem _ _ (hI N)) (Submodule.smul_mem _ _ (hg.1 1))⟩,
      fun h hh => Subtype.ext (by simp only [IsRightInvariantSpace.rep_val, rightTranslate_sub, rightTranslate_smul, fix N h hh, h₂ h hh])⟩
  have lim : ∀ χ : 𝔣.Fn →ₗ[ℂ] ℂ, Integrable (fun b => χ (f ((w0 M)⁻¹ * M.nt b))) (volU n v) →
      Tendsto (fun N => (χ ∘ₗ T) (d N)) atTop (𝓝 (D * ∫ b, χ (f ((w0 M)⁻¹ * M.nt b)) ∂volU n v - c * χ (g 1))) :=
    fun χ h => by simpa [T, d, eI] using ((lim_ball h).const_mul D).sub_const (c * χ (g 1))
  refine sub_eq_zero.1 (tendsto_nhds_unique (lim φ hφ) (fd_lim
    (fun p : (∀ i, (𝔣.δ i).V) × IntegralGLSubgroup v (Fin n) => evalCoefficient p.1 p.2.1 ∘ₗ T) (fun w hw => ?_) d (fun p => ?_) _))
  · refine Subtype.ext (Subtype.ext (funext fun x => ?_))
    obtain ⟨l, p, k, hk, hQ, rfl⟩ := exists_parabolic_mul_integral 𝔣.β x
    rw [(Fam.mem_Pi.1 w.1.2).2 l p k hQ, hS.1 (w.1.1 k) fun y => hw (y, ⟨k, hk⟩)]; simp
  · simpa only [(H' p.1 _ p.2.2).2, sub_self] using lim _ (H' p.1 _ p.2.2).1
theorem whittakerIntertwiningConvergence_of_whittakerBoundGL (hL : StLift M) (hS : StStage M 𝔣) (hA : InAdm 𝔣) (hE : InExpGL 𝔣) (h22 : WhittakerBoundGL 𝔣 ψ) :
    WhittakerIntertwiningConvergence M 𝔣 := fun Λ hΛ du => by
  obtain ⟨c, c0, c1, hc⟩ := inductionInStages_unipotent_mul hL hA du
  refine ⟨c⁻¹, ((n * (n + 1) / 2 + 1 : ℕ) + n + 2 : ℝ), inv_ne_zero c0, fun h => by simp [c1 h],
    fun z hz D f g hf hg hJ x a => ?_⟩
  have i := intg hL (vSec_rt_of_vSec M hf x) (whittaker_majorant_of_jacquet hA hE h22 hΛ _ du z hz a) (volU n v) continuous_id fun m => by
    rw [Set.preimage_id, ball, symmetricVolume_ball, ← pow_mul, ← zpow_natCast, Nat.cast_mul]
  refine ⟨i, comm (c := c⁻¹) hL hS hA (vSec_rt_of_vSec M hf x) (vSec_rt_of_vSec M hg x) (fun x' y => ?_) (Λ z ∘ₗ rtL a) i |>.trans
    (by simp)⟩
  obtain ⟨x₀, e₀, e₁⟩ : ∃ x₀, (if du then x₀ else w0 M * x₀) = x' * x ∧ toG M 𝔣 (!du) g x₀ = g (x' * x) 1 := by
    cases du
    · exact ⟨(w0 M)⁻¹ * (x' * x), by simp, by simp [toG]⟩
    · exact ⟨x' * x, rfl, rfl⟩
  obtain ⟨h1, h2⟩ := hJ x₀ y
  have t := transport (volU n v) (ι_emb du) (ι_add du) (mem_radical_inf_opposite_iff_symmetric (𝔣 := 𝔣) du) (Kv n v)
    (by simpa only [ι_K] using symmetricVolume_integral_eq_one) fun u => 𝔣.cof y (toG M 𝔣 du f (can M u * x₀))
  rw [t.1] at h1; rw [t.2, e₁] at h2
  simp only [can_ι hL, hc z f hf, e₀, map_smul, smul_eq_mul, integral_const_mul] at h1 h2
  simp only [evalCoefficient, LinearMap.comp_apply, LinearMap.proj_apply, rightTranslate_apply₂, mul_assoc _ x' x]
  exact ⟨(integrable_const_mul_iff (IsUnit.mk0 _ c0) _).1 h1, by rw [← h2]; field_simp⟩
end SymplecticTransfer.IntertwiningOperatorMajorants
end
end
